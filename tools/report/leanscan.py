"""Scanner for the declaration files of the Lean library (lean/Paper/{Defs,Statements,Cited}).

It splits a file into its top-level commands, following Lean's lexical rules for comments
(`--` line comments, nested `/- ... -/` block comments, doc comments `/-- ... -/` and module doc
comments `/-! ... -/`) and string literals, and tracks `namespace`/`section`/`end` scopes and the
`variable` commands in scope.  A declaration is a top-level doc comment followed by the command it
documents.  Only the layout conventions of the library are assumed: top-level commands start at
column 0, and the lines of a command after its first line are indented (except for a few
continuation forms such as `| ...`, `deriving`, `where`).
"""

import re
from dataclasses import dataclass, field

DECL_KEYWORDS = (
    "def", "theorem", "lemma", "structure", "inductive", "abbrev", "irreducible_def",
    "instance", "class", "opaque", "axiom", "example", "coinductive",
)
MODIFIERS = ("noncomputable", "private", "protected", "partial", "unsafe", "nonrec", "scoped",
             "local")
# Column-0 lines that continue the preceding command.
CONTINUATIONS = ("|", "deriving", "where", "termination_by", "decreasing_by", ")", "]", "}", "⟩",
                 "with", ":=")


def comment_spans(text):
    """Return the block comments of `text` as (start, end, kind) with kind in {'doc', 'mod',
    'plain'} (end exclusive), and the line comments as (start, end, 'line').  Nested block comments
    are part of the outer span."""
    spans = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            spans.append((i, j, "line"))
            i = j
        elif text.startswith("/-", i):
            kind = "doc" if text.startswith("/--", i) and not text.startswith("/--/", i) else (
                "mod" if text.startswith("/-!", i) else "plain")
            depth, j = 1, i + 2
            while j < n and depth > 0:
                if text.startswith("/-", j):
                    depth += 1
                    j += 2
                elif text.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            if depth:
                raise ValueError("unterminated comment at offset %d" % i)
            spans.append((i, j, kind))
            i = j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            i = j + 1
        else:
            i += 1
    return spans


@dataclass
class Decl:
    file: str            # path relative to the repository root
    line: int            # 1-based line of the doc comment
    doc: str             # content of the doc comment, without the delimiters
    code: str            # the documented command (with a preceding `open ... in`), verbatim
    keyword: str         # def, theorem, structure, ...
    short_name: str      # the name as written (empty for an anonymous instance)
    full_name: str       # with the enclosing namespaces
    variables: list = field(default_factory=list)  # `variable` commands in scope, verbatim
    code_line: int = 0   # 1-based line of the declaration's first line (after the doc comment)
    code_lines: int = 0  # number of lines of the declaration (without an `open ... in` prefix)


@dataclass
class FileInfo:
    path: str
    module_doc: str
    decls: list
    undocumented: list   # (line, text) of declaration commands without a doc comment


def _first_word(s):
    m = re.match(r"\S+", s)
    return m.group(0) if m else ""


def parse_header(code):
    """Return (keyword, name) of a declaration command."""
    s = code
    # drop `open ... in` / `set_option ... in` prefixes and attributes
    while True:
        s = s.lstrip()
        m = re.match(r"(open|set_option)\b[^\n]*?\bin\b", s)
        if m:
            s = s[m.end():]
            continue
        if s.startswith("@["):
            depth, j = 0, 0
            while j < len(s):
                if s[j] == "[":
                    depth += 1
                elif s[j] == "]":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            s = s[j + 1:]
            continue
        w = _first_word(s)
        if w in MODIFIERS:
            s = s[len(w):]
            continue
        break
    w = _first_word(s)
    if w not in DECL_KEYWORDS:
        raise ValueError("no declaration keyword in: %r" % code[:200])
    rest = s[len(w):].lstrip()
    if w == "instance":
        # `instance (priority := n) name : T` or anonymous `instance : T`
        rest = re.sub(r"^\(priority\s*:=[^)]*\)\s*", "", rest)
        m = re.match(r"([^\s:({\[]+)\s*[:({\[]", rest)
        name = m.group(1) if m and not rest.startswith(":") else ""
        return w, name
    if w == "example":
        return w, ""
    m = re.match(r"[^\s:({\[⦃]+", rest)
    if not m:
        raise ValueError("no name in: %r" % code[:200])
    name = m.group(0)
    if name.startswith("«"):
        name = name
    return w, name


def classify(line):
    """Classify a column-0 command line."""
    w = _first_word(line)
    if w in ("namespace",):
        return "namespace"
    if w == "end":
        return "end"
    if w == "section" or (w == "noncomputable" and _first_word(line[len(w):].lstrip()) == "section"):
        return "section"
    if w in ("open", "set_option", "omit", "include"):
        return "open_in" if re.search(r"\bin\s*$", line) else w
    if w in ("variable", "universe", "attribute", "import", "export"):
        return w
    if w.startswith("#"):
        return "hash"
    if w.startswith("@[") or w in DECL_KEYWORDS or w in MODIFIERS:
        return "decl"
    if any(line.startswith(c) for c in CONTINUATIONS):
        return "cont"
    return "other"


def scan_file(path, relpath):
    text = open(path, encoding="utf-8").read()
    lines = text.split("\n")
    starts = []
    off = 0
    for ln in lines:
        starts.append(off)
        off += len(ln) + 1
    spans = [s for s in comment_spans(text) if s[2] != "line"]
    # map: line index -> block comment span that starts at column 0 of that line
    span_at_line = {}
    inside = [False] * len(lines)
    k = 0
    for i, st in enumerate(starts):
        while k < len(spans) and spans[k][1] <= st:
            k += 1
        if k < len(spans) and spans[k][0] < st < spans[k][1]:
            inside[i] = True
        if k < len(spans) and spans[k][0] == st:
            span_at_line[i] = spans[k]

    # events: (line index, kind, payload)
    events = []
    i = 0
    while i < len(lines):
        ln = lines[i]
        if inside[i] or not ln or ln[0].isspace():
            i += 1
            continue
        if i in span_at_line:
            s0, s1, kind = span_at_line[i]
            end_line = text.count("\n", 0, s1)
            after = text[s1:starts[end_line] + len(lines[end_line])]
            events.append((i, {"doc": "doc", "mod": "mod", "plain": "comment"}[kind],
                           (s0, s1, end_line, after)))
            i = end_line + 1 if not after.strip() else end_line
            if after.strip():
                # a command on the same line as the end of the comment: treat as its own line
                events.append((end_line, "inline_after", after))
                i = end_line + 1
            continue
        if ln.startswith("--"):
            events.append((i, "linecomment", ln))
            i += 1
            continue
        events.append((i, classify(ln), ln))
        i += 1

    scopes = []          # list of dicts: kind, parts, vars
    module_doc = []
    decls = []
    undocumented = []
    pending_prefix = []  # `open ... in` lines preceding a doc comment
    STOP = {"doc", "mod", "comment", "linecomment", "namespace", "end", "section", "open",
            "open_in", "variable", "universe", "attribute", "import", "export", "omit",
            "include", "hash", "decl"}

    def ns_prefix():
        parts = []
        for s in scopes:
            if s["kind"] == "namespace":
                parts.extend(s["parts"])
        return parts

    def vars_in_scope():
        out = []
        for s in scopes:
            out.extend(s["vars"])
        return out + file_vars

    file_vars = []

    def command_text(e_idx):
        """Lines of the command starting at event e_idx (up to the next stopping event)."""
        i0 = events[e_idx][0]
        j = e_idx + 1
        while j < len(events) and events[j][1] not in STOP:
            j += 1
        i1 = events[j][0] if j < len(events) else len(lines)
        block = lines[i0:i1]
        while block and not block[-1].strip():
            block.pop()
        return block, j

    e = 0
    while e < len(events):
        li, kind, payload = events[e]
        if kind == "mod":
            s0, s1, _, _ = payload
            module_doc.append(text[s0 + 3:s1 - 2].strip())
            e += 1
        elif kind == "namespace":
            name = payload.split()[1]
            scopes.append({"kind": "namespace", "parts": name.split("."), "vars": []})
            e += 1
        elif kind == "section":
            scopes.append({"kind": "section", "parts": [], "vars": []})
            e += 1
        elif kind == "end":
            if not scopes:
                raise ValueError("%s:%d: unmatched end" % (relpath, li + 1))
            scopes.pop()
            e += 1
        elif kind == "variable":
            block, j = command_text(e)
            (scopes[-1]["vars"] if scopes else file_vars).append("\n".join(block))
            e = j
        elif kind == "open_in":
            pending_prefix.append(payload)
            e += 1
        elif kind == "doc":
            s0, s1, end_line, after = payload
            doc = text[s0 + 3:s1 - 2]
            if e + 1 >= len(events):
                raise ValueError("%s:%d: doc comment at end of file" % (relpath, li + 1))
            # the documented command: the next event (attributes/keyword line)
            nxt = e + 1
            if events[nxt][1] not in ("decl", "inline_after"):
                raise ValueError("%s:%d: doc comment not followed by a declaration (%s: %r)"
                                 % (relpath, li + 1, events[nxt][1], events[nxt][2]))
            if events[nxt][1] == "inline_after":
                # `/-- doc -/ def ...` on one line: the code starts after the comment
                block, j = command_text(nxt)
                block[0] = payload[3].lstrip()
            else:
                block, j = command_text(nxt)
            code = "\n".join(pending_prefix + block)
            pending_prefix = []
            kw, name = parse_header("\n".join(block))
            if name.startswith("_root_."):
                full = name[len("_root_."):]
            elif name:
                full = ".".join(ns_prefix() + [name])
            else:
                full = ""
            decls.append(Decl(relpath, li + 1, doc, code, kw, name, full, vars_in_scope(),
                              events[nxt][0] + 1, len(block)))
            e = j
        elif kind == "decl":
            block, j = command_text(e)
            undocumented.append((li + 1, "\n".join(pending_prefix + block)))
            pending_prefix = []
            e = j
        else:
            if pending_prefix and kind not in ("comment", "linecomment"):
                raise ValueError("%s:%d: `open ... in` not followed by a doc comment"
                                 % (relpath, li + 1))
            e += 1
    if scopes:
        raise ValueError("%s: unclosed scopes %r" % (relpath, scopes))
    return FileInfo(relpath, "\n\n".join(module_doc), decls, undocumented), events
