#!/usr/bin/env python3
"""Generate the table of the changes to the frozen files (report/gen/frozen_changes.tex).

The table lists every change to the frozen files (lean/Paper/Defs, lean/Paper/Cited,
lean/Paper/Statements) since the original freeze, the tag `frozen-r0`: the changes of the history
`git diff frozen-r0 frozen -- <frozen files>`, where the tag `frozen` marks the freeze of the
statements of the current version of the paper, and the changes of the working tree since the tag
`frozen` (`git diff frozen -- <frozen files>`, normally empty).  See gen_frozen_diff.py.

Source: report/gen/frozen_changes.md, with one heading "## lean/Paper/..." for each frozen file
that changed after the original freeze other than by the renumbering of line references, followed
by a Markdown table with the columns

    declaration | change | reason

and one row per change (a row may name several declarations, each in a code span, with the names
relative to Paper.Defs, Paper.Cited or Paper.Statements).  A cell is inline Markdown (code spans,
emphasis), converted by mdtex.py; a literal "|" outside a code span is written "\\|".  The kind of
a change is read from the first words of its change cell: "New definition(s)" and "New
statement(s)" for declarations added after the freeze, "Docstring(s) only" for changes of
docstrings alone (the Lean text unchanged), anything else for a change of the Lean text.

A last heading "## Line references renumbered ..." has a table with the columns

    files | change | reason

with one row per group of files (the first cell holds one or more glob patterns in code spans, such
as `lean/Paper/Defs/*.lean`): a revision of the paper changed its line numbers, and the references
to them were renumbered.  A declaration (or module docstring) of a file of such a group that no row
names is accepted if its only changes are this renumbering: every changed line of the original
version is replaced by a line that differs from it only in numbers, each changed number n becoming
m(n), where m is the correspondence between the lines of the version of main.tex at `frozen-r0`
and those of the version at `frozen` (gen_frozen_diff.line_correspondence).  A file whose only changes are of this kind needs no heading.

Checks against the history diff (the declarations are located with leanscan.py in the version of
each file at `frozen` and at `frozen-r0`):
  * the headings are files that the diff changes, and every changed file has a heading or is
    covered by a renumbering group in which all its changes are renumberings;
  * every declaration whose docstring or Lean text the diff changes is named in the declaration
    column of its file, or its changes are renumberings in a file of a renumbering group; changed
    module docstrings (and section headings) need a row whose declaration cell says "module
    docstring", changed imports one that says "imports", unless the change is a renumbering (the
    lines namespace, section and end, which enclose the declarations, are not counted);
  * every name of the declaration column is a declaration of the file (either version);
  * the kinds agree with the diff: a "New" declaration is absent from the version at `frozen-r0`, a
    "Docstring only" declaration has no changed line outside its docstring, and the declarations
    of the other rows exist in both versions and have a changed line outside their docstrings;
  * the working tree does not differ from the tag `frozen` in the frozen files.
The text before the table says whether this difference is empty and gives the counts of the rows.
A row whose reason starts with "Revision n" is checked against the part of the history made for the
n-th revision of the paper (gen_frozen_diff.segments), the other rows against the part before the
first revision.
The output depends only on the source and the repository (deterministic).

Usage:
  gen_frozen_changes.py           write report/gen/frozen_changes.tex
  gen_frozen_changes.py --check   only check, write nothing
Exit status 1 if a check fails (the table is written anyway, unless --check).
"""

import argparse
import fnmatch
import os
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mdtex  # noqa: E402
import leanscan  # noqa: E402
import gen_frozen_diff as gfd  # noqa: E402

ROOT = gfd.ROOT
SRC = os.path.join(ROOT, "report", "gen", "frozen_changes.md")
OUT = os.path.join(ROOT, "report", "gen", "frozen_changes.tex")
COLUMNS = ("declaration", "change", "reason")
GROUP_COLUMNS = ("files", "change", "reason")
WIDTHS = (0.25, 0.44, 0.28)
HEADER = ("Declaration", "Change", "Reason")
PREFIXES = ("Paper.Defs.", "Paper.Cited.", "Paper.Statements.", "Paper.")


# ---------------------------------------------------------------- the Markdown source

def split_row(line):
    """Split a table row at the bars outside code spans that are not escaped as "\\|"."""
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|") and not s.endswith("\\|"):
        s = s[:-1]
    cells, cur, i = [], [], 0
    while i < len(s):
        c = s[i]
        if c == "`":
            j = i
            while j < len(s) and s[j] == "`":
                j += 1
            k = s.find(s[i:j], j)
            if k < 0:
                cur.append(s[i:])
                break
            cur.append(s[i:k + j - i])
            i = k + j - i
            continue
        if c == "\\" and i + 1 < len(s) and s[i + 1] == "|":
            cur.append("|")
            i += 2
            continue
        if c == "|":
            cells.append("".join(cur).strip())
            cur = []
        else:
            cur.append(c)
        i += 1
    cells.append("".join(cur).strip())
    return cells


def parse(text):
    files, groups, cur, problems = [], [], None, []
    for n, line in enumerate(text.split("\n"), 1):
        m = re.match(r"^##\s+(.*)$", line)
        if m:
            head = m.group(1).strip().strip("`")
            if head.lower().startswith("line references renumbered"):
                cur = {"group": True, "title": head, "rows": []}
                groups.append(cur)
            else:
                cur = {"path": head, "rows": []}
                files.append(cur)
            continue
        if not line.lstrip().startswith("|"):
            continue
        if re.fullmatch(r"\s*\|(\s*:?-{3,}:?\s*\|)+\s*", line):
            continue
        cells = split_row(line)
        if [c.lower() for c in cells] in (list(COLUMNS), list(GROUP_COLUMNS)):
            continue
        if cur is None:
            problems.append("line %d: table row before any heading" % n)
            continue
        if len(cells) != len(COLUMNS):
            problems.append("line %d: %d cells instead of %d" % (n, len(cells), len(COLUMNS)))
            continue
        if cur.get("group"):
            row = dict(zip(GROUP_COLUMNS, cells))
            row["line"] = n
            row["globs"] = re.findall(r"`([^`]+)`", row["files"])
            if not row["globs"]:
                problems.append("line %d: a renumbering row without a file pattern" % n)
            cur["rows"].append(row)
            continue
        row = dict(zip(COLUMNS, cells))
        row["line"] = n
        row["names"] = re.findall(r"`([^`]+)`", row["declaration"])
        row["kind"] = kind_of(row["change"])
        cur["rows"].append(row)
    return files, groups, problems


def kind_of(change):
    c = change.lstrip("*_ ").lower()
    if c.startswith(("new definition", "new statement")):
        return "new"
    if c.startswith(("docstring only", "docstrings only")):
        return "doc"
    return "code"


# ---------------------------------------------------------------- the diff

def changed_lines(diff):
    """For each file of the diff: the changed lines of the final version ('+') and of the frozen
    version ('-'), 1-based."""
    out, cur = {}, None
    for ln in diff.split("\n"):
        m = re.match(r"^diff --git a/\S+ b/(\S+)", ln)
        if m:
            cur = out.setdefault(m.group(1), {"+": [], "-": []})
            continue
        m = re.match(r"^@@ -(\d+)(?:,\d+)? \+(\d+)(?:,\d+)? @@", ln)
        if m:
            old, new = int(m.group(1)), int(m.group(2))
            continue
        if cur is None or ln.startswith(("+++ ", "--- ")):
            continue
        if ln.startswith("+"):
            cur["+"].append((new, ln[1:]))
            new += 1
        elif ln.startswith("-"):
            cur["-"].append((old, ln[1:]))
            old += 1
        elif ln.startswith(" "):
            old += 1
            new += 1
    return out


def relname(full):
    for p in PREFIXES:
        if full.startswith(p):
            return full[len(p):]
    return full


def scan_text(text, relpath):
    """leanscan on a text (written to a temporary file)."""
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "f.lean")
        with open(p, "w", encoding="utf-8") as f:
            f.write(text)
        info, events = leanscan.scan_file(p, relpath)
    mod_lines = set()
    for li, kind, payload in events:
        if kind == "mod":
            mod_lines.update(range(li + 1, payload[2] + 2))
    spans = []
    for d in info.decls:
        spans.append((d.line, d.code_line, d.code_line + d.code_lines, relname(d.full_name)))
    return spans, mod_lines


def comment_only_lines(text):
    """The lines (1-based) of a Lean text that hold only comments (line comments, block comments
    and docstrings, nested) and white space: such a line inside a declaration, for instance the
    docstring of a field of a structure, is counted as documentation, not as Lean text."""
    code = set()                # lines with a character outside comments
    i, n, line, depth = 0, len(text), 1, 0
    while i < n:
        c = text[i]
        if c == "\n":
            line += 1
            i += 1
            continue
        if depth == 0:
            if text.startswith("--", i):
                j = text.find("\n", i)
                i = n if j < 0 else j
                continue
            if text.startswith("/-", i):
                depth, i = 1, i + 2
                continue
            if c == '"':
                code.add(line)
                j = i + 1
                while j < n and text[j] != '"':
                    if text[j] == "\n":
                        line += 1
                    j += 2 if text[j] == "\\" else 1
                i = j + 1
                continue
            if not c.isspace():
                code.add(line)
            i += 1
            continue
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        else:
            i += 1
    return set(range(1, line + 1)) - code


def classify(lines, text, spans, mod_lines):
    """Assign each changed line to its declaration ('doc' or 'code' line), to a module docstring
    or to the imports.  Returns owner -> (set of kinds, list of the changed lines in order)."""
    src = text.split("\n")
    comments = comment_only_lines(text)
    out = {}
    for n, content in lines:
        if not content.strip():
            continue
        owner = None
        for start, code_start, end, name in spans:
            if start <= n < end:
                owner = (name, "code" if n >= code_start and n not in comments else "doc")
                break
        if owner is None:
            if n in mod_lines:
                owner = ("module docstring", "doc")
            elif content.startswith("import "):
                owner = ("imports", "code")
            elif re.match(r"(namespace|end|section)\b", content):
                continue        # scoping lines, which come with the declarations they enclose
            else:
                owner = ("other: " + src[n - 1].strip(), "code")
        kinds, contents = out.setdefault(owner[0], (set(), []))
        kinds.add(owner[1])
        contents.append(content)
    return out


def diff_facts(a=None, b=None):
    """For each file changed between the revisions a and b (by default the history since the
    original freeze, from `frozen-r0` to `frozen`): the changed declarations with the kinds of
    their changed lines and whether their changes are renumberings only, and the names of the
    declarations of the two versions of the file."""
    a, b = a or gfd.ORIGIN, b or gfd.TAG
    facts = {}
    corr = gfd.line_correspondence(a, b)
    for path, ch in changed_lines(gfd.diff(a, b)).items():
        new_text = gfd.show(b, path)
        old_text = gfd.show(a, path)
        new_spans, new_mod = scan_text(new_text, path) if new_text else ([], set())
        old_spans, old_mod = scan_text(old_text, path) if old_text else ([], set())
        plus = classify(ch["+"], new_text, new_spans, new_mod)
        minus = classify(ch["-"], old_text, old_spans, old_mod)
        touched, renum = {}, {}
        for k in set(plus) | set(minus):
            kp, lp = plus.get(k, (set(), []))
            km, lm = minus.get(k, (set(), []))
            touched[k] = kp | km
            renum[k] = (not k.startswith("other: ") and len(lp) == len(lm) and
                        all(gfd.renumbered(x, y, corr)[0] is None for x, y in zip(lm, lp)))
        facts[path] = {"touched": touched, "renum": renum,
                       "new": {s[3] for s in new_spans}, "old": {s[3] for s in old_spans}}
    return facts


def part_facts():
    """The parts of the history that are reproduced in full (gen_frozen_diff.segments), with the
    revision number of each (0 before the first revision of the paper) and their facts."""
    out, rev = [], 0
    for k, (kind, a, b) in enumerate(gfd.segments()):
        if kind == "renumber":
            rev += 1
            continue
        out.append({"index": k, "revision": rev, "a": a, "b": b, "facts": diff_facts(a, b)})
    return out


def row_revision(row):
    """The revision of the paper for which a row's change was made: n if its reason cell starts
    with "Revision n", otherwise 0 (a change before the first revision)."""
    m = re.match(r"\W*Revision (\d+)", row["reason"])
    return int(m.group(1)) if m else 0


def check_part(files, part):
    """Check the rows of the revision of a part against the diff of that part: every change of the
    part is named in such a row, every such row names declarations that the part changes, and the
    kinds agree with the part."""
    problems, rev, fa_all = [], part["revision"], part["facts"]
    where = "part %d (git diff %s %s)" % (part["index"] + 1, gfd.short(part["a"]),
                                          gfd.short(part["b"]))
    for f in files:
        rows = [r for r in f["rows"] if row_revision(r) == rev]
        fa = fa_all.get(f["path"])
        if fa is None:
            if rows:
                problems.append("%s: rows of revision %d, but %s does not change the file"
                                % (f["path"], rev, where))
            continue
        named = {}
        for r in rows:
            for nm in r["names"]:
                named.setdefault(nm, []).append(r)
                if nm not in fa["new"] and nm not in fa["old"]:
                    continue        # reported by the check of the history
                k = r["kind"]
                t = fa["touched"].get(nm, set())
                if k == "new" and nm in fa["old"]:
                    problems.append("%s: `%s` is listed as new but exists before %s"
                                    % (f["path"], nm, where))
                if k == "doc" and "code" in t:
                    problems.append("%s: `%s` is listed as docstring only but its Lean text "
                                    "changed in %s" % (f["path"], nm, where))
                if k == "code" and (nm not in fa["old"] or "code" not in t):
                    problems.append("%s: `%s` is listed as a change of the Lean text, but in %s %s"
                                    % (f["path"], nm, where, "it is new" if nm not in fa["old"]
                                       else "only its docstring changed"))
                if not t:
                    problems.append("%s: `%s` is listed for revision %d but %s does not change it"
                                    % (f["path"], nm, rev, where))
        decl_text = " ".join(r["declaration"].lower() for r in rows)
        for nm in sorted(fa["touched"]):
            if (nm == "module docstring" and "module docstring" in decl_text) or \
                    (nm == "imports" and "imports" in decl_text) or nm in named:
                continue
            if nm.startswith("other: "):
                continue            # reported by the check of the history
            problems.append("%s: `%s` is changed by %s but named in no row of revision %d"
                            % (f["path"], nm, where, rev))
    heads = {f["path"] for f in files}
    for p in sorted(set(fa_all) - heads):
        problems.append("file changed by %s without a heading: %s" % (where, p))
    return problems


def check(files, groups, facts, parts):
    problems = []
    globs = [g for grp in groups for r in grp["rows"] for g in r["globs"]]
    used_globs = set()

    def covered(path):
        return [g for g in globs if fnmatch.fnmatch(path, g)]

    renumbered_only = {}     # path -> owners accepted as renumberings only
    heads = [f["path"] for f in files]
    for p in sorted(set(heads) - set(facts)):
        problems.append("heading for a file that the diff does not change: %s" % p)
    for p in sorted(set(facts) - set(heads)):
        fa = facts[p]
        hit = covered(p)
        bad = sorted(k for k in fa["touched"] if not fa["renum"][k])
        if hit and not bad:
            used_globs.update(hit)
            renumbered_only[p] = set(fa["touched"])
        elif hit:
            problems.append("file changed by the diff without a heading, with changes other than "
                            "renumberings: %s (%s)" % (p, ", ".join(bad)))
        else:
            problems.append("file changed by the diff without a heading: %s" % p)
    revs = {pt["revision"] for pt in parts}
    for f in files:
        for r in f["rows"]:
            if row_revision(r) not in revs:
                problems.append("%s: line %d: no part of the history for revision %d"
                                % (f["path"], r["line"], row_revision(r)))
        fa = facts.get(f["path"])
        if fa is None:
            continue
        hit = covered(f["path"])
        named = set()
        for r in f["rows"]:
            for nm in r["names"]:
                named.add(nm)
                if nm not in fa["new"] and nm not in fa["old"]:
                    problems.append("%s: line %d: `%s` is not a declaration of the file"
                                    % (f["path"], r["line"], nm))
        decl_text = " ".join(r["declaration"].lower() for r in f["rows"])
        for nm in sorted(fa["touched"]):
            explained = (nm == "module docstring" and "module docstring" in decl_text) or \
                (nm == "imports" and "imports" in decl_text) or nm in named
            if explained:
                continue
            if hit and fa["renum"][nm]:
                used_globs.update(hit)
                renumbered_only.setdefault(f["path"], set()).add(nm)
                continue
            if nm == "module docstring":
                problems.append("%s: a module docstring changed; no row says so" % f["path"])
            elif nm == "imports":
                problems.append("%s: the imports changed; no row says so" % f["path"])
            elif nm.startswith("other: "):
                problems.append("%s: changed line outside the declarations: %s"
                                % (f["path"], nm[7:]))
            else:
                problems.append("%s: `%s` is changed by the diff but named in no row"
                                % (f["path"], nm))
    for g in globs:
        if g not in used_globs:
            problems.append("renumbering pattern %s covers no renumbered declaration" % g)
    for pt in parts:
        problems += check_part(files, pt)
    if gfd.current_diff():
        problems.append("the frozen files of the working tree differ from the tag %s (move the "
                        "tag after the review, or list the changes)" % gfd.TAG)
    return problems, renumbered_only


# ---------------------------------------------------------------- output

def counts(files):
    c = {"new": set(), "code": set(), "doc": set()}
    for f in files:
        for r in f["rows"]:
            for nm in r["names"]:
                c[r["kind"]].add((f["path"], nm))
    return {k: len(v) for k, v in c.items()}


def group_counts(row, renumbered_only):
    """The files of a renumbering row and the declarations and module docstrings in them whose
    only changes are renumberings (and that no other row names)."""
    paths = [p for p in renumbered_only if any(fnmatch.fnmatch(p, g) for g in row["globs"])]
    decls = sum(len([o for o in renumbered_only[p] if o != "module docstring"]) for p in paths)
    mods = sum(1 for p in paths if "module docstring" in renumbered_only[p])
    return len(paths), decls, mods


def plural(n, word, words=None):
    return "%d %s" % (n, word if n == 1 else (words or word + "s"))


def to_tex(files, groups, renumbered_only, parts):
    n = counts(files)
    nrows = sum(len(f["rows"]) for f in files)
    grows = [r for g in groups for r in g["rows"]]
    nren = sum(len(v) for v in renumbered_only.values())
    spec = "".join("P{%s}" % w for w in WIDTHS)
    cur = gfd.current_diff()
    if not cur:
        head = ("The difference of the frozen files of the final state from the tag \\texttt{%s} "
                "is empty (%s prints nothing), so every change listed belongs to the history since "
                "the original freeze, %s. "
                % (gfd.TAG, mdtex.code_span(gfd.COMMAND), mdtex.code_span(gfd.HISTORY_COMMAND)))
    else:
        head = ("The frozen files of the working tree differ from the tag \\texttt{%s}; these "
                "changes are not yet in the table. " % gfd.TAG)
    out = ["% Generated by tools/report/gen_frozen_changes.py from report/gen/frozen_changes.md. "
           "Do not edit.",
           head +
           "The table has %d rows for the %d files that changed other than by the renumbering of "
           "line references, and %s for that renumbering. The rows name %d declarations added "
           "after the original freeze (new definitions and new statements), %d existing "
           "declarations whose Lean text changed, and %d whose docstring alone changed, besides "
           "the module docstrings and imports listed. Besides, %d declarations and module "
           "docstrings in %d files changed only by the renumbering of the line references in "
           "their documentation, as the generator checks."
           % (nrows, len(files), plural(len(grows), "row"), n["new"], n["code"], n["doc"], nren,
              len(renumbered_only)),
           "",
           "{\\footnotesize\\setlength{\\tabcolsep}{3pt}",
           "\\begin{longtable}{@{}%s@{}}" % spec,
           "\\toprule",
           " & ".join("\\textbf{%s}" % h for h in HEADER) + " \\\\",
           "\\midrule",
           "\\endhead",
           "\\bottomrule",
           "\\endlastfoot"]
    first = True
    for f in files:
        if not f["rows"]:
            continue
        if not first:
            out.append("\\midrule")
        first = False
        labs = parts.get(f["path"], [])
        links = " and ".join("\\hyperref[%s]{\\pageref*{%s}}" % (lab, lab) for lab in labs)
        out.append("\\multicolumn{3}{@{}p{\\textwidth}@{}}{\\textbf{%s} (diff: %s~%s)} \\\\*[2pt]"
                   % (gfd.tex_path(f["path"]), "pages" if len(labs) > 1 else "page", links))
        for r in f["rows"]:
            out.append(" & ".join(mdtex.inline(r[c]) for c in COLUMNS) + " \\\\")
            out.append("\\addlinespace[3pt]")
    for g in groups:
        if not g["rows"]:
            continue
        out.append("\\midrule")
        out.append("\\multicolumn{3}{@{}p{\\textwidth}@{}}{\\textbf{%s}} \\\\*[2pt]"
                   % mdtex.inline(g["title"]))
        for r in g["rows"]:
            nf, nd, nm = group_counts(r, renumbered_only)
            extra = (" Changed only by the renumbering (named in no other row): %s and %s, in %s."
                     % (plural(nd, "declaration"), plural(nm, "module docstring"),
                        plural(nf, "file")))
            out.append(" & ".join([mdtex.inline(r["files"]), mdtex.inline(r["change"]) + extra,
                                   mdtex.inline(r["reason"])]) + " \\\\")
            out.append("\\addlinespace[3pt]")
    while out[-1] in ("\\midrule", "\\addlinespace[3pt]"):
        out.pop()
    out.append("\\end{longtable}}")
    return "\n".join(out) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--check", action="store_true", help="check only, write nothing")
    args = ap.parse_args()
    files, groups, problems = parse(open(SRC, encoding="utf-8").read())
    pr, renumbered_only = check(files, groups, diff_facts(), part_facts())
    problems += pr
    n = counts(files)
    print("%s: %d files, %d rows; declarations named: %d new, %d with a changed Lean text, "
          "%d with a changed docstring only; renumbering rows: %d; changed only by the "
          "renumbering: %d declarations or module docstrings in %d files"
          % (os.path.relpath(SRC, ROOT), len(files), sum(len(f["rows"]) for f in files),
             n["new"], n["code"], n["doc"], sum(len(g["rows"]) for g in groups),
             sum(len(v) for v in renumbered_only.values()), len(renumbered_only)))
    for p in problems:
        print("problem: " + p)
    if not args.check:
        with open(OUT, "w", encoding="utf-8") as f:
            f.write(to_tex(files, groups, renumbered_only, gfd.file_parts()))
        print("-> %s" % os.path.relpath(OUT, ROOT))
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
