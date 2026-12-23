#!/usr/bin/env python3
"""Generate the Statements and Cited-results parts of the report from the Lean files.

Reads lean/Paper/Defs/*.lean, lean/Paper/Statements/*.lean and lean/Paper/Cited/*.lean, and writes
  report/gen/statements_defs.tex    every declaration of Paper.Defs, grouped by file;
  report/gen/statements_claims.tex  every declaration of Paper.Statements: the main results, then
                                    the other claims in the order of the paper, grouped by its
                                    sections and subsections;
  report/gen/cited_lean.tex         every declaration of Paper.Cited;
  report/gen/claims_index.tex       an index of the claims (Lean name, paper location, page).
Each entry shows the part of the docstring that quotes the paper (or the source), the Lean code
verbatim, and the remaining paragraphs of the docstring (the reading and the formalization choices).
No argument; the paths are relative to the repository root (two levels above this script).
Prints statistics of the docstring split and of the declarations emitted.
"""

import collections
import glob
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import leanscan  # noqa: E402
import mdtex  # noqa: E402
import paperinfo  # noqa: E402

ROOT = paperinfo.ROOT
GEN = os.path.join(ROOT, "report", "gen")
NAMESPACES = ("Defs", "Statements", "Cited")
CORE_DEFS = ("Digraph", "WellLinked", "Expansion", "DTW", "Butterfly", "Undirected", "Packing")
MAIN_RESULTS = ("thm_grid_main", "thm_intro_stage1", "thm_intro_stage2", "thm_intro_stage3",
                "thm_stage1", "thm_closing", "thm_stage3")
LITERAL = "Literal transcription; no formalization choice beyond the definitions used."

# ----------------------------------------------------------------------------------------------
# docstring split

PARA_MARKER = re.compile(r"(Formali[sz]ation|Formali[sz]ed|Readings?|Here|Names|Fields)\b")
INLINE_MARKER = re.compile(r"(?<=[.;:!?\"”)\]])\s+(Formali[sz]ation|Formali[sz]ed|Readings?|Here)\b")
CITED_SOURCE_PARA = re.compile(
    r"(Source (definitions|conventions)|Conventions of the source|Setting of |The source's "
    r"definitions|Definitions of the source|\(The `\.txt`)")
LOCATION_ONLY = re.compile(r"\((main\.tex )?(lines?|l\.|ll\.)\s*[\d\-–, ]+\)[.,;]?")


def strip_code(s):
    """Replace code spans by blanks of the same length (positions are kept)."""
    return re.sub(r"(`+)(.+?)(?<!`)\1(?!`)", lambda m: " " * len(m.group(0)), s, flags=re.S)


def quote_positions(s):
    """Positions of the straight double quotes outside code spans."""
    t = strip_code(s)
    return [i for i, c in enumerate(t) if c == '"']


def split_doc(doc, ns):
    """Split a docstring into (paper part, rest, method); both parts are Markdown."""
    paras = mdtex.paragraphs(doc)
    if not paras:
        return "", "", "empty"
    paper = [paras[0]]
    k = 1
    method = "none"
    while k < len(paras):
        p = paras[k]
        if len(quote_positions("\n\n".join(paper))) % 2 == 1:
            paper.append(p)            # inside a quotation that runs over several paragraphs
        elif PARA_MARKER.match(p):
            method = "paragraph:" + PARA_MARKER.match(p).group(1)
            break
        elif p.startswith(('"', "“")) or re.match(r"(and|with)\b", p) or \
                paper[-1].rstrip().endswith(":"):
            paper.append(p)            # a further quotation
        elif ns == "Cited" and CITED_SOURCE_PARA.match(p):
            paper.append(p)            # quotations of the source's conventions
        else:
            method = "paragraph:other"
            break
        k += 1
    rest = paras[k:]
    text = "\n\n".join(paper)
    # a formalization note inside the last paper paragraph
    qpos = quote_positions(text)
    for m in INLINE_MARKER.finditer(text):
        if sum(1 for q in qpos if q < m.start()) % 2 == 0 and strip_code(text)[m.start(1)] != " ":
            rest = [text[m.start():].strip()] + rest
            text = text[:m.start()].rstrip()
            method = "inline:" + m.group(1)
            break
    # a note after a quotation: the paper part ends after the quotation that is followed by
    # a sentence of commentary (or by any text, for the last quotation)
    qpos = quote_positions(text)
    if qpos and len(qpos) % 2 == 0:
        for k in range(1, len(qpos), 2):
            q = qpos[k]
            nxt = qpos[k + 1] if k + 1 < len(qpos) else None
            tail = text[q + 1:nxt] if nxt is not None else text[q + 1:]
            lead = re.match(r"[.,;:]*", tail).group(0)
            if text[:q].count("(") > text[:q].count(")"):
                lead = re.match(r"[.,;:)]*", tail).group(0)
            body = tail[len(lead):].strip()
            if nxt is None:
                split_here = bool(body) and not LOCATION_ONLY.fullmatch(body)
            else:
                split_here = is_commentary(body)
            if split_here:
                cut = q + 1 + len(lead)
                rest = [text[cut:].strip()] + rest
                text = text[:cut]
                method = "after-quote" if method == "none" else method + "+after-quote"
                break
    return text, "\n\n".join(rest), method


COMMENTARY_WORDS = re.compile(r"formali[sz]|Formali[sz]|read as|[Rr]eading|[Ss]tated (as|for)|"
                              r"we take|Lean|Mathlib|the claim|is written")
LOCATION_INTRO = re.compile(
    r"(Lines?\b|l\.|ll\.|Caption|Proof|Section|Footnote|Item|In the proof|At line|Also|Lemma|"
    r"Definition|Theorem|Observation|Figure|Equation|Remark|Corollary|Proposition|p\.|page|"
    r"`[a-z]+:|\*|\(?[A-Z]\d|\([ivx]+\)|Similarly|And\b|Then\b|Later|Below|Above|Before|After)")


def is_commentary(connector):
    """Whether the text between two quotations is a note (rather than the location of the next
    quotation or a short connective such as "and")."""
    c = strip_code(connector)
    if COMMENTARY_WORDS.search(c):
        return True
    if re.match(r"[A-Z`]", connector) and not LOCATION_INTRO.match(connector):
        return True
    return len(connector) > 100


def check_split(doc, paper, rest):
    norm = lambda s: re.sub(r"\s+", "", s)
    return norm(doc) == norm(paper + rest)


# ----------------------------------------------------------------------------------------------
# paper locations

LINE_REF = re.compile(r"\b(?:main\.tex,?\s+)?(?:[Ll]ines?|l\.|ll\.)\s*~?(\d{2,5})")


def main_tex_line_refs(s):
    """Line numbers of main.tex cited in s (references to other files are skipped)."""
    out = []
    for m in LINE_REF.finditer(s):
        before = s[max(0, m.start() - 40):m.start()]
        if re.search(r"[\w-]+\.tex`?,?\s*$", before) and not re.search(r"main\.tex`?,?\s*$", before):
            continue
        if re.search(r"(arXiv|source|HKMM26\w*|CLNS26|CLMS22|ccb|preliminaries)[^.;:]*$", before):
            continue
        out.append(int(m.group(1)))
    return out


def lead_text(paper):
    """The text before the first quotation (the location of the quote), or the first sentence."""
    q = quote_positions(paper)
    if q:
        return paper[:q[0]]
    m = re.search(r"[.:](\s|$)", paper)
    return paper[:m.end()] if m else paper


class Ctx:
    def __init__(self):
        self.labels = paperinfo.labels()
        self.label_lines = paperinfo.label_lines()
        self.enclosing = paperinfo.enclosing_env_labels()
        self.units = paperinfo.sections()
        self.mangled = {}
        for lab in self.label_lines:
            self.mangled.setdefault(re.sub(r"[^A-Za-z0-9]", "_", lab), lab)

    def name_label(self, rel):
        """(label, suffix) if the first component of the relative Lean name is a paper label."""
        first, _, suffix = rel.partition(".")
        lab = self.mangled.get(first)
        return (lab, suffix) if lab else (None, rel)

    def label_title(self, lab):
        t, num = self.labels.get(lab, ("", ""))
        name = paperinfo.TYPE_NAMES.get(t, "")
        if t == "equation":
            num = "(%s)" % num
        if t == "item" and lab in self.enclosing:
            pt, pn = self.labels.get(self.enclosing[lab], ("", ""))
            name = "%s %s, item" % (paperinfo.TYPE_NAMES.get(pt, ""), pn)
        return ("%s %s" % (name, num)).strip() if num else name


def primary_line(dc, paper, ctx):
    """(line, how): the main.tex line of a declaration's paper location."""
    refs = main_tex_line_refs(lead_text(paper))
    if refs:
        return refs[0], "first sentence"
    lab, _ = ctx.name_label(dc.rel)
    if lab and lab in ctx.label_lines:
        return ctx.label_lines[lab], "label of the name"
    for m in re.finditer(r"`([a-z]+:[A-Za-z0-9\-]+)`", lead_text(paper)):
        if m.group(1) in ctx.label_lines:
            return ctx.label_lines[m.group(1)], "label in the first sentence"
    refs = main_tex_line_refs(dc.doc)
    if refs:
        return refs[0], "line anywhere in the docstring"
    return None, "none"


# ----------------------------------------------------------------------------------------------
# LaTeX output

def heading_text(s):
    return mdtex.plain(s)


def tt(s):
    return mdtex.code_span(s)


def anchor_id(dc):
    return "lean-" + "".join(c if (c.isascii() and c.isalnum()) or c == "." else
                             ("-" if c == "_" else "x%X" % ord(c)) for c in dc.full_name or
                             "%s-%d" % (dc.file, dc.line))


def pdf_string(s):
    """Text for a PDF bookmark: no TeX specials."""
    return re.sub(r"[\\{}$&#^_%~]", lambda m: {"_": "_"}.get(m.group(0), " "), s).replace("_", "\\_")


def entry(dc, ctx, kind):
    """LaTeX of one declaration.  kind: 'Paper' or 'Source' (label of the quoted part)."""
    out = []
    rel = dc.rel
    lab, suffix = ctx.name_label(rel)
    if lab:
        title = ctx.label_title(lab)
        head = "%s (%s)" % (title, tt(lab)) if title else tt(lab)
        if suffix:
            head += ", " + tt(suffix)
    else:
        head = tt(rel) if rel else "anonymous instance (line %d of %s)" % (
            dc.code_line, tt(os.path.basename(dc.file)))
    aid = anchor_id(dc)
    out.append("\\phantomsection\\label{%s}%%" % aid)
    out.append("\\subsubsection*{%s}" % head)
    out.append("\\pdfbookmark[3]{%s}{%s-bm}%%" % (pdf_string(rel or "instance"), aid))
    out.append("\\lname{%s} (%s)\n" % (dc.full_name or "(anonymous instance)", dc.keyword))
    paper, rest, method = dc.split
    has_quote = bool(quote_positions(paper))
    if has_quote:
        out.append("\\paragraph{%s.}" % kind)
        out.append("\\begin{paperstatement}\n%s\n\\end{paperstatement}\n" % mdtex.markdown(paper))
    else:
        out.append("\\paragraph{Description.} %s\n" % mdtex.markdown(paper))
    out.append("\\paragraph{Lean.} {\\small\\texttt{%s}, %s}" % (
        mdtex.escape_chars(dc.file),
        "line %d" % dc.code_line if dc.code_lines == 1 else
        "lines %d--%d" % (dc.code_line, dc.code_line + dc.code_lines - 1)))
    if dc.variables:
        out.append("{\\small Variables in scope (Lean includes those the declaration uses):}")
        out.append("\\begin{leancode}\n%s\n\\end{leancode}" % "\n".join(dc.variables))
    out.append("\\begin{leancode}\n%s\n\\end{leancode}" % dc.code)
    if rest:
        out.append("\\paragraph{Reading and differences.}\n%s\n" % mdtex.markdown(rest))
    elif has_quote:
        out.append("\\paragraph{Reading and differences.} %s\n" % LITERAL)
    return "\n".join(out) + "\n"


def file_intro(fi):
    """Title (from the '# ...' line of the module docstring) and the rest of it as LaTeX."""
    first = mdtex.paragraphs(fi.first_module_doc) if fi.first_module_doc else []
    title, body = "", []
    if first and first[0].startswith("#"):
        # the title is wrapped over the lines of the first paragraph
        title = re.sub(r"^#+\s*", "", " ".join(ln.strip() for ln in first[0].split("\n")))
        body = first[1:]
    else:
        body = first
    return title, mdtex.markdown("\n\n".join(body), headings=True) if body else ""


def subsection(title_latex, title_plain, star=False):
    return "\\subsection%s{\\texorpdfstring{%s}{%s}}\n" % ("*" if star else "", title_latex,
                                                          pdf_string(title_plain))


# ----------------------------------------------------------------------------------------------

def load():
    files = {}
    for ns in NAMESPACES:
        files[ns] = []
        for path in sorted(glob.glob(os.path.join(ROOT, "lean", "Paper", ns, "*.lean"))):
            rel = os.path.relpath(path, ROOT)
            fi, _ = leanscan.scan_file(path, rel)
            text = open(path, encoding="utf-8").read()
            m = re.search(r"/-!(.*?)-/", text, re.S)
            fi.first_module_doc = m.group(1).strip() if m else ""
            for dc in fi.decls:
                dc.ns = ns
                prefix = "Paper.%s." % ns
                dc.rel = dc.full_name[len(prefix):] if dc.full_name.startswith(prefix) else \
                    dc.full_name
                dc.split = split_doc(dc.doc, ns)
            files[ns].append(fi)
    return files


def low_key(keys):
    """The paper position of a file: the smallest main.tex line cited by its declarations,
    ignoring the lowest tenth (references to earlier sections, e.g. by helpers)."""
    keys = sorted(k for k in keys if k and k < 10 ** 6)
    return keys[len(keys) // 10] if keys else 10 ** 6


def grep_count(path):
    """Column-0 lines that start (after modifiers and attributes) with a declaration keyword."""
    pat = re.compile(r"^(@\[[^\]]*\]\s*)?((private|protected|noncomputable|partial|unsafe|nonrec)"
                     r"\s+)*(def|theorem|lemma|structure|inductive|abbrev|irreducible_def|instance|"
                     r"class|opaque|axiom|example)\b")
    text = open(path, encoding="utf-8").read()
    spans = [sp for sp in leanscan.comment_spans(text) if sp[2] != "line"]
    total = inside = off = 0
    for ln in text.split("\n"):
        if pat.match(ln):
            total += 1
            inside += any(a < off < b for a, b, _ in spans)
        off += len(ln) + 1
    return total, inside


def main():
    ctx = Ctx()
    files = load()
    stats = collections.Counter()
    problems = []
    for ns in NAMESPACES:
        for fi in files[ns]:
            for dc in fi.decls:
                paper, rest, method = dc.split
                if not check_split(dc.doc, paper, rest):
                    problems.append("split loses text: %s" % dc.full_name)
                stats[(ns, "split " + method)] += 1
                stats[(ns, "with reading part" if rest else "without reading part")] += 1
                stats[(ns, "quote" if quote_positions(paper) else "description")] += 1
                if len(quote_positions(paper)) % 2:
                    stats[(ns, "odd number of quotes in paper part")] += 1
                    problems.append("odd quotes in paper part: %s" % dc.full_name)
                if not dc.full_name:
                    problems.append("anonymous declaration: %s:%d" % (dc.file, dc.line))
            for ln, txt in fi.undocumented:
                problems.append("undocumented command (not emitted): %s:%d: %s"
                                % (fi.path, ln, txt.split("\n")[0][:80]))

    # ---- definitions ----
    for fi in files["Defs"]:
        keys = []
        for dc in fi.decls:
            line, how = primary_line(dc, dc.split[0], ctx)
            dc.pline = line
            if line:
                keys.append(line)
        fi.order_key = low_key(keys)
    def_files = sorted(files["Defs"], key=lambda f: (
        0 if os.path.basename(f.path)[:-5] in CORE_DEFS else 1,
        CORE_DEFS.index(os.path.basename(f.path)[:-5]) if os.path.basename(f.path)[:-5] in CORE_DEFS
        else f.order_key, f.path))
    out = ["% Generated by tools/report/gen_statements.py from lean/Paper/Defs/*.lean. Do not edit.\n"]
    n_defs = 0
    for fi in def_files:
        title, body = file_intro(fi)
        base = os.path.basename(fi.path)
        out.append(subsection("Definitions: %s (\\texttt{%s})" % (
            mdtex.inline(title) if title else base, mdtex.escape_chars(base)),
            "Definitions: %s (%s)" % (re.sub(r"`", "", title) if title else base, base)))
        if body:
            out.append(body + "\n")
        for dc in fi.decls:
            out.append(entry(dc, ctx, "Paper"))
            n_defs += 1
    write("statements_defs.tex", "\n".join(out))

    # ---- claims ----
    claims = []
    stmt_files = files["Statements"]
    for fidx, fi in enumerate(stmt_files):
        prev = None
        for pos, dc in enumerate(fi.decls):
            line, how = primary_line(dc, dc.split[0], ctx)
            if line is None:
                line, how = (prev, "previous declaration of the file") if prev else (10 ** 6, "none")
            dc.pline, dc.phow = line, how
            stats[("Statements", "position: " + how)] += 1
            prev = line
            claims.append(dc)
    # file order: by the smallest line of the file's claims, for ties between equal lines
    forder = {fi.path: low_key([d.pline for d in fi.decls]) for fi in stmt_files}
    pos_in_file = {id(d): (forder[d.file], d.file, k) for fi in stmt_files
                   for k, d in enumerate(fi.decls)}
    main_res = []
    for nm in MAIN_RESULTS:
        main_res += [d for d in claims if d.rel == nm]
    others = [d for d in claims if d.rel not in MAIN_RESULTS]
    others.sort(key=lambda d: (d.pline, pos_in_file[id(d)]))
    out = ["% Generated by tools/report/gen_statements.py from lean/Paper/Statements/*.lean. "
           "Do not edit.\n"]
    out.append(subsection("Conventions of the statement files", "Conventions of the statement files"))
    out.append("The module docstrings of the files of \\texttt{lean/Paper/Statements}, which state "
               "the conventions shared by the claims of each file.\n")
    for fi in sorted(stmt_files, key=lambda f: (forder[f.path], f.path)):
        title, body = file_intro(fi)
        out.append("\\paragraph{\\texttt{%s}.} %s\n" % (
            mdtex.escape_chars(os.path.basename(fi.path)), mdtex.inline(title) if title else ""))
        if body:
            out.append(body + "\n")
    out.append(subsection("Main results", "Main results"))
    for dc in main_res:
        out.append(entry(dc, ctx, "Paper"))
    cur = None
    index_rows = []
    for dc in main_res + others:
        unit = paperinfo.unit_of_line(ctx.units, dc.pline) if dc.pline < 10 ** 6 else None
        dc.unit = unit
    for dc in others:
        unit = dc.unit
        key = unit[0] if unit else "?"
        if key != cur:
            cur = key
            if unit:
                num, title, lab, a, b = unit
                lt = ("Claims of Section %s: %s (lines %d--%d)" % (num, mdtex.plain(title), a, b)
                      if num != "0" else "Claims of the %s (lines %d--%d)" % (
                          mdtex.plain(title.lower()), a, b))
                pt = ("Claims of Section %s: %s" % (num, title)) if num != "0" else \
                    "Claims of the " + title.lower()
            else:
                lt = pt = "Claims without a paper location"
            out.append(subsection(lt, pt))
        out.append(entry(dc, ctx, "Paper"))
    write("statements_claims.tex", "\n".join(out))

    # ---- claims index ----
    rows = []
    for dc in main_res + others:
        lab, suffix = ctx.name_label(dc.rel)
        loc = []
        if lab:
            t = ctx.label_title(lab)
            loc.append("%s%s" % (t + " " if t else "", tt(lab)))
        if dc.pline < 10 ** 6:
            loc.append("l.~%d" % dc.pline)
        sec = ("\\S%s" % dc.unit[0]) if dc.unit and dc.unit[0] != "0" else ""
        rows.append("\\hyperref[%s]{%s} & %s & %s & \\pageref{%s} \\\\" % (
            anchor_id(dc), tt(dc.rel), ", ".join(loc), sec, anchor_id(dc)))
    idx = ["% Generated by tools/report/gen_statements.py. Do not edit.",
           "{\\small", "\\begin{longtable}{@{}P{0.46}P{0.34}P{0.07}r@{}}", "\\toprule",
           "Lean name (in \\texttt{Paper.Statements}) & Paper location & Section & Page \\\\",
           "\\midrule", "\\endhead"] + rows + ["\\bottomrule", "\\end{longtable}}", ""]
    write("claims_index.tex", "\n".join(idx))

    # ---- cited ----
    cited_files = files["Cited"]
    for fi in cited_files:
        keys = [primary_line(dc, dc.split[0], ctx)[0] for dc in fi.decls]
        keys = [k for k in keys if k]
        if not keys:   # the module docstring: a line or a label of the paper
            title = fi.first_module_doc
            keys = main_tex_line_refs(title) or [
                ctx.label_lines[m] for m in re.findall(r"`([a-z]+:[A-Za-z0-9\-]+)`", title)
                if m in ctx.label_lines][:1]
        fi.order_key = low_key(keys)
    out = ["% Generated by tools/report/gen_statements.py from lean/Paper/Cited/*.lean. Do not edit.\n"]
    n_cited = 0
    for fi in sorted(cited_files, key=lambda f: (f.order_key, f.path)):
        title, body = file_intro(fi)
        base = os.path.basename(fi.path)
        out.append(subsection("%s (\\texttt{%s})" % (mdtex.inline(title) if title else base,
                                                     mdtex.escape_chars(base)),
                              "%s (%s)" % (re.sub(r"`", "", title) if title else base, base)))
        if body:
            out.append(body + "\n")
        for dc in fi.decls:
            out.append(entry(dc, ctx, "Source"))
            n_cited += 1
    write("cited_lean.tex", "\n".join(out))

    # ---- statistics ----
    print("Declarations emitted: Defs %d, Statements %d (main results %d), Cited %d"
          % (n_defs, len(claims), len(main_res), n_cited))
    for ns in NAMESPACES:
        g = [grep_count(os.path.join(ROOT, fi.path)) for fi in files[ns]]
        u = sum(len(fi.undocumented) for fi in files[ns])
        n = sum(len(fi.decls) for fi in files[ns])
        print("  %-10s parsed %4d + undocumented commands %d; column-0 keyword lines (grep) %d, "
              "of which %d inside comments" % (ns, n, u, sum(a for a, _ in g), sum(b for _, b in g)))
    print("Docstring split:")
    for (ns, k), v in sorted(stats.items()):
        print("  %-10s %-45s %5d" % (ns, k, v))
    print("Defs file order:", ", ".join(os.path.basename(f.path)[:-5] for f in def_files))
    print("Cited file order:", ", ".join(os.path.basename(f.path)[:-5] for f in
                                         sorted(cited_files, key=lambda f: (f.order_key, f.path))))
    if problems:
        print("Problems (%d):" % len(problems))
        for p in problems:
            print("  " + p)
    return 0


def write(name, text):
    os.makedirs(GEN, exist_ok=True)
    with open(os.path.join(GEN, name), "w", encoding="utf-8") as f:
        f.write(text)


if __name__ == "__main__":
    sys.exit(main())
