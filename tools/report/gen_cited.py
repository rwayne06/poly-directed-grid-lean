#!/usr/bin/env python3
"""Generate the tables of the section "Cited results" of the report (report/gen/cited.tex).

Sources:
  report/gen/cited.md            two tables: "## Kept as assumptions" (declaration | source | status |
                                 comparison | tests), one row per declaration of Paper.Cited, and
                                 "## Results of the paper taken from the literature" (location |
                                 Lean claim | source cited by the paper | remark);
  report/logs/audit-*.log        the dependency graph printed by lean/scripts/audit.sh, by default
                                 the newest log (see gen_structure.log_key: the final audit);
  lean/Paper/Cited/*.lean        the declarations of Paper.Cited (to check that every one has a row).
From the audit log the generator adds, for each cited result, the proofs that take it as a
hypothesis, and, for each result of the paper taken from the literature, the cited results on which
its Lean proof rests (directly, or through other claims of the paper).

Usage:
  gen_cited.py              write report/gen/cited.tex
  gen_cited.py --check      only check structure.md against the log and the Lean files
  gen_cited.py --log F      read the audit log F instead of the newest one
Exit status 1 if a check fails: a declaration of Paper.Cited without a row (or a row without a
declaration), a status "assumption" for a declaration that no proof uses, or the converse, or a Lean
claim of the second table without a proof in the audit log.
"""

import argparse
import glob
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_statements as gs  # noqa: E402
import gen_structure  # noqa: E402
import mdtex  # noqa: E402
import paperinfo  # noqa: E402

ROOT = paperinfo.ROOT
SRC = os.path.join(ROOT, "report", "gen", "cited.md")
OUT = os.path.join(ROOT, "report", "gen", "cited.tex")
LOG = gen_structure.LOG
CITED_COLS = ("declaration", "source", "status", "comparison", "tests")
CITED_WIDTHS = (0.15, 0.20, 0.12, 0.30, 0.17)
LIT_COLS = ("location", "lean claim", "source cited by the paper", "remark")
LIT_WIDTHS = (0.14, 0.21, 0.23, 0.37)
MAX_LISTED = 6


def read_md(path):
    tables, cur, problems = {}, None, []
    for n, line in enumerate(open(path, encoding="utf-8").read().split("\n"), 1):
        m = re.match(r"^##\s+(.*)$", line)
        if m:
            cur = m.group(1).strip().lower()
            tables.setdefault(cur, [])
            continue
        if not line.lstrip().startswith("|") or re.fullmatch(r"\s*\|(\s*:?-{3,}:?\s*\|)+\s*", line):
            continue
        if cur is None:
            problems.append("line %d: table row before any heading" % n)
            continue
        tables[cur].append((n, gen_structure.split_row(line)))
    cited, lit = [], []
    for n, cells in tables.get("kept as assumptions", []):
        if tuple(c.lower() for c in cells) == CITED_COLS:
            continue
        if len(cells) != len(CITED_COLS) or not gen_structure.code_name(cells[0]):
            problems.append("cited.md line %d: expected %d cells, the first a code span"
                            % (n, len(CITED_COLS)))
            continue
        cited.append(dict(zip(CITED_COLS, cells), name=gen_structure.code_name(cells[0])))
    for n, cells in tables.get("results of the paper taken from the literature", []):
        if tuple(c.lower() for c in cells) == LIT_COLS:
            continue
        if len(cells) != len(LIT_COLS) or not gen_structure.code_name(cells[1]):
            problems.append("cited.md line %d: expected %d cells, the second a code span"
                            % (n, len(LIT_COLS)))
            continue
        lit.append(dict(zip(LIT_COLS, cells), name=gen_structure.code_name(cells[1])))
    return cited, lit, problems


def cited_declarations():
    names = []
    for path in sorted(glob.glob(os.path.join(ROOT, "lean", "Paper", "Cited", "*.lean"))):
        for m in re.finditer(r"^def\s+([A-Za-z0-9_']+)\s*:\s*Prop", open(path, encoding="utf-8").read(),
                             re.M):
            names.append(m.group(1))
    return names


def closure(deps):
    """Map claim -> set of the cited results on which its proof rests (transitively)."""
    memo = {}

    def go(k, stack=()):
        if k in memo:
            return memo[k]
        if k in stack:
            raise ValueError("cycle in the dependency graph at %s" % k)
        s = set()
        for h in deps.get(k, []):
            if h.startswith("Cited."):
                s.add(h[len("Cited."):])
            else:
                s |= go(h[len("Statements."):], stack + (k,))
        memo[k] = s
        return s

    for k in deps:
        go(k)
    return memo


def names_tex(names, cited=False):
    mark = "\\textsuperscript{\\dag}" if cited else ""
    return ", ".join(mdtex.code_span(n) + mark for n in names)


def lean_proof_cell(name, deps, clo):
    direct = sorted(h[len("Cited."):] for h in deps[name] if h.startswith("Cited."))
    others = sorted(clo[name] - set(direct))
    if not direct and not others:
        return "Proved in Lean; rests on no cited result."
    parts = []
    if direct:
        parts.append("From the cited result%s %s." % ("s" if len(direct) > 1 else "",
                                                     names_tex(direct, True)))
    if others:
        via = sorted(h[len("Statements."):] for h in deps[name]
                     if h.startswith("Statements.") and clo[h[len("Statements."):]] & set(others))
        if len(others) <= MAX_LISTED:
            what = names_tex(others, True)
        else:
            what = "%d cited results" % len(others)
        parts.append("%s on %s, through %s." % ("Also rests" if direct else "Rests", what,
                                                names_tex(via)))
    return " ".join(parts)


def location_cell(s, ctx):
    lab = gen_structure.code_name(s)
    if lab and lab in ctx.label_lines:
        title = ctx.label_title(lab)
        return "%s (%s)" % (mdtex.plain(title), mdtex.code_span(lab)) if title else \
            mdtex.code_span(lab)
    return gen_structure.cell(s)


def to_tex(cited, lit, users, deps, clo, ctx, decl_anchor, claim_anchor, log=LOG):
    out = ["% Generated by tools/report/gen_cited.py from report/gen/cited.md and " +
           os.path.relpath(log, ROOT) + ". Do not edit."]
    out.append("\\subsection{Cited results kept as assumptions}\\label{sec:cited-assumptions}")
    out.append("{\\scriptsize\\setlength{\\tabcolsep}{3pt}")
    out.append("\\begin{longtable}{@{}%s@{}}" % "".join("P{%s}" % w for w in CITED_WIDTHS))
    out += ["\\toprule",
            "\\textbf{Declaration} & \\textbf{Source and copy consulted} & \\textbf{Status} & "
            "\\textbf{Comparison of the Lean statement with the source} & \\textbf{Tests} \\\\",
            "\\midrule", "\\endhead", "\\bottomrule", "\\endlastfoot"]
    for r in cited:
        name = r["name"]
        u = users.get(name, [])
        if u:
            extra = re.sub(r"^assumption[.;,]?\s*", "", r["status"], flags=re.I)
            status = "Assumption, used by the proof of %s." % names_tex(u)
            if extra:
                status += " " + gen_structure.cell(extra)
        else:
            status = gen_structure.cell(r["status"][:1].upper() + r["status"][1:])
        # a long name of a work (BoydVandenberghe04) may break before a capital or a digit
        decl = re.sub(r"(?<=[a-z])(?=[A-Z0-9])", r"\\allowbreak{}", mdtex.code_span(name))
        if name in decl_anchor:
            decl = "\\hyperref[%s]{%s}" % (decl_anchor[name], decl)
        out.append(" & ".join([decl, gen_structure.cell(r["source"]), status,
                               gen_structure.cell(r["comparison"]),
                               gen_structure.cell(r["tests"])]) + " \\\\")
        out.append("\\addlinespace[2pt]")
    if out[-1].startswith("\\addlinespace"):
        out.pop()
    out.append("\\end{longtable}}")
    out.append("")
    out.append("\\subsection{Results of the paper taken from the literature}"
               "\\label{sec:cited-proved}")
    out.append("{\\scriptsize\\setlength{\\tabcolsep}{3pt}")
    out.append("\\begin{longtable}{@{}%s@{}}" % "".join("P{%s}" % w for w in LIT_WIDTHS))
    out += ["\\toprule",
            "\\textbf{Location} & \\textbf{Lean claim} & \\textbf{Source cited by the paper} & "
            "\\textbf{Lean proof} \\\\",
            "\\midrule", "\\endhead", "\\bottomrule", "\\endlastfoot"]
    for r in lit:
        name = r["name"]
        claim = mdtex.code_span(name)
        if name in claim_anchor:
            claim = "\\hyperref[%s]{%s}" % (claim_anchor[name], claim)
        proof = lean_proof_cell(name, deps, clo)
        if r["remark"]:
            proof += " " + gen_structure.cell(r["remark"])
        out.append(" & ".join([location_cell(r["location"], ctx), claim,
                               gen_structure.cell(r["source cited by the paper"]), proof]) + " \\\\")
    out.append("\\end{longtable}}")
    return "\n".join(out) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--check", action="store_true", help="check only")
    ap.add_argument("--log", default=LOG, help="audit log")
    args = ap.parse_args()
    print("reading the audit log %s" % os.path.relpath(args.log, ROOT))
    deps, _, _, header = gen_structure.read_log(args.log)
    cited, lit, problems = read_md(SRC)
    decls = cited_declarations()
    users = {}
    for k, hs in deps.items():
        for h in hs:
            if h.startswith("Cited."):
                users.setdefault(h[len("Cited."):], []).append(k)
    rows = [r["name"] for r in cited]
    for d in decls:
        if d not in rows:
            problems.append("declaration of Paper.Cited without a row: %s" % d)
    for r in cited:
        if r["name"] not in decls:
            problems.append("row for %s, which is not a declaration of Paper.Cited" % r["name"])
        is_assumption = r["status"].lower().startswith("assumption")
        if is_assumption and r["name"] not in users:
            problems.append("%s: status 'assumption', but no proof takes it as a hypothesis"
                            % r["name"])
        if not is_assumption and r["name"] in users:
            problems.append("%s: used by %s, but its status is not 'assumption'"
                            % (r["name"], ", ".join(users[r["name"]])))
        for m in gen_structure.INTERNAL.finditer(" ".join(r[c] for c in CITED_COLS)):
            problems.append("internal word %r in the row of %s" % (m.group(0), r["name"]))
    for r in lit:
        if r["name"] not in deps:
            problems.append("literature result %s has no proof in the audit log" % r["name"])
    for u in users:
        if u not in decls:
            problems.append("the audit uses Cited.%s, which is not a declaration" % u)
    clo = closure(deps) if not problems else {}
    print("audit log: %s" % header)
    print("Paper.Cited: %d declarations; %d assumptions used by proofs; not used: %s"
          % (len(decls), len(users), ", ".join(d for d in decls if d not in users)))
    if clo:
        scratch = [r["name"] for r in lit if not clo[r["name"]]]
        print("results taken from the literature: %d; proved without any cited result: %d (%s)"
              % (len(lit), len(scratch), ", ".join(scratch)))
    for p in problems:
        print("problem: " + p)
    if problems:
        return 1
    if not args.check:
        ctx = gs.Ctx()
        files = gs.load()
        decl_anchor = {dc.rel: gs.anchor_id(dc) for fi in files["Cited"] for dc in fi.decls}
        claim_anchor = {dc.rel: gs.anchor_id(dc) for fi in files["Statements"] for dc in fi.decls}
        with open(OUT, "w", encoding="utf-8") as f:
            f.write(to_tex(cited, lit, users, deps, clo, ctx, decl_anchor, claim_anchor, args.log))
        print("-> %s" % os.path.relpath(OUT, ROOT))
    return 0


if __name__ == "__main__":
    sys.exit(main())
