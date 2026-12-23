#!/usr/bin/env python3
"""Generate the tables of the section "Proof structure" of the report (report/gen/structure.tex).

Sources:
  report/logs/audit-*.log        the output of lean/scripts/audit.sh, by default the newest log (the
                                 rounds audit-round<N>.log, then the audits after a revision of the
                                 paper, audit-revision<N>*.log): the dependency graph (one line
                                 "X <- [Statements.Y, Cited.Z, ...]" per proof), the unused
                                 hypotheses ("warning: unused hypothesis: ...") and the claims
                                 without a proof ("error: proof: ... has no ...");
  report/gen/structure.md        the comparison with the paper's proofs: a table "## Differences"
                                 (claim | difference(s) explained), one row per claim whose
                                 hypotheses differ from the results the paper's proof uses; a table
                                 "## Unused hypotheses" (proof | unused hypothesis | explanation),
                                 one row per unused hypothesis of the audit; and a table
                                 "## Claims without a proof" (claim | explanation).
The hypotheses are read from the audit log only, so that the tables follow a new run of the audit.
The claims are grouped by the sections of the paper and ordered as in the section "Statements"
(by the line of main.tex that their docstring cites).  Each row gives the claim, the claims and
cited results its proof assumes, and the comparison with the paper's proof: the explanation of the
differences, or "as in the paper".

Usage:
  gen_structure.py              write report/gen/structure.tex
  gen_structure.py --check      only check the consistency of the audit log and structure.md
  gen_structure.py --log F      read the audit log F instead of the newest one
Exit status 1 if a check fails (a claim of structure.md that is not in the audit, an unused
hypothesis without an explanation or an explanation without one, a claim without a proof that is
not explained); nothing is written then.
"""

import argparse
import glob
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_statements as gs  # noqa: E402
import mdtex  # noqa: E402
import paperinfo  # noqa: E402

ROOT = paperinfo.ROOT
LOGDIR = os.path.join(ROOT, "report", "logs")


def log_key(path):
    """Order of the audit logs: the rounds of the first version (audit-round<N>.log), then the
    audits after each revision of the paper (audit-revision<N>[-<suffix>].log); other audit-*.log
    files by modification time, before both.  Ties are broken by the modification time."""
    name = os.path.basename(path)
    mtime = os.path.getmtime(path)
    m = re.fullmatch(r"audit-(round|revision)(\d+)(.*)\.log", name)
    if m:
        return (1 if m.group(1) == "round" else 2, int(m.group(2)), mtime, name)
    return (0, 0, mtime, name)


def default_log():
    """The newest audit log of report/logs/ (see log_key): the final audit."""
    logs = glob.glob(os.path.join(LOGDIR, "audit-*.log"))
    return max(logs, key=log_key) if logs else os.path.join(LOGDIR, "audit.log")


LOG = default_log()
SRC = os.path.join(ROOT, "report", "gen", "structure.md")
OUT = os.path.join(ROOT, "report", "gen", "structure.tex")
COUNTS = os.path.join(ROOT, "report", "gen", "structure_counts.tex")
AS_IN_PAPER = "as in the paper"
WIDTHS = (0.24, 0.32, 0.41)
# Words that the published text must not contain: optional lists of patterns (one regular expression per
# line), kept outside the repository, named in the environment variable REPORT_WORDLIST (paths separated by
# ':'); without them, only absolute paths outside the repository are checked.
_PATS = [r"(?<![\w.])/(?:tmp|home|root)/"]
for _wl in [p for p in os.environ.get("REPORT_WORDLIST", "").split(":") if p]:
    if os.path.exists(_wl):
        _PATS += [ln.strip() for ln in open(_wl, encoding="utf-8") if ln.strip() and not ln.startswith("#")]
INTERNAL = re.compile("|".join(_PATS), re.I)


# ----------------------------------------------------------------------------------------------
# the audit log

def read_log(path):
    deps, unused, noproof, header = {}, [], [], ""
    for ln in open(path, encoding="utf-8"):
        ln = ln.rstrip("\n")
        m = re.match(r"^(\S+) <- \[(.*)\]\s*$", ln)
        if m:
            deps[m.group(1)] = [h.strip() for h in m.group(2).split(",") if h.strip()]
            continue
        m = re.match(r"^warning: unused hypothesis: Paper\.Proofs\.(\S+) does not use "
                     r"Paper\.(?:Statements|Cited)\.(\S+)\s*$", ln)
        if m:
            unused.append((m.group(1), m.group(2)))
            continue
        m = re.match(r"^error: proof: Paper\.Statements\.(\S+) has no Paper\.Proofs\.", ln)
        if m:
            noproof.append(m.group(1))
            continue
        m = re.match(r"^# (\d+) claims of the paper, (\d+) cited results", ln)
        if m:
            header = ln[2:]
    return deps, unused, noproof, header


# ----------------------------------------------------------------------------------------------
# structure.md

def split_row(line):
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|") and not s.endswith("\\|"):
        s = s[:-1]
    return [c.strip().replace("\\|", "|") for c in re.split(r"(?<!\\)\|", s)]


def code_name(cell):
    m = re.fullmatch(r"`([^`]+)`", cell.strip())
    return m.group(1) if m else None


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
        cells = split_row(line)
        if cur is None:
            problems.append("line %d: table row before any heading" % n)
            continue
        tables[cur].append((n, cells))
    diffs, unused, noproof = {}, {}, {}
    for n, cells in tables.get("differences", []):
        if [c.lower() for c in cells] == ["claim", "difference(s) explained"]:
            continue
        name = code_name(cells[0]) if len(cells) == 2 else None
        if not name:
            problems.append("structure.md line %d: expected `claim` | explanation" % n)
            continue
        if name in diffs:
            problems.append("structure.md line %d: second row for %s" % (n, name))
        diffs[name] = cells[1]
    for n, cells in tables.get("unused hypotheses", []):
        if [c.lower() for c in cells] == ["proof", "unused hypothesis", "explanation"]:
            continue
        p = code_name(cells[0]) if len(cells) == 3 else None
        h = code_name(cells[1]) if len(cells) == 3 else None
        if not (p and h):
            problems.append("structure.md line %d: expected `proof` | `hypothesis` | explanation"
                            % n)
            continue
        unused[(p, h)] = cells[2]
    for n, cells in tables.get("claims without a proof", []):
        if [c.lower() for c in cells] == ["claim", "explanation"]:
            continue
        name = code_name(cells[0]) if len(cells) == 2 else None
        if not name:
            problems.append("structure.md line %d: expected `claim` | explanation" % n)
            continue
        noproof[name] = cells[1]
    return diffs, unused, noproof, problems


# ----------------------------------------------------------------------------------------------
# order of the claims (as in gen_statements.py)

def ordered_claims():
    ctx = gs.Ctx()
    files = gs.load()
    stmt_files = files["Statements"]
    claims = []
    for fi in stmt_files:
        prev = None
        for dc in fi.decls:
            line, _ = gs.primary_line(dc, dc.split[0], ctx)
            if line is None:
                line = prev if prev else 10 ** 6
            dc.pline = line
            prev = line
            claims.append(dc)
    forder = {fi.path: gs.low_key([d.pline for d in fi.decls]) for fi in stmt_files}
    pos = {id(d): (forder[d.file], d.file, k) for fi in stmt_files for k, d in enumerate(fi.decls)}
    claims.sort(key=lambda d: (d.pline, pos[id(d)]))
    return ctx, claims


# ----------------------------------------------------------------------------------------------
# LaTeX

def cell(s):
    """Text with `code spans`, without other Markdown."""
    out = []
    for k, part in enumerate(re.split(r"`([^`]*)`", s)):
        if k % 2:
            out.append(mdtex.code_span(part))
        elif part:
            out.append(mdtex.escape_text(part))
    return "".join(out)


def short_hyp(h, claim):
    """A hypothesis without its namespace; a dot abbreviates the label of the claim, and a dagger
    marks a cited result."""
    if h.startswith("Cited."):
        return mdtex.code_span(h[len("Cited."):]) + "\\textsuperscript{\\dag}"
    name = h[len("Statements."):] if h.startswith("Statements.") else h
    label = claim.split(".")[0]
    if name.startswith(label + ".") and name != claim:
        name = name[len(label):]
    return mdtex.code_span(name)


def assumes_cell(claim, hyps, unused_set):
    if not hyps:
        return "none"
    parts = []
    for h in hyps:
        t = short_hyp(h, claim)
        bare = h.split(".", 1)[1] if h.startswith(("Statements.", "Cited.")) else h
        if (claim, bare) in unused_set:
            t += " \\emph{(unused)}"
        parts.append(t)
    return ", ".join(parts)


def comparison_cell(claim, diffs, unused_expl, unused_of):
    parts = []
    if claim in diffs:
        parts.append(cell(diffs[claim]))
    for h in unused_of.get(claim, []):
        parts.append("Unused: %s. %s" % (mdtex.code_span(h), cell(unused_expl[(claim, h)])))
    return " ".join(parts) if parts else AS_IN_PAPER


def to_tex(ctx, claims, deps, diffs, unused_expl, unused_of, noproof_expl, header, log=LOG):
    unused_set = set(unused_expl)
    units = paperinfo.sections()
    spec = "".join("P{%s}" % w for w in WIDTHS)
    out = ["% Generated by tools/report/gen_structure.py from " + os.path.relpath(log, ROOT) +
           " and report/gen/structure.md. Do not edit."]
    cur_sec = cur_unit = None
    open_table = False

    def close():
        if open_table:
            out.append("\\end{longtable}}")

    for dc in claims:
        unit = paperinfo.unit_of_line(units, dc.pline) if dc.pline < 10 ** 6 else None
        sec = unit[0].split(".")[0] if unit else "?"
        if sec != cur_sec:
            close()
            cur_sec, cur_unit = sec, None
            if unit and sec != "0":
                top = [u for u in units if u[0] == sec][0]
                title = "Section %s: %s" % (sec, mdtex.plain(top[1]))
                plain_title = "Section %s: %s" % (sec, top[1])
            elif unit:
                title = plain_title = "Front matter"
            else:
                title = plain_title = "Claims without a paper location"
            out.append("\\subsection{\\texorpdfstring{%s}{%s}}" % (title, gs.pdf_string(plain_title)))
            out.append("{\\scriptsize\\setlength{\\tabcolsep}{3pt}")
            out.append("\\begin{longtable}{@{}%s@{}}" % spec)
            out.append("\\toprule")
            out.append("\\textbf{Claim} & \\textbf{Assumes} & \\textbf{Comparison with the "
                       "paper's proof} \\\\")
            out.append("\\midrule")
            out.append("\\endhead")
            out.append("\\bottomrule")
            out.append("\\endlastfoot")
            open_table = True
        if unit and unit[0] != cur_unit and "." in unit[0]:
            cur_unit = unit[0]
            out.append("\\multicolumn{3}{@{}p{\\textwidth}@{}}{\\textbf{%s %s}} \\\\*[1pt]"
                       % (unit[0], mdtex.plain(unit[1])))
        name = dc.rel
        link = "\\hyperref[%s]{%s}" % (gs.anchor_id(dc), mdtex.code_span(name))
        if name in deps:
            assumes = assumes_cell(name, deps[name], unused_set)
            comp = comparison_cell(name, diffs, unused_expl, unused_of)
        else:
            assumes = "\\emph{no proof}"
            comp = cell(noproof_expl.get(name, ""))
        out.append("%s & %s & %s \\\\" % (link, assumes, comp))
    close()
    return "\n".join(out) + "\n"


# ----------------------------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--check", action="store_true", help="check only")
    ap.add_argument("--log", default=LOG, help="audit log")
    args = ap.parse_args()
    print("reading the audit log %s" % os.path.relpath(args.log, ROOT))
    deps, unused, noproof, header = read_log(args.log)
    diffs, unused_expl, noproof_expl, problems = read_md(SRC)
    ctx, claims = ordered_claims()
    names = {d.rel for d in claims}
    known = names | {h.split(".", 1)[1] for hs in deps.values() for h in hs if h.startswith("Cited.")}

    # consistency of the log with the statements
    for k in deps:
        if k not in names:
            problems.append("audit: proof of %s, which is not a declaration of Paper.Statements" % k)
    for k in sorted(names - set(deps)):
        if k not in noproof:
            problems.append("claim %s has neither a proof in the audit log nor an error line" % k)
    # structure.md against the log
    for k in diffs:
        if k not in deps:
            problems.append("structure.md: difference for %s, which has no proof in the audit" % k)
    log_unused = set(unused)
    for p, h in sorted(log_unused - set(unused_expl)):
        problems.append("unused hypothesis without an explanation: %s does not use %s" % (p, h))
    for p, h in sorted(set(unused_expl) - log_unused):
        problems.append("structure.md: explanation of %s / %s, which the audit does not report "
                        "as unused" % (p, h))
    for k in noproof:
        if k not in noproof_expl:
            problems.append("claim without a proof and without an explanation: %s" % k)
    for k in noproof_expl:
        if k not in noproof:
            problems.append("structure.md: %s is listed without a proof but has one" % k)
    # names in code spans of the explanations, and internal words
    notes = []
    for where, text in ([("difference of " + k, v) for k, v in diffs.items()] +
                        [("unused %s/%s" % k, v) for k, v in unused_expl.items()] +
                        [("no proof " + k, v) for k, v in noproof_expl.items()]):
        for m in INTERNAL.finditer(text):
            problems.append("internal word %r in the %s" % (m.group(0), where))
        for c in re.findall(r"`([^`]+)`", text):
            c2 = c[len("Cited."):] if c.startswith("Cited.") else c
            if re.fullmatch(r"[a-z][A-Za-z0-9_']*(\.[A-Za-z0-9_']+)+", c2) and c2 not in known \
                    and "_" in c2.split(".")[0]:
                notes.append("name in a code span that is not a claim or cited result: %s (%s)"
                             % (c, where))
    unused_of = {}
    for p, h in unused:
        unused_of.setdefault(p, []).append(h)

    n_diff = sum(1 for k in deps if k in diffs or k in unused_of)
    print("audit log: %s" % header)
    print("proofs in the dependency graph: %d; claims without a proof: %d (%s)"
          % (len(deps), len(noproof), ", ".join(noproof)))
    print("claims with a difference: %d (explained in the table of differences: %d; only unused "
          "hypotheses: %d); unused hypotheses: %d in %d proofs"
          % (n_diff, len(diffs), sum(1 for k in unused_of if k not in diffs), len(unused),
             len(unused_of)))
    print("claims as in the paper: %d" % (len(deps) - n_diff))
    for n in notes:
        print("note: " + n)
    for p in problems:
        print("problem: " + p)
    if problems:
        return 1
    if not args.check:
        with open(OUT, "w", encoding="utf-8") as f:
            f.write(to_tex(ctx, claims, deps, diffs, unused_expl, unused_of, noproof_expl, header,
                           args.log))
        n_cited = sum(1 for k in deps if any(h.startswith("Cited.") for h in deps[k]))
        with open(COUNTS, "w", encoding="utf-8") as f:
            f.write("%% Generated by tools/report/gen_structure.py from %s. Do not edit.\n"
                    % os.path.relpath(args.log, ROOT) +
                    "\\newcommand{\\StructClaims}{%d}%% claims of Paper.Statements\n"
                    "\\newcommand{\\StructProofs}{%d}%% proofs in the dependency graph\n"
                    "\\newcommand{\\StructNoProof}{%d}%% claims without a proof\n"
                    "\\newcommand{\\StructDiff}{%d}%% proofs with a difference\n"
                    "\\newcommand{\\StructSame}{%d}%% proofs as in the paper\n"
                    "\\newcommand{\\StructUnused}{%d}%% unused hypotheses\n"
                    "\\newcommand{\\StructUnusedProofs}{%d}%% proofs with an unused hypothesis\n"
                    "\\newcommand{\\StructCitedProofs}{%d}%% proofs with a cited hypothesis\n"
                    % (len(names), len(deps), len(noproof), n_diff, len(deps) - n_diff,
                       len(unused), len(unused_of), n_cited))
        print("-> %s, %s" % (os.path.relpath(OUT, ROOT), os.path.relpath(COUNTS, ROOT)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
