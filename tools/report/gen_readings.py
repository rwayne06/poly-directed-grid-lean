#!/usr/bin/env python3
"""Generate the Readings table of the report (report/gen/readings.tex, a longtable).

Source: report/gen/readings.md, a Markdown file with, under headings "## Section ...", tables with
the columns  location | paper's wording | meaning formalized | why the text settles it.
The sections are sorted in the order of the paper (by the first section number of the heading,
then by its first line number); each heading becomes a row spanning the four columns.

Usage:
  gen_readings.py              read report/gen/readings.md
  gen_readings.py --refresh SRC  first copy the working notes SRC (kept outside the repository) to
                                 report/gen/readings.md, after checking them (see WORDLIST)
  gen_readings.py --source F   read the Markdown file F instead
The headings are normalized (provenance notes such as ", from notes-x.md" are dropped) both in the
copy and in the table.  Nothing is written if the text contains a word of the list WORDLIST.
"""

import argparse
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mdtex  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GEN = os.path.join(ROOT, "report", "gen")
PUBLISHED = os.path.join(GEN, "readings.md")
NOTES = None  # the working notes are outside the repository; pass their path to --refresh
OUT = os.path.join(GEN, "readings.tex")

# Regular expressions (one per line, case-insensitive) of words that must not be published, kept
# with the working notes outside the repository; the check is skipped when the list is absent.
WORDLIST = os.environ.get("REPORT_WORDLIST", "")  # optional list of patterns, kept outside the repository


def forbidden():
    lists = [p for p in WORDLIST.split(":") if p and os.path.exists(p)]
    if not lists:
        print("note: no word list (REPORT_WORDLIST); the check of the text is skipped")
        return None
    pats = [ln.strip() for p in lists for ln in open(p, encoding="utf-8")
            if ln.strip() and not ln.startswith("#")]
    return re.compile("|".join("(?:%s)" % p for p in pats), re.I) if pats else None


def clean_heading(h):
    """Drop provenance notes and internal chunk names from a section heading."""
    h = re.sub(r"[,;]?\s*from\s+(/[\w./-]+/)?[\w.-]+\.md", "", h).strip()
    h = re.sub(r"\(\s*\)", "", h).strip()
    m = re.match(r"^([a-z][A-Za-z0-9]*)\s+\((.*)\)$", h)
    if m:
        h = m.group(2).strip()
    h = re.sub(r"\s*\(([a-z][A-Za-z0-9]*)\)", "", h).strip()
    return h.rstrip(",;").strip()


def normalize(md):
    out = []
    for ln in md.split("\n"):
        m = re.match(r"^(##+)\s+(.*)$", ln)
        out.append("%s %s" % (m.group(1), clean_heading(m.group(2))) if m else ln)
    return "\n".join(out)


def check(md, where):
    bad = []
    pat = forbidden()
    if pat is None:
        return bad
    for i, ln in enumerate(md.split("\n"), 1):
        for m in pat.finditer(ln):
            bad.append("%s:%d: %r in: %s" % (where, i, m.group(0), ln[max(0, m.start() - 60):
                                                                       m.end() + 60]))
    return bad


def split_cells(row):
    """Split a Markdown table row into cells.  A '|' separates cells only outside code spans and
    braces, with white space on both sides (or at an end of the row): the readings quote formulas
    such as "|V(R)|" or "{Q_x | x ∈ X}" outside code spans."""
    s = " " + row.strip() + " "
    cells, cur, i, depth = [], [], 0, 0
    while i < len(s):
        c = s[i]
        if c == "`":
            j = i
            while j < len(s) and s[j] == "`":
                j += 1
            ticks = s[i:j]
            k = s.find(ticks, j)
            if k < 0:
                cur.append(s[i:])
                break
            cur.append(s[i:k + len(ticks)])
            i = k + len(ticks)
            continue
        if c == "\\" and i + 1 < len(s) and s[i + 1] == "|":
            cur.append("|")
            i += 2
            continue
        if c == "{":
            depth += 1
        elif c == "}":
            depth = max(0, depth - 1)
        if c == "|" and depth == 0 and s[i - 1].isspace() and s[i + 1].isspace():
            cells.append("".join(cur).strip())
            cur = []
        else:
            cur.append(c)
        i += 1
    cells.append("".join(cur).strip())
    if cells and cells[0] == "":
        cells = cells[1:]
    if cells and cells[-1] == "":
        cells = cells[:-1]
    return cells


def section_key(heading, order):
    nums = re.findall(r"Sections?\s+(\d+)(?:\.(\d+))?", heading)
    lines = re.findall(r"lines?\s+(\d+)", heading)
    sec = (int(nums[0][0]), int(nums[0][1] or 0)) if nums else (99, 0)
    return (sec, int(lines[0]) if lines else 0, order)


def parse(md):
    sections, cur, problems = [], None, []
    for i, ln in enumerate(md.split("\n"), 1):
        m = re.match(r"^##+\s+(.*)$", ln)
        if m:
            cur = {"heading": m.group(1).strip(), "rows": [], "order": len(sections)}
            sections.append(cur)
            continue
        if not ln.lstrip().startswith("|"):
            continue
        if re.fullmatch(r"\s*\|?(\s*:?-{2,}:?\s*\|)+\s*(:?-{2,}:?)?\s*", ln):
            continue
        cells = split_cells(ln)
        if [c.lower() for c in cells[:2]] == ["location", "paper's wording"]:
            continue
        if cur is None:
            problems.append("line %d: table row before any heading" % i)
            continue
        if len(cells) != 4:
            problems.append("line %d: %d cells instead of 4: %s" % (i, len(cells), ln[:100]))
            cells = (cells + ["", "", "", ""])[:4] if len(cells) < 4 else \
                cells[:3] + [" | ".join(cells[3:])]
        cur["rows"].append(cells)
    return sections, problems


def to_tex(sections):
    out = ["% Generated by tools/report/gen_readings.py from report/gen/readings.md. Do not edit.",
           "{\\small", "\\begin{longtable}{@{}P{0.12}P{0.28}P{0.28}P{0.26}@{}}", "\\toprule",
           "Location & Paper & Formalized as & Settled by \\\\", "\\midrule", "\\endhead"]
    for sec in sorted(sections, key=lambda s: section_key(s["heading"], s["order"])):
        if not sec["rows"]:
            continue
        out.append("\\multicolumn{4}{@{}p{\\textwidth}@{}}{\\textbf{%s}} \\\\*" % mdtex.inline(sec["heading"]))
        out.append("\\midrule")
        for cells in sec["rows"]:
            out.append(" & ".join(mdtex.inline(c) for c in cells) + " \\\\")
            out.append("\\addlinespace")
        out.append("\\midrule")
    if out[-1] == "\\midrule":
        out.pop()
    out += ["\\bottomrule", "\\end{longtable}}"]
    return "\n".join(out) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--refresh", metavar="SRC",
                    help="copy the working notes SRC to report/gen/readings.md first")
    ap.add_argument("--source", help="read this Markdown file instead")
    args = ap.parse_args()
    if args.refresh:
        md = normalize(open(args.refresh, encoding="utf-8").read())
        bad = check(md, args.refresh)
        if bad:
            print("Not copied: the notes contain words that must not be published:")
            print("\n".join("  " + b for b in bad))
            return 2
        os.makedirs(GEN, exist_ok=True)
        with open(PUBLISHED, "w", encoding="utf-8") as f:
            f.write(md)
        print("copied (headings normalized) to %s" % os.path.relpath(PUBLISHED, ROOT))
    src = args.source or PUBLISHED
    md = normalize(open(src, encoding="utf-8").read())
    bad = check(md, src)
    if bad:
        print("Not generated: the source contains words that must not be published:")
        print("\n".join("  " + b for b in bad))
        return 2
    sections, problems = parse(md)
    with open(OUT, "w", encoding="utf-8") as f:
        f.write(to_tex(sections))
    n = sum(len(s["rows"]) for s in sections)
    print("%s: %d sections, %d readings -> %s" % (src, len(sections), n,
                                                os.path.relpath(OUT, ROOT)))
    for s in sorted(sections, key=lambda s: section_key(s["heading"], s["order"])):
        print("  %3d  %s" % (len(s["rows"]), s["heading"]))
    for p in problems:
        print("  problem: " + p)
    return 0


if __name__ == "__main__":
    sys.exit(main())
