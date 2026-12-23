#!/usr/bin/env python3
"""Generate the appendix of the report that reproduces the changes to the frozen files
(report/gen/frozen_diff.tex).

Two tags mark freezes of the frozen files (lean/Paper/Defs, lean/Paper/Cited,
lean/Paper/Statements): `frozen-r0`, the original freeze, and `frozen`, the freeze of the statements
of the current version of the paper (moved after each revision of the paper).  The appendix gives

  1. the output of `git diff frozen -- <frozen files>` (the working tree against the tag), which is
     empty when the frozen files are those of the tag; it is reproduced in full otherwise;
  2. the history since the original freeze, `git diff frozen-r0 frozen -- <frozen files>`, as the
     composition of the diffs between consecutive points of the history.  The points are the tags
     and, for each commit of the range that changes paper/main.tex (a revision of the paper), its
     parent and the commit itself.  Such a commit brings the revised paper and renumbers the
     references to the lines of main.tex; its diff of the frozen files is not reproduced but checked:
     every changed line differs from the line it replaces only in numbers, and every changed number
     n becomes m(n), where m is the correspondence between the lines of the two versions of main.tex
     (computed with difflib: equal and replaced lines are matched in order).  The diffs between the other
     consecutive points are reproduced in full, set verbatim in a small font, cut before each line
     "diff --git ...", so that every changed file gets a heading with a label (used by the table of
     gen_frozen_changes.py); the concatenation of the verbatim blocks of a part is the output of its
     command, line for line.

The file depends only on the repository (the tags, the commits between them and the working tree):
running the script twice gives the same file.

Usage:
  gen_frozen_diff.py           write report/gen/frozen_diff.tex
  gen_frozen_diff.py --check   only run the diffs and the check of the renumbering, and print the
                               files and the counts
Exit status 1 if the working tree differs from the tag `frozen` in the frozen files (the appendix is
written anyway) or if a renumbering commit changes more than line numbers (nothing is written then).
"""

import argparse
import difflib
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(ROOT, "report", "gen", "frozen_diff.tex")
TAG = "frozen"
ORIGIN = "frozen-r0"
PAPER = "paper/main.tex"
FROZEN_PATHS = ("lean/Paper/Defs", "lean/Paper/Cited", "lean/Paper/Statements")
COMMAND = "git diff %s -- %s" % (TAG, " ".join(FROZEN_PATHS))
HISTORY_COMMAND = "git diff %s %s -- %s" % (ORIGIN, TAG, " ".join(FROZEN_PATHS))


def git(*args):
    r = subprocess.run(["git", "-C", ROOT] + list(args), capture_output=True, text=True,
                       encoding="utf-8")
    if r.returncode != 0:
        raise SystemExit("git %s failed: %s" % (" ".join(args), r.stderr.strip()))
    return r.stdout


def diff(a=TAG, b=None, *opts):
    """The diff of the frozen files from the revision `a` to the revision `b` (to the working tree
    if b is None)."""
    revs = [a] + ([b] if b else [])
    return git("diff", "--no-color", "--no-ext-diff", *opts, *revs, "--", *FROZEN_PATHS)


def current_diff():
    """`git diff frozen -- <frozen files>`: the working tree against the tag."""
    return diff(TAG)


def history_diff():
    """`git diff frozen-r0 frozen -- <frozen files>`: all changes since the original freeze."""
    return diff(ORIGIN, TAG)


def git_diff():
    """The diff against which the table of changes is checked: the history since the original
    freeze."""
    return history_diff()


def show(rev, path):
    """The content of `path` at the revision `rev` ("" if the file does not exist there)."""
    r = subprocess.run(["git", "-C", ROOT, "show", "%s:%s" % (rev, path)], capture_output=True,
                       text=True, encoding="utf-8")
    return r.stdout if r.returncode == 0 else ""


def short(rev):
    return git("rev-parse", "--short", rev + "^{commit}").strip()


def full(rev):
    return git("rev-parse", rev + "^{commit}").strip()


# ---------------------------------------------------------------- revisions and the renumbering

def revision_commits():
    """The commits between the two tags that change paper/main.tex, oldest first."""
    out = git("log", "--format=%H", "--reverse", "%s..%s" % (ORIGIN, TAG), "--", PAPER)
    return [ln for ln in out.split("\n") if ln]


def line_correspondence(a, b):
    """The correspondence from the lines of main.tex at revision a to those at revision b
    (1-based), as a dict: equal lines and replaced lines are matched in order (a replaced line
    beyond the end of its replacement goes to the last line of the replacement); deleted lines
    have no counterpart."""
    old = show(a, PAPER).split("\n")
    new = show(b, PAPER).split("\n")
    m = {}
    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, old, new,
                                                       autojunk=False).get_opcodes():
        for i in range(i1, i2):
            if tag == "equal":
                m[i + 1] = j1 + (i - i1) + 1
            elif tag == "replace":
                m[i + 1] = min(j1 + (i - i1), j2 - 1) + 1
    return m


def renumbered(old, new, corr):
    """None if the line `new` differs from `old` only in numbers, each changed number n being
    corr[n]; otherwise the reason.  Returns also the number of changed numbers."""
    a, b = re.split(r"(\d+)", old), re.split(r"(\d+)", new)
    if len(a) != len(b):
        return "different text", 0
    n = 0
    for k, (x, y) in enumerate(zip(a, b)):
        if x == y:
            continue
        if k % 2 == 0:
            return "different text", 0
        if corr.get(int(x)) != int(y):
            return "%s -> %s does not follow the correspondence of lines (%s -> %s)" % (x, y, x, corr.get(int(x))), 0
        n += 1
    return None, n


def check_renumbering(parent, commit):
    """Check that the commit changes the frozen files only by renumbering the references to the
    lines of main.tex.  Returns (stats, problems)."""
    corr = line_correspondence(parent, commit)
    text = diff(parent, commit, "-U0")
    files, pairs, numbers, problems = set(), 0, 0, []
    cur, minus, plus = None, [], []

    def flush():
        nonlocal pairs, numbers, minus, plus
        if len(minus) != len(plus):
            problems.append("%s: a hunk with %d removed and %d added lines" % (cur, len(minus),
                                                                              len(plus)))
        else:
            for x, y in zip(minus, plus):
                why, n = renumbered(x, y, corr)
                if why:
                    problems.append("%s: %s: %s" % (cur, why, y.strip()[:100]))
                pairs += 1
                numbers += n
        minus, plus = [], []

    for ln in text.split("\n"):
        m = re.match(r"^diff --git a/\S+ b/(\S+)", ln)
        if m:
            flush()
            cur = m.group(1)
            files.add(cur)
            continue
        if ln.startswith("@@"):
            flush()
            continue
        if ln.startswith(("+++ ", "--- ")):
            continue
        if ln.startswith("-"):
            minus.append(ln[1:])
        elif ln.startswith("+"):
            plus.append(ln[1:])
    flush()
    return {"files": len(files), "lines": pairs, "numbers": numbers,
            "shifts": shifted_ranges(corr)}, problems


def shifted_ranges(corr):
    """The correspondence of lines as ranges with a constant shift: [(first, last, shift)], for the description."""
    out = []
    for n in sorted(corr):
        s = corr[n] - n
        if out and out[-1][2] == s and out[-1][1] == n - 1:
            out[-1][1] = n
        else:
            out.append([n, n, s])
    return [tuple(r) for r in out]


def segments():
    """The parts of the history: ("diff", a, b) for a diff reproduced in full, ("renumber", a, b)
    for a revision commit b with parent a.  Empty diffs are left out."""
    segs, start = [], ORIGIN
    for c in revision_commits():
        parent = git("rev-parse", c + "^").strip()
        if full(start) != parent:
            segs.append(("diff", start, parent))
        segs.append(("renumber", parent, c))
        start = c
    if full(start) != full(TAG):
        segs.append(("diff", start, TAG))
    return segs


def split_files(text):
    """Cut a diff into (path, text) at the lines "diff --git a/X b/Y"; the texts keep every line,
    so that their concatenation is the diff."""
    parts = []
    for chunk in re.split(r"(?m)^(?=diff --git )", text):
        if not chunk:
            continue
        m = re.match(r"diff --git a/(\S+) b/(\S+)", chunk)
        parts.append((m.group(2) if m else "", chunk))
    return parts


def diff_label(path, part="current"):
    """The LaTeX label of the part of the appendix that shows the diff of `path` in the part
    `part` (the index of a segment of the history, or "current")."""
    return "frozen-diff-%s-%s" % (part, re.sub(r"[^A-Za-z0-9]+", "-", path).strip("-"))


def file_parts():
    """For each file of the history: the labels of the parts of the appendix that show its diff,
    in order (the current diff first, if it is not empty)."""
    out = {}
    for path, _ in split_files(current_diff()):
        out.setdefault(path, []).append(diff_label(path))
    for k, (kind, a, b) in enumerate(segments()):
        if kind != "diff":
            continue
        for path, _ in split_files(diff(a, b)):
            out.setdefault(path, []).append(diff_label(path, k))
    return out


def tex_path(path):
    """A file name in \\texttt, breakable after '/'."""
    return r"\texttt{%s}" % path.replace("_", r"\_").replace("/", r"/\allowbreak{}")


VERBATIM_OPTIONS = "fontsize=\\scriptsize,breaklines=true,breakanywhere=false"


def stat_tex(stat):
    return stat.replace("(+)", "(\\texttt{+})").replace("(-)", "(\\texttt{-})")


def verbatim_parts(text, part):
    out = []
    for path, chunk in split_files(text):
        if "\\end{Verbatim}" in chunk:
            raise SystemExit("the diff contains \\end{Verbatim}; cannot set it verbatim")
        out.append("\\paragraph{%s}\\phantomsection\\label{%s}" % (tex_path(path),
                                                                    diff_label(path, part)))
        out.append("\\begin{Verbatim}[%s]" % VERBATIM_OPTIONS)
        out.append(chunk.rstrip("\n"))
        out.append("\\end{Verbatim}")
        out.append("")
    return out


def leancode(cmd):
    return ["\\begin{leancode}", cmd, "\\end{leancode}"]


def to_tex(cur, segs, renum):
    tag_c, origin_c = short(TAG), short(ORIGIN)
    hist_stat = git("diff", "--no-color", "--shortstat", ORIGIN, TAG, "--", *FROZEN_PATHS).strip()
    nrev = sum(1 for kind, _, _ in segs if kind == "renumber")
    words = {2: "two", 3: "three", 4: "four", 5: "five"}
    revs = ("the revision of the paper" if nrev == 1 else
            "each of the %s revisions of the paper" % words.get(nrev, str(nrev)))
    out = ["% Generated by tools/report/gen_frozen_diff.py. Do not edit.",
           "The definitions, the cited results and the statements (\\texttt{lean/Paper/Defs}, "
           "\\texttt{lean/Paper/Cited}, \\texttt{lean/Paper/Statements}) were first frozen at the "
           "commit \\texttt{%s}, tagged \\texttt{%s}. After %s, the statements of the revised "
           "version were frozen again and the tag \\texttt{%s} was moved to that freeze; it now "
           "marks the commit \\texttt{%s}. This appendix gives the difference of the frozen files "
           "from the tag \\texttt{%s} and their history since the original freeze. It is generated "
           "by \\texttt{tools/report/gen\\_frozen\\_diff.py}; lines that begin with \\texttt{-} are "
           "those of the earlier version, lines that begin with \\texttt{+} those of the later one."
           % (origin_c, ORIGIN, revs, TAG, tag_c, TAG),
           "",
           "\\subsection*{Difference from the tag \\texttt{%s}}" % TAG,
           "The command"] + leancode(COMMAND)
    if not cur:
        out.append("run from the root of the repository prints nothing: the frozen files of the "
                   "final state are those of the commit tagged \\texttt{%s}." % TAG)
    else:
        stat = git("diff", "--no-color", "--shortstat", TAG, "--", *FROZEN_PATHS).strip()
        out.append("run from the root of the repository prints the following (%s); every change "
                   "is listed in Section~\\ref{sec:frozen-changes}." % stat_tex(stat))
        out.append("")
        out += verbatim_parts(cur, "current")
    out += ["", "\\subsection*{History since the original freeze}",
            "The history is the output of the command"] + leancode(HISTORY_COMMAND)
    out.append("(%s), against which the table of Section~\\ref{sec:frozen-changes} is checked. "
               "It is the composition of the following parts, in this order. A commit that "
               "brings a revised version of \\texttt{paper/main.tex} also renumbers the references "
               "to its lines; its diff of the frozen files is not reproduced, because the generator "
               "checks it: every changed line differs from the line that it replaces only in "
               "numbers, and every changed number \\(n\\) becomes the number of the line of the "
               "revised paper that corresponds to the line \\(n\\) of the earlier version (the "
               "correspondence of lines computed from the two versions with Python's \\texttt{difflib}). The "
               "other parts are reproduced in full, cut before each line "
               "\\texttt{diff -{}-git}, so that each changed file has a heading; the blocks of a "
               "part, taken in order, are the output of its command line for line."
               % stat_tex(hist_stat))
    out.append("")
    rev = 0
    for k, (kind, a, b) in enumerate(segs):
        ca, cb = short(a), short(b)
        name_a = ORIGIN if full(a) == full(ORIGIN) else ca
        name_b = TAG if full(b) == full(TAG) else cb
        if kind == "renumber":
            rev += 1
            st = renum[k]
            ranges = ", ".join(
                "lines %d--%d %s" % (lo, hi, ("unchanged" if s == 0 else "%+d" % s))
                for lo, hi, s in st["shifts"])
            out.append("\\subsubsection*{Part %d: %s (commit \\texttt{%s})}\n"
                       "The commit "
                       "\\texttt{%s} replaces \\texttt{paper/main.tex} by its revised version and "
                       "renumbers the references to its lines in the frozen files: "
                       "\\texttt{git diff %s %s} changes %d lines of %d frozen files, and %d "
                       "numbers in them. The check described above passes. The correspondence shifts "
                       "the lines of the earlier version as follows (a line that the revision "
                       "rewrote corresponds to the first line of its new version): %s."
                       % (k + 1, ("the revised paper" if nrev == 1 else
                                  "the paper of revision %d" % rev), cb, cb, ca, cb, st["lines"],
                          st["files"], st["numbers"], ranges))
            out.append("")
            continue
        text = diff(a, b)
        stat = git("diff", "--no-color", "--shortstat", a, b, "--", *FROZEN_PATHS).strip()
        if len(segs) == 1:
            what = "all changes"
        elif rev == 0:
            what = ("changes before the revision of the paper" if nrev == 1 else
                    "changes before the first revision of the paper")
        else:
            what = ("changes made for the revised paper" if nrev == 1 else
                    "changes made for revision %d of the paper" % rev)
        out.append("\\subsubsection*{Part %d: %s}\nThe output of" % (k + 1, what))
        out += leancode("git diff %s %s -- %s" % (name_a, name_b, " ".join(FROZEN_PATHS)))
        out.append("(%s)." % stat_tex(stat))
        out.append("")
        out += verbatim_parts(text, k)
    return "\n".join(out) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--check", action="store_true",
                    help="run the diffs and the checks only, write nothing")
    args = ap.parse_args()
    status = 0
    cur = current_diff()
    print("%s: %d files%s" % (COMMAND, len(split_files(cur)),
                              "" if not cur else " (the frozen files differ from the tag)"))
    for path, _ in split_files(cur):
        print("  " + path)
    if cur:
        status = 1
    hist = history_diff()
    plus = sum(1 for ln in hist.split("\n") if ln.startswith("+") and not ln.startswith("+++"))
    minus = sum(1 for ln in hist.split("\n") if ln.startswith("-") and not ln.startswith("---"))
    print("%s: %d files, %d lines of diff (%d added, %d removed)"
          % (HISTORY_COMMAND, len(split_files(hist)), hist.count("\n"), plus, minus))
    segs = segments()
    renum, problems = {}, []
    for k, (kind, a, b) in enumerate(segs):
        if kind == "renumber":
            st, pr = check_renumbering(a, b)
            renum[k] = st
            problems += pr
            print("  part %d: revision commit %s: %d lines of %d files renumbered (%d numbers)%s"
                  % (k + 1, short(b), st["lines"], st["files"], st["numbers"],
                     "" if not pr else "; %d problems" % len(pr)))
        else:
            t = diff(a, b)
            print("  part %d: git diff %s %s: %d files, %d lines"
                  % (k + 1, short(a), short(b), len(split_files(t)), t.count("\n")))
    for p in problems:
        print("problem: " + p)
    if problems:
        return 1
    if not args.check:
        with open(OUT, "w", encoding="utf-8") as f:
            f.write(to_tex(cur, segs, renum))
        print("-> %s" % os.path.relpath(OUT, ROOT))
    return status


if __name__ == "__main__":
    sys.exit(main())
