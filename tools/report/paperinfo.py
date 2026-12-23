"""Information about the paper used by the report generators: the line ranges of its sections and
subsections in paper/main.tex, and the numbers of its labels.

The numbers are read from the .aux file of one pdfLaTeX pass over paper/main.tex, run in a temporary
directory (no file of the repository is written except the cache report/gen/paper_labels.tsv,
which `labels()` regenerates when it is missing or main.tex has changed).
"""

import hashlib
import os
import re
import shutil
import subprocess
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
MAIN = os.path.join(ROOT, "paper", "main.tex")
CACHE = os.path.join(ROOT, "report", "gen", "paper_labels.tsv")

TYPE_NAMES = {
    "theorem": "Theorem", "lemma": "Lemma", "corollary": "Corollary",
    "proposition": "Proposition", "definition": "Definition", "observation": "Observation",
    "remark": "Remark", "claim": "Claim", "conjecture": "Conjecture", "property": "Property",
    "example": "Example", "note": "Note", "figure": "Figure", "equation": "Equation",
    "section": "Section", "subsection": "Section", "item": "Item", "step": "Step",
    "proofstep": "Part", "table": "Table",
}
THEOREM_LIKE = ("theorem", "lemma", "corollary", "proposition", "definition", "observation",
                "remark", "claim", "conjecture", "property", "example", "note")


def _braced(s, i):
    """Return (content, index after) of the balanced group starting at s[i] == '{'."""
    assert s[i] == "{", s[i:i + 20]
    depth, j = 0, i
    while j < len(s):
        if s[j] == "\\":
            j += 2
            continue
        if s[j] == "{":
            depth += 1
        elif s[j] == "}":
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
        j += 1
    raise ValueError("unbalanced group")


def _clean_number(v, numbers):
    v = re.sub(r"\\ref\s*\*?\s*\{([^}]*)\}", lambda m: numbers.get(m.group(1), m.group(1)), v)
    v = re.sub(r"\\textnormal\s*", "", v)
    v = v.replace("{", "").replace("}", "").replace("~", " ")
    return v.strip()


def _parse_aux(aux):
    raw_num, types = {}, {}
    for m in re.finditer(r"\\newlabel\{([^}]*)\}\{", aux):
        body, _ = _braced(aux, m.end() - 1)
        num, _ = _braced(body, 0)
        raw_num[m.group(1)] = num
    for m in re.finditer(r"\\zref@newlabel\{([^}]*)\}\{", aux):
        body, _ = _braced(aux, m.end() - 1)
        t = re.search(r"\\zc@type\{([^}]*)\}", body)
        if t:
            types[m.group(1)] = t.group(1)
    numbers = {}
    for _ in range(3):  # resolve \ref* chains
        for k, v in raw_num.items():
            numbers[k] = _clean_number(v, numbers)
    for m in re.finditer(r"\\newlabel\{([^}]*)\}\{", aux):
        k = m.group(1)
        if k not in types:
            body, _ = _braced(aux, m.end() - 1)
            parts = []
            j = 0
            while j < len(body) and len(parts) < 4:
                g, j = _braced(body, j)
                parts.append(g)
            anchor = parts[3] if len(parts) > 3 else ""
            types[k] = anchor.split(".")[0].rstrip("*")
    return numbers, types


def _compile_labels():
    tmp = tempfile.mkdtemp(prefix="paperlabels")
    try:
        for f in os.listdir(os.path.join(ROOT, "paper")):
            shutil.copy(os.path.join(ROOT, "paper", f), tmp)
        subprocess.run(["pdflatex", "-interaction=batchmode", "-draftmode", "main.tex"],
                       cwd=tmp, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                       timeout=600)
        aux = open(os.path.join(tmp, "main.aux"), encoding="utf-8", errors="replace").read()
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    return _parse_aux(aux)


def labels():
    """Map label -> (type, number) for every label of main.tex (type '' if unknown)."""
    text = open(MAIN, encoding="utf-8").read()
    all_labels = re.findall(r"\\label\{([^}#]*)\}", text)
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    header = "# label, type, number (one pdfLaTeX pass over paper/main.tex, sha256 %s)\n" % digest
    if not (os.path.exists(CACHE) and open(CACHE, encoding="utf-8").readline() == header):
        numbers, types = _compile_labels()
        os.makedirs(os.path.dirname(CACHE), exist_ok=True)
        with open(CACHE, "w", encoding="utf-8") as f:
            f.write(header)
            for lab in sorted(set(all_labels) | set(numbers)):
                f.write("%s\t%s\t%s\n" % (lab, types.get(lab, ""), numbers.get(lab, "")))
    out = {}
    for ln in open(CACHE, encoding="utf-8"):
        if ln.startswith("#"):
            continue
        lab, t, num = ln.rstrip("\n").split("\t")
        out[lab] = (t, num)
    return out


def label_lines():
    """Map label -> line of main.tex where it is defined."""
    out = {}
    for i, ln in enumerate(open(MAIN, encoding="utf-8"), 1):
        for m in re.finditer(r"\\label\{([^}#]*)\}", ln):
            out.setdefault(m.group(1), i)
    return out


def enclosing_env_labels():
    """Map label -> label of the innermost theorem-like environment around it (for items)."""
    lines = open(MAIN, encoding="utf-8").read().split("\n")
    stack, out = [], {}
    pat = re.compile(r"\\(begin|end)\{(%s)\}|\\label\{([^}#]*)\}" % "|".join(THEOREM_LIKE))
    for ln in lines:
        if ln.lstrip().startswith("%"):
            continue
        for m in pat.finditer(ln):
            if m.group(1) == "begin":
                stack.append([m.group(2), None])
            elif m.group(1) == "end":
                if stack:
                    stack.pop()
            else:
                lab = m.group(3)
                if stack and stack[-1][1] is None:
                    stack[-1][1] = lab
                elif stack:
                    out[lab] = stack[-1][1]
    return out


def sections():
    """List of units (number, title, label, first line, last line), where a unit is a subsection
    or the part of a section before its first subsection, in the order of main.tex.  The front
    matter (before the first section) is the unit '0'."""
    lines = open(MAIN, encoding="utf-8").read().split("\n")
    heads = []
    sec = sub = 0
    for i, ln in enumerate(lines, 1):
        m = re.match(r"\s*\\(section|subsection)\{(.*?)\}(\\label\{([^}]*)\})?", ln)
        if not m or ln.lstrip().startswith("%"):
            continue
        if m.group(1) == "section":
            sec, sub = sec + 1, 0
            heads.append(("%d" % sec, m.group(2), m.group(4) or "", i))
        else:
            sub += 1
            heads.append(("%d.%d" % (sec, sub), m.group(2), m.group(4) or "", i))
    end = len(lines)
    units = [("0", "Front matter and abstract", "", 1, heads[0][3] - 1)]
    for k, (num, title, lab, start) in enumerate(heads):
        stop = heads[k + 1][3] - 1 if k + 1 < len(heads) else end
        units.append((num, title, lab, start, stop))
    return units


def unit_of_line(units, line):
    for u in units:
        if u[3] <= line <= u[4]:
            return u
    return units[-1]
