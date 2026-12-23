"""Conversion of the Markdown of Lean docstrings (and of the readings table) to LaTeX for the report.

Supported Markdown: `code` spans (also with double backticks), *emphasis*, **bold**, bullet lists
(lines starting with "* " or "- ") and numbered lists ("1. "), paragraphs, and "#" headings of
module docstrings.  Everything else is text: LaTeX special characters are escaped (quotes of the
paper that contain LaTeX source are printed as written, not interpreted).

The main font of the report (Latin Modern) covers only Latin text; every maximal run of other
characters (Greek, mathematical symbols, subscripts, script letters, ...) outside code spans is set
in the monospaced font (JuliaMono), which covers all of them.
"""

import re
import unicodedata

# Characters set in the main font: the Latin and punctuation repertoire that Latin Modern Roman
# covers in all its shapes (regular, italic, bold, bold italic, all optical sizes), as read from the
# font files of TeX Live (lmroman*.otf), restricted to U+0020-U+024F, combining diacritics and
# general punctuation.  Greek and mathematical symbols always go to the monospaced font.
_LM_RANGES = (
    (0x0020, 0x007E), (0x00A0, 0x0137), (0x0139, 0x0148), (0x014A, 0x0165), (0x0168, 0x017F),
    (0x018E, 0x018E), (0x0192, 0x0192), (0x01A0, 0x01A1), (0x01AF, 0x01B0), (0x01CD, 0x01D4),
    (0x01D7, 0x01DD), (0x01E6, 0x01E7), (0x01EA, 0x01EB), (0x01F0, 0x01F0), (0x01F4, 0x01F5),
    (0x01FA, 0x0201), (0x0204, 0x0205), (0x0208, 0x0209), (0x020C, 0x020D), (0x0210, 0x0211),
    (0x0214, 0x0215), (0x0218, 0x021B), (0x0237, 0x0237), (0x0300, 0x0304), (0x0306, 0x030C),
    (0x030F, 0x030F), (0x0311, 0x0311), (0x0323, 0x0323), (0x0326, 0x0326), (0x032E, 0x0332),
    (0x2010, 0x2011), (0x2013, 0x2014), (0x2016, 0x2016), (0x2018, 0x201A), (0x201C, 0x201E),
    (0x2020, 0x2022), (0x2026, 0x2026),
)


def in_main_font(ch):
    o = ord(ch)
    return any(a <= o <= b for a, b in _LM_RANGES)


_SPECIALS = {
    "\\": r"\textbackslash{}", "{": r"\{", "}": r"\}", "$": r"\$", "&": r"\&", "#": r"\#",
    "^": r"\textasciicircum{}", "_": r"\_", "%": r"\%", "~": r"\textasciitilde{}",
}
# input ligatures of TeX fonts (Ligatures=TeX) that must not fire on verbatim text
_LIGS = re.compile(r"(?<=-)(?=-)|(?<=')(?=')|(?<=`)(?=`)|(?<=<)(?=<)|(?<=>)(?=>)|(?<=,)(?=,)"
                   r"|(?<=[!?])(?=`)")


def escape_chars(s):
    """Escape LaTeX specials and break TeX input ligatures; no font handling."""
    s = s.replace("\t", "    ")
    s = _LIGS.sub("\x05", s)          # placeholder for an empty group
    out = []
    for ch in s:
        if ch in _SPECIALS:
            out.append(_SPECIALS[ch])
        elif ch == "`":
            out.append(r"\textasciigrave{}")
        elif ch == "\x05":
            out.append("{}")
        elif ord(ch) < 32 and ch not in "\n\x01\x02\x03\x04":
            out.append(" ")
        else:
            out.append(ch)
    return "".join(out)


def escape_text(s):
    """Escape text outside code spans: specials, ligatures, and runs of characters that the main
    font lacks, which are set in \\texttt.  A combining mark stays with its base character."""
    clusters = []
    for ch in s:
        if clusters and unicodedata.combining(ch):
            clusters[-1] += ch
        else:
            clusters.append(ch)
    out, run, run_main = [], [], None
    for c in clusters:
        is_main = all(in_main_font(x) or x in "\n\x01\x02\x03\x04" for x in c)
        if run and is_main != run_main:
            t = "".join(run)
            out.append(escape_chars(t) if run_main else r"\texttt{%s}" % escape_chars(t))
            run = []
        run.append(c)
        run_main = is_main
    if run:
        t = "".join(run)
        out.append(escape_chars(t) if run_main else r"\texttt{%s}" % escape_chars(t))
    return "".join(out)


def code_span(s, breakable=True):
    """A Markdown code span: \\texttt with escaping; a long token (no space for 12 characters)
    may break after '.', '_', '/', ',', ':', '-' and after relation and operation symbols, and a
    token of at least 20 characters also before a capital that follows a lower-case letter or a
    digit and precedes a lower-case letter (camel case)."""
    s = re.sub(r"\s+", " ", s)
    e = escape_chars(s)
    if breakable:
        def brk(m):
            tok = m.group(0)
            if len(tok) < 12:
                return tok
            tok = re.sub(r"(\.|\\_|/|,|:|-|=|·|\+|≤|≥|<|>|→|↦|∧|∨|∪|∩|×|⊆)(?=[^\s.,=:\-{])",
                         r"\1\\allowbreak{}", tok)
            # a long camel-case name (HKMM26bQuestion64YesRestricted) may also break before a capital
            if len(tok) >= 20:
                tok = re.sub(r"(?<=[a-z0-9])(?=[A-Z][a-z])", r"\\allowbreak{}", tok)
            return tok
        e = re.sub(r"\S+", brk, e)
    return r"\texttt{%s}" % e


_CODE = re.compile(r"(`+)(.+?)(?<!`)\1(?!`)", re.S)
_BOLD = re.compile(r"(?<![\w*\\])\*\*(?=\S)(.+?)(?<=\S)\*\*(?![\w*])", re.S)
_EMPH = re.compile(r"(?<![\w*\\])\*(?=[^\s*])(.+?)(?<=[^\s*])\*(?![\w*])", re.S)


def inline(s):
    """Convert one block of inline Markdown (no paragraph breaks) to LaTeX."""
    codes = []

    def keep(m):
        c = m.group(2)
        if c.startswith(" ") and c.endswith(" ") and c.strip():
            c = c[1:-1]
        codes.append(c)
        return "\x00%d\x00" % (len(codes) - 1)

    s = _CODE.sub(keep, s)
    s = _BOLD.sub(lambda m: "\x01" + m.group(1) + "\x02", s)
    s = _EMPH.sub(lambda m: "\x03" + m.group(1) + "\x04", s)
    parts = re.split(r"\x00(\d+)\x00", s)
    out = []
    for k, p in enumerate(parts):
        if k % 2:
            out.append(code_span(codes[int(p)]))
        else:
            out.append(escape_text(p))
    r = "".join(out)
    r = r.replace("\x01", r"\textbf{").replace("\x02", "}")
    r = r.replace("\x03", r"\emph{").replace("\x04", "}")
    r = re.sub(r"[ \t]*\n[ \t]*", "\n", r)
    return r.strip()


_BULLET = re.compile(r"^(\s*)([*\-]) (.*)$")
_NUMBER = re.compile(r"^(\s*)(\d+)\. (.*)$")


def block(paragraph):
    """Convert a paragraph (no blank lines), possibly with lists, to LaTeX."""
    lines = paragraph.split("\n")
    out, cur, items, kind = [], [], [], None

    def flush_text():
        if cur:
            out.append(inline("\n".join(cur)))
            cur.clear()

    def flush_list():
        nonlocal kind
        if items:
            env = "itemize" if kind == "b" else "enumerate"
            body = []
            for label, txt in items:
                lab = "" if kind == "b" else "[%s.]" % label
                body.append("\\item%s %s" % (lab, inline("\n".join(txt))))
            out.append("\\begin{%s}\n%s\n\\end{%s}" % (env, "\n".join(body), env))
            items.clear()
        kind = None

    prev = ""
    for ln in lines:
        mb, mn = _BULLET.match(ln), _NUMBER.match(ln)
        if mb:
            if kind != "b":
                flush_text()
                flush_list()
                kind = "b"
            items.append((None, [mb.group(3)]))
        elif mn and (kind == "n" or prev.rstrip().endswith((":", ";")) or not prev):
            if kind != "n":
                flush_text()
                flush_list()
                kind = "n"
            items.append((mn.group(2), [mn.group(3)]))
        elif kind and ln.startswith((" ", "\t")):
            items[-1][1].append(ln)
        else:
            flush_list()
            cur.append(ln)
        prev = ln
    flush_text()
    flush_list()
    return "\n".join(out)


def paragraphs(text):
    """Split Markdown text into paragraphs (blank-line separated), with surrounding blanks
    removed and the common indentation kept."""
    return [p.strip("\n") for p in re.split(r"\n[ \t]*\n", text.strip("\n")) if p.strip()]


def markdown(text, headings=False):
    """Convert Markdown text (several paragraphs) to LaTeX paragraphs."""
    out = []
    for p in paragraphs(text):
        p = "\n".join(ln.rstrip() for ln in p.split("\n"))
        p = re.sub(r"^\s+", "", p) if not _BULLET.match(p.split("\n")[0]) else p
        m = re.match(r"^(#+)\s+(.*)$", p.split("\n")[0])
        if m:
            rest = "\n".join(p.split("\n")[1:])
            out.append(r"\textbf{%s}" % inline(m.group(2)) if headings else inline(p))
            if rest.strip():
                out.append(block(rest))
            continue
        out.append(block(p))
    return "\n\n".join(out)


def plain(s):
    """Text without Markdown (e.g. a title): escape and handle fonts."""
    return escape_text(s)
