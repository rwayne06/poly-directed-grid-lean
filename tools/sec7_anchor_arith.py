#!/usr/bin/env python3
"""Numeric steps of Section 7 of paper/main.tex: the return lemma (lem:return, lines 5352-5391)
and the dense step (lem:dense-anchored, lines 5408-5427).

Checked:
  lem_return.step_4 (5376-5382): with W = 4w and integers 0 <= z < s <= w, at most 3z of the W
      chosen paths are discarded and |A_1| >= W - 3z > z (so |A_1| >= z + 1);
  lem_return.step_5 (5383-5384): the same count in the reverse digraph (|A_2| > z);
  lem_return.step_6 (5386-5389): z + 1 vertices can be chosen in A_1 and in A_2;
  lem_return (5358): the restriction of S_2..S_{m-1} has m - 2 clusters, i.e. length m - 3, and
      width w <= W, for every m >= 3;
  lem_dense_anchored.step_2 / step_6 (5418-5426): the parameters at (4w, l+4, delta) satisfy the
      hypotheses w_0 >= 1, L >= 3 of cor:timed-dense; the corollary's length L - 2 = l + 2 gives
      clusters S_1..S_{l+3}; m = l + 3 >= 3; W = 4w = w_0; the return lemma gives length m - 3 = l;
      the pair count sum_{V in H} #{R meeting V} >= |H| delta c = delta |T| |V| with |T| = c;
      and the closed forms n_*(4w,delta) = 2^46 w^2 L^8 a^6, gamma(4w,delta) = 2^23 L^4 a^3 with
      a = max(4/delta, 2^13 w L).
Method: symbolic certificates over the whole range (integer variables written as shifts of
nonnegative integers, all coefficients of the difference nonnegative), and exhaustive enumeration
for w <= 400, l <= 400.
Exit status: nonzero iff some check FAILs.
"""
import sys
from fractions import Fraction

import sympy as sp

FAILS = []
NCHECK = [0]


def report(ok, label, detail=""):
    NCHECK[0] += 1
    print(f"[{'PASS' if ok else 'FAIL'}] {label}" + (f" -- {detail}" if detail else ""))
    if not ok:
        FAILS.append(label)


def certificate(expr, newvars, strict=False):
    expr = sp.together(sp.sympify(expr))
    num, den = sp.fraction(expr)
    num = sp.Poly(sp.expand(num), *newvars)
    den = sp.Poly(sp.expand(den), *newvars)
    if all(c <= 0 for c in den.coeffs()):
        num, den = -num, -den
    zero = (0,) * len(newvars)
    if any(c < 0 for c in den.coeffs()) or den.as_dict().get(zero, 0) <= 0:
        return False, "denominator not certified positive"
    neg = [(m, c) for m, c in num.as_dict().items() if c < 0]
    if neg:
        return False, f"negative coefficients {neg[:3]}"
    if num.is_zero:
        return (not strict), "identically 0"
    if strict and num.as_dict().get(zero, 0) <= 0:
        return False, "no positive constant term"
    return True, f"{len(num.terms())} monomial(s), all coefficients >= 0" + (
        f", constant term {num.as_dict().get(zero, 0)}" if strict else "")


def cert(label, expr, newvars, strict=False):
    ok, msg = certificate(expr, newvars, strict)
    report(ok, label, msg)


print("=" * 100)
print("Section 7: lem:return (5352-5391) and lem:dense-anchored (5408-5427)")
print("=" * 100)

z, b, c, l, w1, t = sp.symbols("z b c l w1 t", nonnegative=True)
# integers 0 <= z < s <= w:  s = z + 1 + b,  w = s + c
s_ = z + 1 + b
w_ = s_ + c
W_ = 4 * w_
print("\n-- lem_return.step_4/5 (5376-5384): |A_1|, |A_2| >= W - 3z >= z + 1 --")
cert("W - 3z - (z + 1) > 0 for W = 4w, 0 <= z < s <= w (integers)", W_ - 3 * z - (z + 1),
     [z, b, c], strict=True)
cert("3z <= W (the discards never exceed the W chosen paths)", W_ - 3 * z, [z, b, c], strict=True)
bad = [(w, z) for w in range(1, 401) for z in range(0, w) if not (4 * w - 3 * z > z and 4 * w - 3 * z >= z + 1)]
report(not bad, "exhaustive: 4w - 3z >= z + 1 for all 1 <= w <= 400, 0 <= z <= w - 1", f"{bad[:3]}")
# slack (informational): the least W with W - 3z > z for all z <= w - 1 is 4w - 3
least = {w: min(Wt for Wt in range(0, 4 * w + 1) if all(Wt - 3 * zz > zz for zz in range(w))) for w in range(1, 50)}
print(f"[INFO] the least width W with W - 3z > z for all 0 <= z <= w-1 is 4w - 3 "
      f"(checked w < 50: {all(least[w] == 4 * w - 3 for w in least)}); the paper's W = 4w has slack 3")
print("\n-- lem_return.step_6 (5386-5389): z + 1 vertices in A_1 and in A_2 --")
cert("|A_i| - (z + 1) >= 0 given |A_i| >= W - 3z", (W_ - 3 * z + t) - (z + 1), [z, b, c, t])
print("   the case s = 0 is immediate (line 5366); then no Z with z < s exists.")

print("\n-- lem_return (5358): restriction of S_2..S_{m-1} has length m-3 and width w <= W --")
m_ = 3 + l
cert("number of clusters m - 2 >= 1 for m >= 3", (m_ - 2) - 1, [l])
report(all((m - 2) - 1 == m - 3 for m in range(3, 500)), "a path with clusters S_2..S_{m-1} "
       "(m - 2 clusters) has length m - 3, 3 <= m < 500 (convention: length = #clusters - 1, line 3562)")
cert("W - w = 3w >= 0", 4 * (1 + w1) - (1 + w1), [w1], strict=True)

print("\n-- lem_dense_anchored (5408-5427) --")
w_d = 1 + w1          # w >= 1
l_d = 1 + l           # l >= 1
L_d = l_d + 4
cert("w_0 = 4w >= 1", 4 * w_d - 1, [w1], strict=True)
cert("L = l + 4 >= 3 (hypothesis L >= 3 of cor:timed-dense)", L_d - 3, [l], strict=True)
report(sp.expand((L_d - 2) - (l_d + 2)) == 0, "length L - 2 = l + 2")
report(sp.expand((L_d - 2) + 1 - (l_d + 3)) == 0, "clusters S_1..S_{l+3} (length + 1 = l + 3)")
cert("m = l + 3 >= 3 (hypothesis m >= 3 of lem:return)", (l_d + 3) - 3, [l], strict=True)
report(sp.expand(4 * w_d - 4 * w_d) == 0, "width of the corollary's path w_0 = 4w = W of lem:return")
report(sp.expand((l_d + 3) - 3 - l_d) == 0, "length of the good path m - 3 = l")
bad = [(w, l) for w in range(1, 401) for l in range(1, 401)
       if not (4 * w >= 1 and l + 4 >= 3 and l + 3 >= 3 and (l + 3) - 3 == l)]
report(not bad, "exhaustive bookkeeping for 1 <= w, l <= 400")
print("[INFO] the bookkeeping would also hold for l = 0 (m = 3); the lemma assumes l >= 1")

# pair count: H = paths of Q* meeting >= delta c paths of R; |T| = |R| = c
Nd, cv, Hs = sp.symbols("Nd cv Hs", positive=True)      # delta = 1/Nd
xs = sp.symbols("x1:6", nonnegative=True)               # excess of each count over delta c
counts = [cv / Nd + xi for xi in xs]                    # #{R meeting V} >= delta c for V in H
cert("sum over 5 paths of H of #{R meeting V} - delta |T| |H| >= 0 (|H| = 5, |T| = c)",
     sum(counts) - (1 / Nd) * cv * 5, list(xs))
print("   (the count is linear in |H|; the same certificate holds for every |H|)")

# closed forms at width 4w
a, Ls, ww, dl = sp.symbols("a Ls ww dl", positive=True)
w0 = 4 * ww
K = 2**9 * Ls**2 * a
nu = (1 / a) / K
h1 = 2**11 * w0 * Ls**2 / nu**2
nst = 16 * w0 * h1 / nu
gam = 32 * K / nu
report(sp.simplify(nst - 2**46 * ww**2 * Ls**8 * a**6) == 0, "n_*(4w,delta) = 2^46 w^2 L^8 a^6")
report(sp.simplify(gam - 2**23 * Ls**4 * a**3) == 0, "gamma(4w,delta) = 2^23 L^4 a^3")
report(2**11 * 4 == 2**13, "a(4w,delta) = max(4/delta, 2^11 (4w) L) = max(4/delta, 2^13 w L)")

print("\n" + "=" * 100)
print(f"{NCHECK[0]} checks, {len(FAILS)} FAIL")
if FAILS:
    for f in FAILS:
        print("  FAIL:", f)
    sys.exit(1)
print("ALL PASS")
