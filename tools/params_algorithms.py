#!/usr/bin/env python3
"""Exponent arithmetic of Section 15 (main.tex: prop:jrst-linkage 10214-10224, thm:long-cycle-algorithm
10234-10281, and the introduction 352).

Checked claims:
  * r = max{2, k, ceil(l/2)} (10235): r >= 2, r >= k, 2r >= l, r <= k + l for all k >= 1, l >= 2
    (case analysis, exhaustive for k, l <= 1500, and a symbolic argument);
  * prop:jrst-linkage (10220-10224): q = w + 2 >= 1; a haven of order w + 2 would give dtw >= w + 1 > w;
    width 3(w+2) - 2 = 3w + 4 = w' - 1 for w' = 3w + 5; the running time O(n^(alpha+1)) of JRST (4.4) with
    alpha = max(4(k+w')+2, 4(k+w')+1) from (4.6) and (4.7) gives 4k + 4w' + 3 = 4k + 12w + 23;
  * thm:long-cycle-algorithm: b = p(r) >= 1 (10245), q = b + 1, width 3(b+1) - 2 = 3b + 1 (10256), linkage
    exponent 4k + 12(3b+1) + 23 = 4k + 36b + 35 (10268), the remark (10258) that a direct use of JRST (4.8)
    gives a smaller exponent;
  * 10269: kl + c1 + 4k + 36b + 35 <= c2 (kl + b) with the absolute constant c2 = c1 + 71, for ALL k >= 1,
    l >= 2, b >= 1, c1 >= 0 (substitution and nonnegative coefficients); the sum of the costs per family is
    bounded by 3 n^(kl + c1 + 4k + 36b + 35) for n >= 1 when c1 >= max(0, c0);
  * 10276-10277: 1 + n(n-1) <= n^2 decision calls (n >= 1), and c2 (kl+b) + 2 <= (c2+1)(kl+b) since kl + b >= 2;
  * 10279-10281: kl <= (k+l)^2, p(r) <= C r^d <= C (k+l)^d for 1 <= r <= k + l;
  * 10247-10249: the number of ordered families of k pairwise disjoint paths with exactly l vertices is at most
    n^(kl), counted exhaustively on random small digraphs; s_i != t_i when l >= 2 (10250).
"""
import sys
import random
import itertools
from math import ceil

import sympy as sp

FAILS = []


def report(name, ok, detail=""):
    print(("PASS" if ok else "FAIL") + "  " + name + (("  [" + detail + "]") if detail else ""))
    if not ok:
        FAILS.append(name)


def nonneg_coeffs(expr, subs):
    e = sp.expand(expr.subs(subs, simultaneous=True))
    gens = sorted(e.free_symbols, key=str)
    if not gens:
        return e >= 0, "constant %s" % e
    coeffs = sp.Poly(e, *gens).coeffs()
    return all(c >= 0 for c in coeffs), "%d terms, min coeff %s" % (len(coeffs), min(coeffs))


print("=" * 78)
print("Section 15 exponent arithmetic (main.tex 10214-10224, 10234-10281, 352)")
print("=" * 78)

# ---------------------------------------------------------------------------
print("\n-- r = max{2, k, ceil(l/2)} (10235)")
ok = True
for kk in range(1, 1501):
    for ll in range(2, 1501):
        r = max(2, kk, (ll + 1) // 2)
        ok &= (r >= 2 and r >= kk and 2 * r >= ll and r <= kk + ll and (ll + 1) // 2 == ceil(ll / 2))
report("r >= 2, r >= k, 2r >= l and r <= k + l for 1 <= k <= 1500, 2 <= l <= 1500", ok)
print("     symbolic: 2 <= 1 + 2 <= k + l; k <= k + l; ceil(l/2) <= l <= k + l; 2 ceil(l/2) >= l, so 2r >= l.")
print("     G_r has r >= k disjoint cycles C_1..C_r of length 2r >= l (def:cyl-grid).")

# ---------------------------------------------------------------------------
print("\n-- prop:jrst-linkage (10214-10224)")
kS, wS, bS, c1S, lS, nS = sp.symbols("k w b c1 l n", nonnegative=True)
wprime = 3 * wS + 5
report("q = w + 2 >= 1 for w >= 0 (hypothesis q >= 1 of prop:clms-width-test)", *nonneg_coeffs(wS + 2 - 1, {}))
report("haven of order w + 2 => dtw >= (w+2) - 1 = w + 1 > w (prop:haven-dtw), contradiction with dtw <= w",
       sp.expand((wS + 2) - 1 - (wS + 1)) == 0)
report("width at most 3q - 2 = 3(w+2) - 2 = 3w + 4 = w' - 1 with w' = 3w + 5",
       sp.expand(3 * (wS + 2) - 2 - (3 * wS + 4)) == 0 and sp.expand(wprime - 1 - (3 * wS + 4)) == 0)
alpha = sp.Max(4 * (kS + wprime) + 2, 4 * (kS + wprime) + 1)
report("JRST (4.6), (4.7): alpha = max(4(k+w')+2, 4(k+w')+1) = 4(k+w') + 2", sp.simplify(alpha - (4 * (kS + wprime) + 2)) == 0)
report("JRST (4.4): n^(alpha+1) = n^(4k + 4w' + 3) = n^(4k + 12w + 23) at w' = 3w + 5",
       sp.expand(4 * (kS + wprime) + 2 + 1 - (4 * kS + 4 * wprime + 3)) == 0
       and sp.expand(4 * kS + 4 * wprime + 3 - (4 * kS + 12 * wS + 23)) == 0)
print("     the n^(c0) term is the width test of prop:clms-width-test with q = w + 2 fixed.")

# ---------------------------------------------------------------------------
print("\n-- thm:long-cycle-algorithm, decision algorithm (10245-10269)")
report("width test with q = b + 1: width <= 3(b+1) - 2 = 3b + 1", sp.expand(3 * (bS + 1) - 2 - (3 * bS + 1)) == 0)
report("linkage test (prop:jrst-linkage with w = 3b + 1): 4k + 12(3b+1) + 23 = 4k + 36b + 35",
       sp.expand(4 * kS + 12 * (3 * bS + 1) + 23 - (4 * kS + 36 * bS + 35)) == 0)
direct = 4 * kS + 4 * (3 * bS + 2) + 3
report("remark 10258: JRST (4.8) directly on width 3b+1 = w'-1, w' = 3b+2: exponent 4k + 12b + 11 <= 4k + 36b + 35",
       sp.expand(direct - (4 * kS + 12 * bS + 11)) == 0
       and nonneg_coeffs(4 * kS + 36 * bS + 35 - direct, {})[0])
print("     cost per family: O(n^c1) + O(n^(4k+36b+35) + n^c0), with c1 >= max(0, c0); n^kl families.")
X = 4 * kS + 36 * bS + 35
E = kS * lS + c1S + X
c0S = sp.symbols("c0", real=True)
# for n >= 1 and exponents e1 <= E: n^e1 <= n^E.  The three exponents kl+c1, kl+X, kl+c0 are <= E:
x_, y_, z_, c_, d_ = sp.symbols("x y z c d", nonnegative=True)
SUB = {kS: 1 + x_, lS: 2 + y_, bS: 1 + z_, c1S: c_}
okE = (nonneg_coeffs(E - (kS * lS + c1S), SUB)[0] and nonneg_coeffs(E - (kS * lS + X), SUB)[0]
       and nonneg_coeffs(E - (kS * lS + (c1S - d_)), SUB)[0])  # c0 = c1 - d with d >= 0
report("n^kl (n^c1 + n^(4k+36b+35) + n^c0) <= 3 n^(kl+c1+4k+36b+35) for n >= 1 (all three exponents <= the sum)",
       okE, "uses c1 >= 0 and c0 <= c1")
c2 = c1S + 71
ok, det = nonneg_coeffs(c2 * (kS * lS + bS) - E, SUB)
report("kl + c1 + 4k + 36b + 35 <= (c1 + 71)(kl + b) for all k >= 1, l >= 2, b >= 1, c1 >= 0", ok, det)
print("     (only kl >= 2 and b >= 1 are used: 4k <= 2kl, c1 + 35 <= (c1 + 35) b)")
# the paper needs SOME absolute c2; report the smallest c2 on a grid for c1 = 0 for information
best = max(((kk * ll + 0 + 4 * kk + 36 * bb + 35) / (kk * ll + bb), (kk, ll, bb))
           for kk in range(1, 40) for ll in range(2, 40) for bb in range(1, 200))
print("     for c1 = 0, max of (kl + 4k + 36b + 35)/(kl + b) on k<40, l<40, b<200: %.3f at (k,l,b)=%s"
      % best)
report("that maximum is <= c1 + 71 = 71", best[0] <= 71)

# ---------------------------------------------------------------------------
print("\n-- recovery of the cycles and the total time (10271-10277)")
ok = all(1 + n * (n - 1) <= n * n for n in range(1, 10**5))
report("initial call + one call per arc: 1 + n(n-1) <= n^2 for 1 <= n < 10^5 (|E(D)| <= n(n-1), no parallel arcs)",
       ok)
print("     (n^2 - 1 - n(n-1) = n - 1 >= 0 for n >= 1; recovery only runs after a yes answer, so n >= kl >= 2)")
c2S = sp.symbols("c2", nonnegative=True)
ok, det = nonneg_coeffs((c2S + 1) * (kS * lS + bS) - (c2S * (kS * lS + bS) + 2), {kS: 1 + x_, lS: 2 + y_, bS: 1 + z_})
report("n^2 n^(c2(kl+b)) <= n^((c2+1)(kl+b)) for n >= 1, as c2(kl+b) + 2 <= (c2+1)(kl+b) when kl + b >= 2", ok, det)

print("\n-- polynomial exponent (10279-10281)")
ok, det = nonneg_coeffs((kS + lS)**2 - kS * lS, {kS: x_, lS: y_})
report("kl <= (k + l)^2 for k, l >= 0", ok, det)
print("     for 1 <= r <= k + l and an integer polynomial p of degree d: p(r) <= (sum |p_i|) r^d <= C (k+l)^d;")
print("     hence c (kl + p(r)) <= c ((k+l)^2 + C (k+l)^d), a polynomial in k + l (d = 20031568, not expanded).")

# ---------------------------------------------------------------------------
print("\n-- number of enumerated families (10247-10250), exhaustive on random small digraphs")


def paths_with(Dn, arcs, l):
    """all directed paths with exactly l vertices (as tuples)"""
    out = [[] for _ in range(Dn)]
    for (u, v) in arcs:
        out[u].append(v)
    res = []

    def ext(p):
        if len(p) == l:
            res.append(tuple(p))
            return
        for v in out[p[-1]]:
            if v not in p:
                p.append(v)
                ext(p)
                p.pop()

    for s in range(Dn):
        ext([s])
    return res


rng = random.Random(10242)
ok = True
cnt = 0
for trial in range(400):
    Dn = rng.randint(1, 7)
    pr = rng.random()
    arcs = [(u, v) for u in range(Dn) for v in range(Dn) if u != v and rng.random() < pr]
    for kk in (1, 2, 3):
        for ll in (2, 3, 4):
            P = paths_with(Dn, arcs, ll)
            ok &= all(p[0] != p[-1] for p in P)
            def count(i, used):
                if i == kk:
                    return 1
                return sum(count(i + 1, used | set(p)) for p in P if not (used & set(p)))
            fam = count(0, set())
            cnt += 1
            ok &= fam <= Dn ** (kk * ll)
report("ordered families of k disjoint paths with l vertices <= n^(kl); start != end when l >= 2", ok,
       "%d (digraph, k, l) cases, n <= 7" % cnt)

print()
if FAILS:
    print("RESULT: FAIL (%d): %s" % (len(FAILS), FAILS))
    sys.exit(1)
print("RESULT: PASS (all checks)")
