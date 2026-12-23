#!/usr/bin/env python3
"""Parameter arithmetic of Stage 1 (main.tex: def:Hwl and eq:Hwl-count, tab:params, eq:stage1-bound, the proofs
of thm:main and thm:stage1, and the O-bound of thm:intro-stage1).

Checked claims:
  * def:Hwl / line 3765 / eq:Hwl-count (3752-3769): H(w,l) built explicitly for small w, l and several random
    bijections chi_j: 2(l+1)w vertices, (l+1)w^2 + lw + w^2 arcs, disjoint arc classes, no loops or parallel arcs;
    k_H = 2(l+1)w + (l+2)w^2 + lw <= 8 w^2 l on the whole range w, l >= 1 (termwise as in the paper);
  * thm_stage1.kH (6477): k_H >= (3l+2)w >= wL, L = l+4;
  * tab:params (6350-6376) row by row, with sec_stage1_params.positivity (6375);
  * (P7) against the threshold of prop:linked-path (3900-3903, rem:clms 3912-3915);
  * eq:stage1-bound (6465-6468): 3(N+1)(floor(N/2)+1) - 4 <= 6 N^2 for every integer N >= 0;
  * the bound chain of the proof of thm:stage1 (6476-6498): a(theta) = 2^14 k_H, gamma_0 = 2^74 k_H^3 L^4,
    d' = 2^409 ..., g = 2^423 ..., m = 2g, r <= 2^12 n gamma_0 g^2 <= 2^946 ..., N <= 2^23913 ... <= 2^27063 ...,
    t_P <= 6 * 2^54126 w^4512 l^2100 (l+4)^3064;
  * the input eq:prep-size (5536) re-derived from rows (R4)-(R6) of tab:prep-params (consistency check);
  * thm:main, last sentence (6315, 6469): an explicit polynomial bound on t_P(k_H, w, l) for ALL k_H, w, l >= 1
    (not only k_H = k_{H(w,l)}), including the branch a(theta) = 2^13 w L that the proof of thm:stage1 excludes;
  * thm:intro-stage1 (396-398): t_P(w,l) = O(w^4512 l^5164) uniformly for w, l >= 1.

Method.  Identities are checked as identities of polynomials in the symbols k (= k_H), w, l, L (sympy).
Inequalities between polynomials of moderate degree are checked on their whole range by the substitution
w = 1 + x, l = 1 + y (etc.) and nonnegativity of all coefficients.  Inequalities between monomials of large
degree (exponents up to 4512) are checked with the exact criterion: for variables x_i >= b_i >= 1,
c * prod x_i^a_i <= c' * prod x_i^a'_i holds for all x iff a_i <= a'_i for every i and the inequality holds at
x = b.  No bound polynomial is expanded.  As an independent cross-check, every row of tab:params and
tab:prep-params is computed EXACTLY (integers and fractions, from the definitions of eq:dense-params and
eq:gamma, not from closed forms) at sample points, and compared with the closed forms and bounds; these numbers
have at most about 2*10^5 bits.
"""
import sys
import random
import itertools
from fractions import Fraction
from math import log2

import sympy as sp

FAILS = []


def report(name, ok, detail=""):
    print(("PASS" if ok else "FAIL") + "  " + name + (("  [" + detail + "]") if detail else ""))
    if not ok:
        FAILS.append(name)


def nonneg_coeffs(expr, subs):
    e = sp.cancel(sp.together(expr.subs(subs, simultaneous=True)))
    num, den = sp.fraction(e)
    if den.free_symbols or not (den > 0):
        return False, "not a polynomial: denominator %s" % den
    e = sp.expand(num)
    gens = sorted(e.free_symbols, key=str)
    if not gens:
        return e >= 0, "constant %s" % e
    coeffs = sp.Poly(e, *gens).coeffs()
    return all(c >= 0 for c in coeffs), "%d terms, min coeff %s" % (len(coeffs), min(coeffs))


class Mono:
    """c * prod v^e with an exact positive rational c (no expansion of anything)."""

    def __init__(self, c, **e):
        self.c = Fraction(c)
        self.e = {k: v for k, v in e.items() if v != 0}

    def __mul__(self, o):
        if not isinstance(o, Mono):
            o = Mono(o)
        e = dict(self.e)
        for k, v in o.e.items():
            e[k] = e.get(k, 0) + v
        return Mono(self.c * o.c, **e)

    __rmul__ = __mul__

    def __pow__(self, n):
        return Mono(self.c ** n, **{k: v * n for k, v in self.e.items()})

    def __eq__(self, o):
        return self.c == o.c and self.e == o.e

    def le(self, o, lb):
        """self <= o for all variables v >= lb[v] (lb >= 1): exact criterion."""
        keys = set(self.e) | set(o.e)
        if any(self.e.get(k, 0) > o.e.get(k, 0) for k in keys):
            return False
        lhs = self.c
        rhs = o.c
        for k in keys:
            lhs *= Fraction(lb[k]) ** self.e.get(k, 0)
            rhs *= Fraction(lb[k]) ** o.e.get(k, 0)
        return lhs <= rhs

    def maxbound(self, o):
        """an upper bound for max(self, o) valid when all variables are >= 1"""
        keys = set(self.e) | set(o.e)
        return Mono(max(self.c, o.c), **{k: max(self.e.get(k, 0), o.e.get(k, 0)) for k in keys})

    def sumbound(self, o):
        keys = set(self.e) | set(o.e)
        return Mono(self.c + o.c, **{k: max(self.e.get(k, 0), o.e.get(k, 0)) for k in keys})

    def __repr__(self):
        c = self.c
        if c.denominator == 1 and c.numerator > 0 and c.numerator & (c.numerator - 1) == 0:
            cs = "2^%d" % (c.numerator.bit_length() - 1)
        elif c.denominator == 1 and c.numerator % 6 == 0 and (c.numerator // 6) & (c.numerator // 6 - 1) == 0:
            cs = "6*2^%d" % ((c.numerator // 6).bit_length() - 1)
        elif c.denominator == 1 and c.numerator % 3 == 0 and (c.numerator // 3) & (c.numerator // 3 - 1) == 0:
            cs = "3*2^%d" % ((c.numerator // 3).bit_length() - 1)
        else:
            cs = "2^%.3f" % (log2(c.numerator) - log2(c.denominator))
        return cs + "".join(" %s^%d" % (k, v) for k, v in sorted(self.e.items()))

    def value(self, **vals):
        r = self.c
        for k, v in self.e.items():
            r *= Fraction(vals[k]) ** v
        return r


LB = {"k": 1, "w": 1, "l": 1, "L": 5}

print("=" * 78)
print("Stage 1 parameter arithmetic (main.tex 3752-3769, 6311-6327, 6350-6376, 6461-6499, 396-398)")
print("=" * 78)

# ---------------------------------------------------------------------------
print("\n-- def:Hwl and line 3765: explicit construction of H(w,l)")


def build_Hwl(w, l, rng):
    I = [[("I", j, i) for i in range(w)] for j in range(l + 1)]
    O = [[("O", j, i) for i in range(w)] for j in range(l + 1)]
    c1 = [(u, v) for j in range(l + 1) for u in I[j] for v in O[j]]
    c2 = []
    for j in range(l):
        perm = list(range(w))
        rng.shuffle(perm)
        c2 += [(O[j][i], I[j + 1][perm[i]]) for i in range(w)]
    c3 = [(v, u) for v in O[l] for u in I[0]]
    V = [x for blk in I + O for x in blk]
    return V, c1, c2, c3


rng = random.Random(3750)
ok = True
cnt = 0
for w in range(1, 7):
    for l in range(1, 7):
        kvals = set()
        for rep in range(3):
            V, c1, c2, c3 = build_Hwl(w, l, rng)
            E = c1 + c2 + c3
            cnt += 1
            ok &= len(set(V)) == len(V) == 2 * (l + 1) * w
            ok &= len(c1) == (l + 1) * w * w and len(c2) == l * w and len(c3) == w * w
            ok &= len(set(c1) | set(c2) | set(c3)) == len(E)        # disjoint classes, no parallel arcs
            ok &= all(u != v for (u, v) in E)                        # no loops
            ok &= len(E) == (l + 1) * w**2 + l * w + w**2
            kvals.add(len(V) + len(E))
        ok &= kvals == {2 * (l + 1) * w + (l + 2) * w**2 + l * w}  # k_H does not depend on chi
report("H(w,l): vertex and arc counts, disjoint classes, no loops/parallel arcs, k_H independent of chi",
       ok, "%d constructions, 1 <= w, l <= 6" % cnt)

w, l, k, L, x, y = sp.symbols("w l k L x y", positive=True)
kH = 2 * (l + 1) * w + (l + 2) * w**2 + l * w
R1 = {w: 1 + x, l: 1 + y}
print("\n-- eq:Hwl-count (3766-3769) on the whole range w, l >= 1")
for lhs, rhs, txt in [(2 * (l + 1) * w, 4 * w**2 * l, "2(l+1)w <= 4w^2 l"),
                      ((l + 2) * w**2, 3 * w**2 * l, "(l+2)w^2 <= 3w^2 l"),
                      (l * w, w**2 * l, "lw <= w^2 l"),
                      (kH, 8 * w**2 * l, "k_H <= 8 w^2 l")]:
    ok_, det = nonneg_coeffs(rhs - lhs, R1)
    report(txt, ok_, det)
report("k_H = 2(l+1)w + (l+2)w^2 + lw equals 2(l+1)w + ((l+1)w^2 + lw + w^2)",
       sp.expand(kH - (2 * (l + 1) * w + (l + 1) * w**2 + l * w + w**2)) == 0)
report("equality case w = l = 1: k_H = 8 = 8 w^2 l (the bound is tight)", kH.subs({w: 1, l: 1}) == 8)

print("\n-- thm_stage1.kH (6477): k_H >= (3l+2)w >= wL with L = l + 4")
report("k_H - (3l+2)w >= 0", *nonneg_coeffs(kH - (3 * l + 2) * w, R1))
report("(3l+2)w - w(l+4) >= 0", *nonneg_coeffs((3 * l + 2) * w - w * (l + 4), R1))

# ---------------------------------------------------------------------------
print("\n-- tab:params (6355-6373): rows as functions of (k_H, w, l)")
report("(P1) n = 16384 k_H = 2^14 k_H", 16384 == 2**14)
report("(P2) theta = 1/(4096 k_H) <= 1, i.e. 4096 k_H - 1 >= 0 for k_H >= 1 (1/theta = 4096 k_H is an integer)",
       *nonneg_coeffs(4096 * k - 1, {k: 1 + x}))
report("(P3) w0 - 1 = 4w - 1 >= 0 and L - 3 = l + 1 >= 0 for w, l >= 1 (hypotheses w0 >= 1, L >= 3 of thm:gdl)",
       nonneg_coeffs(4 * w - 1, R1)[0] and nonneg_coeffs(l + 4 - 3, R1)[0])
print("     (P4) a(theta) = max(4/theta, 2^11 w0 L) = max(2^14 k_H, 2^13 w L)")
report("4/theta = 2^14 k_H and 2^11 * w0 * L = 2^13 w L", 4 * 4096 == 2**14 and 2**11 * 4 == 2**13)

# ---------------------------------------------------------------------------
print("\n-- eq:stage1-bound (6465-6468) for every integer N >= 0")
M, u = sp.symbols("M u", nonnegative=True)
tP_even = 3 * (2 * M + 1) * (M + 1) - 4          # N = 2M
tP_odd = 3 * (2 * M + 2) * (M + 1) - 4           # N = 2M + 1
ok_e, det_e = nonneg_coeffs(6 * (2 * M)**2 - tP_even, {M: 1 + u})
ok_o, det_o = nonneg_coeffs(6 * (2 * M + 1)**2 - tP_odd, {M: u})
report("N = 2M, M >= 1: 6N^2 - t_P has nonnegative coefficients in M - 1", ok_e, det_e)
report("N = 2M + 1, M >= 0: 6N^2 - t_P has nonnegative coefficients in M", ok_o, det_o)
report("N = 0: t_P = 3*1*1 - 4 = -1 <= 0 (and 0 <= 0 with truncated subtraction)", 3 * 1 * 1 - 4 <= 0)
ok = all(3 * (N + 1) * (N // 2 + 1) - 4 <= 6 * N * N for N in range(0, 10**6 + 1))
report("brute force 0 <= N <= 10^6", ok)
print("     (P7) versus prop:linked-path: with g(N) = (N+1)(floor(N/2)+1) - 1 (rem:clms), t_P = 3 g(N) - 1,")
print("     which is the threshold 3(N+1)(floor(N/2)+1) - 4 of prop:linked-path, one more than the width 3g(N)-2.")
ok = all(3 * (N + 1) * (N // 2 + 1) - 4 == 3 * ((N + 1) * (N // 2 + 1) - 1) - 1 for N in range(0, 10**5))
report("t_P = 3 g(N) - 1 = 3g(N) - 2 + 1 for 0 <= N < 10^5 (identity)", ok)

# ---------------------------------------------------------------------------
print("\n-- proof of thm:stage1 (6476-6498), with k = k_H, L = l + 4 kept as symbols")
# branch conditions of the two maxima
ok1, det1 = nonneg_coeffs(2**14 * kH - 2**13 * w * (l + 4), R1)
ok2, det2 = nonneg_coeffs(2**17 * kH - 2**13 * w * (l + 4), R1)
report("a(theta) = max(2^14 k_H, 2^13 wL) = 2^14 k_H, since 2^14 k_H >= 2^13 wL on the whole range", ok1, det1)
report("a(4w, delta_0) = max(4/delta_0 = 8n = 2^17 k_H, 2^13 wL) = 2^17 k_H", ok2, det2)
a_th = Mono(2**14, k=1)
a_0 = Mono(2**17, k=1)
n_ = Mono(2**14, k=1)
gamma0 = Mono(2**23, L=4) * a_0**3
report("gamma_0 = 2^23 L^4 a(4w,delta_0)^3 = 2^74 k_H^3 L^4", gamma0 == Mono(2**74, k=3, L=4), repr(gamma0))
nA = Mono(2**117) * Mono(4, w=1)**2 * Mono(1, L=22) * a_th**14
hA = Mono(2**151) * Mono(4, w=1)**3 * Mono(1, L=28) * a_th**18
dp = hA
g_ = n_ * dp
report("d' = h_A(4w, L, 2^14 k_H) = 2^409 k_H^18 w^3 L^28  (151 + 6 + 252 = 409)",
       dp == Mono(2**409, k=18, w=3, L=28) and 151 + 6 + 14 * 18 == 409, repr(dp))
report("g = n d' = 2^423 k_H^19 w^3 L^28", g_ == Mono(2**423, k=19, w=3, L=28), repr(g_))
report("d' = h_A >= n_A (sec_stage1_params.positivity, 6375)", nA.le(hA, LB))
wg = Mono(1, w=2) * gamma0**2
report("w^2 gamma_0^2 = 2^148 k_H^6 w^2 L^8 <= d'", wg == Mono(2**148, k=6, w=2, L=8) and wg.le(dp, LB), repr(wg))
report("d' <= g and n <= g (so m = max(2g, w^2 gamma_0^2) = 2g)", dp.le(g_, LB) and n_.le(g_, LB))
m_ = 2 * g_
NI = 128 * n_ * gamma0 * m_
# r = 8 (n + g) N_I, a sum: check the identity and the bound with sympy on the monomial pieces
ks, ws, Ls = sp.symbols("k w L", positive=True)


def sym(mo):
    r_ = sp.Rational(mo.c.numerator, mo.c.denominator)
    for kk_, v in mo.e.items():
        r_ *= {"k": ks, "w": ws, "L": Ls, "l": l}[kk_] ** v
    return r_


r_exact = 8 * (sym(n_) + sym(g_)) * sym(NI)
report("r = 8(n+g) N_I = 2^11 (n+g) n gamma_0 g  (N_I = 128 n gamma_0 m, m = 2g)",
       sp.expand(r_exact - 2**11 * (sym(n_) + sym(g_)) * sym(n_) * sym(gamma0) * sym(g_)) == 0)
rb = Mono(2**12) * n_ * gamma0 * g_**2
report("2^11 (n+g) n gamma_0 g <= 2^12 n gamma_0 g^2, i.e. n <= g", n_.le(g_, LB))
report("2^12 n gamma_0 g^2 = 2^946 k_H^42 w^6 L^60  (12+14+74+846 = 946, 1+3+38 = 42, 4+56 = 60)",
       rb == Mono(2**946, k=42, w=6, L=60), repr(rb))
Nb1 = Mono(2**263, w=6, L=32) * rb**25
report("N <= 2^263 w^6 L^32 r^25 <= 2^263 w^6 L^32 (2^946 k^42 w^6 L^60)^25 = 2^23913 k_H^1050 w^156 L^1532",
       Nb1 == Mono(2**23913, k=1050, w=156, L=1532) and 263 + 25 * 946 == 23913, repr(Nb1))
# k_H <= 8 w^2 l and monotonicity of x -> x^1050 on [0, oo)
Nb2 = Mono(2**23913, w=156, L=1532) * Mono(8, w=2, l=1)**1050
report("substituting k_H <= 8 w^2 l: N <= 2^27063 w^2256 l^1050 L^1532  (23913 + 3*1050 = 27063)",
       Nb2 == Mono(2**27063, w=2256, l=1050, L=1532), repr(Nb2))
tb = 6 * Nb2**2
report("t_P <= 6 N^2 <= 6 * 2^54126 w^4512 l^2100 L^3064 (the bound of thm:stage1, L = l + 4)",
       tb == Mono(6 * 2**54126, w=4512, l=2100, L=3064), repr(tb))

# ---------------------------------------------------------------------------
print("\n-- input eq:prep-size (lem:prep-size, 5536), re-derived from rows (R4)-(R6) of tab:prep-params")
rs, z, x2, y2 = sp.symbols("r z x2 y2", positive=True)
print("     gamma_0 = 2^23 L^4 a^3 with a >= 2^13 wL gives gamma_0 >= 2^62 w^3 L^7, so r = 8(n+g)N_I >= 2^10 wL")
print("     and a(4w, delta_1) = max(4/delta_1 = 8r, 2^13 wL) = 8r.")
report("2^62 w^3 L^7 >= 2^10 w L for w, L >= 1", Mono(2**10, w=1, L=1).le(Mono(2**62, w=3, L=7), LB))
gamma1 = 2**23 * Ls**4 * (8 * rs)**3
F = ws**2 * gamma1**2
K1 = 2 * gamma1 * F
ng = 8 * rs * K1
Sig = 2 * F * (K1 + 2)
Np = sp.expand(ng * Sig)
ok_, det = nonneg_coeffs(2**263 * ws**6 * Ls**32 * rs**25 - Np, {ws: 1 + x2, Ls: 5 + y2, rs: 1 + z})
report("N_p = n_g Sigma <= 2^263 w^6 L^32 r^25 for w >= 1, L >= 5, r >= 1 (exact rows, a(4w,delta_1) = 8r)",
       ok_, det)
print("     N_p = %s" % Np)

# ---------------------------------------------------------------------------
print("\n-- thm:main (6315, 6469): an explicit polynomial bound on t_P(k_H, w, l) for all k_H, w, l >= 1")
print("     (max(A, B) and A + B are bounded by monomials using that all variables are >= 1)")
a_th_g = Mono(2**14, k=1).maxbound(Mono(2**13, w=1, L=1))
a_0_g = Mono(2**17, k=1).maxbound(Mono(2**13, w=1, L=1))
nA_g = Mono(2**117) * Mono(4, w=1)**2 * Mono(1, L=22) * a_th_g**14
hA_g = Mono(2**151) * Mono(4, w=1)**3 * Mono(1, L=28) * a_th_g**18
g_g = n_ * hA_g
gamma0_g = Mono(2**23, L=4) * a_0_g**3
m_g = (2 * g_g).maxbound(Mono(1, w=2) * gamma0_g**2)
NI_g = 128 * n_ * gamma0_g * m_g
r_g = 8 * n_.sumbound(g_g) * NI_g
N_g = Mono(2**263, w=6, L=32) * r_g**25
t_g = 6 * N_g**2
# L = l + 4 <= 5 l
t_gl = Mono(t_g.c * Fraction(5) ** t_g.e.get("L", 0), k=t_g.e.get("k", 0), w=t_g.e.get("w", 0),
            l=t_g.e.get("L", 0))
print("     a(theta) <= %s;  r <= %s" % (a_th_g, r_g))
print("     t_P(k_H, w, l) <= %s  (with L = l + 4)" % t_g)
print("     t_P(k_H, w, l) <= %s  (using l + 4 <= 5 l)" % t_gl)
print("     (each step uses only monotonicity and max(A,B), A+B <= (coefficient) * (componentwise maximal")
print("     monomial) for monomials A, B in variables >= 1; it is checked numerically below)")
print("     degrees of the bound: k_H:%d, w:%d, l:%d" % (t_gl.e["k"], t_gl.e["w"], t_gl.e["l"]))

# ---------------------------------------------------------------------------
print("\n-- thm:intro-stage1 (396-398): O(w^4512 l^5164) uniformly on w, l >= 1")
report("l + 4 <= 5l for l >= 1", *nonneg_coeffs(5 * l - (l + 4), {l: 1 + y}))
intro = Mono(6 * 2**54126 * 5**3064, w=4512, l=5164)
report("6*2^54126 w^4512 l^2100 (l+4)^3064 <= 6*2^54126*5^3064 w^4512 l^(2100+3064), 2100+3064 = 5164",
       2100 + 3064 == 5164 and (Mono(6 * 2**54126, w=4512, l=2100) * Mono(5, l=1)**3064) == intro)

# ---------------------------------------------------------------------------
print("\n-- exact evaluation of all rows from the definitions at sample points")


def dense(w0_, L_, delta):
    """eq:dense-params / eq:gamma from the definitions (exact)."""
    a_ = max(4 / Fraction(delta), Fraction(2**11 * w0_ * L_))
    assert a_.denominator == 1
    a_ = a_.numerator
    eps = Fraction(1, a_)
    K = 2**9 * L_**2 * a_
    nu = eps / K
    h1 = 2**11 * w0_ * L_**2 / nu**2
    nstar = 16 * w0_ * h1 / nu
    hM = 8 * w0_ * nstar / nu
    gamma = 32 * K / nu
    return dict(a=a_, nu=nu, nstar=nstar, hM=hM, gamma=gamma)


def rows(kH_, w_, l_):
    R = {}
    n = 16384 * kH_
    theta = Fraction(1, 4096 * kH_)
    w0_, L_ = 4 * w_, l_ + 4
    dth = dense(w0_, L_, theta)
    a_ = dth["a"]
    nA_ = 2**117 * w0_**2 * L_**22 * a_**14
    hA_ = 2**151 * w0_**3 * L_**28 * a_**18
    dp_ = hA_
    g = n * dp_
    # tab:prep-params
    d0 = Fraction(1, 2 * n)
    D0 = dense(4 * w_, L_, d0)
    gam0 = D0["gamma"]
    m = max(2 * g, w_**2 * gam0**2)
    NI_ = 128 * n * gam0 * m
    q0 = n + g
    r = 8 * q0 * NI_
    d1 = Fraction(1, 2 * r)
    D1 = dense(4 * w_, L_, d1)
    gam1 = D1["gamma"]
    F_ = w_**2 * gam1**2
    K1_ = 2 * gam1 * F_
    ng_ = 8 * r * K1_
    Sig_ = 2 * F_ * (K1_ + 2)
    N = ng_ * Sig_
    for v in (gam0, m, NI_, r, gam1, F_, K1_, ng_, Sig_, N):
        assert Fraction(v).denominator == 1 and v > 0
    tP = 3 * (N + 1) * (N // 2 + 1) - 4
    R.update(n=n, a=a_, a0=D0["a"], a1=D1["a"], nA=nA_, hA=hA_, dp=dp_, g=int(g), gam0=int(gam0), m=int(m),
             NI=int(NI_), r=int(r), N=int(N), tP=int(tP), L=L_)
    return R


ok = True
lines = []
pts = [(w_, l_) for w_ in range(1, 5) for l_ in range(1, 5)] + [(1, 50), (50, 1), (7, 13), (100, 100)]
for (w_, l_) in pts:
    k_ = 2 * (l_ + 1) * w_ + (l_ + 2) * w_**2 + l_ * w_
    R = rows(k_, w_, l_)
    L_ = R["L"]
    c = [R["a"] == 2**14 * k_,
         R["a0"] == 2**17 * k_,
         R["gam0"] == 2**74 * k_**3 * L_**4,
         R["dp"] == 2**409 * k_**18 * w_**3 * L_**28,
         R["g"] == 2**423 * k_**19 * w_**3 * L_**28,
         R["dp"] >= R["nA"],
         R["m"] == 2 * R["g"],
         R["r"] == 2**11 * (R["n"] + R["g"]) * R["n"] * R["gam0"] * R["g"],
         R["r"] <= 2**12 * R["n"] * R["gam0"] * R["g"]**2 == 2**946 * k_**42 * w_**6 * L_**60,
         R["a1"] == 8 * R["r"],
         R["N"] >= 4,
         R["N"] <= 2**263 * w_**6 * L_**32 * R["r"]**25,
         R["N"] <= 2**23913 * k_**1050 * w_**156 * L_**1532,
         R["N"] <= 2**27063 * w_**2256 * l_**1050 * L_**1532,
         R["tP"] <= 6 * R["N"]**2,
         R["tP"] <= 6 * 2**54126 * w_**4512 * l_**2100 * L_**3064,
         R["tP"] <= 6 * 2**54126 * 5**3064 * w_**4512 * l_**5164]
    ok &= all(c)
    bound = 6 * 2**54126 * w_**4512 * l_**2100 * L_**3064
    lines.append("     (w,l)=(%d,%d): k_H=%d, log2 r=%.1f, log2 N=%.1f, log2 t_P=%.1f, log2 bound=%.1f, "
                 "slack 2^%.1f%s" % (w_, l_, k_, log2(R["r"]), R["N"].bit_length(), R["tP"].bit_length(),
                                      bound.bit_length(), bound.bit_length() - R["tP"].bit_length(),
                                      "" if all(c) else "  FAILED: %s" % [i for i, b in enumerate(c) if not b]))
print("\n".join(lines))
report("H(w,l) case: every closed form and bound of the proof of thm:stage1 holds exactly at %d points" % len(pts),
       ok)

ok = True
cnt = 0
br = {"a=2^14 k": 0, "a=2^13 wL": 0}
for k_, w_, l_ in itertools.product([1, 2, 3, 17, 1000], [1, 2, 9, 300], [1, 2, 5, 40]):
    R = rows(k_, w_, l_)
    br["a=2^14 k" if 2**14 * k_ >= 2**13 * w_ * (l_ + 4) else "a=2^13 wL"] += 1
    c = [R["N"] >= 4, R["dp"] >= R["nA"],
         R["tP"] <= 6 * R["N"]**2,
         Fraction(R["tP"]) <= t_g.value(k=k_, w=w_, L=l_ + 4),
         Fraction(R["tP"]) <= t_gl.value(k=k_, w=w_, l=l_)]
    cnt += 1
    if not all(c):
        ok = False
        print("     failure at", (k_, w_, l_), c)
report("general k_H: t_P(k_H, w, l) <= the explicit polynomial bound, N >= 4, d' >= n_A at %d points" % cnt, ok,
       "branches of a(theta): %s" % br)

print()
if FAILS:
    print("RESULT: FAIL (%d): %s" % (len(FAILS), FAILS))
    sys.exit(1)
print("RESULT: PASS (all checks)")
