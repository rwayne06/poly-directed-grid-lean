#!/usr/bin/env python3
"""Parameter arithmetic of the composition of the three stages (main.tex Section 14 and the introduction).

Checked claims:
  * inputs from Stage 3: w_3(k) = W(11k^2), l_3(k) = C(11k^2) + 1 (eq:s3-thresholds, 8074; W, C of
    lem:anchored-grid, 9461-9479): degrees 20 and 58, positive leading coefficients, integer coefficients,
    w_3(k) >= 1 and l_3(k) >= 2 for every integer k >= 2 (thm:stage3, 8078);
  * inputs from Stage 2: the closed form w_2' = 2^211 3^11 w^29 (l+1)^30 (eq:stage2-closed, 8011-8014,
    rem:closing-size 8023) and eq:stage2-ell2bound (8032-8036) l_2' <= 2^162 3^8 w^23 (l+1)^24, re-derived from
    def:closing-params (6558-6575) and checked on the whole range w >= 1, l >= 2;
  * thm:intro-stage2 (406-408): w_2' = O(w^29 l^30), l_2' = O(w^23 l^24) uniformly on w >= 1, l >= 2;
  * thm:intro-stage3 (415-417): w_3 = O(k^20), l_3 = O(k^58);
  * eq:main-wl, eq:pk (9902-9910), lem:pk-degree (9914-9931): degrees 2320, 1852, 20 031 568, positive leading
    coefficients, positivity and integrality of w'(k), l'(k), p(k) for k >= 2;
  * proof of thm:grid-main (9935-9948): t_P(w'(k), l'(k)) <= p(k), w_2'(w_3(k), l_3(k)) = w'(k),
    l_2'(w_3(k), l_3(k)) <= l'(k), and the hypotheses w, l >= 1 of thm:stage1 and w >= 1, l >= 2 of thm:closing;
  * thm:grid-main (320-321): f(k) = O(k^20031568); sec_intro_stages.stage1_cost (427): 20031568 = 4512*2320 +
    5164*1852;
  * cor:younger (10034-10053) and the introduction (338-341): the chain tau <= (dtw+1) nu <= (k-1) p(k) on
    integers, and deg(n p(n+1)) = 20 031 569 (O(nu^20031569));
  * cor:strong-pattern (10081-10089, 10169-10171): w = p(sk) - 1 >= 0, k(w+1) = k p(sk), and degree 20 031 569
    in k for fixed s >= 2.

Method.  W, C, w_3, l_3 (degrees <= 58) and the Stage 2 closed forms (degree <= 47) are expanded with sympy /
python-flint; inequalities on a range are checked by substituting w = 1 + x, l = 2 + y, k = 2 + t and checking
that all coefficients are nonnegative.  The polynomials w', l', p of degree 2320, 1852 and 20 031 568 are NEVER
expanded or evaluated: their degrees and leading coefficients are computed from those of w_3 and l_3 by the
degree rules over the integral domain Z (deg(fg) = deg f + deg g, lc(fg) = lc(f) lc(g) for nonzero f, g;
deg(f + c) = deg f when deg f > 0), on (degree, leading coefficient) pairs; leading coefficients are kept in
factored form (exponents of primes) or as signs.
"""
import sys
from fractions import Fraction

import sympy as sp
import flint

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


print("=" * 78)
print("Composition of the stages: Section 14 and the introduction (main.tex 320-428, 9894-9951, 10034-10171)")
print("=" * 78)

# ---------------------------------------------------------------------------
print("\n-- input: W and C of lem:anchored-grid (9461-9479), w_3 and l_3 of eq:s3-thresholds (8074)")
K, k, t = sp.symbols("K k t")
wK = (K**2 - 1)**2 + 1
qK = 2 * K * (K - 1)
Nb = 4 * (4 * K - 7) * (wK - 1)
Tb = 4 * K - 3
Lb = (12 * K + 1) * K**3
Mb = 2 * Lb * K**2
Qb = 3 + Mb * (Tb + 1)
lA = (wK - 1)**4
lB = 2 * Qb * ((Nb - 1)**4 + 1) - 1
W = sp.Poly((Nb - 1)**2 + 1, K)
C = sp.Poly((qK + 1) * lB + qK * lA + 2 * qK, K)
degs = {name: sp.Poly(e, K).degree() for name, e in
        [("w", wK), ("q", qK), ("N", Nb), ("L", Lb), ("M", Mb), ("Q", Qb), ("l_A", lA), ("l_B", lB)]}
report("degree table of lem:anchored-grid (w 4, q 2, N 5, L 4, M 6, Q 7, l_A 16, l_B 27)",
       degs == {"w": 4, "q": 2, "N": 5, "L": 4, "M": 6, "Q": 7, "l_A": 16, "l_B": 27}, str(degs))
report("deg W = 10, deg C = 29, positive leading coefficients, integer coefficients",
       W.degree() == 10 and C.degree() == 29 and W.LC() > 0 and C.LC() > 0
       and all(c.is_integer for c in W.all_coeffs() + C.all_coeffs()), "lc W = %s, lc C = %s" % (W.LC(), C.LC()))
w3 = sp.Poly(W.as_expr().subs(K, 11 * k**2), k)
l3 = sp.Poly(C.as_expr().subs(K, 11 * k**2) + 1, k)
report("deg w_3 = 20, deg l_3 = 58, lc(w_3) = 11^10 lc W, lc(l_3) = 11^29 lc C",
       w3.degree() == 20 and l3.degree() == 58 and w3.LC() == 11**10 * W.LC() and l3.LC() == 11**29 * C.LC())
print("NOTE  w_3(k) = W(11k^2) = (N-1)^2 + 1 >= 1 at every integer k (a square plus one)")
ok_c, det_c = nonneg_coeffs(C.as_expr() - K, {K: 2 + t})
report("C(K) >= K for K >= 2 (all coefficients of C(2+t) - (2+t) are >= 0)", ok_c, det_c)
report("hence l_3(k) = C(11k^2) + 1 >= 11k^2 + 1 >= 45 >= 2 for k >= 2 (11k^2 >= 44 >= 2 is in the range of C)",
       ok_c and 11 * 2**2 + 1 == 45)
lc_w3 = int(w3.LC())
lc_l3 = int(l3.LC())
print("     lc(w_3) = %s = %s" % (lc_w3, sp.factorint(lc_w3)))
print("     lc(l_3) = %s = %s" % (lc_l3, sp.factorint(lc_l3)))

# thm:intro-stage3: |q(k)| <= (sum |q_i|) k^deg for k >= 1, checked exactly on a range for w_3 and l_3
Sw = sum(abs(int(c)) for c in w3.all_coeffs())
Sl = sum(abs(int(c)) for c in l3.all_coeffs())
fw = flint.fmpz_poly([int(c) for c in reversed(w3.all_coeffs())])
fl = flint.fmpz_poly([int(c) for c in reversed(l3.all_coeffs())])
ok = all(0 < fw(kk) <= Sw * kk**20 and 2 <= fl(kk) <= Sl * kk**58 for kk in range(1, 400))
report("thm:intro-stage3: 0 < w_3(k) <= (sum|coeff|) k^20 and 2 <= l_3(k) <= (sum|coeff|) k^58, exact for "
       "1 <= k < 400 (the bound |q(k)| <= (sum|q_i|) k^deg q holds for every k >= 1)", ok,
       "w_3 has %d negative coefficients, l_3 has %d" % (sum(1 for c in w3.all_coeffs() if c < 0),
                                                         sum(1 for c in l3.all_coeffs() if c < 0)))

# ---------------------------------------------------------------------------
print("\n-- input: Stage 2 closed forms (def:closing-params 6558-6575, 8003-8014, rem:closing-size 8021-8037)")
w, l, x, y = sp.symbols("w l x y", positive=True)
R2 = {w: 1 + x, l: 2 + y}
L2 = l + 1
w0 = 3 * w
n1 = 3 * 2**12 * w**3 * L2**2
delta = 1 / (4 * n1)
report("4/delta = 16 n1 = 3*2^16 w^3 L^2 >= 3*2^11 w L = 2^11 w0 L (so a = 3*2^16 w^3 L^2)",
       sp.simplify(4 / delta - 3 * 2**16 * w**3 * L2**2) == 0
       and nonneg_coeffs(3 * 2**16 * w**3 * L2**2 - 2**11 * w0 * L2, R2)[0])
a2 = 3 * 2**16 * w**3 * L2**2
eps = 1 / a2
Kd = 2**9 * L2**2 * a2
nu = eps / Kd
h1 = 2**11 * w0 * L2**2 / nu**2
nstar = sp.simplify(16 * w0 * h1 / nu)
gamma = sp.simplify(32 * Kd / nu)
report("n_* = 2^138 3^8 w^20 L^20 (from the definitions of eq:dense-params)",
       sp.simplify(nstar - 2**138 * 3**8 * w**20 * L2**20) == 0)
report("gamma = 2^71 3^3 w^9 L^10", sp.simplify(gamma - 2**71 * 3**3 * w**9 * L2**10) == 0)
r2 = 2 * nstar
w2p = sp.simplify(2 * gamma * r2)
report("eq:stage2-closed: r_2 = 2 n_* = 2^139 3^8 w^20 L^20, w_2' = 2 gamma r_2 = 2^211 3^11 w^29 L^30",
       sp.simplify(r2 - 2**139 * 3**8 * w**20 * L2**20) == 0
       and sp.simplify(w2p - 2**211 * 3**11 * w**29 * L2**30) == 0)
s_ = (2 * r2 + 1) * l + 4
h0 = n1 / (4 * w0)
K2 = 2**6 * w * L2
m1 = 2**20 * w**5 * L2**2
P = 4 * K2
b = 4 * r2 + 4 * m1
g2 = h0 * L2
l2p = sp.expand((P + 2) * (b * g2 + s_))
report("h_0 = n1/(4 w0) = 2^10 w^2 L^2", sp.simplify(h0 - 2**10 * w**2 * L2**2) == 0)
for expr, txt in [(r2 - 4 * m1, "4 m_1 <= r_2"), (8 * r2 - b, "b <= 5 r_2 <= 8 r_2"),
                  (2**9 * w * L2 - (P + 2), "P + 2 <= 2^9 w L"), (4 * r2 * L2 - s_, "s <= 4 r_2 L"),
                  (b * g2 - 4 * r2 * L2, "4 r_2 L <= b g")]:
    report("rem:closing-size: " + txt + " on w >= 1, l >= 2", *nonneg_coeffs(expr, R2))
ell2_bound = 2**162 * 3**8 * w**23 * L2**24
report("2^23 w^3 L^4 r_2 = 2^162 3^8 w^23 L^24", sp.simplify(2**23 * w**3 * L2**4 * r2 - ell2_bound) == 0)
ok_l2, det_l2 = nonneg_coeffs(ell2_bound - l2p, R2)
report("eq:stage2-ell2bound: l_2' = (P+2)(bg+s) <= 2^162 3^8 w^23 (l+1)^24 on the whole range w >= 1, l >= 2",
       ok_l2, det_l2)

print("\n-- thm:intro-stage2 (406-408): O(w^29 l^30) and O(w^23 l^24), uniformly on w >= 1, l >= 2")
report("l + 1 <= (3/2) l for l >= 2 (equality at l = 2)", *nonneg_coeffs(sp.Rational(3, 2) * l - (l + 1), R2))
c_w = Fraction(2**211 * 3**11) * Fraction(3, 2)**30
c_l = Fraction(2**162 * 3**8) * Fraction(3, 2)**24
print("     w_2' <= 2^211 3^11 (3/2)^30 w^29 l^30 = 2^%d 3^%d w^29 l^30" % (211 - 30, 11 + 30))
print("     l_2' <= 2^162 3^8 (3/2)^24 w^23 l^24 = 2^%d 3^%d w^23 l^24" % (162 - 24, 8 + 24))
report("constants: 2^211 3^11 (3/2)^30 = 2^181 3^41, 2^162 3^8 (3/2)^24 = 2^138 3^32",
       c_w == 2**181 * 3**41 and c_l == 2**138 * 3**32)

# ---------------------------------------------------------------------------
print("\n-- eq:main-wl, eq:pk and the thresholds in the proof of thm:grid-main (9939-9943)")
W3, L3, Wp, Lp = sp.symbols("W3 L3 Wp Lp", positive=True)  # W3 = w_3(k), L3 = l_3(k); Wp = w'(k), Lp = l'(k)
wprime = 2**211 * 3**11 * W3**29 * (L3 + 1)**30
lprime = 2**162 * 3**8 * W3**23 * (L3 + 1)**24
report("w_2'(w_3(k), l_3(k)) = w'(k): the closed form at w = w_3(k), l = l_3(k) is eq:main-wl",
       sp.simplify(w2p.subs({w: W3, l: L3}, simultaneous=True) - wprime) == 0)
report("l_2'(w_3(k), l_3(k)) <= l'(k): eq:stage2-ell2bound at w = w_3(k) >= 1, l = l_3(k) >= 2 is eq:main-wl",
       ok_l2 and sp.simplify(ell2_bound.subs({w: W3, l: L3}, simultaneous=True) - lprime) == 0)
stage1_bound = 6 * 2**54126 * Wp**4512 * Lp**2100 * (Lp + 4)**3064
p_def = 6 * 2**54126 * Wp**4512 * Lp**2100 * (Lp + 4)**3064
report("p(k) of eq:pk is the bound of thm:stage1 at w = w'(k), l = l'(k) (same expression)",
       sp.simplify(stage1_bound - p_def) == 0)
print("     thm:stage1 needs w'(k), l'(k) >= 1 (integers): products of positive integers for k >= 2, below;")
print("     thm:closing needs w = w_3(k) >= 1 and l = l_3(k) >= 2: checked above.")

# ---------------------------------------------------------------------------
print("\n-- lem:pk-degree (9914-9931): degrees and leading coefficients by the degree rules over Z")


class DL:
    """(degree, leading coefficient as a factorization {prime: exponent} with a sign)"""

    def __init__(self, deg, lcfac, sign=1):
        self.deg, self.f, self.sign = deg, dict(lcfac), sign

    def __mul__(self, o):
        f = dict(self.f)
        for p_, e_ in o.f.items():
            f[p_] = f.get(p_, 0) + e_
        return DL(self.deg + o.deg, f, self.sign * o.sign)

    def __pow__(self, n):
        return DL(self.deg * n, {p_: e_ * n for p_, e_ in self.f.items()}, self.sign ** n)

    def add_const(self):
        # deg(f + c) = deg f and lc(f + c) = lc f when deg f > 0
        assert self.deg > 0
        return DL(self.deg, self.f, self.sign)


def const(c):
    return DL(0, sp.factorint(c), 1 if c > 0 else -1)


dl_w3 = DL(20, sp.factorint(lc_w3))
dl_l3 = DL(58, sp.factorint(lc_l3))
dl_wp = const(2**211 * 3**11) * dl_w3**29 * dl_l3.add_const()**30
dl_lp = const(2**162 * 3**8) * dl_w3**23 * dl_l3.add_const()**24
dl_p = const(6 * 2**54126) * dl_wp**4512 * dl_lp**2100 * dl_lp.add_const()**3064
report("deg w' = 29*20 + 30*58 = 2320, leading coefficient > 0", dl_wp.deg == 29 * 20 + 30 * 58 == 2320
       and dl_wp.sign > 0)
report("deg l' = 23*20 + 24*58 = 1852, leading coefficient > 0", dl_lp.deg == 23 * 20 + 24 * 58 == 1852
       and dl_lp.sign > 0)
report("deg p = 4512*2320 + (2100+3064)*1852 = 20031568, leading coefficient > 0",
       dl_p.deg == 4512 * 2320 + (2100 + 3064) * 1852 == 20031568 and dl_p.sign > 0)
log2lc = sum(e_ * float(sp.log(p_, 2)) for p_, e_ in dl_p.f.items())
print("     lc(w') = %s;  lc(l') = %s" % (dl_wp.f, dl_lp.f))
print("     log2 lc(p) = %.1f (kept factored, never expanded)" % log2lc)
report("sec_intro_stages.stage1_cost (427): 20031568 = 4512*2320 + 5164*1852 = 10467840 + 9563728",
       4512 * 2320 + 5164 * 1852 == 20031568 and 4512 * 2320 == 10467840 and 5164 * 1852 == 9563728)
# check of the degree rules themselves on factors of moderate size (flint, exact)
f_small = (fw**2) * ((fl + 1)**3)
report("degree rules cross-checked by exact expansion of w_3^2 (l_3 + 1)^3 (degree 2*20 + 3*58 = 214, lc as predicted)",
       f_small.degree() == 214 and int(f_small[214]) == lc_w3**2 * lc_l3**3)
print("     positivity for k >= 2 (9928-9930): w_3(k) >= 1 and l_3(k) >= 2 are integers, so w'(k), l'(k) are")
print("     products of positive integers, and p(k) = 6*2^54126 w'^4512 l'^2100 (l'+4)^3064 as well.")
report("w'(k), l'(k), p(k) are products of positive integer factors for k >= 2 (integer constants 2^211 3^11, "
       "2^162 3^8, 6*2^54126)", ok_c and all(isinstance(c, int) and c > 0 for c in
                                            (2**211 * 3**11, 2**162 * 3**8, 6 * 2**54126)))

print("\n-- thm:grid-main (320-321): f(k) = p(k) for k >= 2 is O(k^20031568)")
print("     for every integer polynomial q of degree d and k >= 1: |q(k)| <= (sum_i |q_i|) k^d; with deg p = 20031568")
print("     this gives f(k) <= C k^20031568 for k >= 2 (f(0), f(1) are arbitrary natural numbers).")
report("the generic bound |q(k)| <= (sum|q_i|) k^deg q, checked on w_3, l_3 above and on 2000 random integer "
       "polynomials", all(
    abs(q_(kk)) <= sum(abs(int(c)) for c in q_.coeffs()) * kk**q_.degree()
    for q_ in [flint.fmpz_poly([((37 * i * j + 11 * j * j) % 23) - 11 for i in range(1 + j % 9)])
               for j in range(1, 2001)] if q_.degree() >= 0 for kk in range(1, 15)))

# ---------------------------------------------------------------------------
print("\n-- cor:younger (10034-10053) and the introduction (338-341)")
ok = True
cnt = 0
for kk in range(1, 9):
    for P_ in range(1, 12):           # P_ = p(k), a positive integer for k >= 2 (any value for k = 1)
        for dtw in range(-1, P_):     # dtw(D) < p(k), dtw >= -1
            for nu_ in range(0, kk):  # nu(D) <= k - 1
                cnt += 1
                ok &= (dtw + 1) * nu_ <= (kk - 1) * P_ and dtw + 1 <= P_ and dtw + 1 >= 0
report("integers: dtw >= -1, dtw < p(k), 0 <= nu <= k-1  =>  0 <= dtw + 1 <= p(k), (dtw+1) nu <= (k-1) p(k)", ok,
       "%d cases" % cnt)
print("NOTE  k = 1: D has no cycle, tau(D) = 0 = (k-1) p(1), whatever the value p(1) is (p(1) is not used)")
dl_cy = DL(1, {}) * dl_p  # n * p(n+1): composition with n+1 keeps degree and leading coefficient
report("deg(n p(n+1)) = deg p + 1 = 20031569, leading coefficient lc(p) > 0", dl_cy.deg == 20031569
       and dl_cy.sign > 0)
fq = flint.fmpz_poly([3, -5, 0, 7])
fcomp = fq(flint.fmpz_poly([1, 1])) * flint.fmpz_poly([0, 1])
report("composition rule checked on an example: deg(n q(n+1)) = deg q + 1 and same leading coefficient",
       fcomp.degree() == 4 and fcomp[4] == 7)

print("\n-- cor:strong-pattern (10081-10089, 10169-10171)")
ok = all(s * kk >= 2 for s in range(2, 50) for kk in range(1, 50))
report("s >= 2, k >= 1 implies sk >= 2 (so p(sk) is a positive integer and thm:grid-main applies)", ok)
ok = all((P_ - 1) >= 0 and kk * ((P_ - 1) + 1) == kk * P_ for P_ in range(1, 200) for kk in range(1, 50))
report("w = p(sk) - 1 >= 0 and k (w + 1) = k p(sk) (prop:akkw bound with w = p(sk) - 1)", ok)
for s in [2, 3, 10]:
    dl_s = DL(1, {}) * DL(dl_p.deg, {**dl_p.f, **{q_: dl_p.f.get(q_, 0) + e_ * dl_p.deg
                                                   for q_, e_ in sp.factorint(s).items()}})
    report("s = %d: deg_k(k p(sk)) = 20031569, leading coefficient lc(p) s^20031568 > 0" % s,
           dl_s.deg == 20031569 and dl_s.sign > 0)
fcomp2 = fq(flint.fmpz_poly([0, 3])) * flint.fmpz_poly([0, 1])
report("composition rule checked on an example: deg(k q(3k)) = deg q + 1, lc = lc(q) 3^deg q",
       fcomp2.degree() == 4 and fcomp2[4] == 7 * 27)

print()
if FAILS:
    print("RESULT: FAIL (%d): %s" % (len(FAILS), FAILS))
    sys.exit(1)
print("RESULT: PASS (all checks)")
