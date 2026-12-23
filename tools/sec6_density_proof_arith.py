#!/usr/bin/env python3
"""Numeric steps of the proofs of thm:density, cor:timed-dense, cor:acyclic and obs:dens-rows
(Section 6 of paper/main.tex, lines 4945-5311).

Part A (symbolic, whole range).  Every inequality of these proofs is checked as an implication:
the hypotheses that the paper's step uses are encoded by a substitution into variables that
range over [0, oo) (for instance h >= 8(w0 r + d)/nu becomes h = 8(w0 r + d)/nu + t, t >= 0, and
nu in (0,1] becomes nu = 1/(1+u), u >= 0), and the difference of the two sides of the claim is
written as num/den.  A positivity certificate is: every coefficient of num and den is >= 0, den has
a positive constant term (and so does num for a strict claim).  Where a strict claim gets its
strictness from a hypothesis 'x > 0', the difference is divided by x and the quotient certified
strictly positive.  This proves the step for all real values allowed by its hypotheses.  Each
encoding is also evaluated at random admissible points as a sanity check of the encoding itself.

Part B (bounded combinatorics, small abstract instances, fixed seeds).  The counting mechanisms of
the proof of thm:density are run on random small instances with small ABSTRACT parameters that
satisfy the same relations as the paper's parameters (the paper's own parameters are far too large
to instantiate, and SCOPE forbids testing at the thresholds): the slot construction with a
monotone subadditive e (lines 4948-4956), the scan for breaks, the ranges and the pieces
(4996-5018, 5064-5068), the covering process (5025-5036), the mean of the h_1 best ranges
(5069-5075), the Cauchy-Schwarz step (5051-5056), and obs:dens-rows (5286-5290), the latter
exhaustively for all 0/1 incidence matrices with at most 4 rows and 4 columns.
Exit status: nonzero iff some check FAILs.
"""
import sys
import random
import itertools
from fractions import Fraction

import sympy as sp

FAILS = []
NCHECK = [0]


def report(ok, label, detail=""):
    NCHECK[0] += 1
    tag = "PASS" if ok else "FAIL"
    print(f"[{tag}] {label}" + (f" -- {detail}" if detail else ""))
    if not ok:
        FAILS.append(label)


def certificate(expr, newvars, strict=False):
    expr = sp.together(sp.sympify(expr))
    num, den = sp.fraction(expr)
    num = sp.Poly(sp.expand(num), *newvars)
    den = sp.Poly(sp.expand(den), *newvars)
    for c in num.coeffs() + den.coeffs():
        if not c.is_Rational:
            return False, f"non-numeric coefficient {c}"
    if all(c <= 0 for c in den.coeffs()):
        num, den = -num, -den
    zero = (0,) * len(newvars)
    dconst = den.as_dict().get(zero, 0)
    nconst = num.as_dict().get(zero, 0)
    if any(c < 0 for c in den.coeffs()) or dconst <= 0:
        return False, "denominator not certified positive"
    neg = [(m, c) for m, c in num.as_dict().items() if c < 0]
    if neg:
        return False, f"{len(neg)} negative coefficient(s) in numerator, e.g. {neg[:3]}"
    if num.is_zero:
        return (not strict), "difference is identically 0"
    if strict and nconst <= 0:
        return False, "no positive constant term (strictness not certified)"
    return True, f"{len(num.terms())} monomial(s), all coefficients >= 0" + (
        f", constant term {nconst}" if strict else "")


RNG = random.Random(20261221)


def spot(expr, newvars, strict, n=200):
    """Evaluate the encoded difference at random admissible points (sanity check of encoding)."""
    f = sp.lambdify(newvars, expr, "math")
    for _ in range(n):
        vals = [RNG.choice([0.0, RNG.random(), 10 * RNG.random(), 1e3 * RNG.random()]) for _ in newvars]
        try:
            v = f(*vals)
        except ZeroDivisionError:
            continue
        if v < -1e-9 * (1 + abs(v)) or (strict and v <= 0):
            return False, vals
    return True, None


def step(label, expr, newvars, strict=False, strict_var=None):
    """Certify expr >= 0 (strict: > 0) on the orthant of newvars.  If strict_var is given, the
    strictness comes from strict_var > 0: certify expr/strict_var > 0 instead."""
    e = sp.together(expr)
    if strict_var is not None:
        q = sp.cancel(e / strict_var)
        ok, msg = certificate(q, newvars, strict=True)
        msg = f"(expr)/{strict_var}: " + msg + f"; strict since {strict_var} > 0"
    else:
        ok, msg = certificate(e, newvars, strict)
    ok2, bad = spot(e, newvars, strict and strict_var is None)
    if not ok2:
        msg += f"; SPOT CHECK FAILED at {bad}"
    report(ok and ok2, label, msg)


def ident(label, expr):
    d = sp.simplify(expr)
    report(d == 0, label, "identity" if d == 0 else f"difference {d}")


two = sp.Integer(2)
# nonnegative auxiliary variables
W, u, t, t2, k, l, s1, s2, r, h, d, x, S, Y, Q, sig, c1, A = sp.symbols(
    "W u t t2 k l s1 s2 r h d x S Y Q sig c1 A", nonnegative=True)

print("=" * 100)
print("Part A: numeric steps of the proofs, certified over their whole range")
print("=" * 100)

# ---------------------------------------------------------------------------------------------
print("\n-- thm_density.d_bound (lines 4946-4947): (G4) => w0 r + d <= nu h/8, d <= h/8, r <= h --")
w0 = 1 + W
nu = 1 / (1 + u)                       # nu in (0,1]  (sec_density.params_pos_int)
hG4 = 8 * (w0 * r + d) / nu + t        # h >= 8(w0 r + d)/nu with d = xi(K+1) >= 0
step("nu h/8 - (w0 r + d) >= 0", nu * hG4 / 8 - (w0 * r + d), [W, u, r, d, t])
step("h/8 - d >= 0  (uses nu <= 1)", hG4 / 8 - d, [W, u, r, d, t])
step("h - r >= 0  (uses 8 w0/nu >= 1)", hG4 - r, [W, u, r, d, t])

# ---------------------------------------------------------------------------------------------
print("\n-- thm_density.slots_exist (4954-4955): e(J) >= delta - 2K nu >= 2 eps >= nu --")
K = 1 + k
nuv = sp.symbols("nuv", nonnegative=True)
eps = K * nuv                          # K nu = eps (sec_density.K_eps_nu)
delta = 4 * eps + t                    # eps <= delta/4 (sec_density.eps_le_delta)
# before the choice of tau_i (1 <= i <= K) at most i-1 <= K-1 slots were chosen, each with e < 2nu
i_minus_1 = sp.symbols("j", nonnegative=True)   # i - 1 = K - 1 - j, j >= 0
step("delta - 2(i-1) nu - (delta - 2K nu) >= 0 for 1 <= i <= K",
     (delta - 2 * (K - 1 - i_minus_1) * nuv) - (delta - 2 * K * nuv), [k, nuv, t, i_minus_1])
step("delta - 2K nu - 2 eps >= 0", delta - 2 * K * nuv - 2 * eps, [k, nuv, t])
step("2 eps - nu >= 0 (K >= 1)", 2 * eps - nuv, [k, nuv])
print("   slot_sum (4956): sum of K values < 2 nu each is < 2K nu = 2 eps: identity 2K nu = 2 eps")
ident("2 K nu - 2 eps = 0", 2 * K * nuv - 2 * eps)

# ---------------------------------------------------------------------------------------------
print("\n-- thm_density.retained (4960-4964): |V \\ V'| <= (K+1) xi = d and |V'| >= h - d >= 7h/8 --")
step("(h - d) - 7h/8 >= 0 given d <= h/8   [d = h/8 - t]", (h - (h / 8 - t)) - 7 * h / 8, [h, t])

# ---------------------------------------------------------------------------------------------
print("\n-- thm_density.orientation_bounds (4971-4976) --")
nstar = sp.symbols("nstar", nonnegative=True)
rr = nstar + s1                        # r >= n_*  (G4)
hh = rr + s2                           # h >= r    (d_bound)
step("forward: r_B = h >= n_*", hh - nstar, [nstar, s1, s2])
step("second: r_B = r >= n_*", rr - nstar, [nstar, s1])
step("second: |B| = |T| = r >= 7 r_B/8 = 7r/8", rr - 7 * rr / 8, [nstar, s1])
ident("r_A r_B = r h in both orientations", (r * h - h * r))

# ---------------------------------------------------------------------------------------------
print("\n-- thm_density.weight_sum, breaks (4998-5010): sum m < 2 eps r_A, #breaks < 2 eps r_A/rho <= r_A/80 --")
rA, e1 = sp.symbols("rA e1", nonnegative=True)
rho = (160 + s1) * e1                  # 160 eps <= rho  (sec_density.eps_le_rho), eps = e1 > 0
# (rho = (160 + s1) eps has no constant term in eps; eps > 0 cancels exactly)
step("r_A/80 - 2 eps r_A/rho >= 0 given rho >= 160 eps (eps > 0 cancelled)",
     sp.cancel(rA / 80 - 2 * e1 * rA / rho), [rA, s1])

# ---------------------------------------------------------------------------------------------
print("\n-- thm_density.uncovered (5031-5036): sum <= |Q_i| nu y/16 + (w0-1)|Y|^2 <= nu y r_B/16 + w0 y^2 --")
y = Y + s1                             # y >= |Y|
rB = Q + s2                            # r_B >= |Q_i|
step("nu y r_B/16 + w0 y^2 - (|Q_i| nu y/16 + (w0-1)|Y|^2) >= 0",
     nuv * y * rB / 16 + w0 * y**2 - (Q * nuv * y / 16 + (w0 - 1) * Y**2), [nuv, Y, s1, Q, s2, W])

# ---------------------------------------------------------------------------------------------
print("\n-- thm_density.forward_count (5045-5050): nu r h - d r - nu r h/16 - w0 r^2 >= (3/4) nu r h --")
dd = nuv * h / 8 - w0 * r - S          # w0 r + d <= nu h/8
step("difference >= 0 given w0 r + d <= nu h/8  [d = nu h/8 - w0 r - S]",
     nuv * r * h - dd * r - nuv * r * h / 16 - w0 * r**2 - sp.Rational(3, 4) * nuv * r * h,
     [nuv, r, h, W, S])
print("   (f_i > 0 follows: (3/4) nu r h > 0 since nu, r, h > 0)")

# ---------------------------------------------------------------------------------------------
print("\n-- thm_density.cauchy_schwarz (5051-5056): nu Phi >= nu K^2/sum f > 2^9 L/5 > 1 --")
Ls, a_ = sp.symbols("Ls a_", positive=True)
Kp = two**9 * Ls**2 * a_
nup = (1 / a_) / Kp
ident("nu K^2 = (K nu) K = eps K = 2^9 L^2 (from K nu = eps and K eps = 2^9 L^2)",
      nup * Kp**2 - two**9 * Ls**2)
Lv = 3 + l
sumf = 5 * Lv / (1 + x)                # 0 < sum f_i < 5L  <=>  x > 0
step("2^9 L^2/sum f - 2^9 L/5 > 0 given sum f < 5L  [sum f = 5L/(1+x), x > 0]",
     two**9 * Lv**2 / sumf - two**9 * Lv / 5, [l, x], strict_var=x)
step("2^9 L/5 - 1 > 0 for L >= 3", two**9 * Lv / 5 - 1, [l], strict=True)
step("2^9 L/5 - 1 > 0 even for L >= 1", two**9 * (1 + l) / 5 - 1, [l], strict=True)

# ---------------------------------------------------------------------------------------------
print("\n-- thm_density.alpha (5057-5062): (3/4) nu r h/|R_i| = (3/4) nu h/f_i, |R_i| = f_i r --")
fi = sp.symbols("f_i", positive=True)
ident("(3/4) nu r h/(f_i r) = (3/4) nu h/f_i", sp.Rational(3, 4) * nuv * r * h / (fi * r)
      - sp.Rational(3, 4) * nuv * h / fi)

# ---------------------------------------------------------------------------------------------
print("\n-- thm_density.range_count (5067-5068) --")
Vp_low = 7 * h / 8 + s1                # |V'| >= 7h/8
Vp_up = h - s2                         # |V'| <= h
step("81h/80 - (|V'| + h/80) >= 0 given |V'| <= h", 81 * h / 80 - (Vp_up + h / 80), [h, s2])
step("(|V'| - h/80) - h/4 >= 0 given |V'| >= 7h/8", (Vp_low - h / 80) - h / 4, [h, s1])
h1s = sp.symbols("h1s", nonnegative=True)
step("h/4 - h_1 >= 0 given h >= n_* >= 4 h_1", (4 * h1s + s1) / 4 - h1s, [h1s, s1])
ident("7/8 - 1/80 = 69/80", sp.Rational(7, 8) - sp.Rational(1, 80) - sp.Rational(69, 80))

# ---------------------------------------------------------------------------------------------
print("\n-- thm_density.chosen_mean (5069-5075): ((3/4)x - 1/80)/(81/80) >= x/2 for x = nu Phi > 1 --")
X = 1 + x
step("((3/4)x - 1/80)/(81/80) - x/2 >= 0 for x >= 1",
     (sp.Rational(3, 4) * X - sp.Rational(1, 80)) / sp.Rational(81, 80) - X / 2, [x], strict=True)
xx = sp.symbols("xx", real=True)
thr = sp.solve(sp.Eq((sp.Rational(3, 4) * xx - sp.Rational(1, 80)) / sp.Rational(81, 80), xx / 2), xx)
report(thr == [sp.Rational(2, 39)], "exact threshold of this inequality is x >= 2/39 (< 1)", f"{thr}")
step("total score lower bound (3/4) nu h Phi - h/80 > 0 when nu Phi >= 1 (so dividing by the "
     "upper bound 81h/80 on the number of ranges is valid)",
     sp.Rational(3, 4) * (1 + h) * X - (1 + h) / 80, [h, x], strict=True)

# ---------------------------------------------------------------------------------------------
print("\n-- thm_density.second_uncovered (5077-5079): nu h_1 r/16 + w0 h_1^2 <= nu r h_1/8 --")
r_ge = 16 * w0 * h1s / nu + t         # r >= n_* = 16 w0 h_1/nu
step("nu r h_1/8 - (nu h_1 r/16 + w0 h_1^2) >= 0 given r >= 16 w0 h_1/nu",
     nu * r_ge * h1s / 8 - (nu * h1s * r_ge / 16 + w0 * h1s**2), [W, u, h1s, t])
ident("(nu r h_1/8)/|R_i| = nu h_1/(8 f_i) with |R_i| = f_i r (slot_alpha_bound, 5085)",
      (nuv * r * h1s / 8) / (fi * r) - nuv * h1s / (8 * fi))

# ---------------------------------------------------------------------------------------------
print("\n-- thm_density.second_sum (5088-5093): sum b_i >= nu Phi/2 - nu Phi/8 = (3/8) nu Phi > 5L --")
ident("1/2 - 1/8 = 3/8", sp.Rational(1, 2) - sp.Rational(1, 8) - sp.Rational(3, 8))
nuPhi = two**9 * Lv / 5 + x           # nu Phi > 2^9 L/5
step("(3/8) nu Phi - 5L > 0 given nu Phi > 2^9 L/5, L >= 3", sp.Rational(3, 8) * nuPhi - 5 * Lv,
     [l, x], strict=True)
step("(3/8) nu Phi - 5L > 0 given nu Phi > 2^9 L/5, even for L >= 1",
     sp.Rational(3, 8) * (two**9 * (1 + l) / 5 + x) - 5 * (1 + l), [l, x], strict=True)

# ---------------------------------------------------------------------------------------------
print("\n-- thm_density.y_ge_h1 and replace (5095-5105) --")
step("y = r >= n_* >= 4 h_1 >= h_1", (4 * h1s + s1 + s2) - h1s, [h1s, s1, s2])
step("y + y/80 <= 2y", 2 * Y - (Y + Y / 80), [Y])

# ---------------------------------------------------------------------------------------------
print("\n-- thm_density.M_s (5107-5111): M <= 16 Sigma/nu, s >= (Sigma - 1/80) y >= (9/10) Sigma y >= 4 L y --")
Ci = sp.symbols("C1:6", nonnegative=True)
yv = sp.symbols("yv", positive=True)
ident("sum_i 16|C_i|/(nu y) = 16 Sigma/nu with Sigma = sum |C_i|/y",
      sum(16 * c / (nuv * yv) for c in Ci) - 16 * (sum(c for c in Ci) / yv) / nuv)
Sig = 5 * Lv + sig                     # Sigma >= 5L
step("(Sigma - 1/80) y - (9/10) Sigma y >= 0 for Sigma >= 5L", (Sig - sp.Rational(1, 80)) * Y
     - sp.Rational(9, 10) * Sig * Y, [l, sig, Y])
step("(9/10) Sigma y - 4 L y >= 0 for Sigma >= 5L", sp.Rational(9, 10) * Sig * Y - 4 * Lv * Y,
     [l, sig, Y])

# ---------------------------------------------------------------------------------------------
print("\n-- thm_density.levels_hyp (5112-5119), hypotheses of lem:levels with y' = 2y --")
ident("2 w0 L^2 (2y) (16 Sigma/nu)^2 = 1024 w0 L^2 y Sigma^2/nu^2",
      2 * w0 * Ls**2 * (2 * yv) * (16 * sig / nuv)**2 - 1024 * w0 * Ls**2 * yv * sig**2 / nuv**2)
h1def = two**11 * w0 * Ls**2 / nuv**2
ident("1024 w0 L^2 y Sigma^2/nu^2 = (1/2) h_1 y Sigma^2", 1024 * w0 * Ls**2 * yv * sig**2 / nuv**2
      - h1def * yv * sig**2 / 2)
step("s - 2 L y' >= 0 with y' = 2y, given s >= 4 L y", (4 * Lv * Y + s1) - 2 * Lv * (2 * Y), [l, Y, s1])
# full chain: the claim s^2 > 2 w0 L^2 y' M^2 is increasing in s >= 0 and decreasing in M >= 0,
# so it suffices to check it at s = (9/10) Sigma y and M = 16 Sigma/nu; y = h_1 + t.
h1u = two**11 * w0 * Lv**2 * (1 + u)**2   # h_1 with nu = 1/(1+u)
yy = h1u + t
Sg = 5 * Lv + sig
Mx = 16 * Sg * (1 + u)
sx = sp.Rational(9, 10) * Sg * yy
step("s^2 - 2 w0 L^2 (2y) M^2 > 0 at the extreme s = (9/10) Sigma y, M = 16 Sigma/nu, y >= h_1",
     sx**2 - 2 * w0 * Lv**2 * (2 * yy) * Mx**2, [W, l, u, t, sig], strict=True)

# ---------------------------------------------------------------------------------------------
print("\n-- thm_density.D3 (5134-5138): w0 L rho r_B = r_B/8, |B| - r_B/8 >= 3 r_B/4 >= w0 --")
ident("w0 L rho r_B = r_B/8 with rho = 1/(8 w0 L)", w0 * Ls * (1 / (8 * w0 * Ls)) * rA - rA / 8)
rBv = 4 * w0 + s1                      # r_B >= n_* >= 4 w0
Bv = 7 * rBv / 8 + s2                  # |B| >= 7 r_B/8
step("(|B| - r_B/8) - w0 >= 0 given |B| >= 7 r_B/8, r_B >= 4 w0", (Bv - rBv / 8) - w0, [W, s1, s2])
ident("7 r_B/8 - r_B/8 = 3 r_B/4", 7 * rA / 8 - rA / 8 - 3 * rA / 4)
print("   at most w0 L pieces in U_1..U_L: L sets of w0 pieces each (|U_i| = w0 by construction)")

# ---------------------------------------------------------------------------------------------
print("\n-- cor_timed_dense.G4 (5271-5276): 8(w0 r + c(K+1))/nu <= 24 K c/nu <= gamma c <= h --")
cc = r + c1                            # r = |T| <= |R| = c
KK = w0 + k                            # w0 <= K (eq:nstar), K >= 1 follows from w0 >= 1
gam = 32 * KK / nu                     # gamma = 32 K/nu (eq:gamma)
step("24Kc/nu - 8(w0 r + c(K+1))/nu >= 0 given r <= c, w0 <= K", 24 * KK * cc / nu
     - 8 * (w0 * r + cc * (KK + 1)) / nu, [W, k, u, r, c1])
step("gamma c - 24 K c/nu >= 0", gam * cc - 24 * KK * cc / nu, [W, k, u, r, c1])
print("\n-- cor_timed_dense.G2 (5278): nu h >= 1 (needs c >= 1; c >= r >= n_* >= 1), so |Pi({i})| <= r <= nu r h --")
hc = 24 * KK * (1 + c1) / nu + t       # h >= 24 K c/nu, c = 1 + c1
step("nu h - 1 >= 0 given h >= 24Kc/nu, c >= 1, K >= 1", nu * hc - 1, [W, k, u, c1, t], strict=True)
step("nu r h - r >= 0 given nu h >= 1", r * (1 + s1) - r, [r, s1])
print("   edge case c = 0: impossible, since c >= |T| >= n_* >= 1 (positivity of n_*, sec6_density_params.py)")

# ---------------------------------------------------------------------------------------------
print("\n-- cor_acyclic (5303-5309) --")
a2, Lq, w0q = sp.symbols("a2 Lq w0q", positive=True)
Kq = two**9 * Lq**2 * a2
nuq = (1 / a2) / Kq
h1q = two**11 * w0q * Lq**2 / nuq**2
nsq = 16 * w0q * h1q / nuq
hMq = 8 * w0q * nsq / nuq
ident("h_M = 8 w0 r/nu with r = n_* (first form of h_M, line 4836)", hMq - 8 * w0q * nsq / nuq)
ident("(G4) with xi = 0 is h >= 8(w0 r + 0)/nu, i.e. h >= h_M", 8 * (w0q * nsq + 0) / nuq - hMq)
rq = 1 + s1                            # r = n_* >= 1
hq = 8 * w0 * rq / nu + t              # h >= h_M = 8 w0 r/nu
step("nu r h - 1 >= 0 given h >= 8 w0 r/nu, r >= 1", nu * rq * hq - 1, [W, u, s1, t], strict=True)
print("   (G2): an injective numbering gives |Pi({i})| <= 1 <= nu r h.")
ident("(G5): (n_*/|T|) * delta |T| h = delta n_* h = delta r h (obs:dens-rows with n = n_*)",
      (nstar / (nstar + s1)) * nuv * (nstar + s1) * h - nuv * nstar * h)

# ---------------------------------------------------------------------------------------------
print("\n-- controls: deliberately false variants must be rejected (the certificate is discriminating) --")


def control(label, expr, newvars):
    ok_cert, _ = certificate(sp.together(expr), newvars)
    ok_spot, bad_pt = spot(sp.together(expr), newvars, False, n=2000)
    report((not ok_cert) and (not ok_spot), f"control rejected: {label}",
           f"certificate fails and a counterexample point exists: {bad_pt}")


control("forward_count with 7/8 instead of 3/4",
        nuv * r * h - dd * r - nuv * r * h / 16 - w0 * r**2 - sp.Rational(7, 8) * nuv * r * h,
        [nuv, r, h, W, S])
control("chosen_mean with (3/4) x on the right-hand side",
        (sp.Rational(3, 4) * X - sp.Rational(1, 80)) / sp.Rational(81, 80) - sp.Rational(3, 4) * X, [x])
control("D3 with |B| >= r_B/8 only", ((rBv / 8 + s2) - rBv / 8) - w0, [W, s1, s2])

# =============================================================================================
print("\n" + "=" * 100)
print("Part B: counting mechanisms of the proof on small abstract instances (fixed seeds)")
print("=" * 100)


def e_of(J, hits, npairs):
    """e(J) = |{pairs with a hit of time in J}|/npairs, with hits[p] the set of hit times of p."""
    Js = set(J)
    return Fraction(sum(1 for ts in hits if ts & Js), npairs)


# ---- B1: slots (4948-4956) -------------------------------------------------------------------
print("\n-- B1 thm_density.e_mono_subadd / slot_bounds / slots_exist / slot_sum (4948-4956) --")
rng = random.Random(1)
inst = 0
bad = []
mono_bad = 0
for trial in range(3000):
    npairs = rng.choice([30, 60, 120, 240])
    T = rng.choice([20, 50, 100])
    hits = []
    for _ in range(npairs):
        kk = rng.choice([0, 0, 1, 1, 2, 3, 5])
        hits.append(set(rng.randrange(T) for _ in range(kk)))
    total = e_of(range(T), hits, npairs)
    if total == 0:
        continue
    nu_min = max(e_of([i], hits, npairs) for i in range(T))      # (G2) needs nu >= this
    Nd = int(-(-Fraction(1) // total))                             # delta = 1/Nd <= total (G5)
    delta_v = Fraction(1, Nd)
    nu_v = nu_min if rng.random() < 0.5 else nu_min * Fraction(rng.randint(10, 15), 10)
    Kmax = int(delta_v / (4 * nu_v))                               # K nu <= delta/4
    if Kmax < 1:
        continue
    K_v = rng.randint(1, Kmax) if rng.random() < 0.5 else Kmax       # include the extreme K
    inst += 1
    # monotone and subadditive on random sets
    for _ in range(3):
        J1 = set(rng.sample(range(T), rng.randint(0, T)))
        J2 = set(rng.sample(range(T), rng.randint(0, T)))
        if not (e_of(J1 & J2, hits, npairs) <= e_of(J1, hits, npairs)
                and e_of(J1 | J2, hits, npairs) <= e_of(J1, hits, npairs) + e_of(J2, hits, npairs)):
            mono_bad += 1
    tau = [-1]
    ok = True
    for i in range(1, K_v + 1):
        rem = e_of(range(tau[-1] + 1, T), hits, npairs)
        if rem < delta_v - 2 * (i - 1) * nu_v or rem < nu_v:
            ok = False
            bad.append(("remaining e too small", trial, i))
            break
        tnext = None
        for tt in range(tau[-1] + 1, T):
            if e_of(range(tau[-1] + 1, tt + 1), hits, npairs) >= nu_v:
                tnext = tt
                break
        if tnext is None:
            ok = False
            bad.append(("slot does not exist", trial, i))
            break
        ej = e_of(range(tau[-1] + 1, tnext + 1), hits, npairs)
        if not (nu_v <= ej < 2 * nu_v):
            bad.append(("nu <= e(J_i) < 2nu fails", trial, i, ej, nu_v))
        tau.append(tnext)
    if ok:
        ssum = sum(e_of(range(tau[i - 1] + 1, tau[i] + 1), hits, npairs) for i in range(1, K_v + 1))
        if not ssum < 2 * K_v * nu_v:
            bad.append(("sum e(J_i) < 2 K nu fails", trial))
report(mono_bad == 0, f"e is monotone and subadditive on {3 * inst} random pairs of sets")
report(not bad and inst > 500, f"slot construction on {inst} random instances (G2, G5, K nu <= delta/4): "
       "all K slots exist, nu <= e(J_i) < 2nu, remaining e >= delta - 2(i-1)nu, sum e(J_i) < 2K nu",
       f"failures {bad[:3]}" if bad else "")
# control: with K nu much larger than delta/4 the construction must be able to fail (non-vacuity)
ctrl_fail = 0
for trial in range(300):
    npairs, T = 60, 50
    hits = [set(rng.randrange(T) for _ in range(rng.choice([0, 1, 2]))) for _ in range(npairs)]
    total = e_of(range(T), hits, npairs)
    nu_v = max(e_of([i], hits, npairs) for i in range(T))
    if nu_v == 0:
        continue
    K_v = int(total / nu_v) + 2                                     # violates K nu <= delta/4
    tau, cnt = -1, 0
    while True:
        tnext = next((tt for tt in range(tau + 1, T) if e_of(range(tau + 1, tt + 1), hits, npairs) >= nu_v), None)
        if tnext is None:
            break
        tau, cnt = tnext, cnt + 1
    if cnt < K_v:
        ctrl_fail += 1
print(f"[INFO] control: with K nu > delta/4 (hypothesis violated) the K slots fail to exist in "
      f"{ctrl_fail}/300 instances, so the test above is not vacuous")

# ---- B2: breaks, ranges, pieces (4996-5018, 5064-5068) ----------------------------------------
print("\n-- B2 thm_density.breaks / ranges / eq:dens-piece / score_sum (4996-5018, 5064-5066) --")
rng = random.Random(2)
viol = []
nlines = 0
for trial in range(4000):
    rB_v = rng.choice([1, 2, 5, 10, 40])
    Kv = rng.choice([1, 2, 3, 7, 15, 30])
    rho_v = Fraction(rng.randint(1, 12), rng.choice([10, 20, 40]))
    # crossers meeting the line in each slot (sets of crosser indices)
    mode = rng.random()
    meet = []
    for i in range(Kv):
        if mode < 0.15:
            S_i = set()
        else:
            S_i = set(rng.sample(range(rB_v), rng.randint(0, rB_v)))
        meet.append(S_i)
    m = [Fraction(len(S_i), rB_v) for S_i in meet]
    if mode > 0.9 and rho_v <= 1:
        # adversarial: weights hitting rho exactly
        m = [rho_v if rng.random() < 0.5 else Fraction(0) for _ in range(Kv)]
        meet = None
    nlines += 1
    run, breaks = Fraction(0), []
    for i in range(Kv):
        if run + m[i] >= rho_v:
            breaks.append(i)
            run = Fraction(0)
        else:
            run += m[i]
    # blocks: each break completes a block of total weight >= rho, blocks disjoint
    if rho_v * len(breaks) > sum(m):
        viol.append(("#breaks > sum m/rho", trial))
    # ranges: maximal runs of non-break slots
    ranges, cur = [], []
    for i in range(Kv):
        if i in breaks:
            if cur:
                ranges.append(cur)
            cur = []
        else:
            cur.append(i)
    if cur:
        ranges.append(cur)
    if len(ranges) > len(breaks) + 1:
        viol.append(("#ranges > #breaks + 1", trial))
    if not breaks and len(ranges) != 1:
        viol.append(("line without break does not have exactly one range", trial))
    for R_ in ranges:
        if not sum(m[i] for i in R_) < rho_v:
            viol.append(("range weight >= rho", trial))
        if meet is not None:
            crossers = set().union(*[meet[i] for i in R_])
            if not len(crossers) <= rho_v * rB_v:
                viol.append(("more than rho r_B crossers on a piece", trial))
    # score_sum: alpha in [0,1]; total range score >= sum alpha - #breaks
    alpha = [Fraction(rng.randint(0, 10), 10) for _ in range(Kv)]
    if sum(alpha[i] for R_ in ranges for i in R_) < sum(alpha) - len(breaks):
        viol.append(("score sum < sum alpha - #breaks", trial))
report(not viol, f"break scan on {nlines} random lines (exact rationals, incl. weights equal to rho, "
       "zero weights, K = 1): rho*#breaks <= sum m; #ranges <= #breaks + 1; one range if no break; "
       "every range has weight < rho; < rho r_B crossers meet a piece; range scores >= sum alpha - #breaks",
       f"violations {viol[:3]}" if viol else "")

# ---- B3: covering a slot (5025-5036) ----------------------------------------------------------
print("\n-- B3 thm_density.cover_chains / uncovered (5025-5036) --")
rng = random.Random(3)
viol = []
ninst = 0
for trial in range(3000):
    ny = rng.randint(1, 12)
    nq = rng.randint(1, 10)
    theta = Fraction(rng.randint(1, 3 * ny), 4)                 # theta = nu y/16 (abstract)
    Ym = [set(rng.sample(range(ny), rng.randint(0, ny))) for _ in range(nq)]   # the sets Y^-(q)
    orders = [list(range(nq))]
    if nq <= 5:
        orders = list(itertools.permutations(range(nq)))
    else:
        for _ in range(5):
            o = list(range(nq)); rng.shuffle(o); orders.append(o)
    for order in orders:
        ninst += 1
        covered, recorded, recorded_by = set(), [], []
        changed = True
        while changed:
            changed = False
            for q in order:
                unc = Ym[q] - covered
                if len(unc) >= theta and unc:
                    recorded.append(unc); recorded_by.append(q)
                    covered |= unc
                    changed = True
        # recorded sets partition C, each is a subset of one Y^-(q) (so the set of a chain)
        if sum(len(R_) for R_ in recorded) != len(covered):
            viol.append(("recorded sets not disjoint", trial))
        if len(set(recorded_by)) != len(recorded_by):
            viol.append(("a crosser recorded twice", trial))
        if len(recorded) * theta > len(covered):
            viol.append(("#recorded > |C|/theta", trial))
        if any(len(Ym[q] - covered) >= theta and (Ym[q] - covered) for q in range(nq)):
            viol.append(("some Y^-(q) minus C has >= theta elements", trial))
        if sum(len(Ym[q] - covered) for q in range(nq)) > nq * theta:
            viol.append(("uncovered sum > |Q_i| theta", trial))
report(not viol, f"covering process on {ninst} (instance, processing order) pairs, all orders for "
       "<= 5 crossers: recorded sets partition C(J), one per crosser at most, at most |C|/theta of "
       "them (theta = nu y/16), every Y^-(q) minus C(J) has < theta elements",
       f"violations {viol[:3]}" if viol else "")

# ---- B4: Cauchy-Schwarz and the mean of the best ranges (5051-5056, 5069-5075) -----------------
print("\n-- B4 thm_density.cauchy_schwarz (AM-HM) and chosen_mean (top-h_1 mean >= mean) --")
rng = random.Random(4)
viol = []
for trial in range(5000):
    Kv = rng.randint(1, 30)
    f = [Fraction(rng.randint(1, 1000), rng.randint(1, 1000)) for _ in range(Kv)]
    if trial % 10 == 0:
        f = [f[0]] * Kv                                         # equality case
    if sum(Fraction(1) / fi_ for fi_ in f) * sum(f) < Kv * Kv:
        viol.append(("AM-HM", trial))
    nr = rng.randint(1, 40)
    sc = [Fraction(rng.randint(0, 100), 7) for _ in range(nr)]
    h1v = rng.randint(1, nr)
    top = sorted(sc, reverse=True)[:h1v]
    if sum(top) * nr < sum(sc) * h1v:
        viol.append(("top mean < mean", trial))
report(not viol, "Phi * sum f_i >= K^2 (AM-HM) on 5000 random positive vectors incl. equality cases; "
       "mean of the h_1 largest scores >= overall mean", f"violations {viol[:3]}" if viol else "")

# ---- B5: obs:dens-rows (5286-5290), exhaustive ---------------------------------------------------
print("\n-- B5 obs_dens_rows (5286-5290): keeping the n rows meeting most columns keeps >= n/|T| of the pairs --")
viol = []
cnt = 0
for nr in range(1, 5):
    for nc in range(0, 5):
        for bits in range(1 << (nr * nc)):
            rows = [bin((bits >> (j * nc)) & ((1 << nc) - 1)).count("1") for j in range(nr)]
            tot = sum(rows)
            srt = sorted(rows, reverse=True)
            for n in range(1, nr + 1):
                cnt += 1
                if nr * sum(srt[:n]) < n * tot:
                    viol.append((nr, nc, bits, n))
report(not viol, f"exhaustive over all 0/1 row-column incidence matrices with <= 4 rows and <= 4 "
       f"columns and all 1 <= n <= |T| ({cnt} cases); ties are irrelevant (equal row sums)",
       f"violations {viol[:3]}" if viol else "")

print("\n" + "=" * 100)
print(f"{NCHECK[0]} checks, {len(FAILS)} FAIL")
if FAILS:
    for f_ in FAILS:
        print("  FAIL:", f_)
    sys.exit(1)
print("ALL PASS")
