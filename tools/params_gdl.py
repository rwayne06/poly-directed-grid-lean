#!/usr/bin/env python3
"""Parameter arithmetic of the geodesic dense lemma (sec:gdl, main.tex lines 6110-6131 and 6188-6199).

Checked claims:
  * the closed forms of eq:dense-params and eq:gamma (lines 4832-4842), used as input;
  * sec_gdl.params (6114-6118): a = a(theta) >= 2^11 w0 L is an integer, 1/nu_theta a positive integer;
  * eq:gdl-params (6120-6124) and the facts stated after it (6125): n_A, h_A positive integers, h_A >= n_A;
  * eq:gdl-ineq (6126-6131) and its verification (6188-6199), step by step;
  * the uses of eq:gdl-ineq in the proof of thm:gdl: (G4) of thm:density with xi = 0 at density theta
    (line 6160) and the size hypotheses of cor:acyclic at density nu_theta (lines 6173-6179).

Method.  Every identity is checked as an identity of rational functions in the symbols w0, L, a (sympy).
Every inequality is checked on its WHOLE stated range w0 >= 1, L >= 3, a >= 2^11 w0 L (a is the maximum
in eq:dense-params, so a >= 2^11 w0 L is all one may assume about it) by the substitution
  w0 = 1 + x,  L = 3 + y,  a = 2^11 w0 L + z     (x, y, z >= 0)
followed by the check that the expanded difference has only nonnegative coefficients in x, y, z.
In addition, all quantities are computed exactly (fractions) from the DEFINITIONS of eq:dense-params,
not from the closed forms, at many sample points (w0, L, 1/theta), covering both branches of the
maximum that defines a.  These sample values are small (at most a few thousand bits).
"""
import sys
from fractions import Fraction
import itertools

import sympy as sp

FAILS = []


def report(name, ok, detail=""):
    print(("PASS" if ok else "FAIL") + "  " + name + (("  [" + detail + "]") if detail else ""))
    if not ok:
        FAILS.append(name)


def nonneg_coeffs(expr, subs):
    """Substitute, expand, and check that every coefficient is >= 0."""
    e = sp.cancel(sp.together(expr.subs(subs, simultaneous=True)))
    num, den = sp.fraction(e)
    if den.free_symbols or not (den > 0):
        return False, "not a polynomial after substitution: denominator %s" % den
    e = sp.expand(num)
    gens = sorted(e.free_symbols, key=str)
    if not gens:
        return e >= 0, "constant %s" % e
    poly = sp.Poly(e, *gens)
    coeffs = poly.coeffs()
    ok = all(c >= 0 for c in coeffs)
    return ok, "%d terms, min coeff %s" % (len(coeffs), min(coeffs))


w0, L, a, x, y, z = sp.symbols("w0 L a x y z", positive=True)
RANGE = {w0: 1 + x, L: 3 + y}
# a >= 2^11 w0 L; substitute after w0 and L (the lower bound of a depends on them)
def on_range(expr):
    e = expr.subs({a: 2**11 * w0 * L + z}, simultaneous=True)
    return nonneg_coeffs(e, RANGE)


print("=" * 78)
print("sec:gdl parameter arithmetic (main.tex 4832-4842, 6110-6131, 6188-6199)")
print("=" * 78)

# ---------------------------------------------------------------------------
print("\n-- eq:dense-params / eq:gamma closed forms (lines 4832-4842), from the definitions")


def dense_defs(w0_, L_, a_):
    """eq:dense-params from the definitions, for a given value a of the maximum."""
    eps = 1 / a_ if not isinstance(a_, int) else Fraction(1, a_)
    K = 2**9 * L_**2 * a_
    nu = eps / K
    h1 = 2**11 * w0_ * L_**2 / nu**2
    nstar = 16 * w0_ * h1 / nu
    hM = 8 * w0_ * nstar / nu
    gamma = 32 * K / nu
    return dict(eps=eps, K=K, nu=nu, h1=h1, nstar=nstar, hM=hM, gamma=gamma)


d = dense_defs(w0, L, a)
closed = dict(nu=1 / (2**9 * L**2 * a**2), h1=2**29 * w0 * L**6 * a**4, nstar=2**42 * w0**2 * L**8 * a**6,
              hM=2**54 * w0**3 * L**10 * a**8, gamma=2**23 * L**4 * a**3)
for key, cf in closed.items():
    report("closed form of %s (eq:dense-params/eq:gamma)" % key, sp.simplify(d[key] - cf) == 0, str(cf))

# ---------------------------------------------------------------------------
print("\n-- sec_gdl.params (lines 6114-6118)")
T = sp.symbols("T", positive=True)  # T = 1/theta, a positive integer
print("     a(theta) = max(4/theta, 2^11 w0 L) = max(4T, 2^11 w0 L): a maximum of two integers, hence an")
print("     integer, and >= 2^11 w0 L by definition of the maximum.")
nu_theta = closed["nu"]
inv_nu = sp.simplify(1 / nu_theta)
report("1/nu_theta = 2^9 L^2 a^2 (a polynomial with integer coefficients, positive for a, L >= 1)",
       sp.simplify(inv_nu - 2**9 * L**2 * a**2) == 0, str(inv_nu))

# ---------------------------------------------------------------------------
print("\n-- eq:gdl-params (6120-6124) and the facts after it (6125)")
nA = 2**117 * w0**2 * L**22 * a**14
hA = 2**151 * w0**3 * L**28 * a**18
report("n_A, h_A are monomials with positive integer coefficients (positive integers for integers >= 1)",
       all(c > 0 and c.is_integer for c in sp.Poly(nA, w0, L, a).coeffs() + sp.Poly(hA, w0, L, a).coeffs()))
ok, det = on_range(hA - nA)
report("h_A >= n_A on w0>=1, L>=3, a>=2^11 w0 L", ok, det)
report("h_A / n_A = 2^34 w0 L^6 a^4", sp.simplify(hA / nA - 2**34 * w0 * L**6 * a**4) == 0)
# the facts also hold under the weaker range w0, L, a >= 1 used by the paper at line 6190
ok, det = nonneg_coeffs(hA - nA, {w0: 1 + x, L: 1 + y, a: 1 + z})
report("h_A >= n_A already for w0, L, a >= 1 (the paper's argument 'as w0, L, a >= 1', line 6190)", ok, det)

# ---------------------------------------------------------------------------
print("\n-- verification of eq:gdl-ineq (lines 6188-6199), step by step")
ok, det = on_range(L**2 * a**2 - w0 * L)
report("line 6191: L^2 a^2 >= w0 L (from a >= 2^11 w0 L >= w0 and L, a >= 1)", ok, det)
four_over_nu = sp.simplify(4 / nu_theta)
report("line 6192: 4/nu_theta = 2^11 L^2 a^2", sp.simplify(four_over_nu - 2**11 * L**2 * a**2) == 0)
ok, det = on_range(2**11 * L**2 * a**2 - 2**11 * w0 * L)
report("line 6192: 2^11 L^2 a^2 >= 2^11 w0 L, hence a(nu_theta) = max(4/nu_theta, 2^11 w0 L) = 2^11 L^2 a^2",
       ok, det)
a_nu = 2**11 * L**2 * a**2
d_nu = dense_defs(w0, L, a_nu)  # parameters at density nu_theta, from the DEFINITIONS
report("1/nu(nu_theta) = 2^9 L^2 a(nu_theta)^2 = 2^31 L^6 a^4 (so the parameters at nu_theta are defined)",
       sp.simplify(1 / d_nu["nu"] - 2**31 * L**6 * a**4) == 0)
lhs1 = sp.simplify(d_nu["nstar"] / nu_theta)
report("line 6195: n_*(nu_theta)/nu_theta = 2^42 w0^2 L^8 (2^11 L^2 a^2)^6 * 2^9 L^2 a^2",
       sp.simplify(lhs1 - 2**42 * w0**2 * L**8 * (2**11 * L**2 * a**2)**6 * 2**9 * L**2 * a**2) == 0)
report("line 6195: ... = n_A = 2^117 w0^2 L^22 a^14   (42+66+9=117, 8+12+2=22, 12+2=14)",
       sp.simplify(lhs1 - nA) == 0 and 42 + 6 * 11 + 9 == 117 and 8 + 12 + 2 == 22 and 12 + 2 == 14)
lhs2 = sp.simplify(d_nu["hM"] / nu_theta)
report("line 6196: h_M(nu_theta)/nu_theta = 2^54 w0^3 L^10 (2^11 L^2 a^2)^8 * 2^9 L^2 a^2",
       sp.simplify(lhs2 - 2**54 * w0**3 * L**10 * (2**11 * L**2 * a**2)**8 * 2**9 * L**2 * a**2) == 0)
report("line 6196: ... = h_A = 2^151 w0^3 L^28 a^18  (54+88+9=151, 10+16+2=28, 16+2=18)",
       sp.simplify(lhs2 - hA) == 0 and 54 + 8 * 11 + 9 == 151 and 10 + 16 + 2 == 28 and 16 + 2 == 18)
nstar_theta = closed["nstar"]
ok, det = on_range(nA - nstar_theta)
report("line 6198: n_*(theta) = 2^42 w0^2 L^8 a^6 <= n_A on the whole range", ok, det)
report("        ratio n_A / n_*(theta) = 2^75 L^14 a^8",
       sp.simplify(nA / nstar_theta - 2**75 * L**14 * a**8) == 0)
q = sp.simplify(8 * w0 * nA / nu_theta)
report("line 6198: 8 w0 n_A / nu_theta = 2^129 w0^3 L^24 a^16", sp.simplify(q - 2**129 * w0**3 * L**24 * a**16) == 0)
ok, det = on_range(hA - q)
report("line 6198: 8 w0 n_A / nu_theta <= h_A on the whole range (ratio 2^22 L^4 a^2)",
       ok and sp.simplify(hA / q - 2**22 * L**4 * a**2) == 0, det)

print("\n-- eq:gdl-ineq (lines 6126-6131) as stated")
report("n_A >= n_*(theta)", on_range(nA - nstar_theta)[0])
report("nu_theta n_A = n_*(nu_theta)", sp.simplify(nu_theta * nA - d_nu["nstar"]) == 0)
report("h_A >= 8 w0 n_A / nu_theta", on_range(hA - 8 * w0 * nA / nu_theta)[0])
report("nu_theta h_A = h_M(nu_theta)", sp.simplify(nu_theta * hA - d_nu["hM"]) == 0)

# ---------------------------------------------------------------------------
print("\n-- uses of eq:gdl-ineq in the proof of thm:gdl")
print("     case 1 (line 6160): thm:density at (w0, L, theta) with xi = 0, r = n_A, h = |V| >= h_A.")
print("     (G4) asks r >= n_*(theta) and h >= 8 (w0 r + 0 (K+1)) / nu(theta), nu(theta) = nu_theta.")
report("(G4) holds: n_A >= n_*(theta), and h >= h_A >= 8 w0 n_A / nu_theta",
       on_range(nA - nstar_theta)[0] and on_range(hA - 8 * w0 * nA / nu_theta)[0])
print("     case 2 (lines 6173-6179): cor:acyclic at density nu_theta needs |T_c| >= n_*(nu_theta),")
print("     |V_c| >= h_M(nu_theta) and >= nu_theta |T_c||V_c| meeting pairs.  From nu r h < e <= r_c h_c,")
print("     r_c <= r = n_A and h_c <= h one gets r_c > nu r = n_*(nu) and h_c > nu h >= nu h_A = h_M(nu).")
# check the elementary implication on integers: e > nu r h, e <= r_c h_c, r_c <= r, h_c <= h imply r_c > nu r
ok = True
cnt = 0
for r_ in range(1, 9):
    for h_ in range(1, 9):
        for inv in range(1, 7):
            nu_ = Fraction(1, inv)
            for rc in range(1, r_ + 1):
                for hc in range(1, h_ + 1):
                    for e in range(0, rc * hc + 1):
                        if e > nu_ * r_ * h_:
                            cnt += 1
                            if not (rc > nu_ * r_ and hc > nu_ * h_ and Fraction(e, rc * hc) > nu_):
                                ok = False
report("brute force: nu r h < e <= r_c h_c, r_c <= r, h_c <= h  =>  r_c > nu r, h_c > nu h, e/(r_c h_c) > nu",
       ok, "%d integer configurations, r, h <= 8, 1/nu <= 6" % cnt)
report("1/nu_theta = 2^9 L^2 a^2 is an integer (cor:acyclic requires 1/delta integer at delta = nu_theta)",
       sp.Poly(2**9 * L**2 * a**2, L, a).coeffs()[0].is_integer)

# ---------------------------------------------------------------------------
print("\n-- exact evaluation from the definitions at sample points (both branches of the maximum)")
samples_w0 = [1, 2, 3, 4, 7, 40]
samples_L = [3, 4, 5, 9, 30]
samples_T = [1, 2, 3, 7, 4096, 4096 * 5, 2**20, 2**20 + 1, 2**30 + 7]
n_pts = 0
branch = {"a=4/theta": 0, "a=2^11 w0 L": 0, "tie": 0}
bad = []
for w0_, L_, T_ in itertools.product(samples_w0, samples_L, samples_T):
    theta = Fraction(1, T_)
    a_ = max(4 / theta, Fraction(2**11 * w0_ * L_))
    assert a_.denominator == 1
    a_ = int(a_)
    if 4 * T_ > 2**11 * w0_ * L_:
        branch["a=4/theta"] += 1
    elif 4 * T_ < 2**11 * w0_ * L_:
        branch["a=2^11 w0 L"] += 1
    else:
        branch["tie"] += 1
    dt = dense_defs(w0_, L_, a_)
    nu_t = dt["nu"]
    nA_ = 2**117 * w0_**2 * L_**22 * a_**14
    hA_ = 2**151 * w0_**3 * L_**28 * a_**18
    inv = 1 / nu_t
    a_nu_ = max(4 / nu_t, Fraction(2**11 * w0_ * L_))
    dn = dense_defs(w0_, L_, int(a_nu_))
    conds = [
        a_ >= 2**11 * w0_ * L_,
        inv.denominator == 1 and inv > 0,
        hA_ >= nA_ > 0,
        a_nu_ == 2**11 * L_**2 * a_**2,
        nA_ >= dt["nstar"],
        nu_t * nA_ == dn["nstar"],
        hA_ >= 8 * w0_ * nA_ / nu_t,
        nu_t * hA_ == dn["hM"],
        all(Fraction(v).denominator == 1 and v > 0 for v in (dt["K"], dt["h1"], dt["nstar"], dt["hM"], dt["gamma"])),
    ]
    n_pts += 1
    if not all(conds):
        bad.append((w0_, L_, T_, conds))
report("all facts of sec:gdl hold exactly at %d sample points" % n_pts, not bad,
       "branches: %s; failures: %s" % (branch, bad[:3]))

print("\n-- edge point w0 = 1, L = 3, theta = 1 (smallest admissible values)")
dt = dense_defs(1, 3, 6144)
print("     a = %d, 1/nu_theta = %s, log2 n_A = %.2f, log2 h_A = %.2f" % (
    6144, 1 / dt["nu"], sp.log(2**117 * 9**11 * 6144**14, 2).evalf(), sp.log(2**151 * 3**28 * 6144**18, 2).evalf()))
report("a(1) = max(4, 2^11*3) = 6144", max(4, 2**11 * 3) == 6144)

print()
if FAILS:
    print("RESULT: FAIL (%d): %s" % (len(FAILS), FAILS))
    sys.exit(1)
print("RESULT: PASS (all checks)")
