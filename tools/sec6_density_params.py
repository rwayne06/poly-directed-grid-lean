#!/usr/bin/env python3
"""Parameter arithmetic of Section 6 (the density theorem) of paper/main.tex.

Checked claims (line numbers of paper/main.tex):
  eq:dense-params (4831-4838), eq:gamma (4839-4842) and the closed forms (4843);
  sec_density.a_integer (4845), sec_density.params_pos_int (4846),
  sec_density.params_poly (4847), sec_density.eps_le_delta (4848),
  sec_density.eps_le_rho (4849), sec_density.K_eps_nu (4850), eq:nstar (4851-4854),
  sec_density.params_at / params_at_facts (4856-4860), and w_0 L rho = 1/8 (used at 5135).

Method.
  1. Symbolic (sympy): the parameters are built from their FIRST forms (nu = eps/K,
     h_1 = 2^11 w_0 L^2/nu^2, ...) and compared with the closed forms as rational functions.
  2. Inequalities over the whole stated range, by positivity certificates: the variables are
     written as w_0 = 1 + W, L = 3 + Lp, 1/delta = N = 1 + Np, and a = 2^11 w_0 L + A or
     a = 4N + A (A >= 0), or by an exact case split of the maximum; the difference of the two
     sides is written as num/den, and every coefficient of num and of den must be >= 0
     (den with a positive constant term, num with a positive constant term for a strict
     inequality).  This proves the inequality for all real values of the new variables >= 0,
     hence on the whole stated range.
  3. Exact rational evaluation (fractions.Fraction) on a grid of inputs that includes the
     boundary cases w_0 = 1, L = 3, delta = 1 and the switch of the maximum defining a
     (4/delta = 2^11 w_0 L and its neighbours).
  4. Boundary of the hypothesis "1/delta is an integer": an input that violates it, to show the
     integrality claim depends on it (expected: integrality fails there; this is not a test of
     the paper's claim, which assumes the hypothesis).
Exit status: nonzero iff some check FAILs.
"""
import sys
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
    """Positivity certificate on the nonnegative orthant of newvars (see the module docstring).
    Returns (ok, message)."""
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
        if strict:
            return False, "difference is identically zero (strict inequality fails)"
        return True, "difference is identically 0"
    if strict and nconst <= 0:
        return False, "numerator has no positive constant term (strictness not certified)"
    return True, f"numerator: {len(num.terms())} monomials, all coefficients >= 0" + (
        f", constant term {nconst} > 0" if strict else "")


def check_cert(label, expr, newvars, strict=False):
    ok, msg = certificate(expr, newvars, strict)
    report(ok, label, msg)


# --------------------------------------------------------------------------------------------
print("=" * 100)
print("Section 6 parameters: eq:dense-params (4831-4838), eq:gamma (4839-4842), facts 4843-4860")
print("=" * 100)

w0, L, a, N = sp.symbols("w0 L a N", positive=True)
two = sp.Integer(2)


def first_forms(w0, L, a):
    """eq:dense-params and eq:gamma, built from the first form of each definition."""
    eps = 1 / a
    rho = 1 / (8 * w0 * L)
    K = two**9 * L**2 * a
    nu = eps / K
    h1 = two**11 * w0 * L**2 / nu**2
    nstar = 16 * w0 * h1 / nu
    hM = 8 * w0 * nstar / nu
    gamma = 32 * K / nu
    return dict(eps=eps, rho=rho, K=K, nu=nu, h1=h1, nstar=nstar, hM=hM, gamma=gamma)


P = first_forms(w0, L, a)
closed = {
    "nu": 1 / (two**9 * L**2 * a**2),
    "h1": two**29 * w0 * L**6 * a**4,
    "nstar": two**42 * w0**2 * L**8 * a**6,
    "hM": two**54 * w0**3 * L**10 * a**8,
    "gamma": two**23 * L**4 * a**3,
}
lines = {"nu": "4835", "h1": "4835", "nstar": "4836", "hM": "4836", "gamma": "4841"}

print("\n-- 1. closed forms (eq_dense_params.closed_forms, eq:gamma) --")
for k, v in closed.items():
    d = sp.simplify(P[k] - v)
    report(d == 0, f"closed form of {k} (line {lines[k]}): first form == closed form",
           f"first form simplifies to {sp.simplify(P[k])}")
d = sp.simplify(1 / P["nu"] - P["K"] / P["eps"])
d2 = sp.simplify(P["K"] / P["eps"] - two**9 * L**2 * a**2)
report(d == 0 and d2 == 0, "line 4843: 1/nu = K/eps = 2^9 L^2 a^2")

print("\n-- 2. K eps = 2^9 L^2 and K nu = eps (sec_density.K_eps_nu, line 4850) --")
report(sp.simplify(P["K"] * P["eps"] - two**9 * L**2) == 0, "K*eps = 2^9 L^2 (line 4850)")
report(sp.simplify(P["K"] * P["nu"] - P["eps"]) == 0, "K*nu = eps (line 4850)")
report(sp.simplify(w0 * L * P["rho"] - sp.Rational(1, 8)) == 0,
       "w_0 L rho = 1/8 (used in (D3), line 5135)")
report(sp.simplify(P["nstar"] - (16 * w0 / P["nu"]) * P["h1"]) == 0,
       "n_* = (16 w_0/nu) h_1 (line 4851)")
# the display in the levels step, line 5115-5117: 1024 w0 L^2/nu^2 = h_1/2
report(sp.simplify(1024 * w0 * L**2 / P["nu"]**2 - P["h1"] / 2) == 0,
       "1024 w_0 L^2/nu^2 = h_1/2 (line 5116, uses the first form of h_1)")

print("\n-- 3. integrality and positivity (sec_density.a_integer 4845, params_pos_int 4846) --")
# The closed forms of K, 1/nu, h_1, n_*, h_M, gamma are monomials with positive integer
# coefficients in w0, L, a: positive integers whenever w0, L, a are positive integers.
for name, expr in [("K", P["K"]), ("1/nu", 1 / closed["nu"]), ("h1", closed["h1"]),
                   ("nstar", closed["nstar"]), ("hM", closed["hM"]),
                   ("gamma", closed["gamma"])]:
    pol = sp.Poly(sp.expand(expr), w0, L, a, domain="ZZ")
    ok = all(c > 0 for c in pol.coeffs()) and len(pol.terms()) == 1
    report(ok, f"{name} is a monomial in (w0,L,a) with positive integer coefficient (line 4846)",
           f"{pol.as_expr()}")
# a = max(4N, 2^11 w0 L): both arguments are integers when N, w0, L are integers.
# a = max(4N, 2^11 w0 L): both arguments are integer polynomials in (N, w0, L).
okI = all(sp.Poly(e, N, w0, L, domain="ZZ").coeffs() for e in [4 * N, two**11 * w0 * L])
report(okI, "4/delta = 4N and 2^11 w0 L are integer polynomials in (N, w0, L), so a = max of "
       "two integers when 1/delta = N is an integer (line 4845)")
# 0 < nu <= 1: 1/nu - 1 >= 0 with L = 3 + Lp, a = 2^11 w0 L + A, w0 = 1 + W
W, Lp, A, Np = sp.symbols("W Lp A Np", nonnegative=True)
sub_aw = {w0: 1 + W, L: 3 + Lp}
a_low = two**11 * (1 + W) * (3 + Lp) + A          # a >= 2^11 w0 L
check_cert("1/nu >= 1, i.e. 0 < nu <= 1 (line 4846), over w0>=1, L>=3, a>=2^11 w0 L",
           (1 / closed["nu"] - 1).subs(a, a_low).subs(sub_aw), [W, Lp, A], strict=True)

print("\n-- 4. a >= 2^11 w0 L, a >= 4/delta, a <= 4/delta + 2^11 w0 L (lines 4845, 4847, 4848) --")
# exact case split of the maximum: case I a = 4N with 4N >= 2^11 w0 L; case II a = 2^11 w0 L
# with 4N <= 2^11 w0 L.  Parametrize case I by N = 2^9 w0 L + t, case II by N = 2^9 w0 L/(1+t).
t = sp.symbols("t", nonnegative=True)
caseI = {a: 4 * (two**9 * w0 * L + t), N: two**9 * w0 * L + t}
caseII = {a: two**11 * w0 * L, N: two**9 * w0 * L / (1 + t)}
for cname, cs in [("case 4/delta >= 2^11 w0 L", caseI), ("case 4/delta <= 2^11 w0 L", caseII)]:
    for lab, e in [("a - 2^11 w0 L >= 0", a - two**11 * w0 * L),
                   ("a - 4/delta >= 0", a - 4 * N),
                   ("4/delta + 2^11 w0 L - a >= 0 (params_poly, line 4847)",
                    4 * N + two**11 * w0 * L - a)]:
        e2 = e.subs(cs).subs(sub_aw)
        check_cert(f"{lab} [{cname}]", e2, [W, Lp, t])
# polynomial bounds: each closed form is increasing in a (monomial with positive coefficient),
# so it is at most its value at a = 4N + 2^11 w0 L.  Report the explicit bounds and degrees.
print("   explicit polynomial bounds in (w0, L, N = 1/delta), from a <= 4N + 2^11 w0 L:")
abound = 4 * N + two**11 * w0 * L
for name, expr in [("K", P["K"]), ("1/nu", 1 / closed["nu"]), ("h1", closed["h1"]),
                   ("nstar", closed["nstar"]), ("hM", closed["hM"]),
                   ("gamma", closed["gamma"])]:
    da = sp.diff(expr, a)
    pol = sp.Poly(sp.expand(da), w0, L, a)
    ok = all(c > 0 for c in pol.coeffs())
    bound = expr.subs(a, abound)
    deg = sp.Poly(sp.expand(bound), w0, L, N).total_degree()
    report(ok, f"{name} <= {sp.factor(bound)} (d/da has positive coefficients)",
           f"bounding polynomial has total degree {deg} in (w0, L, 1/delta)")

print("\n-- 5. eps <= delta/4 (sec_density.eps_le_delta, line 4848) --")
eps = P["eps"]
check_cert("delta/4 - eps >= 0 for a = 4N + A, N = 1/delta >= 1",
           (1 / (4 * N) - eps).subs(a, 4 * N + A).subs(N, 1 + Np), [Np, A])

print("\n-- 6. 160 eps <= 160/(2^11 w0 L) <= 1/(8 w0 L) = rho (sec_density.eps_le_rho, 4849) --")
check_cert("160/(2^11 w0 L) - 160 eps >= 0 for a >= 2^11 w0 L",
           (160 / (two**11 * w0 * L) - 160 * eps).subs(a, a_low).subs(sub_aw), [W, Lp, A])
check_cert("1/(8 w0 L) - 160/(2^11 w0 L) > 0",
           (1 / (8 * w0 * L) - 160 / (two**11 * w0 * L)).subs(sub_aw), [W, Lp], strict=True)
report(sp.simplify(P["rho"] - 1 / (8 * w0 * L)) == 0, "rho = 1/(8 w0 L) (definition)")

print("\n-- 7. eq:nstar (lines 4851-4854): w0 <= K, 4 h_1 <= n_*, 4 w0 <= n_* --")
for lab, e in [("K - w0 >= 0", P["K"] - w0), ("n_* - 4 h_1 >= 0", closed["nstar"] - 4 * closed["h1"]),
               ("n_* - 4 w0 >= 0", closed["nstar"] - 4 * w0)]:
    check_cert(f"{lab} over w0>=1, L>=3, a>=2^11 w0 L", e.subs(a, a_low).subs(sub_aw), [W, Lp, A],
               strict=True)
# the margin used later: 16 w0/nu >= 16 since nu <= 1
check_cert("16 w0/nu - 4 >= 0 (the factor in n_* = (16 w0/nu) h_1)",
           (16 * w0 / closed["nu"] - 4).subs(a, a_low).subs(sub_aw), [W, Lp, A], strict=True)

print("\n-- 8. params_at (lines 4856-4860): same facts at (w', L, delta') --")
# All checks above are symbolic in w0, L, a; they hold verbatim with w' in place of w0 and
# delta' in place of delta, for every L >= 3 fixed by the context.  Additionally check that
# the parameters depend on (w', L, delta') only through the stated closed forms: n_*, h_M
# depend on w', gamma and 1/nu do not (except through a).
wp = sp.symbols("wp", positive=True)
Pp = first_forms(wp, L, a)
report(sp.simplify(Pp["gamma"] - two**23 * L**4 * a**3) == 0 and wp not in sp.simplify(Pp["gamma"]).free_symbols,
       "gamma(w', delta') = 2^23 L^4 a(w',delta')^3 depends on w' only through a (line 4858)")
report(sp.simplify(Pp["nstar"] - two**42 * wp**2 * L**8 * a**6) == 0,
       "n_*(w', delta') = 2^42 w'^2 L^8 a(w',delta')^6 (line 4858)")

print("\n-- 9. exact evaluation on a grid (Fractions), including the switch of the maximum --")
def exact_params(w0v, Lv, Nv):
    """eq:dense-params and eq:gamma evaluated exactly from the first forms, delta = 1/Nv."""
    delta = Fraction(1, Nv)
    a_v = max(Fraction(4) / delta, Fraction(2**11 * w0v * Lv))
    eps = 1 / a_v
    rho = Fraction(1, 8 * w0v * Lv)
    K = 2**9 * Lv**2 * a_v
    nu = eps / K
    h1 = 2**11 * w0v * Lv**2 / nu**2
    nstar = 16 * w0v * h1 / nu
    hM = 8 * w0v * nstar / nu
    gamma = 32 * K / nu
    return dict(delta=delta, a=a_v, eps=eps, rho=rho, K=K, nu=nu, h1=h1, nstar=nstar, hM=hM,
                gamma=gamma)


def is_pos_int(x):
    return x.denominator == 1 and x > 0


grid_fail = []
npoints = 0
for w0v in range(1, 9):
    for Lv in range(3, 13):
        s = 2**9 * w0v * Lv
        for Nv in sorted({1, 2, 3, 5, 8, 100, 1000, s - 1, s, s + 1, 7 * s + 3, 10**6}):
            if Nv < 1:
                continue
            npoints += 1
            q = exact_params(w0v, Lv, Nv)
            a_v = q["a"]
            conds = {
                "a integer": a_v.denominator == 1,
                "a >= 2^11 w0 L": a_v >= 2**11 * w0v * Lv,
                "a >= 4/delta": a_v >= 4 * Nv,
                "a <= 4/delta + 2^11 w0 L": a_v <= 4 * Nv + 2**11 * w0v * Lv,
                "closed nu": q["nu"] == Fraction(1, 2**9 * Lv**2) / a_v**2,
                "closed h1": q["h1"] == 2**29 * w0v * Lv**6 * a_v**4,
                "closed nstar": q["nstar"] == 2**42 * w0v**2 * Lv**8 * a_v**6,
                "closed hM": q["hM"] == 2**54 * w0v**3 * Lv**10 * a_v**8,
                "closed gamma": q["gamma"] == 2**23 * Lv**4 * a_v**3,
                "K,1/nu,h1,n*,hM,gamma positive integers": all(
                    is_pos_int(x) for x in [q["K"], 1 / q["nu"], q["h1"], q["nstar"], q["hM"], q["gamma"]]),
                "0 < nu <= 1": 0 < q["nu"] <= 1,
                "eps <= delta/4": q["eps"] <= q["delta"] / 4,
                "160 eps <= 160/(2^11 w0 L) <= rho": 160 * q["eps"] <= Fraction(160, 2**11 * w0v * Lv) <= q["rho"],
                "K eps = 2^9 L^2": q["K"] * q["eps"] == 2**9 * Lv**2,
                "K nu = eps": q["K"] * q["nu"] == q["eps"],
                "w0 <= K": w0v <= q["K"],
                "4 h1 <= n*": 4 * q["h1"] <= q["nstar"],
                "4 w0 <= n*": 4 * w0v <= q["nstar"],
                "w0 L rho = 1/8": w0v * Lv * q["rho"] == Fraction(1, 8),
            }
            for k, v in conds.items():
                if not v:
                    grid_fail.append((w0v, Lv, Nv, k))
report(not grid_fail, f"all 19 facts at {npoints} grid points (w0 in 1..8, L in 3..12, "
       "1/delta in {1,2,3,5,8,100,1000, 2^9 w0 L - 1, 2^9 w0 L, 2^9 w0 L + 1, 7*2^9 w0 L+3, 10^6})",
       f"failures: {grid_fail[:5]}" if grid_fail else "no failure")
q = exact_params(1, 3, 1)
print(f"   smallest case w0=1, L=3, delta=1: a={q['a']}, K={q['K']}, 1/nu={1/q['nu']}, "
      f"h1 ~ {float(q['h1']):.3e}, n_* ~ {float(q['nstar']):.3e}, h_M ~ {float(q['hM']):.3e}, "
      f"gamma ~ {float(q['gamma']):.3e}")

print("\n-- 10. boundary of the hypothesis '1/delta is an integer' (informational) --")
# w0 = 1, L = 3, so 2^11 w0 L = 6144.  delta = 3/4000 gives 4/delta = 16000/3 < 6144, so a is
# still an integer; delta = 3/40000 gives 4/delta = 160000/3 > 6144, a non-integer.
for dv in [Fraction(3, 4000), Fraction(3, 40000)]:
    a_v = max(4 / dv, Fraction(2**11 * 3))
    print(f"   delta = {dv} (1/delta not an integer): a = {a_v}, integer: {a_v.denominator == 1}"
          f"  -> integrality of a needs the hypothesis only when 4/delta > 2^11 w0 L")
print("[INFO] without '1/delta integer' a can be a non-integer (delta = 3/40000, w0=1, L=3); "
      "the paper assumes the hypothesis, so this is not a defect")

print("\n" + "=" * 100)
print(f"{NCHECK[0]} checks, {len(FAILS)} FAIL")
if FAILS:
    for f in FAILS:
        print("  FAIL:", f)
    sys.exit(1)
print("ALL PASS")
