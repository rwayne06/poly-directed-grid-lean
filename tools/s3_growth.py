#!/usr/bin/env python3
"""lem:s3-growth (main.tex lines 9181-9299), fig:s3-growth (9189-9263), and the final step of the proof of
thm:s3-extraction (lines 9440-9453).

Part 1 (expectation identity, line 9293): for a set B of bijections X -> Y between p-sets,
with c = |B| and gamma uniform among the p! permutations of Y,
    E |gamma B  symdiff  B| = 2c(1 - c/p!),
which is >= c when c <= p!/2.  Checked exactly (rational arithmetic) for all B when p <= 3,
and for all B of size <= 3, their complements, and 3000 random B when p = 4; the
boundary c = p!/2 (equality) and the failure for c > p!/2 are recorded.

Part 2 (growth bound in an abstract model).  Fix p-sets in [N].  The interval F = [h+1,h']
is modelled by arbitrary sets R(Y,Z) of bijections Y -> Z ("realized in F").  Words are
composites of elements of R and inverses; L is the largest shortest-word length of a
permutation of a p-set (instances in which some permutation is not a word are discarded,
as the hypothesis fails).  The fibers B_Y = Phi_{g,h}(X,Y) are arbitrary sets with
|B_Y| >= a.  By lem:s3-join-pairings (ii), (iii), every fiber Phi_{g,h'}(X,Z) contains
    Phi'(X,Z) = B_Z  union  U_Y R(Y,Z) o B_Y,
and the proof uses only this; with b' = max_Z |Phi'(X,Z)| (<= b) the proof gives: if
b' <= p!/2 then b' >= a(1 + 1/(2L)), which implies the lemma.  We test this stronger form,
and the intermediate bounds |beta B_Y symdiff B_Z| <= 2(b'-a) (beta in R(Y,Z)) and
|f B_Y symdiff B_Z| <= 2 l (b'-a) for shortest words f of length l, on random and on
adversarial instances (B_Y unions of cosets of a subgroup of S_p, R close to invariant).

Part 3 (end of the proof of thm:s3-extraction): if A, B are sets of bijections U -> Y with
|A|, |B| > p!/2 they intersect, and the composite phi = omega o beta o tau o alpha o sigma.
"""
import itertools
import random
import sys
from fractions import Fraction
from math import factorial

SEED = 31337
rng = random.Random(SEED)
FAILS = []
COUNTS = {}


def report(name, ok, detail=""):
    print(("PASS" if ok else "FAIL") + "  " + name + (("  [" + detail + "]") if detail else ""))
    if not ok:
        FAILS.append(name)


def tally(key, ok):
    c = COUNTS.setdefault(key, [0, 0])
    c[0 if ok else 1] += 1


def bij(X, Y):
    return [tuple(zip(X, img)) for img in itertools.permutations(Y)]


def comp(g, f):
    gd = dict(g)
    return tuple((x, gd[y]) for (x, y) in f)


def inv(f):
    return tuple(sorted((y, x) for (x, y) in f))


def norm(f):
    return tuple(sorted(f))


# ------------------------------------------------------------------ part 1
print("lem:s3-growth (seed %d)" % SEED)
ok_id = True
ok_ge = True
ok_eq = True
ok_fail = True
ncount = 0
for p in range(1, 5):
    X = tuple(range(1, p + 1))
    Y = tuple(range(p + 1, 2 * p + 1))
    allb = [norm(f) for f in bij(X, Y)]
    perms = [norm(g) for g in bij(Y, Y)]
    n = factorial(p)
    if p <= 3:
        subsets = [set(S) for r in range(0, n + 1) for S in itertools.combinations(allb, r)]
    else:
        subsets = [set(S) for r in range(0, 4) for S in itertools.combinations(allb, r)]
        subsets += [set(allb) - S for S in subsets]
        subsets += [set(rng.sample(allb, rng.randint(0, n))) for _ in range(3000)]
    for B in subsets:
        c = len(B)
        tot = 0
        for g in perms:
            gB = {norm(comp(g, f)) for f in B}
            tot += len(gB ^ B)
        E = Fraction(tot, n)
        ncount += 1
        ok_id &= E == 2 * c * (1 - Fraction(c, n))
        if 2 * c <= n:
            ok_ge &= E >= c
        if 2 * c == n:
            ok_eq &= E == c
        if 2 * c > n:
            ok_fail &= E < c
report("line 9293: E|gamma B symdiff B| = 2c(1 - c/p!) exactly (p <= 3 all B; p = 4 sampled)", ok_id,
       "%d sets B" % ncount)
report("line 9293: E >= c whenever c <= p!/2", ok_ge)
report("boundary c = p!/2: E = c exactly (equality case)", ok_eq)
report("hypothesis b <= p!/2 is needed for this step: E < c whenever c > p!/2", ok_fail)

# symmetric difference facts used in the proof
okt = True
for t in range(2000):
    U = list(range(12))
    A1, A2, A3 = (set(rng.sample(U, rng.randint(0, 12))) for _ in range(3))
    okt &= len(A1 ^ A3) <= len(A1 ^ A2) + len(A2 ^ A3)
    perm = U[:]
    rng.shuffle(perm)
    okt &= len({perm[x] for x in A1} ^ {perm[x] for x in A2}) == len(A1 ^ A2)
    # union of two sets of size >= a inside a set of size <= b differ in <= 2(b-a)
    b_ = rng.randint(0, 12)
    S = set(rng.sample(U, b_))
    if S:
        P = set(rng.sample(sorted(S), rng.randint(0, len(S))))
        Q = set(rng.sample(sorted(S), rng.randint(0, len(S))))
        a_ = min(len(P), len(Q))
        okt &= len(P ^ Q) <= 2 * (len(S) - a_)
report("symmetric difference: triangle inequality, invariance under bijections, |P symdiff Q| <= 2(b-a) for "
       "P, Q in a set of size b with |P|,|Q| >= a", okt)


# ------------------------------------------------------------------ part 2
def word_lengths(R, psets, p):
    """Shortest word lengths from id_X for every p-set X; R: dict (Y,Z) -> set of bijections."""
    letters = {}
    for (Y, Z), S in R.items():
        for f in S:
            letters.setdefault(Y, set()).add(f)
            letters.setdefault(Z, set()).add(inv(f))
    out = {}
    for X in psets:
        start = tuple((x, x) for x in X)
        dist = {start: 0}
        fr = [start]
        while fr:
            nx = []
            for st in fr:
                Z = tuple(sorted(y for _, y in st))
                for ell in letters.get(Z, ()):
                    ns = norm(comp(ell, st))
                    ns = tuple(sorted(ns))
                    if ns not in dist:
                        dist[ns] = dist[st] + 1
                        nx.append(ns)
            fr = nx
        out[X] = dist
    return out


def subgroup_cosets(p):
    """Some subgroups of S_p as sets of patterns (tuples)."""
    idt = tuple(range(1, p + 1))
    res = [{idt}]
    if p >= 2:
        sw = list(idt)
        sw[0], sw[1] = sw[1], sw[0]
        res.append({idt, tuple(sw)})
    if p >= 3:
        cyc = tuple(list(range(2, p + 1)) + [1])
        G = {idt}
        x = idt
        for _ in range(p):
            x = tuple(cyc[c - 1] for c in x)
            G.add(x)
        res.append(G)
    return res


def pattern(f):
    xs = sorted(x for x, _ in f)
    d = dict(f)
    ys = sorted(d.values())
    return tuple(ys.index(d[x]) + 1 for x in xs)


def instance(N, p, mode):
    labs = list(range(1, N + 1))
    psets = list(itertools.combinations(labs, p))
    X = rng.choice(psets)
    R = {}
    if mode == "random":
        dens = rng.choice([0.05, 0.1, 0.2, 0.35])
        for Y in psets:
            for Z in psets:
                S = {norm(f) for f in bij(Y, Z) if rng.random() < dens}
                if S:
                    R[(Y, Z)] = S
        B = {}
        for Y in psets:
            k = rng.randint(1, max(1, factorial(p) // 2))
            B[Y] = set(rng.sample([norm(f) for f in bij(X, Y)], k))
    else:
        # adversarial: B_Y = bijections with pattern in a subgroup H (natural orders); R mostly
        # pattern-preserving (pattern in H), plus few generators outside H so that all permutations are words
        H = rng.choice(subgroup_cosets(p))
        B = {Y: {norm(f) for f in bij(X, Y) if pattern(f) in H} for Y in psets}
        for Y in psets:
            for Z in psets:
                S = {norm(f) for f in bij(Y, Z) if pattern(f) in H and rng.random() < 0.5}
                if S:
                    R[(Y, Z)] = S
        extra = rng.randint(1, 3)
        for _ in range(extra):
            Y = rng.choice(psets)
            Z = rng.choice(psets)
            f = norm(rng.choice(bij(Y, Z)))
            R.setdefault((Y, Z), set()).add(f)
        if p >= 2:
            # an adjacent transposition pattern somewhere, so that S_p is generated
            Y = rng.choice(psets)
            sw = list(Y)
            sw[0], sw[1] = sw[1], sw[0]
            R.setdefault((Y, Y), set()).add(norm(tuple(zip(Y, sw))))
            cyc = list(Y[1:]) + [Y[0]]
            R.setdefault((Y, Y), set()).add(norm(tuple(zip(Y, cyc))))
    return X, psets, R, B


def check_growth(N, p, mode):
    X, psets, R, B = instance(N, p, mode)
    dist = word_lengths(R, psets, p)
    Lst = 0
    for Y in psets:
        for img in itertools.permutations(Y):
            d = dist[Y].get(norm(tuple(zip(Y, img))))
            if d is None:
                return None
            Lst = max(Lst, d)
    Lst = max(Lst, 1)
    a = min(len(B[Y]) for Y in psets)
    Phi = {}
    for Z in psets:
        S = set(B[Z])
        for Y in psets:
            for beta in R.get((Y, Z), ()):
                for f in B[Y]:
                    S.add(norm(comp(beta, f)))
        Phi[Z] = S
    bp = max(len(S) for S in Phi.values())
    Delta = bp - a
    ok_step = True
    for (Y, Z), S in R.items():
        for beta in S:
            bB = {norm(comp(beta, f)) for f in B[Y]}
            ok_step &= len(bB ^ B[Z]) <= 2 * Delta
            binv = inv(beta)
            bB2 = {norm(comp(binv, f)) for f in B[Z]}
            ok_step &= len(bB2 ^ B[Y]) <= 2 * Delta
    tally("|beta B_Y symdiff B_Z| <= 2(b'-a) for beta realized in F and for its inverse", ok_step)
    ok_word = True
    for Y in psets:
        for f, l in dist[Y].items():
            Z = tuple(sorted(y for _, y in f))
            fB = {norm(comp(f, g)) for g in B[Y]}
            ok_word &= len(fB ^ B[Z]) <= 2 * l * Delta
    tally("|f B_Y symdiff B_Z| <= 2 l (b'-a) for every word f of length l", ok_word)
    nonvac = 2 * bp <= factorial(p)
    ok = (not nonvac) or Fraction(bp) >= Fraction(a) * (1 + Fraction(1, 2 * Lst))
    tally("lem:s3-growth (stronger form with b'): b' <= p!/2 implies b' >= a(1+1/(2L)) [%s]" % mode, ok)
    if nonvac:
        tally("non-vacuous instances (b' <= p!/2) [%s]" % mode, ok)
        return Fraction(bp, a) / (1 + Fraction(1, 2 * Lst))
    return Fraction(10**9)


worst = {}
for (N, p, trials) in [(3, 2, 400), (4, 2, 400), (4, 3, 300), (5, 3, 150), (4, 4, 40), (5, 4, 15)]:
    for mode in ("random", "adversarial"):
        for _ in range(trials):
            r = check_growth(N, p, mode)
            if r is not None:
                key = (N, p, mode)
                worst[key] = min(worst.get(key, Fraction(10**9)), r)
for key, (good, bad) in COUNTS.items():
    report(key, bad == 0, "%d instances, %d failures" % (good + bad, bad))
for key, r in sorted(worst.items()):
    if r < 10**9:
        print("INFO  N=%d p=%d %s: smallest observed (b'/a)/(1+1/(2L)) over non-vacuous instances = %.4f"
              % (key[0], key[1], key[2], float(r)))

# exhaustive single-p-set case N = p = 3, and local search for N = p = 4: here X = Y = [p],
# Phi'(X,X) = B union R B, a = |B|
def growth_single(p, R, B, L):
    bp = len(B | {norm(comp(r, f)) for r in R for f in B})
    return bp, len(B)


def gen_closure(R, p):
    X = tuple(range(1, p + 1))
    letters = set(R) | {inv(r) for r in R}
    start = tuple((x, x) for x in X)
    dist = {start: 0}
    fr = [start]
    while fr:
        nx = []
        for st in fr:
            for ell in letters:
                ns = norm(comp(ell, st))
                if ns not in dist:
                    dist[ns] = dist[st] + 1
                    nx.append(ns)
        fr = nx
    return dist


ok_ex = True
nonvac = 0
minratio = None
p = 3
Xp = tuple(range(1, p + 1))
S3 = [norm(f) for f in bij(Xp, Xp)]
for rmask in range(1, 1 << 6):
    R = [S3[t] for t in range(6) if rmask >> t & 1]
    dist = gen_closure(R, p)
    if len(dist) < 6:
        continue
    L = max(max(dist.values()), 1)
    for bmask in range(1, 1 << 6):
        B = {S3[t] for t in range(6) if bmask >> t & 1}
        bp, a = growth_single(p, R, B, L)
        if 2 * bp <= 6:
            nonvac += 1
            ok_ex &= Fraction(bp) >= Fraction(a) * (1 + Fraction(1, 2 * L))
            rt = Fraction(bp, a) / (1 + Fraction(1, 2 * L))
            minratio = rt if minratio is None else min(minratio, rt)
report("lem:s3-growth exhaustive for N = p = 3: all generating R in S_3, all B: b' <= 3 implies "
       "b' >= a(1+1/(2L))", ok_ex, "%d non-vacuous pairs, smallest ratio %.4f" % (nonvac, float(minratio)))

p = 4
Xp = tuple(range(1, p + 1))
S4 = [norm(f) for f in bij(Xp, Xp)]
ok_ls = True
best = None
for t in range(120):
    while True:
        R = rng.sample(S4, rng.randint(1, 3))
        dist = gen_closure(R, p)
        if len(dist) == 24:
            break
    L = max(dist.values())
    B = set(rng.sample(S4, rng.randint(1, 12)))
    for it in range(300):
        bp, a = growth_single(p, R, B, L)
        cur = Fraction(bp, a) if 2 * bp <= 24 else Fraction(10**6)
        # try flipping one element
        cand = set(B)
        x = rng.choice(S4)
        if x in cand and len(cand) > 1:
            cand.remove(x)
        else:
            cand.add(x)
        bp2, a2 = growth_single(p, R, cand, L)
        new = Fraction(bp2, a2) if 2 * bp2 <= 24 else Fraction(10**6)
        if new <= cur:
            B = cand
    bp, a = growth_single(p, R, B, L)
    if 2 * bp <= 24:
        ok_ls &= Fraction(bp) >= Fraction(a) * (1 + Fraction(1, 2 * L))
        rt = Fraction(bp, a) / (1 + Fraction(1, 2 * L))
        best = rt if best is None else min(best, rt)
report("lem:s3-growth, N = p = 4, local search for B minimizing b'/a (120 generating sets R)", ok_ls,
       "smallest (b'/a)/(1+1/(2L)) = %.4f" % float(best) if best is not None else "no non-vacuous case")

# ------------------------------------------------------------------ part 3
okI = True
for p in range(1, 4):
    n = factorial(p)
    U = tuple(range(1, p + 1))
    Yv = tuple(range(p + 1, 2 * p + 1))
    allb = [norm(f) for f in bij(U, Yv)]
    for A in itertools.combinations(allb, n // 2 + 1):
        for Bs in itertools.combinations(allb, n // 2 + 1):
            okI &= bool(set(A) & set(Bs))
report("thm:s3-extraction final step: two families of > p!/2 bijections U_2 -> Y intersect (p <= 3, all "
       "families of size floor(p!/2)+1)", okI)
okC = True
for t in range(300):
    p = rng.randint(1, 4)
    N = rng.randint(p, 7)
    labs = list(range(1, N + 1))
    Xs, U1, V1, U2, V2, Ys = (tuple(sorted(rng.sample(labs, p))) for _ in range(6))
    sigma = norm(tuple(zip(Xs, rng.sample(U1, p))))
    tau = norm(tuple(zip(V1, rng.sample(U2, p))))
    omega = norm(tuple(zip(V2, rng.sample(Ys, p))))
    allA = [norm(f) for f in bij(U1, V1)]
    allB = [norm(f) for f in bij(U2, V2)]
    n = factorial(p)
    A = rng.sample(allA, n // 2 + 1)
    Bf = rng.sample(allB, n // 2 + 1)
    phi = norm(tuple(zip(Xs, rng.sample(Ys, p))))
    fam1 = {norm(comp(phi, inv(comp(tau, comp(al, sigma))))): al for al in A}
    fam2 = {norm(comp(omega, be)): be for be in Bf}
    common = set(fam1) & set(fam2)
    okC &= bool(common)
    if common:
        c0 = next(iter(common))
        al, be = fam1[c0], fam2[c0]
        okC &= norm(comp(omega, comp(be, comp(tau, comp(al, sigma))))) == phi
report("thm:s3-extraction: phi = omega o beta o tau o alpha o sigma for some alpha in A, beta in B "
       "(300 random instances, p <= 4)", okC)

print()
if FAILS:
    print("RESULT: FAIL (%d): %s" % (len(FAILS), "; ".join(FAILS)))
    sys.exit(1)
print("RESULT: all checks PASS")
