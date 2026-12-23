#!/usr/bin/env python3
"""Pairing tables on explicit small digraphs (Section 13, main.tex lines 8177-8219, 8839-8985,
8991-8997, 9141-9171, 9181-9262).

We build explicit paths of well-linked sets S_1,...,S_m of width N in {2,3,4}:
every cluster is a small random digraph with interfaces A(S_i), B(S_i) such that
A(S_i) is well-linked to B(S_i) in S_i (checked over all subsets, def:linked) and
which has one-shift routing (def:s3-ordered (ii), checked over all order pairs);
the joining linkages are single arcs or paths with one inner vertex, with a random
pairing.  Then we follow def:s3-oneshift-refs literally: witnessing orders,
identity linkages L_i, reference paths R^1..R^N with a random labelling, local
orders, positions.  Fibers Phi_{g,h}(X,Y) (def:s3-pairing-table) are computed
  - directly, by exhaustive search for vertex-disjoint paths in the part D_{g,h},
    on all intervals with at most two clusters (three for N = 2), and
  - by composing the single-cluster fibers along the interval; the two agree on
    every interval where both are computed (this is the decomposition of a linkage
    of D_{g,h} at the joining paths, and the converse of lem:s3-join-pairings (ii)).
Checked claims:
  def:s3-ordered: C17 (identity required), C18 (identity pairs outside [c,d]),
    par:s3-reverse-orders (reversal preserves increasing linkage through rank p,
    and the failure of the same for one-shift routing), fig:s3-oneshift;
  def:s3-oneshift-refs and lines 8851-8857 (C004-C008);
  (OS) (lines 8866-8872); lem:s3-join-pairings (i)-(v);
  line 8925: "the inverse of a realized bijection need not be realized" (an example
    is searched for and printed);
  lem:s3-normalization (shortest word length of the increasing bijection <= 2p);
  def:s3-long-pair and lem:s3-short-words (when (F,j) has a long pair, every
    permutation of every p-set is a word of length <= 2p^3);
  lem:s3-growth on the real fibers: for g <= h < h', with L the largest shortest
    word length of a permutation of a p-set in [h+1,h'] (when all are words), and
    a = max_X min_Y |Phi_{g,h}(X,Y)|, b = largest rank-p fiber of [g,h']:
    b > p!/2 or b >= a(1 + 1/(2L)).
Usage: s3_pairing_digraphs.py [number of paths per width]  (deterministic seed).
"""
import itertools
import random
import sys
from fractions import Fraction
from math import factorial

SEED = 7351
random.seed(SEED)
NPATHS = int(sys.argv[1]) if len(sys.argv) > 1 else 300
FAILS = []
COUNTS = {}


def report(name, ok, detail=""):
    print(("PASS" if ok else "FAIL") + "  " + name + (("  [" + detail + "]") if detail else ""))
    if not ok:
        FAILS.append(name)


def tally(key, ok):
    c = COUNTS.setdefault(key, [0, 0])
    c[0 if ok else 1] += 1


# ---------------------------------------------------------------- digraph tools
def simple_paths(n, adj, s, t):
    """All simple paths from s to t, as (bitmask, vertex list)."""
    out = []
    stack = [(s, 1 << s, [s])]
    while stack:
        u, mask, path = stack.pop()
        if u == t:
            out.append((mask, path))
            continue
        for v in adj[u]:
            if not (mask >> v) & 1:
                stack.append((v, mask | (1 << v), path + [v]))
    return out


class PathCache:
    def __init__(self, n, arcs):
        self.n = n
        self.adj = [[] for _ in range(n)]
        for (u, v) in arcs:
            self.adj[u].append(v)
        self.cache = {}

    def paths(self, s, t):
        key = (s, t)
        if key not in self.cache:
            self.cache[key] = [m for (m, _) in simple_paths(self.n, self.adj, s, t)]
        return self.cache[key]


def linkable(pc, pairs):
    """Vertex-disjoint paths, one from s to t for each (s,t) in pairs."""
    if not pairs:
        return True
    ends = 0
    for (s, t) in pairs:
        ends |= (1 << s) | (1 << t)
    terms = [((1 << s) | (1 << t)) for (s, t) in pairs]
    if len(set(x for st in pairs for x in st)) != 2 * len(pairs):
        # repeated terminals: only possible if some s == t (trivial path) shared... reject
        return False
    order = sorted(range(len(pairs)), key=lambda i: len(pc.paths(*pairs[i])))

    def rec(idx, used):
        if idx == len(order):
            return True
        i = order[idx]
        s, t = pairs[i]
        forbid = used | (ends & ~terms[i])
        for m in pc.paths(s, t):
            if m & forbid:
                continue
            if rec(idx + 1, used | m):
                return True
        return False
    return rec(0, 0)


def well_linked(pc, A, B):
    for r in range(1, len(A) + 1):
        for As in itertools.combinations(A, r):
            for Bs in itertools.combinations(B, r):
                if not any(linkable(pc, list(zip(As, perm))) for perm in itertools.permutations(Bs)):
                    return False
    return True


def oneshift_matchings(N):
    """Index matchings (c,d) with identity pairs and at most one forward shift, increasing."""
    res = []
    for r in range(0, N + 1):
        for ids in itertools.combinations(range(N), r):
            res.append(tuple((e, e) for e in ids))
    for c in range(N):
        for d in range(c + 1, N):
            outside = [e for e in range(N) if e < c or e > d]
            for r in range(0, len(outside) + 1):
                for ids in itertools.combinations(outside, r):
                    res.append(tuple(sorted([(c, d)] + [(e, e) for e in ids])))
    return res


def increasing(m):
    return all((c1 < c2) == (d1 < d2) for (c1, d1) in m for (c2, d2) in m if (c1, d1) != (c2, d2)) and \
        len(set(c for c, _ in m)) == len(m) and len(set(d for _, d in m)) == len(m)


def has_oneshift(pc, Aord, Bord, N):
    for m in oneshift_matchings(N):
        if not linkable(pc, [(Aord[c], Bord[d]) for (c, d) in m]):
            return False
    return True


def incr_linkage_through(pc, Aord, Bord, p):
    N, Np = len(Aord), len(Bord)
    for r in range(0, p + 1):
        for cs in itertools.combinations(range(N), r):
            for ds in itertools.combinations(range(Np), r):
                if not linkable(pc, [(Aord[c], Bord[d]) for c, d in zip(cs, ds)]):
                    return False
    return True


# ---------------------------------------------------------------- cluster generation
def random_cluster(N, rng):
    t = rng.choice([0, 1, 1, 2, 2, 3]) if N <= 3 else rng.choice([0, 1, 2])
    n = 2 * N + t
    A = list(range(N))
    B = list(range(N, 2 * N))
    arcs = set()
    perm = list(range(N))
    rng.shuffle(perm)
    for c in range(N):
        arcs.add((A[c], B[perm[c]]))
    rho = rng.choice([0.06, 0.1, 0.14, 0.18, 0.25, 0.35])
    for u in range(n):
        for v in range(n):
            if u != v and rng.random() < rho:
                arcs.add((u, v))
    return n, A, B, sorted(arcs)


def make_cluster(N, rng, tries=4000):
    for _ in range(tries):
        n, A, B, arcs = random_cluster(N, rng)
        pc = PathCache(n, arcs)
        if not well_linked(pc, A, B):
            continue
        witnesses = []
        for Ao in itertools.permutations(A):
            for Bo in itertools.permutations(B):
                if has_oneshift(pc, Ao, Bo, N):
                    witnesses.append((Ao, Bo))
        if not witnesses:
            continue
        return dict(n=n, A=A, B=B, arcs=arcs, pc=pc, witnesses=witnesses)
    raise RuntimeError("no cluster found")


# ---------------------------------------------------------------- path of well-linked sets
class WLPath:
    def __init__(self, clusters, rng):
        self.N = N = len(clusters[0]["A"])
        self.m = m = len(clusters)
        self.clusters = clusters
        off = 0
        self.off = []
        arcs = []
        for C in clusters:
            self.off.append(off)
            arcs += [(u + off, v + off) for (u, v) in C["arcs"]]
            off += C["n"]
        # witnessing orders and identity linkages
        self.aord, self.bord, self.Lseg = [], [], []
        for i, C in enumerate(clusters):
            Ao, Bo = rng.choice(C["witnesses"])
            self.aord.append([x + self.off[i] for x in Ao])
            self.bord.append([x + self.off[i] for x in Bo])
            segs = self.identity_linkage(C, Ao, Bo, rng)
            self.Lseg.append([[x + self.off[i] for x in s] for s in segs])
        # joining linkages: random pairing, arc or path with one inner vertex
        self.join = []
        for i in range(m - 1):
            pi = list(range(N))
            rng.shuffle(pi)
            paths = []
            for c in range(N):
                b = self.clusters[i]["B"][c] + self.off[i]
                a = self.clusters[i + 1]["A"][pi[c]] + self.off[i + 1]
                if rng.random() < 0.5:
                    paths.append([b, a])
                    arcs.append((b, a))
                else:
                    x = off
                    off += 1
                    paths.append([b, x, a])
                    arcs += [(b, x), (x, a)]
            self.join.append(paths)
        self.nv = off
        self.arcs = arcs
        # references: start from the identity segments of S_1 and follow joining paths
        refs = []
        for c in range(N):
            seg = next(s for s in self.Lseg[0] if s[0] == self.aord[0][c])
            R = list(seg)
            for i in range(m - 1):
                jp = next(P for P in self.join[i] if P[0] == R[-1])
                seg = next(s for s in self.Lseg[i + 1] if s[0] == jp[-1])
                R += jp[1:-1] + seg
            refs.append(R)
        lab = list(range(1, N + 1))
        rng.shuffle(lab)
        self.ref = {lab[c]: refs[c] for c in range(N)}
        self.a = [{} for _ in range(m)]
        self.b = [{} for _ in range(m)]
        for lam, R in self.ref.items():
            for i in range(m):
                seg = next(s for s in self.Lseg[i] if s[0] in R)
                self.a[i][lam] = seg[0]
                self.b[i][lam] = seg[-1]
        self.pos = [{lam: self.aord[i].index(self.a[i][lam]) + 1 for lam in self.ref} for i in range(m)]
        self.order = [sorted(self.ref, key=lambda lam: self.pos[i][lam]) for i in range(m)]
        self.cpc = [C["pc"] for C in clusters]
        self.fib1 = [self.single_fibers(i) for i in range(m)]
        self.fibcache = {}

    @staticmethod
    def identity_linkage(C, Ao, Bo, rng):
        pc = C["pc"]
        pairs = list(zip(Ao, Bo))
        ends = 0
        for s, t in pairs:
            ends |= (1 << s) | (1 << t)
        sols = []

        def rec(i, used, chosen):
            if len(sols) > 50:
                return
            if i == len(pairs):
                sols.append(list(chosen))
                return
            s, t = pairs[i]
            forbid = used | (ends & ~((1 << s) | (1 << t)))
            for (msk, path) in simple_paths(pc.n, pc.adj, s, t):
                if msk & forbid:
                    continue
                chosen.append(path)
                rec(i + 1, used | msk, chosen)
                chosen.pop()
        rec(0, 0, [])
        return rng.choice(sols)

    def single_fibers(self, i):
        """Phi_{i,i}(X,Y) for all X,Y of equal size, as dict (X,Y) -> set of bijections."""
        N = self.N
        labs = sorted(self.ref)
        off = self.off[i]
        pc = self.cpc[i]
        res = {}
        for r in range(0, N + 1):
            for X in itertools.combinations(labs, r):
                for Y in itertools.combinations(labs, r):
                    S = set()
                    for img in itertools.permutations(Y):
                        pairs = [(self.a[i][x] - off, self.b[i][y] - off) for x, y in zip(X, img)]
                        if linkable(pc, pairs):
                            S.add(tuple(zip(X, img)))
                    res[(X, Y)] = S
        return res

    def fibers(self, g, h):
        """Phi_{g,h} (1-based cluster indices) by composition of single-cluster fibers."""
        key = (g, h)
        if key in self.fibcache:
            return self.fibcache[key]
        if g == h:
            res = self.fib1[g - 1]
        else:
            prev = self.fibers(g, h - 1)
            one = self.fib1[h - 1]
            res = {}
            for (X, Z), S1 in prev.items():
                for (Z2, Y), S2 in one.items():
                    if Z2 != Z or len(Y) != len(X):
                        continue
                    T = res.setdefault((X, Y), set())
                    for f in S1:
                        for gg in S2:
                            T.add(compose(gg, f))
            labs = sorted(self.ref)
            for r in range(0, self.N + 1):
                for X in itertools.combinations(labs, r):
                    for Y in itertools.combinations(labs, r):
                        res.setdefault((X, Y), set())
        self.fibcache[key] = res
        return res

    def part_cache(self, g, h):
        """PathCache of the part D_{g,h} (vertex ids of the whole union)."""
        verts = set()
        for i in range(g - 1, h):
            verts |= set(range(self.off[i], self.off[i] + self.clusters[i]["n"]))
        for i in range(g - 1, h - 1):
            for P in self.join[i]:
                verts |= set(P)
        arcs = [(u, v) for (u, v) in self.arcs if u in verts and v in verts]
        idx = {v: t for t, v in enumerate(sorted(verts))}
        pc = PathCache(len(idx), [(idx[u], idx[v]) for (u, v) in arcs])
        return pc, idx, verts, arcs


def compose(gmap, fmap):
    """g o f for bijections given as tuples of pairs."""
    gd = dict(gmap)
    return tuple(sorted((x, gd[y]) for (x, y) in fmap))


def inverse(fmap):
    return tuple(sorted((y, x) for (x, y) in fmap))


def ident(X):
    return tuple((x, x) for x in X)


# ---------------------------------------------------------------- checks
def check_definitions_ordered(rng):
    """C17, C18, fig:s3-oneshift, par:s3-reverse-orders on abstract index matchings."""
    ok17 = all(any(m == tuple((e, e) for e in range(N)) for m in oneshift_matchings(N)) for N in range(1, 8))
    report("C17 def_s3_ordered.identity_required: the full identity matching is one-shift (N<=7)", ok17)
    ok18 = True
    for N in range(1, 9):
        for c in range(N):
            for d in range(c + 1, N):
                for e in range(N):
                    m = ((c, d), (e, e))
                    if e in (c, d):
                        continue  # distinct entries forbid e = c and e = d
                    if increasing(m) != (e < c or e > d):
                        ok18 = False
                for e in (c, d):
                    m = [(c, d), (e, e)]
                    if len(set(x for x, _ in m)) == 2 and len(set(y for _, y in m)) == 2:
                        ok18 = False
    report("C18 def_s3_ordered.identity_outside_shift: with a forward shift (c,d), an identity pair "
           "(e,e) keeps the matching increasing iff e<c or e>d (N<=8)", ok18)
    m = ((1, 1), (2, 5), (6, 6))
    okf = increasing(m) and all(not increasing(m + ((e, e),)) for e in (3, 4)) and \
        sum(1 for (c, d) in m if c < d) == 1 and sum(1 for (c, d) in m if c == d) == 2
    report("C19 fig_s3_oneshift: {(a1,b1),(a2,b5),(a6,b6)} increasing, one forward shift, two identity pairs; "
           "adding (a3,b3) or (a4,b4) breaks monotonicity", okf)
    okrev = True
    for N in range(1, 7):
        for Np in range(1, 7):
            for r in range(0, min(N, Np) + 1):
                for cs in itertools.combinations(range(N), r):
                    for ds in itertools.permutations(range(Np), r):
                        mm = tuple(zip(cs, ds))
                        rev = tuple((N - 1 - c, Np - 1 - d) for (c, d) in mm)
                        if increasing(mm) != increasing(rev):
                            okrev = False
    report("C21 par_s3_reverse_orders: reversing both orders preserves 'increasing' (N,N'<=6, all matchings)", okrev)


def run_width(N, npaths, rng, pool_size):
    print("\n== width N = %d: cluster pool of %d clusters, %d paths ==" % (N, pool_size, npaths))
    pool = [make_cluster(N, rng) for _ in range(pool_size)]
    # reversal for one-shift routing: is it preserved?  (expected: not always)
    rev_os_fail = 0
    rev_incr_ok = True
    for C in pool:
        Ao, Bo = C["witnesses"][0]
        if not has_oneshift(C["pc"], tuple(reversed(Ao)), tuple(reversed(Bo)), N):
            rev_os_fail += 1
        for p in range(1, N + 1):
            if incr_linkage_through(C["pc"], Ao, Bo, p) != incr_linkage_through(
                    C["pc"], tuple(reversed(Ao)), tuple(reversed(Bo)), p):
                rev_incr_ok = False
    report("C21 N=%d: increasing linkage through rank p is invariant under reversing both orders (pool, all p)" % N,
           rev_incr_ok)
    print("INFO  N=%d: reversing both witnessing orders destroys one-shift routing in %d of %d pool clusters "
          "(the paragraph claims reversal only for increasing linkage)" % (N, rev_os_fail, len(pool)))

    inverse_example = None
    for t in range(npaths):
        m = rng.choice([2, 3, 4, 5, 6]) if N <= 3 else rng.choice([2, 3, 4])
        clusters = [rng.choice(pool) for _ in range(m)]
        W = WLPath(clusters, rng)
        labs = sorted(W.ref)
        # C004-C008: references
        okref = True
        allv = [v for R in W.ref.values() for v in R]
        okref &= len(allv) == len(set(allv))
        arcset = set(W.arcs)
        for R in W.ref.values():
            okref &= all((u, v) in arcset for u, v in zip(R, R[1:]))
        for i in range(m):
            okref &= sorted(W.a[i].values()) == sorted(x + W.off[i] for x in W.clusters[i]["A"])
            okref &= sorted(W.b[i].values()) == sorted(x + W.off[i] for x in W.clusters[i]["B"])
            for lam in labs:
                okref &= W.a[i][lam] == W.aord[i][W.pos[i][lam] - 1]
                okref &= W.b[i][lam] == W.bord[i][W.pos[i][lam] - 1]
            if i < m - 1:
                for lam in labs:
                    okref &= any(P[0] == W.b[i][lam] and P[-1] == W.a[i + 1][lam] for P in W.join[i])
        for g in range(1, m + 1):
            for h in range(g, m + 1):
                _, _, verts, _ = W.part_cache(g, h)
                for lam in labs:
                    R = W.ref[lam]
                    sub = R[R.index(W.a[g - 1][lam]):R.index(W.b[h - 1][lam]) + 1]
                    okref &= set(sub) <= verts
        tally("C004-C008 references: disjoint paths of D, a_i, b_i bijections, a_i(l)=a^i_pos, "
              "b_i(l)=b^i_pos, joining along P_i, R[a_g,b_h] in D_{g,h}", okref)
        # lem:s3-lift (i): every auxiliary digraph Gamma_i is strongly connected
        okG = True
        for i in range(m):
            refv = {}
            for lam in labs:
                seg = next(sg for sg in W.Lseg[i] if sg[0] == W.a[i][lam])
                for v in seg:
                    refv[v] = lam
            cv = set(range(W.off[i], W.off[i] + W.clusters[i]["n"]))
            adj = {}
            for (u, v) in W.arcs:
                if u in cv and v in cv:
                    adj.setdefault(u, []).append(v)
            gam = {lam: set() for lam in labs}
            for x, lam in refv.items():
                stack, seen = [x], {x}
                while stack:
                    z = stack.pop()
                    for y in adj.get(z, ()):
                        if y in refv:
                            if refv[y] != lam:
                                gam[lam].add(refv[y])
                        elif y not in seen:
                            seen.add(y)
                            stack.append(y)
            # strong connectivity: every label reaches every label
            for lam in labs:
                reach, st = {lam}, [lam]
                while st:
                    z = st.pop()
                    for y in gam[z]:
                        if y not in reach:
                            reach.add(y)
                            st.append(y)
                okG &= reach == set(labs)
        tally("lem:s3-lift (i): every auxiliary digraph Gamma_i (hops between references) is strongly connected", okG)
        # (OS)
        okos = True
        for i in range(m):
            F1 = W.fib1[i]
            for r in range(1, N + 1):
                for X in itertools.combinations(labs, r):
                    for x0 in X:
                        for y0 in labs:
                            if y0 in X and y0 != x0:
                                continue
                            if W.pos[i][x0] > W.pos[i][y0]:
                                continue
                            if not all(W.pos[i][x] < W.pos[i][x0] or W.pos[i][x] > W.pos[i][y0]
                                       for x in X if x != x0):
                                continue
                            Y = tuple(sorted([x for x in X if x != x0] + [y0]))
                            psi = tuple(sorted([(x, x) for x in X if x != x0] + [(x0, y0)]))
                            okos &= psi in F1[(X, Y)]
        tally("(OS) every bijection allowed by (OS) is in Phi_{i,i}", okos)
        # direct computation vs composition
        maxlen = 3 if N == 2 else 2
        okdir = True
        for g in range(1, m + 1):
            for h in range(g, min(m, g + maxlen - 1) + 1):
                if h == g:
                    continue
                pc, idx, _, _ = W.part_cache(g, h)
                comp = W.fibers(g, h)
                for r in range(1, N + 1):
                    for X in itertools.combinations(labs, r):
                        for Y in itertools.combinations(labs, r):
                            direct = set()
                            for img in itertools.permutations(Y):
                                pairs = [(idx[W.a[g - 1][x]], idx[W.b[h - 1][y]]) for x, y in zip(X, img)]
                                if linkable(pc, pairs):
                                    direct.add(tuple(zip(X, img)))
                            okdir &= direct == comp[(X, Y)]
        tally("fibers by disjoint-path search in D_{g,h} equal composed single-cluster fibers", okdir)
        # lem:s3-join-pairings
        ok1 = ok2 = ok3 = ok4 = ok5 = True
        for g in range(1, m + 1):
            for h in range(g, m + 1):
                Fg = W.fibers(g, h)
                for (X, Y), S in Fg.items():
                    r = len(X)
                    if X == Y:
                        ok1 &= ident(X) in S
                    ok5 &= 1 <= len(S) <= factorial(r)
                    for f in S:
                        for rr in range(0, r + 1):
                            for Xp in itertools.combinations(X, rr):
                                fr = tuple(pr for pr in f if pr[0] in Xp)
                                Yp = tuple(sorted(y for (_, y) in fr))
                                ok4 &= fr in Fg[(Xp, Yp)]
                    for gp in range(1, g + 1):
                        for hp in range(h, m + 1):
                            ok3 &= S <= W.fibers(gp, hp)[(X, Y)]
                for hp in range(h + 1, m + 1):
                    F2 = W.fibers(h + 1, hp)
                    F3 = W.fibers(g, hp)
                    for (X, Y), S in Fg.items():
                        for (Y2, Z), S2 in F2.items():
                            if Y2 != Y or len(Z) != len(X):
                                continue
                            for f in S:
                                for gg in S2:
                                    ok2 &= compose(gg, f) in F3[(X, Z)]
        tally("lem:s3-join-pairings (i) identity in Phi_{g,h}(X,X)", ok1)
        tally("lem:s3-join-pairings (ii) composition", ok2)
        tally("lem:s3-join-pairings (iii) extension of intervals", ok3)
        tally("lem:s3-join-pairings (iv) restriction", ok4)
        tally("lem:s3-join-pairings (v) 1 <= |Phi| <= r!", ok5)
        # inverse of a realized bijection need not be realized
        for g in range(1, m + 1):
            for h in range(g, m + 1):
                Fg = W.fibers(g, h)
                for (X, Y), S in Fg.items():
                    for f in S:
                        if inverse(f) not in Fg[(Y, X)]:
                            cand = (h - g, len(X), W.nv, t)
                            if inverse_example is None or cand < inverse_example[0]:
                                inverse_example = (cand, W, g, h, X, Y, f)
        # words
        for g in range(1, m + 1):
            for h in range(g, m + 1):
                for p in range(1, N + 1):
                    dist = word_lengths(W, g, h, p)
                    # lem:s3-normalization
                    for j in range(g, h + 1):
                        okn = True
                        for X in itertools.combinations(labs, p):
                            for Y in itertools.combinations(labs, p):
                                Xs = sorted(X, key=lambda l: W.pos[j - 1][l])
                                Ys = sorted(Y, key=lambda l: W.pos[j - 1][l])
                                f = tuple(sorted(zip(Xs, Ys)))
                                d = dist.get(X, {}).get(f)
                                okn &= d is not None and d <= 2 * p
                        tally("lem:s3-normalization: increasing bijection for <_j is a word of length <= 2p", okn)
                        if p >= 2:
                            lp = long_pairs(W, g, h, j, p)
                            if lp:
                                oks = True
                                for Y in itertools.combinations(labs, p):
                                    for img in itertools.permutations(Y):
                                        gam = tuple(zip(Y, img))
                                        d = dist.get(Y, {}).get(gam)
                                        oks &= d is not None and d <= 2 * p**3
                                tally("lem:s3-short-words: long pair => every permutation of every p-set is a word "
                                      "of length <= 2p^3 (p=%d)" % p, oks)
        # lem:s3-growth on the real fibers
        for g in range(1, m + 1):
            for h in range(g, m + 1):
                for hp in range(h + 1, m + 1):
                    for p in range(1, N + 1):
                        dist = word_lengths(W, h + 1, hp, p)
                        Lst = 0
                        allw = True
                        for Y in itertools.combinations(labs, p):
                            for img in itertools.permutations(Y):
                                d = dist.get(Y, {}).get(tuple(zip(Y, img)))
                                if d is None:
                                    allw = False
                                else:
                                    Lst = max(Lst, d)
                        if not allw:
                            continue
                        Lst = max(Lst, 1)
                        Fgh = W.fibers(g, h)
                        a = max(min(len(Fgh[(X, Y)]) for Y in itertools.combinations(labs, p))
                                for X in itertools.combinations(labs, p))
                        Fg2 = W.fibers(g, hp)
                        b = max(len(Fg2[(X, Y)]) for X in itertools.combinations(labs, p)
                                for Y in itertools.combinations(labs, p))
                        okg = (2 * b > factorial(p)) or (Fraction(b) >= Fraction(a) * (1 + Fraction(1, 2 * Lst)))
                        tally("lem:s3-growth on real fibers: b > p!/2 or b >= a(1+1/(2L)) (p=%d)" % p, okg)
                        if 2 * b <= factorial(p):
                            tally("lem:s3-growth non-vacuous cases (b <= p!/2) with p=%d" % p, okg)
    return inverse_example


def word_lengths(W, g, h, p):
    """Shortest word lengths in F=[g,h]: dict X -> {bijection X->Z : length}."""
    labs = sorted(W.ref)
    Fg = W.fibers(g, h)
    letters = {}
    for (X, Y), S in Fg.items():
        if len(X) != p:
            continue
        for f in S:
            letters.setdefault(X, set()).add(f)
            letters.setdefault(Y, set()).add(inverse(f))
    out = {}
    for X in itertools.combinations(labs, p):
        start = ident(X)
        dist = {start: 0}
        frontier = [start]
        while frontier:
            nxt = []
            for st in frontier:
                Z = tuple(sorted(y for (_, y) in st))
                for ell in letters.get(Z, ()):
                    ns = compose(ell, st)
                    if ns not in dist:
                        dist[ns] = dist[st] + 1
                        nxt.append(ns)
            frontier = nxt
        out[X] = dist
    return out


def long_pairs(W, g, h, j, p):
    N = W.N
    labs = sorted(W.ref)
    res = []
    for i in range(g, h + 1):
        o = W.order[i - 1]
        for c in range(N - 1):
            l1, l2 = o[c], o[c + 1]
            a1, a2 = sorted((W.pos[j - 1][l1], W.pos[j - 1][l2]))
            if p - 1 <= a1 <= a2 - 2 <= N - p:
                res.append((l1, l2, i))
    return res


def cluster_props(n, A, B, arcs):
    """(well-linked, witnesses of one-shift routing, inverse failure (X,Y,phi) in the cluster with the
    labelling by positions in the first witnessing order of A and the identity linkage)."""
    pc = PathCache(n, arcs)
    if not well_linked(pc, A, B):
        return None
    N = len(A)
    for Ao, Bo in itertools.product(itertools.permutations(A), itertools.permutations(B)):
        if not has_oneshift(pc, Ao, Bo, N):
            continue
        # label = position: a(l) = Ao[l-1], b(l) = Bo[l-1]
        for r in range(1, N + 1):
            for X in itertools.combinations(range(1, N + 1), r):
                for Y in itertools.combinations(range(1, N + 1), r):
                    for img in itertools.permutations(Y):
                        f = list(zip(X, img))
                        if linkable(pc, [(Ao[x - 1], Bo[y - 1]) for x, y in f]) and \
                                not linkable(pc, [(Ao[y - 1], Bo[x - 1]) for x, y in f]):
                            return (Ao, Bo, X, Y, f)
    return None


def minimal_inverse_example(rng, tries=3000):
    """Search single clusters of width 3 without inner vertices, then delete arcs greedily."""
    N = 3
    A, B = list(range(N)), list(range(N, 2 * N))
    best = None
    for _ in range(tries):
        arcs = set((A[c], B[c]) for c in range(N))
        rho = rng.choice([0.2, 0.3, 0.4])
        for u in range(2 * N):
            for v in range(2 * N):
                if u != v and rng.random() < rho:
                    arcs.add((u, v))
        arcs = sorted(arcs)
        res = cluster_props(2 * N, A, B, arcs)
        if res is None:
            continue
        changed = True
        while changed:
            changed = False
            for e in list(arcs):
                trial = [x for x in arcs if x != e]
                r2 = cluster_props(2 * N, A, B, trial)
                if r2 is not None:
                    arcs, res = trial, r2
                    changed = True
                    break
        if best is None or len(arcs) < len(best[0]):
            best = (arcs, res)
    return best


def main():
    print("Pairing tables on explicit paths of well-linked sets with one-shift routing (seed %d)" % SEED)
    rng = random.Random(SEED)
    check_definitions_ordered(rng)
    examples = []
    for N, npaths, pool in ((2, NPATHS, 16), (3, NPATHS, 30), (4, max(4, NPATHS // 8), 8)):
        ex = run_width(N, npaths, rng, pool)
        examples.append(ex)
    print()
    for key, (good, bad) in COUNTS.items():
        report(key, bad == 0, "%d instances, %d failures" % (good + bad, bad))
    # report the inverse example
    ex = min((e for e in examples if e is not None), key=lambda e: e[0], default=None)
    if ex is None:
        report("line 8925: an example of a realized bijection whose inverse is not realized", False,
               "no example found")
    else:
        (_, W, g, h, X, Y, f) = ex
        # re-verify directly in D_{g,h}
        pc, idx, verts, arcs = W.part_cache(g, h)
        direct_f = linkable(pc, [(idx[W.a[g - 1][x]], idx[W.b[h - 1][y]]) for (x, y) in f])
        direct_inv = linkable(pc, [(idx[W.a[g - 1][y]], idx[W.b[h - 1][x]]) for (x, y) in f])
        report("line 8925: the inverse of a realized bijection need not be realized (example found and "
               "re-verified by disjoint-path search in D_{g,h})", direct_f and not direct_inv)
        print("  example: width N=%d, clusters %d..%d, phi = %s realized in [%d,%d], inverse %s not realized"
              % (W.N, g, h, dict(f), g, h, dict(inverse(f))))
        if g == h:
            C = W.clusters[g - 1]
            off = W.off[g - 1]
            name = {}
            for lam in W.ref:
                name[W.a[g - 1][lam] - off] = "a(%d)" % lam
                name[W.b[g - 1][lam] - off] = "b(%d)" % lam
            for v in range(C["n"]):
                name.setdefault(v, "x%d" % v)
            print("  cluster S_%d: vertices %s" % (g, [name[v] for v in range(C["n"])]))
            print("  arcs: %s" % ", ".join("%s->%s" % (name[u], name[v]) for (u, v) in C["arcs"]))
            print("  order of A(S): %s ; order of B(S): %s" % (
                [name[x - off] for x in W.aord[g - 1]], [name[x - off] for x in W.bord[g - 1]]))
    # a small explicit example in one cluster of width 3 (arc-minimal for the property)
    best = minimal_inverse_example(random.Random(SEED + 1))
    if best is None:
        report("line 8925: arc-minimal single-cluster example", False, "none found")
    else:
        arcs, (Ao, Bo, X, Y, f) = best
        nm = {}
        for l in range(1, 4):
            nm[Ao[l - 1]] = "a%d" % l
            nm[Bo[l - 1]] = "b%d" % l
        pc = PathCache(6, arcs)
        okwl = well_linked(pc, list(range(3)), list(range(3, 6)))
        okos = has_oneshift(pc, Ao, Bo, 3)
        okf = linkable(pc, [(Ao[x - 1], Bo[y - 1]) for x, y in f])
        oki = not linkable(pc, [(Ao[y - 1], Bo[x - 1]) for x, y in f])
        report("line 8925: arc-minimal single-cluster example (width 3, %d arcs): A well-linked to B, "
               "one-shift routing for a1<a2<a3, b1<b2<b3, phi realized, inverse not" % len(arcs),
               okwl and okos and okf and oki)
        print("  arcs: %s" % ", ".join("%s->%s" % (nm[u], nm[v]) for (u, v) in arcs))
        print("  labels = positions (identity linkage a_l -> b_l); phi: %s -> %s, %s; inverse %s not realized"
              % (list(X), list(Y), ", ".join("%d->%d" % (x, y) for x, y in f),
                 ", ".join("%d->%d" % (y, x) for x, y in f)))
    print()
    if FAILS:
        print("RESULT: FAIL (%d): %s" % (len(FAILS), "; ".join(FAILS)))
        sys.exit(1)
    print("RESULT: all checks PASS")


if __name__ == "__main__":
    main()
