#!/usr/bin/env python3
"""The webs behind the restricted answer to [HKMM26b, Question 6.4] (main.tex lines 328-329).

Line 328 restricts the answer to Question 6.4 to the case c >= h.  In Lean, the claim
Paper.Statements.sec_intro.webs_questions.q64 is proved from the polynomial Directed Grid Theorem and
the claim q64_remark, whose proof (lean/Paper/Proofs/IntroQ64.lean) rests on three helper results:
  GRID  (Paper.Lib.WebGrid.cylGrid_hasSplitWebCert) for h', v' >= 1 and k >= max(2v', h' + v'), the
        cylindrical grid G_k has a split web with h' horizontal and v' vertical paths and an arc-cut
        certificate of size h';
  LIFT  (Paper.Lib.WebContract.HasSplitWebCert.of_isButterflyMinor) such a web lifts from a butterfly
        minor to the digraph that contains it (one butterfly contraction at a time, with the lift of
        paths `lift F u v`, and through subgraphs);
  CONV  (Paper.Lib.WebSplit.HasSplitWebCert.toHKMM) it gives a 2-horizontal web of [HKMM26b,
        Definition 4.7] whose horizontal paths are weakly h'-minimal with respect to the vertical
        paths ([HKMM26b, Definition 2.5]).
This script checks these constructions by computation, with the definitions of the Lean files:
G_k as in def:cyl-grid (cylGrid: vertices (i, j), i in [k], j in [2k]); the web of WebGrid (the t-th
horizontal path goes down the even column 2t from level 2v' to level 1; the p-th vertical path runs
along the cycle C_p from position 1 to j_p = 2h' + 2v' + 1 - 2p, up the odd column j_p to level
v' + p - 1, then along the cycle C_{v'+p} from position j_p through position 2k to position 2h').

Checked, literally as in the Lean definitions:
  split web     IsSplitWeb: the pieces are non-empty, every H1 ++ H2 and V1 ++ V2 is a path of the
                digraph, distinct horizontal (vertical) paths are disjoint, V1_j meets H2_i, every
                vertex of V2_j on H_i lies on H1_i, and V2_j meets H1_i;
  2-horizontal  IsTwoHorizontalWebHKMM26b with the decompositions used by CONV (the junction of H_i is
                the last vertex of H1_i, that of V_j the first vertex of V2_j): (H, V) is a web
                (linkages, every vertical path meets every horizontal path), the decompositions are
                decompositions of HKMM26b (p.7), and the conditions for x = 1 and x = 2 hold;
  weak minimality  IsWeaklyMinimalHKMM26b H (D(V)) c: for every split H_i = L1 e L2 at an arc e that
                is not an arc of a vertical path, the least size of a V(L1)-V(L2)-separator in
                (H u V) - e (vertices of L1 and L2 allowed, computed as a maximum number of disjoint
                paths by a maximum flow) is at most c - 1;
  certificate   HasCutCert: for every such split, the set S of the vertices of level > l (the split
                at the arc from level l + 1 to level l) contains V(L1), misses V(L2) and is left by at
                most h' arcs of the union; the least number of arcs of the union leaving a set S with
                V(L1) in S and V(L2) outside S is also computed by a maximum flow; and the separator
                built by CONV (the tails of the arcs other than e that leave S) has at most h' - 1
                vertices and separates.
Part A: for 1 <= h', v' <= 5 and the smallest k = max(2v', h' + v'): all of the above, so that the web
  meets the conditions of Question 6.4 for (h, v, c) = (h', v', c) whenever c >= h'.  The least c for
  which the horizontal paths are weakly c-minimal is printed: it lies between 1 and h' (it is not 0,
  since the horizontal paths have arcs that are not arcs of vertical paths).  With k - 1 in place of
  k, the lists of the construction are not all paths of G_{k-1}.
Part B: random reverse butterfly contractions (fixed seed).  Starting from G_k and its web, each step
  either splits a vertex x into an arc uv (u = x, v new) such that uv is contractible in the new
  digraph F (the only arc leaving u, or the only arc entering v) and contracting uv in F (as `contract`
  does: v merged into u, loops and parallel arcs removed) gives back the digraph exactly, the other
  arcs at x being distributed at random among u, v or both; or adds a new vertex or new arcs (the
  subgraph step).  After a split, the web is lifted as in WebContract (each piece of a path P through
  u gets the block blk F u v P = [u], [v] or [u, v] in place of u, given by alphaP, betaP and hub), and
  the split-web and 2-horizontal conditions are checked again after every step; weak h'-minimality and
  the arc-cut certificate (by maximum flow) after every fifth step and at the end.  Control: the web
  kept unchanged in F (no lift) is in general not a split web of F, so the checks detect a wrong lift.
"""
import itertools
import random
import sys
from collections import deque

SEED = 328
REPS = 32
FAILS = []


def report(name, ok, detail=""):
    print(("PASS" if ok else "FAIL") + "  " + name + (("  [" + detail + "]") if detail else ""))
    if not ok:
        FAILS.append(name)


# ---------------------------------------------------------------- G_k and the web of WebGrid
def cyl_grid(k):
    """cylGrid k (def:cyl-grid): vertices (i, j), cycle arcs (i, j)(i, j+1) and (i, 2k)(i, 1), path arcs
    (i, j)(i+1, j) for odd j and (i+1, j)(i, j) for even j."""
    V = {(i, j) for i in range(1, k + 1) for j in range(1, 2 * k + 1)}
    A = set()
    for i in range(1, k + 1):
        for j in range(1, 2 * k):
            A.add(((i, j), (i, j + 1)))
        A.add(((i, 2 * k), (i, 1)))
    for i in range(1, k):
        for j in range(1, 2 * k + 1):
            if j % 2 == 1:
                A.add(((i, j), (i + 1, j)))
            else:
                A.add(((i + 1, j), (i, j)))
    return V, A


def jcol(hp, vp, p):
    return 2 * hp + 2 * vp + 1 - 2 * p


def grid_web(hp, vp, k):
    """The lists H1, H2 (t = 1..h') and V1, V2 (p = 1..v') of WebGrid."""
    H1 = [[(2 * vp - s, 2 * t) for s in range(0, vp)] for t in range(1, hp + 1)]
    H2 = [[(2 * vp - s, 2 * t) for s in range(vp, 2 * vp)] for t in range(1, hp + 1)]
    V1, V2 = [], []
    for p in range(1, vp + 1):
        jp = jcol(hp, vp, p)
        V1.append([(p, j) for j in range(1, jp)] + [(l, jp) for l in range(p, p + vp)])
        V2.append([(vp + p, j) for j in range(jp, 2 * k + 1)] + [(vp + p, j) for j in range(1, 2 * hp + 1)])
    return H1, H2, V1, V2


# ---------------------------------------------------------------- the conditions
def arcs_of(P):
    return list(zip(P, P[1:]))


def is_path(D, P):
    V, A = D
    return (len(P) > 0 and len(set(P)) == len(P) and all(x in V for x in P)
            and all(e in A for e in arcs_of(P)))


def is_split_web(D, H1, H2, V1, V2):
    """IsSplitWeb (Paper.Lib.WebSplit)."""
    a, b = len(H1), len(V1)
    for i in range(a):
        if not (is_path(D, H1[i] + H2[i]) and H1[i] and H2[i]):
            return False
    for j in range(b):
        if not (is_path(D, V1[j] + V2[j]) and V1[j] and V2[j]):
            return False
    for i, i2 in itertools.combinations(range(a), 2):
        if set(H1[i] + H2[i]) & set(H1[i2] + H2[i2]):
            return False
    for j, j2 in itertools.combinations(range(b), 2):
        if set(V1[j] + V2[j]) & set(V1[j2] + V2[j2]):
            return False
    for i in range(a):
        Hi, h1 = set(H1[i] + H2[i]), set(H1[i])
        for j in range(b):
            if not set(V1[j]) & set(H2[i]):
                return False
            if not all(x in h1 for x in V2[j] if x in Hi):
                return False
            if not set(V2[j]) & h1:
                return False
    return True


def is_decomp(W, W1, W2):
    """IsDecompHKMM26b W W1 W2: non-empty pieces, last of W1 = first of W2, W = W1 ++ tail W2."""
    return bool(W1) and bool(W2) and W1[-1] == W2[0] and W == W1 + W2[1:]


def is_two_horizontal(D, H1, H2, V1, V2):
    """IsTwoHorizontalWebHKMM26b D H V with the decompositions of CONV."""
    H = [h1 + h2 for h1, h2 in zip(H1, H2)]
    W = [v1 + v2 for v1, v2 in zip(V1, V2)]
    # web: linkages of D, every vertical path meets every horizontal path
    for fam in (H, W):
        if not all(is_path(D, P) for P in fam):
            return False
        if any(set(P) & set(Q) for P, Q in itertools.combinations(fam, 2)):
            return False
    if not all(set(Q) & set(P) for Q in W for P in H):
        return False
    hd = [(H1[i], [H1[i][-1]] + H2[i]) for i in range(len(H))]
    vd = [(V1[j] + [V2[j][0]], V2[j]) for j in range(len(W))]
    if not all(is_decomp(H[i], *hd[i]) for i in range(len(H))):
        return False
    if not all(is_decomp(W[j], *vd[j]) for j in range(len(W))):
        return False
    for i, P in enumerate(H):
        Ps = set(P)
        h1, h2 = set(hd[i][0]), set(hd[i][1])
        for j in range(len(W)):
            v1, v2 = vd[j]
            if not all(x in h1 or x in h2 for x in v1 if x in Ps):
                return False
            if not any(x in h2 for x in v1):
                return False
            if not all(x in h1 for x in v2 if x in Ps):
                return False
            if not any(x in h1 for x in v2):
                return False
    return True


def max_flow(nodes, cap, s, t):
    """Edmonds-Karp on a capacity dict cap[(a, b)]; returns the value of a maximum s-t flow."""
    adj = {x: [] for x in nodes}
    res = {}
    for (a, b), c in cap.items():
        if (a, b) not in res:
            res[(a, b)] = 0
            res[(b, a)] = res.get((b, a), 0)
            adj[a].append(b)
            adj[b].append(a)
        res[(a, b)] += c
    flow = 0
    while True:
        par = {s: None}
        dq = deque([s])
        while dq and t not in par:
            x = dq.popleft()
            for y in adj[x]:
                if y not in par and res[(x, y)] > 0:
                    par[y] = x
                    dq.append(y)
        if t not in par:
            return flow
        y, bott = t, None
        while par[y] is not None:
            x = par[y]
            bott = res[(x, y)] if bott is None else min(bott, res[(x, y)])
            y = x
        y = t
        while par[y] is not None:
            x = par[y]
            res[(x, y)] -= bott
            res[(y, x)] += bott
            y = x
        flow += bott


INF = 10 ** 9


def min_vertex_sep(verts, arcs, A, B):
    """Least |X| (X a set of vertices, which may contain vertices of A and B) such that no A-B path
    avoids X: maximum number of vertex-disjoint A-B paths (Menger), by node splitting."""
    nodes = {("i", x) for x in verts} | {("o", x) for x in verts} | {"s", "t"}
    cap = {}
    for x in verts:
        cap[(("i", x), ("o", x))] = 1
    for a, b in arcs:
        cap[(("o", a), ("i", b))] = INF
    for a in A:
        cap[("s", ("i", a))] = INF
    for b in B:
        cap[(("o", b), "t")] = INF
    return max_flow(nodes, cap, "s", "t")


def min_arc_cut(verts, arcs, A, B):
    """Least number of arcs leaving a set S with A in S and B outside S."""
    nodes = set(verts) | {"s", "t"}
    cap = {}
    for e in arcs:
        cap[e] = 1
    for a in A:
        cap[("s", a)] = INF
    for b in B:
        cap[(b, "t")] = INF
    return max_flow(nodes, cap, "s", "t")


def separates(verts, arcs, A, B, X):
    """IsSeparator: no A-B path in the digraph minus X."""
    succ = {}
    for a, b in arcs:
        if a not in X and b not in X:
            succ.setdefault(a, []).append(b)
    start = [a for a in A if a not in X]
    seen = set(start)
    dq = deque(start)
    Bs = set(B) - set(X)
    while dq:
        x = dq.popleft()
        if x in Bs:
            return False
        for y in succ.get(x, []):
            if y not in seen:
                seen.add(y)
                dq.append(y)
    return True


def union(H, W):
    V, A = set(), set()
    for P in H + W:
        V |= set(P)
        A |= set(arcs_of(P))
    return V, A


def splits(H, W):
    """The splits H_i = L1 ++ L2 at an arc e = (last L1, first L2) that is not an arc of a vertical
    path."""
    VA = set()
    for Q in W:
        VA |= set(arcs_of(Q))
    for P in H:
        for n in range(1, len(P)):
            e = (P[n - 1], P[n])
            if e not in VA:
                yield P, P[:n], P[n:], e


def weak_min_profile(H, W):
    """For every relevant split, the least separator size in (H u V) - e; returns the list of sizes."""
    UV, UA = union(H, W)
    return [min_vertex_sep(UV, UA - {e}, set(L1), set(L2)) for _, L1, L2, e in splits(H, W)]


def least_weak_c(profile):
    """The least c with IsWeaklyMinimalHKMM26b: every size s satisfies s + 1 <= c (c = 0 iff there is
    no relevant split)."""
    return max((s + 1 for s in profile), default=0)


def cut_profile(H, W):
    UV, UA = union(H, W)
    return [min_arc_cut(UV, UA, set(L1), set(L2)) for _, L1, L2, e in splits(H, W)]


# ---------------------------------------------------------------- butterfly contractions and the lift
def contract(D, u, v):
    """contract F u v: v removed, arcs mapped by mergeInto u v (v -> u), uv deleted, loops removed."""
    V, A = D
    m = lambda x: u if x == v else x
    A2 = set()
    for e in A:
        if e == (u, v):
            continue
        f = (m(e[0]), m(e[1]))
        if f[0] != f[1]:
            A2.add(f)
    return V - {v}, A2


def contractible(D, u, v):
    V, A = D
    return (u, v) in A and (all(e == (u, v) for e in A if e[0] == u)
                            or all(e == (u, v) for e in A if e[1] == v))


def random_split(D, rng, fresh, web_verts):
    """A digraph F with a contractible arc uv (u = x) whose contraction is D."""
    V, A = D
    pool = sorted(web_verts, key=repr) if rng.random() < 0.7 else sorted(V, key=repr)
    x = rng.choice(pool)
    u, v = x, fresh
    ins = sorted((a for (a, b) in A if b == x), key=repr)
    outs = sorted((b for (a, b) in A if a == x), key=repr)
    A2 = {e for e in A if x not in e}
    A2.add((u, v))
    if rng.random() < 0.5:          # uv the only arc leaving u
        for b in outs:
            A2.add((v, b))
        for a in ins:
            r = rng.randrange(3)
            if r in (0, 2):
                A2.add((a, u))
            if r in (1, 2):
                A2.add((a, v))
    else:                           # uv the only arc entering v
        for a in ins:
            A2.add((a, u))
        for b in outs:
            r = rng.randrange(3)
            if r in (0, 2):
                A2.add((u, b))
            if r in (1, 2):
                A2.add((v, b))
    if rng.random() < 0.3:
        A2.add((v, u))
    return (V | {v}), A2, u, v


def lift_web(F, u, v, H1, H2, V1, V2):
    """The lift of WebContract: every piece of a path P is lifted with the block blk F u v P."""
    _, A = F
    caseA = all(e == (u, v) for e in A if e[0] == u)
    hub = v if caseA else u

    def alpha(a):
        return v if ((a, v) in A and a != u) else u

    def beta(b):
        return u if ((u, b) in A and b != v) else v

    def blk(P):
        i = P.index(u)
        al = alpha(P[i - 1]) if i > 0 else hub
        be = beta(P[i + 1]) if i + 1 < len(P) else hub
        return [al] if al == be else [u, v]

    def lift(P1, P2):
        P = P1 + P2
        if u not in P:
            return P1, P2
        b = blk(P)
        g = lambda L: [y for x in L for y in (b if x == u else [x])]
        return g(P1), g(P2)
    nh = [lift(a, b) for a, b in zip(H1, H2)]
    nv = [lift(a, b) for a, b in zip(V1, V2)]
    return [a for a, _ in nh], [b for _, b in nh], [a for a, _ in nv], [b for _, b in nv]


def add_random(D, rng, fresh):
    """The subgraph step: a new vertex with random arcs, or random new arcs."""
    V, A = D
    vs = sorted(V, key=repr)
    A2 = set(A)
    V2 = set(V)
    if rng.random() < 0.5:
        V2.add(fresh)
        for _ in range(rng.randint(1, 3)):
            y = rng.choice(vs)
            A2.add((fresh, y) if rng.random() < 0.5 else (y, fresh))
    else:
        for _ in range(rng.randint(1, 3)):
            a, b = rng.choice(vs), rng.choice(vs)
            if a != b:
                A2.add((a, b))
    return V2, A2


# ---------------------------------------------------------------- main
def main():
    print("Restricted Question 6.4 of [HKMM26b] (lines 328-329): the web in G_k and its lift (seed %d)"
          % SEED)
    print()
    print("-- Part A: the web of WebGrid in G_k, k = max(2v', h' + v'), 1 <= h', v' <= 5")
    leasts = {}
    allok = {"split": True, "twoh": True, "cert": True, "flowcut": True, "conv": True, "weak": True,
             "least": True, "size": True, "boundary": True, "nx": True}
    nsplits = 0
    for hp in range(1, 6):
        for vp in range(1, 6):
            k = max(2 * vp, hp + vp)
            D = cyl_grid(k)
            H1, H2, V1, V2 = grid_web(hp, vp, k)
            H = [a + b for a, b in zip(H1, H2)]
            W = [a + b for a, b in zip(V1, V2)]
            allok["split"] &= is_split_web(D, H1, H2, V1, V2)
            allok["twoh"] &= is_two_horizontal(D, H1, H2, V1, V2)
            allok["size"] &= len({tuple(P) for P in H}) == hp and len({tuple(Q) for Q in W}) == vp
            UV, UA = union(H, W)
            # explicit certificate and the separator of CONV
            for P, L1, L2, e in splits(H, W):
                nsplits += 1
                l = L2[0][0]                      # the split at the arc from level l + 1 to level l
                S = {z for z in D[0] if z[0] > l}
                out = [f for f in UA if f[0] in S and f[1] not in S]
                allok["cert"] &= (all(z in S for z in L1) and not any(z in S for z in L2)
                                  and len(out) <= hp)
                X = {f[0] for f in out if f != e}
                allok["conv"] &= (len(X) + 1 <= hp and X <= UV
                                  and separates(UV, UA - {e}, set(L1), set(L2), X))
            prof = weak_min_profile(H, W)
            cuts = cut_profile(H, W)
            allok["weak"] &= all(s + 1 <= hp for s in prof)
            allok["flowcut"] &= all(c <= hp for c in cuts)
            least = least_weak_c(prof)
            allok["least"] &= 1 <= least <= hp
            leasts[(hp, vp)] = least
            # boundary: the construction does not fit into G_{k-1}
            Dm = cyl_grid(k - 1)
            allok["boundary"] &= not all(is_path(Dm, P) for P in H + W)
    # cross-check of the flow computations with networkx on the 25 webs
    try:
        import networkx as nx
        for hp in range(1, 6):
            for vp in range(1, 6):
                k = max(2 * vp, hp + vp)
                H1, H2, V1, V2 = grid_web(hp, vp, k)
                H = [a + b for a, b in zip(H1, H2)]
                W = [a + b for a, b in zip(V1, V2)]
                UV, UA = union(H, W)
                for (P, L1, L2, e), s in zip(splits(H, W), weak_min_profile(H, W)):
                    G = nx.DiGraph()
                    for x in UV:
                        G.add_edge(("i", x), ("o", x), capacity=1)
                    for a, b in UA - {e}:
                        G.add_edge(("o", a), ("i", b), capacity=INF)
                    for a in L1:
                        G.add_edge("s", ("i", a), capacity=INF)
                    for b in L2:
                        G.add_edge(("o", b), "t", capacity=INF)
                    allok["nx"] &= nx.maximum_flow_value(G, "s", "t") == s
        nxnote = "networkx agrees on every split"
    except ImportError:
        nxnote = "networkx not available, cross-check skipped"
    report("the 25 webs are split webs of G_k (IsSplitWeb)", allok["split"])
    report("the derived decompositions make them 2-horizontal webs (IsTwoHorizontalWebHKMM26b)",
           allok["twoh"])
    report("|H| = h' and |V| = v' (distinct paths)", allok["size"])
    report("arc-cut certificate: the vertices of level > l contain V(L1), miss V(L2), and at most h' arcs"
           " of the union leave them (HasCutCert)", allok["cert"], "%d splits" % nsplits)
    report("arc-cut certificate by maximum flow: at most h' arcs leave a set separating V(L1) from V(L2)",
           allok["flowcut"])
    report("the separator of CONV (tails of the arcs other than e leaving S) has at most h' - 1 "
           "vertices and separates V(L1) from V(L2) in (H u V) - e", allok["conv"])
    report("weak h'-minimality by maximum flow (IsWeaklyMinimalHKMM26b H D(V) h')", allok["weak"],
           nxnote if allok["nx"] else "networkx DISAGREES")
    report("the least c with H weakly c-minimal with respect to V lies between 1 and h'", allok["least"])
    for hp in range(1, 6):
        print("INFO  least c for h' = %d, v' = 1..5: %s" % (hp, ", ".join(str(leasts[(hp, vp)])
                                                                    for vp in range(1, 6))))
    report("boundary: with k - 1 the lists of the construction are not all paths of G_{k-1}",
           allok["boundary"])

    print()
    print("-- Part B: random reverse butterfly contractions and subgraph steps")
    rng = random.Random(SEED)
    runs = 0
    steps_total = 0
    splits_total = 0
    blocks = {"[u]": 0, "[v]": 0, "[u, v]": 0}
    ok = {"contract": True, "split": True, "twoh": True, "weak": True, "cut": True, "size": True}
    least_after = {}
    max_verts = 0
    naive_total = naive_bad = 0
    for hp in range(1, 6):
        for vp in range(1, 6):
            for rep in range(REPS):
                k = max(2 * vp, hp + vp)
                D = cyl_grid(k)
                H1, H2, V1, V2 = grid_web(hp, vp, k)
                nsteps = rng.randint(20, 120)
                for s in range(nsteps):
                    if rng.random() < 0.8:
                        web_verts = set().union(*map(set, H1 + H2 + V1 + V2))
                        F_V, F_A, u, v = random_split(D, rng, ("n", runs, s), web_verts)
                        F = (F_V, F_A)
                        ok["contract"] &= contractible(F, u, v) and contract(F, u, v) == D
                        Hb = [a + b for a, b in zip(H1, H2)] + [a + b for a, b in zip(V1, V2)]
                        if any(u in P for P in Hb):
                            # control: the web kept unchanged (every block [u]) in F
                            naive_total += 1
                            naive_bad += not is_split_web(F, H1, H2, V1, V2)
                        H1, H2, V1, V2 = lift_web(F, u, v, H1, H2, V1, V2)
                        Ha = [a + b for a, b in zip(H1, H2)] + [a + b for a, b in zip(V1, V2)]
                        for P, Q in zip(Hb, Ha):
                            if u in P:
                                i = P.index(u)
                                blk = Q[i:i + len(Q) - len(P) + 1]
                                key = "[u, v]" if len(blk) == 2 else ("[u]" if blk == [u] else "[v]")
                                blocks[key] += 1
                        D = F
                        splits_total += 1
                    else:
                        D = add_random(D, rng, ("a", runs, s))
                    steps_total += 1
                    ok["split"] &= is_split_web(D, H1, H2, V1, V2)
                    ok["twoh"] &= is_two_horizontal(D, H1, H2, V1, V2)
                    if (s + 1) % 5 == 0 or s == nsteps - 1:
                        H = [a + b for a, b in zip(H1, H2)]
                        W = [a + b for a, b in zip(V1, V2)]
                        prof = weak_min_profile(H, W)
                        ok["weak"] &= all(x + 1 <= hp for x in prof)
                        ok["cut"] &= all(c <= hp for c in cut_profile(H, W))
                        if s == nsteps - 1:
                            lc = least_weak_c(prof)
                            ok["weak"] &= 1 <= lc
                            key = "c = h'" if lc == hp else "c < h'"
                            least_after[key] = least_after.get(key, 0) + 1
                ok["size"] &= (len({tuple(a + b) for a, b in zip(H1, H2)}) == hp
                               and len({tuple(a + b) for a, b in zip(V1, V2)}) == vp)
                max_verts = max(max_verts, len(D[0]))
                runs += 1
    detail = "%d runs, %d steps (%d vertex splits), up to %d vertices" % (runs, steps_total,
                                                                          splits_total, max_verts)
    report("every split is the inverse of a butterfly contraction: uv contractible in F and contract F u v"
           " is the digraph before the split", ok["contract"], detail)
    report("the lifted webs are split webs (IsSplitWeb) after every step", ok["split"],
           "blocks used in the lifts: %s" % ", ".join("%s %d" % kv for kv in blocks.items()))
    report("the lifted webs are 2-horizontal webs (IsTwoHorizontalWebHKMM26b) after every step",
           ok["twoh"])
    report("the lifted horizontal paths are weakly h'-minimal (maximum flow), every fifth step and at "
           "the end", ok["weak"],
           "least c at the end: c = h' in %d runs, 1 <= c < h' in %d runs"
           % (least_after.get("c = h'", 0), least_after.get("c < h'", 0)))
    report("arc-cut certificates of size h' exist for the lifted webs (maximum flow)", ok["cut"])
    report("control: keeping the paths unchanged instead of lifting them (every block [u]) does not give "
           "a split web of F in general", naive_bad > 0,
           "not a split web after %d of %d splits of a vertex of the web" % (naive_bad, naive_total))
    report("the lifted webs keep h' horizontal and v' vertical paths", ok["size"])

    print()
    if FAILS:
        print("RESULT: FAIL (%d): %s" % (len(FAILS), "; ".join(FAILS)))
        return 1
    print("RESULT: all checks PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
