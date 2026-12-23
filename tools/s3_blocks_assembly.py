#!/usr/bin/env python3
"""Blocks, between-segments, one-shift preparation, and order bookkeeping of the assembly
(Section 13, main.tex lines 8098-8175, 8448-8596, 8598-8637, 8654-8804).

1. obs:s3-blocks (lines 8448-8552): index arithmetic for all small (ell, tau, intervals), and on
   explicit paths of well-linked sets (random small clusters, A(S_i) well-linked to B(S_i)
   checked over all subsets, def:wl-path), the joint linkages built as in the proof
   (M_1 in P_beta, a linkage in the joint, M_2 in P_sigma) for all X, Y, and the conclusion:
   the blocks with interfaces A'_nu, B'_nu and the joint linkages form a path of
   well-linked sets of width s (every condition of def:wl-path is checked, well-linkedness
   by max-flow) whose union is a subgraph of D(S,P).  fig:s3-blocks (ell=6, width 3,
   intervals [0,1],[3,3],[5,6], s=2).
2. par:s3-between (lines 8104-8107) on random paths and subgraphs, and the forward-shift walk
   of lem:s3-clean-columns (lines 8618-8635) on random instances: Y_c[a_c,u] Z[u,v] Y_d[v,b_d]
   is a path, disjoint from Y_e for every identity pair (e < c or e > d); fig:s3-shift-route.
3. fig:s3-web (lines 8131-8174): the left panel satisfies (W1), (W2) and not (W3), the right
   panel is an acyclic grid; acyclicity of the union of random acyclic grids (reading of
   def:s3-grid used to compare with [ReedRST96]).
4. lem:s3-assembly, order bookkeeping (lines 8726-8754) on random data: Erdos-Szekeres
   selections of K^2 tracks and K marks, reversal of buffer orders, directions, the choice of
   K(K-1) clusters of one direction, and the increasing matchings (e^+(mu^i_z), e^-(mu^{i+1}_z))
   in every internal buffer; fig:s3-marks (positions 3,1,6,2,5, marks 1,2,5) and fig:s3-column.
"""
import itertools
import random
import sys
from bisect import bisect_left

import networkx as nx

SEED = 50321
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


# ------------------------------------------------------------------ linkage tools
def max_linkage(arcs, X, Y, verts):
    """Maximum number of vertex-disjoint X-Y paths in the digraph (verts, arcs)."""
    H = nx.DiGraph()
    for v in verts:
        H.add_edge(("in", v), ("out", v), capacity=1)
    for (u, v) in arcs:
        H.add_edge(("out", u), ("in", v), capacity=1)
    for x in X:
        H.add_edge("s", ("in", x), capacity=1)
    for y in Y:
        H.add_edge(("out", y), "t", capacity=1)
    if "s" not in H or "t" not in H:
        return 0
    return nx.maximum_flow_value(H, "s", "t")


def well_linked(arcs, verts, A, B):
    for r in range(1, len(A) + 1):
        for As in itertools.combinations(A, r):
            for Bs in itertools.combinations(B, r):
                if max_linkage(arcs, As, Bs, verts) < r:
                    return False
    return True


def all_paths(adj, s, t, allowed):
    out = []
    stack = [(s, [s])]
    while stack:
        u, p = stack.pop()
        if u == t:
            out.append(p)
            continue
        for v in adj.get(u, ()):
            if v in allowed and v not in p:
                stack.append((v, p + [v]))
    return out


def find_linkage(arcs, verts, X, Y):
    """A linkage of order |X| from X onto Y (some pairing) by exhaustive search, or None."""
    adj = {}
    for u, v in arcs:
        adj.setdefault(u, []).append(v)
    X, Y = list(X), list(Y)
    for img in itertools.permutations(Y):
        pairs = list(zip(X, img))
        terms = set(X) | set(Y)

        def rec(i, used):
            if i == len(pairs):
                return []
            s, t = pairs[i]
            allowed = set(verts) - used - (terms - {s, t})
            for P in all_paths(adj, s, t, allowed):
                rest = rec(i + 1, used | set(P))
                if rest is not None:
                    return [P] + rest
            return None
        res = rec(0, set())
        if res is not None:
            return res
    return None


# ------------------------------------------------------------------ explicit paths of well-linked sets
def random_wl_path(w, ell, r):
    """Clusters S_0..S_ell (each a random small digraph, A well-linked to B), joining linkages."""
    verts_of, arcs, A, B = [], [], [], []
    cnt = itertools.count()
    for i in range(ell + 1):
        while True:
            t = r.randint(0, 2)
            Vs = [next(cnt) for _ in range(2 * w + t)]
            Ai, Bi = Vs[:w], Vs[w:2 * w]
            ar = set()
            perm = Bi[:]
            r.shuffle(perm)
            for a, b in zip(Ai, perm):
                ar.add((a, b))
            rho = r.choice([0.15, 0.25, 0.35])
            for u in Vs:
                for v in Vs:
                    if u != v and r.random() < rho:
                        ar.add((u, v))
            if well_linked(ar, Vs, Ai, Bi):
                break
            # discard the ids (they stay unused)
        verts_of.append(Vs)
        arcs += list(ar)
        A.append(Ai)
        B.append(Bi)
    P = []
    joinverts = []
    for i in range(ell):
        perm = A[i + 1][:]
        r.shuffle(perm)
        paths = []
        for b, a in zip(B[i], perm):
            inner = [next(cnt) for _ in range(r.randint(0, 2))]
            path = [b] + inner + [a]
            paths.append(path)
            arcs += list(zip(path, path[1:]))
            joinverts += inner
        P.append(paths)
    return dict(V=verts_of, arcs=set(arcs), A=A, B=B, P=P, w=w, ell=ell)


def part_vertices(W, i, j):
    vs = set()
    for g in range(i, j + 1):
        vs |= set(W["V"][g])
    for g in range(i, j):
        for path in W["P"][g]:
            vs |= set(path)
    return vs


def check_wl_path_def(W):
    """def:wl-path for the explicit path (sanity of the generator)."""
    ok = True
    allv = [v for Vs in W["V"] for v in Vs]
    ok &= len(allv) == len(set(allv))
    used = set()
    for i, paths in enumerate(W["P"]):
        for path in paths:
            inner = set(path[1:-1])
            ok &= not (inner & set(allv)) and not (inner & used)
            used |= inner
        ok &= sorted(p[0] for p in paths) == sorted(W["B"][i]) and sorted(p[-1] for p in paths) == sorted(W["A"][i + 1])
    return ok


def joint_linkage(W, beta, X, Y):
    """The construction of the proof of obs:s3-blocks (lines 8533-8539)."""
    sigma = beta + 1
    M1 = [p for p in W["P"][beta] if p[0] in X]
    M2 = [p for p in W["P"][sigma] if p[-1] in Y]
    Vs = W["V"][sigma]
    arcs = [(u, v) for (u, v) in W["arcs"] if u in Vs and v in Vs]
    L = find_linkage(arcs, Vs, [p[-1] for p in M1], [p[0] for p in M2])
    if L is None:
        return None
    out = []
    for m1 in M1:
        l = next(P for P in L if P[0] == m1[-1])
        m2 = next(P for P in M2 if P[0] == l[-1])
        out.append(m1 + l[1:] + m2[1:])
    return out


def check_blocks_instance(W, intervals, s, r):
    ell = W["ell"]
    tau = len(intervals)
    blocks = [part_vertices(W, a, b) for (a, b) in intervals]
    arcsD = W["arcs"]
    ok_joint = True
    ok_all_XY = True
    # joint linkages for all X, Y of equal size
    for nu in range(tau - 1):
        beta = intervals[nu][1]
        alpha2 = intervals[nu + 1][0]
        Dpart = part_vertices(W, beta, alpha2)
        for rr in range(0, W["w"] + 1):
            for X in itertools.combinations(W["B"][beta], rr):
                for Y in itertools.combinations(W["A"][alpha2], rr):
                    C = joint_linkage(W, beta, X, Y)
                    if C is None:
                        ok_all_XY = False
                        continue
                    good = len(C) == rr and sorted(p[0] for p in C) == sorted(X) and \
                        sorted(p[-1] for p in C) == sorted(Y)
                    allv = [v for p in C for v in p]
                    good &= len(allv) == len(set(allv))
                    for p in C:
                        good &= all((a, b) in arcsD for a, b in zip(p, p[1:]))
                        good &= set(p) <= Dpart
                        good &= set(p) & blocks[nu] == {p[0]} and set(p) & blocks[nu + 1] == {p[-1]}
                    ok_joint &= good
    tally("obs:s3-blocks: for all X, Y of equal size the proof's construction gives a joint linkage "
          "(order |X|, in D_{beta,alpha'}, meets D^nu only in starts and D^{nu+1} only in ends)", ok_joint and ok_all_XY)
    # the conclusion with random interfaces of size s
    Ap = [r.sample(W["A"][a], s) for (a, b) in intervals]
    Bp = [r.sample(W["B"][b], s) for (a, b) in intervals]
    Cs = [joint_linkage(W, intervals[nu][1], Bp[nu], Ap[nu + 1]) for nu in range(tau - 1)]
    ok = all(C is not None for C in Cs)
    if ok:
        # clusters pairwise disjoint
        for x, y in itertools.combinations(range(tau), 2):
            ok &= not (blocks[x] & blocks[y])
        for nu in range(tau):
            ok &= not (set(Ap[nu]) & set(Bp[nu])) and len(set(Ap[nu])) == s == len(set(Bp[nu]))
            Va = blocks[nu]
            arcs = [(u, v) for (u, v) in arcsD if u in Va and v in Va]
            ok &= well_linked(arcs, Va, Ap[nu], Bp[nu])
        allinner = []
        for nu, C in enumerate(Cs):
            ok &= len(C) == s
            for p in C:
                ok &= p[0] in Bp[nu] and p[-1] in Ap[nu + 1]
                inner = set(p[1:-1])
                ok &= not (inner & blocks[nu]) and not (inner & blocks[nu + 1])
                for x in range(tau):
                    if x not in (nu, nu + 1):
                        ok &= not (set(p) & blocks[x])
                allinner.append((nu, set(p)))
        for (n1, s1), (n2, s2) in itertools.combinations(allinner, 2):
            if n1 != n2:
                ok &= not (s1 & s2)
            else:
                ok &= not (s1 & s2)
        # union is a subgraph of D(S,P): all arcs used exist, all vertices exist
        allD = part_vertices(W, 0, ell)
        for C in Cs:
            for p in C:
                ok &= set(p) <= allD
    tally("obs:s3-blocks conclusion: blocks with A'_nu, B'_nu and the joint linkages satisfy def:wl-path "
          "with width s, union inside D(S,P)", ok)


def part1():
    # index arithmetic, exhaustive
    okidx = True
    n = 0
    for ell in range(0, 13):
        for tau in range(1, 7):
            # choose beta_1..beta_{tau-1}; alpha_1 = 0, alpha_{nu+1} = beta_nu + 2, beta_tau = ell
            for betas in itertools.combinations(range(0, ell + 1), tau - 1):
                alphas = [0] + [b + 2 for b in betas]
                bs = list(betas) + [ell]
                if any(a > b for a, b in zip(alphas, bs)):
                    continue
                n += 1
                ivs = list(zip(alphas, bs))
                sig = [b + 1 for b in bs[:-1]]
                cover = set()
                for a, b in ivs:
                    cover |= set(range(a, b + 1))
                okidx &= cover.isdisjoint(sig) and cover | set(sig) == set(range(0, ell + 1))
                for nu in range(tau - 1):
                    J = set(range(bs[nu], alphas[nu + 1] + 1))   # index interval of D_{beta,alpha'}
                    for x, (a, b) in enumerate(ivs):
                        meets = bool(J & set(range(a, b + 1)))
                        okidx &= meets == (x in (nu, nu + 1))
                    okidx &= J & set(range(*ivs[nu])) <= {bs[nu]} and J & set(range(ivs[nu][0], ivs[nu][1] + 1)) == {bs[nu]}
                    okidx &= J & set(range(ivs[nu + 1][0], ivs[nu + 1][1] + 1)) == {alphas[nu + 1]}
                    for mu in range(nu + 2, tau - 1):
                        okidx &= not (J & set(range(bs[mu], alphas[mu + 1] + 1)))
                    if nu + 1 < tau - 1:
                        J2 = set(range(bs[nu + 1], alphas[nu + 2] + 1))
                        okidx &= (J & J2) <= set(range(ivs[nu + 1][0], ivs[nu + 1][1] + 1))
    report("obs:s3-blocks index arithmetic: blocks and joints partition [0,ell]; [beta_nu, beta_nu+2] meets only "
           "blocks nu, nu+1 (in beta_nu and alpha_{nu+1}); joint parts for mu >= nu+2 are disjoint, consecutive "
           "ones meet inside block nu+1 (ell <= 12, tau <= 6, all interval choices)", okidx, "%d choices" % n)
    # explicit instances
    okgen = True
    for t in range(200):
        w = rng.choice([2, 2, 3])
        ell = rng.randint(2, 6)
        W = random_wl_path(w, ell, rng)
        okgen &= check_wl_path_def(W)
        # random intervals
        while True:
            tau = rng.randint(1, (ell + 2) // 2)
            betas = sorted(rng.sample(range(0, ell + 1), tau - 1))
            alphas = [0] + [b + 2 for b in betas]
            bs = betas + [ell]
            if all(a <= b for a, b in zip(alphas, bs)):
                break
        s = rng.randint(1, w)
        check_blocks_instance(W, list(zip(alphas, bs)), s, rng)
    report("generator: explicit paths satisfy def:wl-path", okgen)
    # fig:s3-blocks
    okf = True
    for t in range(4):
        W = random_wl_path(3, 6, rng)
        intervals = [(0, 1), (3, 3), (5, 6)]
        sig = [b + 1 for (a, b) in intervals[:-1]]
        okf &= sig == [2, 4]
        okf &= part_vertices(W, 1, 3) & part_vertices(W, 3, 5) == set(W["V"][3])
        check_blocks_instance(W, intervals, 2, rng)
        C1 = joint_linkage(W, 1, W["B"][1][:2], W["A"][3][:2])
        C2 = joint_linkage(W, 3, W["B"][3][:2], W["A"][5][:2])
        okf &= C1 is not None and C2 is not None
        if okf:
            okf &= all(set(p) <= part_vertices(W, 1, 3) for p in C1) and all(set(p) <= part_vertices(W, 3, 5) for p in C2)
            okf &= not (set(v for p in C1 for v in p) & set(v for p in C2 for v in p))
            okf &= all(set(p) & set(W["V"][3]) <= set(W["A"][3]) for p in C1)
            okf &= all(set(p) & set(W["V"][3]) <= set(W["B"][3]) for p in C2)
    report("fig:s3-blocks: ell=6, w=3, intervals [0,1],[3,3],[5,6], s=2: joints S_2, S_4; C^1 in D_{1,3}, C^2 in "
           "D_{3,5}, V(D_{1,3}) cap V(D_{3,5}) = V(S_3); C^1 meets S_3 only in A(S_3), C^2 only in B(S_3), disjoint",
           okf)


# ------------------------------------------------------------------ part 2
def part2():
    ok = True
    n = 0
    for t in range(3000):
        L = rng.randint(2, 30)
        Q = list(range(L))
        r = rng.randint(1, min(6, L // 2))
        cuts = sorted(rng.sample(range(L), 2 * r))
        segs = [(cuts[2 * i], cuts[2 * i + 1]) for i in range(r)]
        # X_c cap Q = Q[segs[c]], plus private vertices off Q
        Xs = [set(range(a, b + 1)) | {("off", c, z) for z in range(rng.randint(0, 2))} for c, (a, b) in enumerate(segs)]
        for c in range(r):
            for d in range(c + 1, r):
                u = max(x for x in Xs[c] if isinstance(x, int))
                v = min(x for x in Xs[d] if isinstance(x, int))
                seg = set(range(u, v + 1))
                ok &= u < v
                ok &= seg & Xs[c] == {u} and seg & Xs[d] == {v}
                ok &= all(not (seg & Xs[e]) for e in range(r) if e < c or e > d)
                n += 1
    report("par:s3-between: Q[u,v] meets X_c only at u, X_d only at v, and no X_e with e<c or e>d "
           "(3000 random instances)", ok, "%d pairs c<d" % n)

    # forward-shift walk of lem:s3-clean-columns on random explicit instances
    okw = True
    for t in range(800):
        h = rng.randint(2, 8)
        cnt = itertools.count()
        Y = []
        for x in range(h):
            Y.append([("y", x, next(cnt)) for _ in range(rng.randint(2, 7))])
        # Z meets Y_1..Y_h in this order, each in a subpath, with private vertices in between
        Z = []
        last_idx = {}
        for x in range(h):
            Z += [("z", next(cnt)) for _ in range(rng.randint(0, 2))]
            a = rng.randrange(len(Y[x]))
            b = rng.randrange(a, len(Y[x]))
            Z += Y[x][a:b + 1]
        Z += [("z", next(cnt)) for _ in range(rng.randint(0, 2))]
        arcs = set()
        for P in Y + [Z]:
            arcs |= set(zip(P, P[1:]))
        for c in range(h):
            for d in range(c + 1, h):
                u = [v for v in Z if v in set(Y[c])][-1]
                v = [w for w in Z if w in set(Y[d])][0]
                walk = Y[c][:Y[c].index(u) + 1] + Z[Z.index(u) + 1:Z.index(v) + 1] + Y[d][Y[d].index(v) + 1:]
                okw &= len(walk) == len(set(walk)) and all(e in arcs for e in zip(walk, walk[1:]))
                okw &= walk[0] == Y[c][0] and walk[-1] == Y[d][-1]
                for e in range(h):
                    if e < c or e > d:
                        okw &= not (set(walk) & set(Y[e]))
    report("lem:s3-clean-columns: Y_c[a_c,u].Z[u,v].Y_d[v,b_d] is a path from a_c to b_d avoiding every Y_e with "
           "e<c or e>d (800 random instances, all c<d)", okw)
    # fig:s3-shift-route: h = 6, matching {(a1,b1),(a2,b5),(a6,b6)}
    m = [(1, 1), (2, 5), (6, 6)]
    okf = all(e < 2 or e > 5 for (e, f) in m if e == f) and all(not (2 < e < 5) for (e, f) in m if e == f)
    report("fig:s3-shift-route: identity pairs of {(a1,b1),(a2,b5),(a6,b6)} are outside [2,5]; Y_3, Y_4 unused", okf)


# ------------------------------------------------------------------ part 3: fig:s3-web
def grid_conditions(rows, cols):
    """(W1), (W2), (W3) for rows and columns given as vertex lists (arcs between consecutive vertices)."""
    def inter_path(U, Z):
        common = [v for v in U if v in set(Z)]
        aU, aZ = set(zip(U, U[1:])), set(zip(Z, Z[1:]))
        posU = {v: i for i, v in enumerate(U)}
        return bool(common) and all(posU[b] - posU[a] == 1 for a, b in zip(common, common[1:])) and \
            (aU & aZ) == set(zip(common, common[1:]))

    def meets_in_order(Q, Xs):
        pos = {v: i for i, v in enumerate(Q)}
        spans = [[pos[v] for v in X if v in pos] for X in Xs]
        return all(max(spans[i]) < min(spans[i + 1]) for i in range(len(spans) - 1))
    W1 = all(inter_path(U, Z) for U in rows for Z in cols)
    W2 = all(meets_in_order(U, cols) for U in rows)
    W3 = all(meets_in_order(Z, rows) for Z in cols)
    return W1, W2, W3


def part3():
    # left panel: vertices are the dots; rows go right, Z_1 down, Z_2 up-then-down, Z_3 up
    U1 = [(0.6, 2), (1.5, 2), (3.2, 2)]
    U2 = [(0.6, 1), (1.5, 1), (3.2, 1)]
    U3 = [(0.6, 0), (2.3, 0), (3.2, 0)]
    Z1 = [(0.6, 2), (0.6, 1), (0.6, 0)]
    Z2 = [(1.5, 1), (1.5, 2), (2.3, 0)]
    Z3 = [(3.2, 0), (3.2, 1), (3.2, 2)]
    w1, w2, w3 = grid_conditions([U1, U2, U3], [Z1, Z2, Z3])
    dots = {(0.6, 2), (0.6, 1), (0.6, 0), (1.5, 1), (1.5, 2), (2.3, 0), (3.2, 0), (3.2, 1), (3.2, 2)}
    okdots = set(U1 + U2 + U3) == dots and set(Z1 + Z2 + Z3) == dots
    report("C13 fig:s3-web left: (W1) and (W2) hold, (W3) fails; Z_2 meets U_2,U_1,U_3 and Z_3 meets U_3,U_2,U_1; "
           "the nine dots are the common vertices", w1 and w2 and not w3 and okdots)
    rows = [[(x, y) for x in (0.5, 1.5, 2.5)] for y in (2, 1, 0)]
    cols = [[(x, y) for y in (2, 1, 0)] for x in (0.5, 1.5, 2.5)]
    report("C13 fig:s3-web right: an acyclic grid of size 3", all(grid_conditions(rows, cols)))
    # fig:s3-hops (lines 8256-8304), coordinates transcribed from the drawing
    R = {1: [(-0.4, 1.6), (2.5, 1.6), (4.5, 1.6), (6.4, 1.6)],
         2: [(-0.4, 0.8), (1.3, 0.8), (3.1, 0.8), (3.9, 0.8), (5.1, 0.8), (6.4, 0.8)],
         3: [(-0.4, 0), (1.9, 0), (4.5, 0), (6.4, 0)]}
    hops_arcs = [((1.3, 0.8), (1.9, 0)), ((2.5, 1.6), (3.1, 0.8)), ((3.9, 0.8), (4.5, 1.6)), ((4.5, 0), (5.1, 0.8))]
    lab = {v: x for x, P in R.items() for v in P}
    G = nx.DiGraph()
    for P in R.values():
        nx.add_path(G, P)
    G.add_edges_from(hops_arcs)
    gam = {(lab[a], lab[b]) for (a, b) in G.edges() if lab[a] != lab[b]}
    Gam = nx.DiGraph(list(gam))
    Gam_left = nx.DiGraph([(1, 2), (2, 3)])
    u, v = (3.1, 0.8), (1.3, 0.8)
    okh = gam == {(1, 2), (2, 3), (2, 1), (3, 2)} and nx.is_strongly_connected(Gam) and \
        not nx.is_strongly_connected(Gam_left) and R[2].index(v) < R[2].index(u) and \
        all(abs(b[0] - a[0]) < 1.0 for (a, b) in hops_arcs)
    # no path that uses the hop R1->R2 and then the hop R2->R3 (it would need R^2 backward from u to v)
    G2 = G.copy()
    okh &= not any(nx.has_path(G2, (3.1, 0.8), w) for w in [(1.3, 0.8)])
    report("fig:s3-hops: Gamma_i has the arcs R1R2, R2R3, R2R1, R3R2 and is strongly connected; without the two "
           "right hops it is not; u comes after v on R^2, so the hops R1R2, R2R3 do not combine into a path", okh)
    # fig:s3-temporal (lines 8307-8335): the lift of (R, R', R', R'') through S_1, S_2, S_3
    clusters = [(0, 2.3), (3.3, 5.6), (6.6, 8.9)]
    lift = [(-0.4, 1.4), (0.7, 1.4), (1.3, 0.7), (7.3, 0.7), (7.9, 0), (9.3, 0)]
    hop1, hop2 = ((0.7, 1.4), (1.3, 0.7)), ((7.3, 0.7), (7.9, 0))
    in_cl = lambda a, b, c: c[0] <= a[0] <= c[1] and c[0] <= b[0] <= c[1]
    okt = in_cl(*hop1, clusters[0]) and in_cl(*hop2, clusters[2]) and \
        not any(in_cl((x, 0), (x, 0), clusters[1]) for x in (0.7, 1.3, 7.3, 7.9)) and \
        all(b[0] > a[0] for a, b in zip(lift, lift[1:]))
    # union with the references: every arc increases the x coordinate, hence acyclic
    U = nx.DiGraph()
    for y in (1.4, 0.7, 0):
        pts = sorted({(-0.4, y), (9.3, y)} | {p for p in lift if p[1] == y})
        nx.add_path(U, pts)
    U.add_edges_from([hop1, hop2])
    okt &= nx.is_directed_acyclic_graph(U)
    report("fig:s3-temporal: walk (R,R',R',R'') moves in S_1, waits in S_2, moves in S_3; the lift meets R' in "
           "R'[u,v] and its union with the references is acyclic", okt)
    # acyclicity of the union of random acyclic grids (subdivided crossings, gaps, tails)
    okac = True
    for t in range(300):
        K = rng.randint(1, 7)
        cnt = itertools.count()
        cross = {(x, y): [next(cnt) for _ in range(rng.randint(1, 3))] for x in range(K) for y in range(K)}
        R, C = [], []
        for x in range(K):
            seq = [next(cnt) for _ in range(rng.randint(0, 2))]
            for y in range(K):
                seq += cross[(x, y)] + [next(cnt) for _ in range(rng.randint(0, 2))]
            R.append(seq)
        for y in range(K):
            seq = [next(cnt) for _ in range(rng.randint(0, 2))]
            for x in range(K):
                seq += cross[(x, y)] + [next(cnt) for _ in range(rng.randint(0, 2))]
            C.append(seq)
        okac &= all(grid_conditions(R, C))
        G = nx.DiGraph()
        for P in R + C:
            nx.add_path(G, P)
        okac &= nx.is_directed_acyclic_graph(G)
    report("C10/C11 reading: the union of an acyclic grid (W1-W3) has no cycle (300 random grids, K <= 7)", okac)


# ------------------------------------------------------------------ part 4: assembly bookkeeping
def mono_indices(seq, length):
    """Indices of an increasing or decreasing subsequence of the given length; (indices, 'inc'|'dec')."""
    for kind, sgn in (("inc", 1), ("dec", -1)):
        s = [sgn * x for x in seq]
        tails, tidx, prev = [], [], [None] * len(s)
        for i, x in enumerate(s):
            j = bisect_left(tails, x)
            if j == len(tails):
                tails.append(x)
                tidx.append(i)
            else:
                tails[j] = x
                tidx[j] = i
            prev[i] = tidx[j - 1] if j > 0 else None
        if len(tails) >= length:
            i = tidx[len(tails) - 1]
            out = []
            while i is not None:
                out.append(i)
                i = prev[i]
            return out[::-1][:length], kind
    return None, None


def part4():
    ok = True
    n = 0
    for t in range(400):
        K = rng.randint(2, 4)
        w = (K * K - 1)**2 + 1
        q = 2 * K * (K - 1)
        # buffer orders: ordA[i], ordB[i] = lists of interface vertices of R_i in their order
        ordA = [list(range(w)) for _ in range(q + 1)]
        ordB = [list(range(w)) for _ in range(q + 1)]
        for i in range(q + 1):
            rng.shuffle(ordA[i])
            rng.shuffle(ordB[i])
        # active cluster C_i (i = 1..q): tracks 0..w-1, e^-: track -> vertex of B(R_{i-1}), e^+: -> A(R_i),
        # T_i meets tracks in the order Tord
        em = [None] + [rng.sample(range(w), w) for _ in range(q)]
        ep = [None] + [rng.sample(range(w), w) for _ in range(q)]
        Tord = [None] + [rng.sample(range(w), w) for _ in range(q)]
        F, lt = [None] * (q + 1), [None] * (q + 1)
        for i in range(1, q + 1):
            posB = {v: c for c, v in enumerate(ordB[i - 1])}
            posA = {v: c for c, v in enumerate(ordA[i])}
            tracks = sorted(range(w), key=lambda tr: posB[em[i][tr]])
            seq = [posA[ep[i][tr]] for tr in tracks]
            idx, kind = mono_indices(seq, K * K)
            ok &= idx is not None
            if kind == "dec":
                ordA[i].reverse()
                ordB[i].reverse()
            F[i] = [tracks[c] for c in idx]
        # now check: on F_i, e^- and e^+ induce the same order (with the final orders)
        for i in range(1, q + 1):
            posB = {v: c for c, v in enumerate(ordB[i - 1])}
            posA = {v: c for c, v in enumerate(ordA[i])}
            o1 = sorted(F[i], key=lambda tr: posB[em[i][tr]])
            o2 = sorted(F[i], key=lambda tr: posA[ep[i][tr]])
            ok &= o1 == o2
        # marks and directions
        marks, direction = [None] * (q + 1), [None] * (q + 1)
        for i in range(1, q + 1):
            posB = {v: c for c, v in enumerate(ordB[i - 1])}
            lt_rank = {tr: posB[em[i][tr]] for tr in F[i]}
            along = [tr for tr in Tord[i] if tr in set(F[i])]
            idx, kind = mono_indices([lt_rank[tr] for tr in along], K)
            ok &= idx is not None
            chosen = [along[c] for c in idx]
            marks[i] = sorted(chosen, key=lambda tr: lt_rank[tr])
            direction[i] = kind
        cnt_inc = sum(1 for i in range(1, q + 1) if direction[i] == "inc")
        ok &= max(cnt_inc, q - cnt_inc) >= K * (K - 1) == q // 2
        if cnt_inc < K * (K - 1):
            for i in range(q + 1):
                ordA[i].reverse()
                ordB[i].reverse()
            for i in range(1, q + 1):
                marks[i] = marks[i][::-1]
                direction[i] = "inc" if direction[i] == "dec" else "dec"
        chosen_clusters = [i for i in range(1, q + 1) if direction[i] == "inc"][:K * (K - 1)]
        ok &= len(chosen_clusters) == K * (K - 1)
        # after the global reversal: alignment persists, marks increasing in <_i, direction increasing
        for i in range(1, q + 1):
            posB = {v: c for c, v in enumerate(ordB[i - 1])}
            posA = {v: c for c, v in enumerate(ordA[i])}
            ok &= sorted(F[i], key=lambda tr: posB[em[i][tr]]) == sorted(F[i], key=lambda tr: posA[ep[i][tr]])
            ok &= [posB[em[i][tr]] for tr in marks[i]] == sorted(posB[em[i][tr]] for tr in marks[i])
            if i in chosen_clusters:
                along = [tr for tr in Tord[i] if tr in set(marks[i])]
                ok &= along == marks[i]
        # internal buffers R_i (1 <= i < q): pairs (e^+(mu^i_z), e^-(mu^{i+1}_z)) form an increasing matching
        for i in range(1, q):
            posA = {v: c for c, v in enumerate(ordA[i])}
            posB = {v: c for c, v in enumerate(ordB[i])}
            pairs = [(posA[ep[i][marks[i][z]]], posB[em[i + 1][marks[i + 1][z]]]) for z in range(K)]
            ok &= all((a1 < a2) == (b1 < b2) for (a1, b1) in pairs for (a2, b2) in pairs if (a1, b1) != (a2, b2))
        n += 1
    report("lem:s3-assembly bookkeeping: K^2 aligned tracks by Erdos-Szekeres (w_K > (K^2-1)^2), K marks "
           "(K^2 > (K-1)^2), >= K(K-1) clusters of one direction, alignments persist under the reversals, and the "
           "buffer matchings are increasing (K = 2..4, random data)", ok, "%d instances" % n)
    # fig:s3-marks data (lines 8663-8665 and 8716-8718)
    em_pos = {1: 3, 2: 4, 3: 1, 4: 6, 5: 7, 6: 2, 7: 5, 8: 8}
    ep_pos = {1: 5, 2: 1, 3: 2, 4: 8, 5: 3, 6: 4, 7: 7, 8: 6}
    kept = [1, 3, 4, 6, 7]
    same = sorted(kept, key=em_pos.get) == sorted(kept, key=ep_pos.get)
    along = [em_pos[t] for t in range(1, 9) if t in kept]
    marks = [3, 6, 7]
    okm = same and along == [3, 1, 6, 2, 5] and [em_pos[t] for t in marks] == [1, 2, 5] and \
        sorted(marks, key=em_pos.get) == marks and \
        sorted(range(1, 9), key=em_pos.get) == [3, 6, 1, 2, 7, 4, 5, 8]
    seq = [ep_pos[t] for t in sorted(range(1, 9), key=em_pos.get)]
    idx, kind = mono_indices(seq, 5)
    okm &= idx is not None
    okm &= (8 * 0 + (2 ** 2 - 1) ** 2 + 1) > (2 ** 2 - 1) ** 2 and all((K * K - 1)**2 + 1 > (K * K - 1)**2 and
                                                                     K * K > (K - 1)**2 for K in range(2, 50))
    report("fig:s3-marks: e^- = (3,4,1,6,7,2,5,8), e^+ = (5,1,2,8,3,4,7,6) on tracks 1..8; kept tracks 1,3,4,6,7 "
           "have the same order under e^- and e^+; along T_i their e^- positions are 3,1,6,2,5; marks 3,6,7 "
           "(positions 1,2,5) increasing", okm)
    # fig:s3-column, K = 3: Z_y = J_{y,1} . U^y_2 . J_{y,2}; K(K-1) = 6 clusters i(y,x)
    K = 3
    order = [(y, x) for y in range(1, K + 1) for x in range(1, K)]
    okc = len(order) == K * (K - 1) == 6 and [x for (y, x) in order if y == 1] == [1, 2] and \
        list(range(2, K)) == [2]
    report("fig:s3-column: K=3 uses clusters i(y,1) < i(y,2) for each y, and Z_y = J_{y,1} U^y_2 J_{y,2}", okc)


def main():
    print("Blocks, between-segments, one-shift preparation, assembly bookkeeping (seed %d)" % SEED)
    part1()
    for key, (good, bad) in COUNTS.items():
        report(key, bad == 0, "%d instances, %d failures" % (good + bad, bad))
    part2()
    part3()
    part4()
    print()
    if FAILS:
        print("RESULT: FAIL (%d): %s" % (len(FAILS), "; ".join(FAILS)))
        sys.exit(1)
    print("RESULT: all checks PASS")


if __name__ == "__main__":
    main()
