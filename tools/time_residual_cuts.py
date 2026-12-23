#!/usr/bin/env python3
"""Computational tests for Section 4.2 (sec:time-cuts) of paper/main.tex, first part.

Claims tested (line numbers refer to paper/main.tex):
  def:residual (4128-4144)           the residual digraph N, its arc types (N1)-(N4), seq(R);
                                     the four arc sets are pairwise disjoint, so the type of an arc is
                                     well defined
  sec_time_cuts.arcs_bipartite (4146) every arc of N joins a negative and a positive copy
  sec_time_cuts.no_loops (4147)      N has no loops
  sec_time_cuts.seq_distinct (4148)  the entries of seq(R) are pairwise distinct
  sec_time_cuts.flow_residual (4152-4156)
                                     N is the residual network of the row flow in the split network
                                     Gamma' (capacities 1 on vertices and on arcs outside G, 2 on G)
  fig:residual (4158-4196)           every assertion of the caption (4191-4194)
  def:cuts (4198-4209)               "closed" in its two formulations ("that is", 4201)
  sec_time_cuts.cut_closed (4211)    every cut is closed
  sec_time_cuts.cut_reach_closed (4212)
                                     every vertex reachable in N from a vertex of a cut lies in the cut
  fig:simple-row (4215-4245)         every assertion of the caption (4240-4243)
  lem:order-at-cut (4249-4277)       items (i), (ii), (iii), and the backward path of the proof (4273)

Method: all subsets Omega of V(N) on every instance with at most 4 vertices (all rows up to
relabelling, all arc sets of G) and on 20000 seeded random instances with 5 vertices, and seeded
random instances with 5 to 9 vertices with random sets,
closed sets (closures under the arcs of type (N4)), cuts (closures under reachability in N) and the
cuts of the chain built from the strong components of N.  Exits with status 1 on a FAIL.
"""
import itertools
import random
import sys

FAILS = []
COUNTS = {}


def count(key, k=1):
    COUNTS[key] = COUNTS.get(key, 0) + k


def check(cond, label, detail=""):
    if not cond:
        if callable(detail):
            detail = detail()
        FAILS.append((label, detail))
        if len(FAILS) <= 20:
            print("FAIL", label, detail)
    return cond


def path_arcs(p):
    return [(p[i], p[i + 1]) for i in range(len(p) - 1)]


class Instance:
    """Rows (a linkage), G (vertex and arc sets), Gamma = D(R u G), and the residual digraph N.
    Vertex v of Gamma has index i; its copies are 2i (negative copy v^-) and 2i+1 (positive v^+)."""

    def __init__(self, rows, GV, GE):
        self.rows = [tuple(r) for r in rows]
        self.GE = set(GE)
        self.GV = set(GV) | {v for a in GE for v in a}
        self.RV = set(v for r in self.rows for v in r)
        self.RE = set(a for r in self.rows for a in path_arcs(r))
        verts = sorted(self.RV | self.GV, key=repr)
        self.verts = verts
        self.idx = {v: i for i, v in enumerate(verts)}
        self.n = len(verts)
        self.GammaE = self.RE | self.GE
        ix = self.idx
        m = lambda v: 2 * ix[v]
        p = lambda v: 2 * ix[v] + 1
        self.minus, self.plus = m, p
        self.N1 = {(p(v), m(v)) for v in self.RV}
        self.N2 = {(m(b), p(a)) for (a, b) in self.RE}
        self.N3 = {(m(v), p(v)) for v in verts if v not in self.RV}
        self.N4 = {(p(a), m(b)) for (a, b) in self.GE}
        self.EN = self.N1 | self.N2 | self.N3 | self.N4
        self.NV = 2 * self.n
        self.out = [0] * self.NV
        self.out4 = [0] * self.NV
        for (x, y) in self.EN:
            self.out[x] |= 1 << y
        for (x, y) in self.N4:
            self.out4[x] |= 1 << y
        self.seq = {}
        for r in self.rows:
            s = []
            for v in r:
                s += [m(v), p(v)]
            self.seq[r] = s

    # sets attached to Omega (bitmask over V(N))
    def bef(self, om):
        return {self.verts[i] for i in range(self.n) if om >> (2 * i + 1) & 1}

    def xset(self, om):
        return {self.verts[i] for i in range(self.n) if (om >> (2 * i) & 1) and not (om >> (2 * i + 1) & 1)}

    def is_cut(self, om):
        x = om
        while x:
            b = x & -x
            i = b.bit_length() - 1
            if self.out[i] & ~om:
                return False
            x ^= b
        return True

    def is_closed(self, om):
        """def:cuts first formulation: no arc of type (N4) leaves Omega."""
        x = om
        while x:
            b = x & -x
            i = b.bit_length() - 1
            if self.out4[i] & ~om:
                return False
            x ^= b
        return True

    def is_closed_alt(self, om):
        """def:cuts second formulation: v^- in Omega for every arc (u,v) of G with u^+ in Omega."""
        for (u, v) in self.GE:
            if (om >> self.plus(u) & 1) and not (om >> self.minus(v) & 1):
                return False
        return True

    def simple(self, r, om):
        """def:cuts: the entries of seq(R) in Omega form an initial segment of seq(R)."""
        bits = [om >> x & 1 for x in self.seq[r]]
        k = sum(bits)
        return all(bits[:k]) and not any(bits[k:])

    def reach_closure(self, om):
        res = om
        frontier = om
        while frontier:
            new = 0
            x = frontier
            while x:
                b = x & -x
                i = b.bit_length() - 1
                new |= self.out[i]
                x ^= b
            new &= ~res
            res |= new
            frontier = new
        return res

    def n4_closure(self, om):
        res = om
        changed = True
        while changed:
            changed = False
            x = res
            while x:
                b = x & -x
                i = b.bit_length() - 1
                if self.out4[i] & ~res:
                    res |= self.out4[i]
                    changed = True
                x ^= b
        return res

    def g_paths(self):
        """All paths of G (vertices in V(G), arcs in E(G)), trivial paths included."""
        adj = {v: sorted(b for (a, b) in self.GE if a == v) for v in self.GV}
        out = []
        for s in sorted(self.GV, key=repr):
            stack = [(s,)]
            while stack:
                pth = stack.pop()
                out.append(pth)
                for w in adj[pth[-1]]:
                    if w not in pth:
                        stack.append(pth + (w,))
        return out

    def strong_components(self):
        """Strong components of N (Tarjan), as a list of bitmasks."""
        NV = self.NV
        succ = [[y for y in range(NV) if self.out[x] >> y & 1] for x in range(NV)]
        index = [None] * NV
        low = [0] * NV
        onst = [False] * NV
        st = []
        comps = []
        counter = [0]

        def visit(v):
            index[v] = low[v] = counter[0]
            counter[0] += 1
            st.append(v)
            onst[v] = True
            for w in succ[v]:
                if index[w] is None:
                    visit(w)
                    low[v] = min(low[v], low[w])
                elif onst[w]:
                    low[v] = min(low[v], index[w])
            if low[v] == index[v]:
                c = 0
                while True:
                    w = st.pop()
                    onst[w] = False
                    c |= 1 << w
                    if w == v:
                        break
                comps.append(c)

        for v in range(NV):
            if index[v] is None:
                visit(v)
        return comps


def is_prefix(path, S):
    bits = [v in S for v in path]
    k = sum(bits)
    return all(bits[:k]) and not any(bits[k:])


def is_suffix(path, S):
    return is_prefix(path[::-1], S)


# ----------------------------------------------------------------------------------------------
# claims on the residual digraph itself
# ----------------------------------------------------------------------------------------------

def check_residual(I, tag):
    T = [I.N1, I.N2, I.N3, I.N4]
    disjoint = all(not (T[a] & T[b]) for a in range(4) for b in range(a + 1, 4))
    check(disjoint, "def:residual types pairwise disjoint", tag)
    check(all((x % 2) != (y % 2) for (x, y) in I.EN), "sec_time_cuts.arcs_bipartite (4146)", tag)
    check(all(x != y for (x, y) in I.EN), "sec_time_cuts.no_loops (4147)", tag)
    for r in I.rows:
        s = I.seq[r]
        check(len(s) == 2 * len(r) and len(set(s)) == len(s), "sec_time_cuts.seq_distinct (4148)", tag)
        # lem:order-at-cut proof (4273) / fig:residual caption: the arcs of types (N1), (N2) that come
        # from R form a path in N traversing seq(R) backward
        back = s[::-1]
        arcsR = set(zip(back, back[1:]))
        fromR = {(I.plus(v), I.minus(v)) for v in r} | {(I.minus(b), I.plus(a)) for (a, b) in path_arcs(r)}
        check(arcsR == fromR and arcsR <= I.EN, "lem:order-at-cut backward path (4273)", tag)
    check_flow(I, tag)


def check_flow(I, tag):
    """Flow interpretation (4152-4156).  Network Gamma': nodes v^-, v^+; arc (v^-,v^+) of capacity 1
    for every vertex; arc (u^+,v^-) for every arc (u,v) of Gamma, capacity 2 if (u,v) in E(G), else 1.
    Flow: one unit along each row from st^- to en^+.  Residual network: (x,y) for every arc with flow
    < capacity, and (y,x) for every arc with flow > 0."""
    cap, flow = {}, {}
    for v in I.verts:
        cap[(I.minus(v), I.plus(v))] = 1
    for (a, b) in I.GammaE:
        cap[(I.plus(a), I.minus(b))] = 2 if (a, b) in I.GE else 1
    for k in cap:
        flow[k] = 0
    for r in I.rows:
        for v in r:
            flow[(I.minus(v), I.plus(v))] += 1
        for (a, b) in path_arcs(r):
            flow[(I.plus(a), I.minus(b))] += 1
    feasible = all(0 <= flow[k] <= cap[k] for k in cap)
    net = [0] * I.NV
    for (x, y), f in flow.items():
        net[x] += f
        net[y] -= f
    srcs = {I.minus(r[0]) for r in I.rows}
    snks = {I.plus(r[-1]) for r in I.rows}
    cons = all(net[x] == (1 if x in srcs else 0) - (1 if x in snks else 0) for x in range(I.NV))
    no_antiparallel = all((y, x) not in cap for (x, y) in cap)
    res = {k for k in cap if flow[k] < cap[k]} | {(y, x) for (x, y) in cap if flow[(x, y)] > 0}
    check(feasible and cons and no_antiparallel, "flow interpretation: flow is feasible (4154)", tag)
    check(res == I.EN, "sec_time_cuts.flow_residual (4152-4156): residual network = N",
          lambda: "%s diff=%s" % (tag, sorted(res ^ I.EN)))


# ----------------------------------------------------------------------------------------------
# def:cuts and lem:order-at-cut for one set Omega
# ----------------------------------------------------------------------------------------------

def prepare(I, gpaths):
    """Bitmask data for fast evaluation of def:cuts and lem:order-at-cut on many sets Omega.
    Masks over V(Gamma) use bit i for the vertex of index i."""
    ix = I.idx
    P = []
    for Q in gpaths:
        qi = [ix[v] for v in Q]
        qm = 0
        for i in qi:
            qm |= 1 << i
        suf = set()
        acc = 0
        suf.add(0)
        for i in reversed(qi):
            acc |= 1 << i
            suf.add(acc)
        P.append((qm, suf, Q))
    R = []
    for r in I.rows:
        ri = [ix[v] for v in r]
        rm = 0
        for i in ri:
            rm |= 1 << i
        pre = set([0])
        acc = 0
        firsts = {}
        for j, i in enumerate(ri):
            # Bef cap V(R) equal to the first j vertices: the allowed X-vertex is r[j]
            firsts[acc] = 1 << i
            acc |= 1 << i
            pre.add(acc)
        firsts[acc] = 0
        sm = 0
        for x in I.seq[r]:
            sm |= 1 << x
        segs = set([0])
        acc = 0
        for x in I.seq[r]:
            acc |= 1 << x
            segs.add(acc)
        R.append((rm, pre, firsts, sm, segs, r))
    rv = 0
    for v in I.RV:
        rv |= 1 << ix[v]
    return P, R, rv


def split(I, om):
    bef = x = 0
    for i in range(I.n):
        a = om >> (2 * i) & 1
        b = om >> (2 * i + 1) & 1
        if b:
            bef |= 1 << i
        elif a:
            x |= 1 << i
    return bef, x


def popcount(x):
    return bin(x).count("1")


def check_omega(I, om, prep, tag):
    P, R, rv = prep
    closed = I.is_closed(om)
    cut = I.is_cut(om)
    if I.is_closed_alt(om) != closed:
        check(False, "def:cuts closed: both formulations agree (4201)", tag)
    if cut:
        count("Omega: cuts")
        check(closed, "sec_time_cuts.cut_closed (4211)", tag)
        check(I.reach_closure(om) == om, "sec_time_cuts.cut_reach_closed (4212)", tag)
    if closed:
        count("Omega: closed")
    bef, X = split(I, om)
    # (i)
    if closed:
        k = 0
        for (qm, suf, Q) in P:
            if not qm & X:
                k += 1
                if (qm & bef) not in suf:
                    check(False, "lem:order-at-cut (i) (4252)",
                          lambda: "%s Omega=%s Q=%s" % (tag, bin(om), Q))
            elif (qm & bef) not in suf:
                count("INFO (i) fails if Q meets X(Omega): hypothesis needed")
        count("(i) pairs (closed Omega, path Q of G avoiding X)", k)
    else:
        for (qm, suf, Q) in P:
            if not qm & X and (qm & bef) not in suf:
                count("INFO (i) fails for some non-closed Omega: hypothesis needed")
                break
    # (ii) and (iii)
    allsimple = True
    for (rm, pre, firsts, sm, segs, r) in R:
        if (om & sm) in segs:
            count("(ii) pairs (row simple at Omega)")
            b = bef & rm
            ok = b in pre and (X & rm) & ~firsts.get(b, 0) == 0
            if not ok:
                check(False, "lem:order-at-cut (ii) (4253)",
                      lambda: "%s Omega=%s row=%s" % (tag, bin(om), r))
        else:
            allsimple = False
            if (bef & rm) not in pre or popcount(X & rm) > 1:
                count("INFO (ii) fails for a row that is not simple: hypothesis needed")
    if cut:
        ok = allsimple and (X & ~rv) == 0 and popcount(X) <= len(I.rows)
        check(ok, "lem:order-at-cut (iii) (4254)", lambda: "%s Omega=%s" % (tag, bin(om)))
        if len(I.rows) >= 1 and popcount(X) == len(I.rows):
            count("(iii) equality |X(Omega)| = r >= 1 attained")


def chain_cuts(I, rng):
    """Cuts Omega_i = K_1 u ... u K_i for a random order of the strong components in which every
    arc between distinct components goes from a higher to a lower index."""
    comps = I.strong_components()
    cid = {}
    for j, c in enumerate(comps):
        for v in range(I.NV):
            if c >> v & 1:
                cid[v] = j
    succ = {j: set() for j in range(len(comps))}
    for (x, y) in I.EN:
        if cid[x] != cid[y]:
            succ[cid[x]].add(cid[y])
    # K_1 must have no arcs to unplaced components: repeatedly pick a component all of whose
    # successors are already placed
    placed, order = set(), []
    while len(order) < len(comps):
        avail = [j for j in range(len(comps)) if j not in placed and succ[j] <= placed]
        j = rng.choice(avail)
        order.append(j)
        placed.add(j)
    cuts, om = [0], 0
    for j in order:
        om |= comps[j]
        cuts.append(om)
    return cuts


# ----------------------------------------------------------------------------------------------
# figures
# ----------------------------------------------------------------------------------------------

def test_fig_residual():
    print("fig:residual (lines 4158-4196, caption 4191-4194)")
    I = Instance([("a", "b", "c")], {"c", "w"}, {("c", "w")})
    m, p = I.minus, I.plus
    drawn_N1 = {(p("a"), m("a")), (p("b"), m("b")), (p("c"), m("c"))}
    drawn_N2 = {(m("b"), p("a")), (m("c"), p("b"))}
    drawn_N4 = {(p("c"), m("w"))}
    drawn_N3 = {(m("w"), p("w"))}
    ok = [("w is not a vertex of a row", "w" not in I.RV),
          ("the drawn arcs of each type are exactly the arcs of N of that type",
           I.N1 == drawn_N1 and I.N2 == drawn_N2 and I.N3 == drawn_N3 and I.N4 == drawn_N4),
          ("V(N) consists of the eight drawn copies", I.NV == 8)]
    seq = I.seq[("a", "b", "c")]
    back = seq[::-1]
    ok.append(("the (N1),(N2) arcs from R form the reverse of seq(R)",
               set(zip(back, back[1:])) == drawn_N1 | drawn_N2))
    # positions of the copies in the drawing (x coordinates of the TikZ nodes)
    xpos = {}
    for name, x in [("a", 0), ("b", 3.1), ("c", 6.2), ("w", 9.3)]:
        xpos[m(name)] = x - 0.7
        xpos[p(name)] = x + 0.7
    ok.append(("seq(R) is read from left to right", all(xpos[s] < xpos[t] for s, t in zip(seq, seq[1:]))))
    ok.append(("(N1),(N2) arcs point backward (right to left)",
               all(xpos[x] > xpos[y] for (x, y) in drawn_N1 | drawn_N2)))
    ok.append(("(N3),(N4) arcs point forward (left to right)",
               all(xpos[x] < xpos[y] for (x, y) in drawn_N3 | drawn_N4)))
    for what, good in ok:
        print("  %-70s %s" % (what, "PASS" if good else "FAIL"))
        check(good, "fig:residual", what)


def test_fig_simple_row():
    print("fig:simple-row (lines 4215-4245, caption 4240-4243)")
    I = Instance([("v1", "v2", "v3")], set(), set())
    m, p = I.minus, I.plus
    om = (1 << m("v1")) | (1 << p("v1")) | (1 << m("v2"))
    r = ("v1", "v2", "v3")
    ok = [("R is simple at Omega", I.simple(r, om)),
          ("V(R) cap Bef(Omega) = {v1}", I.bef(om) & set(r) == {"v1"}),
          ("V(R) cap X(Omega) = {v2}", I.xset(om) & set(r) == {"v2"}),
          ("v2 is the first vertex of R outside Bef(Omega), as in lem:order-at-cut (ii)",
           [v for v in r if v not in I.bef(om)][0] == "v2")]
    # general form of the last sentence, for rows with 1..7 vertices and every initial segment
    good_even, good_odd = True, True
    for plen in range(1, 8):
        row = tuple("w%d" % i for i in range(plen))
        J = Instance([row], {"z"}, set())
        s = J.seq[row]
        for L in range(0, 2 * plen + 1):
            om2 = 0
            for x in s[:L]:
                om2 |= 1 << x
            # extra vertices outside seq(R) do not matter
            for extra in (0, (1 << J.minus("z")), (1 << J.minus("z")) | (1 << J.plus("z"))):
                Xr = J.xset(om2 | extra) & set(row)
                if L % 2 == 0:
                    good_even &= (Xr == set())
                else:
                    good_odd &= (Xr == {row[L // 2]})
    ok.append(("segment ending with a positive copy (or empty): no vertex of X(Omega) on R", good_even))
    ok.append(("segment ending with a negative copy v_j^-: V(R) cap X(Omega) = {v_j}", good_odd))
    for what, good in ok:
        print("  %-78s %s" % (what, "PASS" if good else "FAIL"))
        check(good, "fig:simple-row", what)


# ----------------------------------------------------------------------------------------------
# instance families
# ----------------------------------------------------------------------------------------------

def partitions(m, maxpart=None):
    if maxpart is None:
        maxpart = m
    if m == 0:
        yield ()
        return
    for k in range(min(m, maxpart), 0, -1):
        for rest in partitions(m - k, k):
            yield (k,) + rest


def shapes(n):
    for m in range(n + 1):
        for part in partitions(m):
            rows, x = [], 0
            for k in part:
                rows.append(tuple(range(x, x + k)))
                x += k
            yield rows


def random_instance(rng, n):
    verts = list(range(n))
    rng.shuffle(verts)
    r = rng.randint(0, min(4, n))
    m = rng.randint(r, n) if r > 0 else 0
    rowverts = verts[:m]
    cuts = sorted(rng.sample(range(1, m), r - 1)) if r > 1 else []
    bounds = [0] + cuts + [m]
    rows = [tuple(rowverts[bounds[i]:bounds[i + 1]]) for i in range(r)]
    GV = set(verts[m:]) | set(v for v in rowverts if rng.random() < 0.5)
    GE = set()
    pr = rng.choice([0.1, 0.2, 0.3, 0.45])
    for a in verts:
        for b in verts:
            if a != b and rng.random() < pr:
                GE.add((a, b))
    for row in rows:
        for a in path_arcs(row):
            if rng.random() < 0.25:
                GE.add(a)
    return rows, GV, GE


def main():
    print("tools/%s: %s" % (__file__.split("/")[-1], __doc__.strip().splitlines()[0]))
    print("(deterministic: fixed seeds; the saved output was produced with pypy3)")
    print()
    rng = random.Random(4126)
    test_fig_residual()
    test_fig_simple_row()

    print("Exhaustive: every instance with at most 4 vertices (rows up to relabelling, all arc sets")
    print("  of G, V(G) = all vertices), every subset Omega of V(N)")
    for n in range(0, 5):
        pairs = [(a, b) for a in range(n) for b in range(n) if a != b]
        ninst = 0
        for rows in shapes(n):
            for gm in range(1 << len(pairs)):
                GE = {pairs[i] for i in range(len(pairs)) if gm >> i & 1}
                I = Instance(rows, set(range(n)), GE)
                tag = "n=%d rows=%s G=%s" % (n, rows, sorted(GE))
                check_residual(I, tag)
                prep = prepare(I, I.g_paths())
                for om in range(1 << I.NV):
                    check_omega(I, om, prep, tag)
                ninst += 1
        print("  n=%d: %d instances, failures so far %d" % (n, ninst, len(FAILS)))
        count("exhaustive instances", ninst)

    print("Seeded random instances with 5 vertices, every subset Omega of V(N)")
    for it in range(20000):
        rows, GV, GE = random_instance(rng, 5)
        I = Instance(rows, GV, GE)
        tag = "random5#%d" % it
        check_residual(I, tag)
        prep = prepare(I, I.g_paths())
        for om in range(1 << I.NV):
            check_omega(I, om, prep, tag)
        count("random instances with 5 vertices, all Omega")
    print("  failures so far %d" % len(FAILS))

    print("Random instances with 5 to 9 vertices (seeded): random sets, closed sets, cuts, chain cuts")
    for it in range(10000):
        n = rng.randint(5, 9)
        rows, GV, GE = random_instance(rng, n)
        I = Instance(rows, GV, GE)
        tag = "random#%d" % it
        check_residual(I, tag)
        gp = I.g_paths()
        if len(gp) > 3000:
            gp = rng.sample(gp, 3000)
        oms = set()
        for _ in range(40):
            om = rng.getrandbits(I.NV)
            oms.add(om)
            oms.add(I.n4_closure(om))
            oms.add(I.reach_closure(om))
            sparse = 0
            for v in range(I.NV):
                if rng.random() < 0.15:
                    sparse |= 1 << v
            oms.add(I.reach_closure(sparse))
            oms.add(I.n4_closure(sparse))
        for _ in range(3):
            for om in chain_cuts(I, rng):
                oms.add(om)
                check(I.is_cut(om), "chain cut is a cut", tag)
        prep = prepare(I, gp)
        for om in sorted(oms):
            check_omega(I, om, prep, tag)
        count("random instances")
        count("random Omegas", len(oms))

    print()
    print("Counts:")
    for k in sorted(COUNTS):
        print("  %-66s %d" % (k, COUNTS[k]))
    print()
    groups = [("def:residual types disjoint, bipartite (4146), no loops (4147), seq distinct (4148)",
               ("def:residual", "sec_time_cuts.arcs", "sec_time_cuts.no_loops", "sec_time_cuts.seq")),
              ("flow interpretation (4152-4156)", ("flow interpretation", "sec_time_cuts.flow")),
              ("def:cuts closed (4201), cut closed (4211), reach-closed (4212)",
               ("def:cuts", "sec_time_cuts.cut")),
              ("lem:order-at-cut (i), (ii), (iii), backward path (4249-4277)", ("lem:order-at-cut",)),
              ("figures fig:residual, fig:simple-row", ("fig:",))]
    for name, prefixes in groups:
        bad = [f for f in FAILS if f[0].startswith(prefixes)]
        print("%-88s %s" % (name, "PASS" if not bad else "FAIL (%d)" % len(bad)))
    if FAILS:
        print("RESULT: FAIL (%d failures)" % len(FAILS))
        sys.exit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
