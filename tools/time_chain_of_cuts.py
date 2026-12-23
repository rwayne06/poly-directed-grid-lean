#!/usr/bin/env python3
"""Computational tests for Section 4.2 (sec:time-cuts) of paper/main.tex, second part.

Claims tested (line numbers refer to paper/main.tex):
  lem:chain-of-cuts (4345-4391)      the nested chain of cuts, for every order of the strong components
                                     of N in which arcs between components go from higher to lower index
    step 1 (4352-4383)               for every arc e=(u,v) of R outside G and EVERY st(R)-en(R)-separator
                                     S of Gamma-e with |S| <= r-1: S has exactly one vertex on each row
                                     other than R_e; Z contains no end of a row; the claim on V(R) cap Z;
                                     Omega is a cut (each of the four arc types separately); u^+ in Omega,
                                     v^- not in Omega; v^- not reachable from u^+ in N
    step 2-3 (4385-4390)             the cuts Omega_i, the indices a < b
  sec_time_cuts.no_residual_path (4393)
                                     G-minimal => no u^+-v^- path in N for (u,v) in E(R)\\E(G)
  sec_time_cuts.residual_cycle_reroutes (4394)
                                     a u^+-v^- path, closed by (v^-,u^+), describes a linkage with the
                                     same order and terminal sets avoiding (u,v); tested per arc in both
                                     directions, and constructively (exchange of arcs along the cycle)
  fig:separator-cut (4281-4343)      every assertion of the caption (4334-4341)
  fig:residual-cycle (4396-4474)     every assertion of the caption (4462-4472)
  sec_time_cuts.kk15_lemma_2_15 (4476-4478)
                                     at most |R| disjoint paths from the part of R before e to the part
                                     after e in D(R u G), for R G-minimal and e outside G
  line 4480                          the conclusion of lem:chain-of-cuts (tested above); informative
                                     count for the previous wording of the sentence ("arranges the
                                     separators", see tools/time_chain_literal_4479.py)

Method: every G-minimal instance with at most 4 vertices (rows up to relabelling, all arc sets of
G), and seeded random instances with 5 to 11 vertices made G-minimal by repeated rerouting (each
rerouting step replaces R by a linkage of D(R u G)-e, which strictly decreases |E(R)\\E(G)|).
Exits with status 1 on a FAIL.
"""
import itertools
import random
import sys
from collections import deque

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


def is_path(p, E):
    return len(p) >= 1 and len(set(p)) == len(p) and all(a in E for a in path_arcs(p))


# ----------------------------------------------------------------------------------------------
# flows: maximum number of disjoint X-Y-paths, with a linkage attaining it
# ----------------------------------------------------------------------------------------------

def max_linkage(V, E, X, Y):
    S, T = ("S",), ("T",)
    cap, orig = {}, {}

    def add(a, b):
        cap.setdefault(a, {})
        cap.setdefault(b, {})
        orig.setdefault(a, {})
        cap[a][b] = cap[a].get(b, 0) + 1
        orig[a][b] = orig[a].get(b, 0) + 1
        cap[b].setdefault(a, 0)

    for v in sorted(V, key=repr):
        add((v, 0), (v, 1))
    for (a, b) in sorted(E, key=repr):
        add((a, 1), (b, 0))
    for x in sorted(X, key=repr):
        if x in V:
            add(S, (x, 0))
    for y in sorted(Y, key=repr):
        if y in V:
            add((y, 1), T)
    if S not in cap or T not in cap:
        return 0, []
    flow = 0
    while True:
        par = {S: None}
        dq = deque([S])
        while dq and T not in par:
            x = dq.popleft()
            for y, c in cap[x].items():
                if c > 0 and y not in par:
                    par[y] = x
                    dq.append(y)
        if T not in par:
            break
        y = T
        while par[y] is not None:
            x = par[y]
            cap[x][y] -= 1
            cap[y][x] += 1
            y = x
        flow += 1
    f = lambda a, b: orig.get(a, {}).get(b, 0) - cap[a][b] if orig.get(a, {}).get(b, 0) else 0
    paths = []
    for node in orig[S]:
        if f(S, node) == 1:
            v = node[0]
            p = [v]
            cur = (v, 1)
            while True:
                if T in orig.get(cur, {}) and f(cur, T) == 1:
                    break
                nxt = [b for b in orig[cur] if b != T and f(cur, b) == 1]
                b = nxt[0][0]
                p.append(b)
                cur = (b, 1)
            paths.append(tuple(p))
    return flow, paths


# ----------------------------------------------------------------------------------------------
# instances and the residual digraph
# ----------------------------------------------------------------------------------------------

class Instance:
    def __init__(self, rows, GV, GE):
        self.rows = [tuple(r) for r in rows]
        self.GE = set(GE)
        self.GV = set(GV) | {v for a in GE for v in a}
        self.RV = set(v for r in self.rows for v in r)
        self.RE = set(a for r in self.rows for a in path_arcs(r))
        self.V = self.RV | self.GV
        self.E = self.RE | self.GE
        self.st = {r[0] for r in self.rows}
        self.en = {r[-1] for r in self.rows}
        self.rowof = {v: r for r in self.rows for v in r}
        m = lambda v: (v, "-")
        p = lambda v: (v, "+")
        self.m, self.p = m, p
        self.N1 = {(p(v), m(v)) for v in self.RV}
        self.N2 = {(m(b), p(a)) for (a, b) in self.RE}
        self.N3 = {(m(v), p(v)) for v in self.V if v not in self.RV}
        self.N4 = {(p(a), m(b)) for (a, b) in self.GE}
        self.EN = self.N1 | self.N2 | self.N3 | self.N4
        self.NV = {m(v) for v in self.V} | {p(v) for v in self.V}
        self.succ = {x: [] for x in self.NV}
        for (x, y) in sorted(self.EN, key=repr):
            self.succ[x].append(y)

    def reach(self, x):
        seen = {x}
        dq = deque([x])
        while dq:
            a = dq.popleft()
            for b in self.succ[a]:
                if b not in seen:
                    seen.add(b)
                    dq.append(b)
        return seen

    def bfs_path(self, x, y):
        par = {x: None}
        dq = deque([x])
        while dq:
            a = dq.popleft()
            if a == y:
                break
            for b in self.succ[a]:
                if b not in par:
                    par[b] = a
                    dq.append(b)
        if y not in par:
            return None
        out = [y]
        while par[out[-1]] is not None:
            out.append(par[out[-1]])
        return out[::-1]

    def leaves(self, Om, arcs):
        return [(x, y) for (x, y) in arcs if x in Om and y not in Om]

    def is_cut(self, Om):
        return not self.leaves(Om, self.EN)

    def bef(self, Om):
        return {v for v in self.V if self.p(v) in Om}

    def xset(self, Om):
        return {v for v in self.V if self.m(v) in Om and self.p(v) not in Om}

    def minimal(self):
        r = len(self.rows)
        for e in sorted(self.RE - self.GE, key=repr):
            if max_linkage(self.V, self.E - {e}, self.st, self.en)[0] >= r:
                return False
        return True

    def strong_components(self):
        index, low, onst, st, comps = {}, {}, set(), [], []
        counter = [0]
        nodes = sorted(self.NV, key=repr)

        def visit(v):
            index[v] = low[v] = counter[0]
            counter[0] += 1
            st.append(v)
            onst.add(v)
            for w in self.succ[v]:
                if w not in index:
                    visit(w)
                    low[v] = min(low[v], low[w])
                elif w in onst:
                    low[v] = min(low[v], index[w])
            if low[v] == index[v]:
                c = set()
                while True:
                    w = st.pop()
                    onst.discard(w)
                    c.add(w)
                    if w == v:
                        break
                comps.append(frozenset(c))

        for v in nodes:
            if v not in index:
                visit(v)
        return comps


def reach_in(V, E, sources):
    adj = {v: [] for v in V}
    for (a, b) in E:
        if a in adj and b in adj:
            adj[a].append(b)
    seen = set(s for s in sources if s in adj)
    dq = deque(seen)
    while dq:
        a = dq.popleft()
        for b in adj[a]:
            if b not in seen:
                seen.add(b)
                dq.append(b)
    return seen


def is_separator(V, E, X, Y, S):
    """S is an X-Y-separator in (V,E): deleting S leaves no X-Y-path (line 3361)."""
    V2 = V - S
    E2 = {(a, b) for (a, b) in E if a in V2 and b in V2}
    return not (reach_in(V2, E2, X & V2) & (Y & V2))


# ----------------------------------------------------------------------------------------------
# lem:chain-of-cuts, step 1 for one arc and one separator
# ----------------------------------------------------------------------------------------------

def check_step1(I, e, S, tag):
    u, v = e
    r = len(I.rows)
    Re = I.rowof[u]
    others = [R for R in I.rows if R != Re]
    ok_c = (len(S) == r - 1 and S <= I.RV - set(Re)
            and all(len(S & set(R)) == 1 for R in others))
    check(ok_c, "lem:chain-of-cuts step 1c (4356-4359): one vertex of S on each other row",
          lambda: "%s e=%s S=%s" % (tag, e, sorted(S, key=repr)))
    if not ok_c:
        return
    x = {R: next(iter(S & set(R))) for R in others}
    x[Re] = v
    Vm = I.V - S
    Em = {(a, b) for (a, b) in I.E if a in Vm and b in Vm and (a, b) != e}
    Z = reach_in(Vm, Em, I.st - S)
    check(not (Z & I.en), "lem:chain-of-cuts step 1d (4360-4361): Z contains no end of a row", tag)
    claim = all({w for w in R if w in Z} == set(R[:R.index(x[R])]) for R in I.rows)
    check(claim, "lem:chain-of-cuts claim (4364-4369): V(R) cap Z = vertices preceding x_R",
          lambda: "%s e=%s S=%s Z=%s" % (tag, e, sorted(S, key=repr), sorted(Z, key=repr)))
    # every arc of Gamma-e that leaves Z ends in S (fig:separator-cut caption, in general)
    leaveZ = [(a, b) for (a, b) in I.E if a in Z and b not in Z and (a, b) != e]
    check(all(b in S for (a, b) in leaveZ), "arcs of Gamma-e leaving Z end in S", tag)
    Om = {I.m(w) for w in Z} | {I.p(w) for w in Z} | {I.m(w) for w in S}
    for name, arcs in [("N1", I.N1), ("N2", I.N2), ("N3", I.N3), ("N4", I.N4)]:
        check(not I.leaves(Om, arcs), "lem:chain-of-cuts step 1f (4371-4381): no arc of type %s leaves Omega" % name,
              lambda: "%s e=%s S=%s" % (tag, e, sorted(S, key=repr)))
    check(I.bef(Om) == Z and I.xset(Om) == S, "Bef(Omega)=Z and X(Omega)=S", tag)
    check(I.p(u) in Om and I.m(v) not in Om, "lem:chain-of-cuts step 1g (4382): u+ in Omega, v- not", tag)
    count("step 1: (arc, separator) pairs checked")


def check_chain(I, rng, tag, norders=3):
    comps = I.strong_components()
    cid = {x: j for j, c in enumerate(comps) for x in c}
    succ = {j: set() for j in range(len(comps))}
    for (x, y) in I.EN:
        if cid[x] != cid[y]:
            succ[cid[x]].add(cid[y])
    seen_orders = set()
    for _ in range(norders):
        placed, order = set(), []
        while len(order) < len(comps):
            avail = sorted(j for j in range(len(comps)) if j not in placed and succ[j] <= placed)
            j = rng.choice(avail)
            order.append(j)
            placed.add(j)
        if tuple(order) in seen_orders:
            continue
        seen_orders.add(tuple(order))
        K = [comps[j] for j in order]   # K_1..K_M
        M = len(K)
        pos = {x: i + 1 for i, c in enumerate(K) for x in c}
        # every arc between distinct components goes from a higher index to a lower one
        check(all(pos[x] >= pos[y] for (x, y) in I.EN), "component order", tag)
        Om = [set()]
        for c in K:
            Om.append(Om[-1] | c)
        ok = (Om[0] == set() and Om[M] == I.NV and all(Om[i] <= Om[i + 1] for i in range(M))
              and all(I.is_cut(o) for o in Om))
        check(ok, "lem:chain-of-cuts (4346): nested cuts from emptyset to V(N)", tag)
        for (u, v) in sorted(I.RE - I.GE, key=repr):
            a, b = pos[I.p(u)], pos[I.m(v)]
            check(a != b and a < b, "lem:chain-of-cuts step 3 (4387-4390): a < b", tag)
            idx = [i for i in range(1, M + 1) if I.p(u) in Om[i] and I.m(v) not in Om[i]]
            check(len(idx) >= 1 and a in idx, "lem:chain-of-cuts (4347): index i in [M]",
                  lambda: "%s arc=%s" % (tag, (u, v)))
        count("chains checked")
        if M == 0:
            count("chains with M = 0")
        # informative (previous wording of 4480): is X(Omega_a) an st(R)-en(R)-separator of Gamma-e?
        for (u, v) in sorted(I.RE - I.GE, key=repr):
            a = pos[I.p(u)]
            Xa = I.xset(Om[a])
            if not is_separator(I.V, I.E - {(u, v)}, I.st, I.en, Xa):
                count("INFO chain cut Omega_a whose X(Omega_a) is not a separator of Gamma-e")


def exchange(I, e, path):
    """Exchange of arcs along the residual cycle path + (v^-,u^+) (fig:residual-cycle (b)).
    Returns the new linkage (or None) and the number of cycles left over."""
    u, v = e
    cyc = path + [path[0]]
    arcs = list(zip(cyc, cyc[1:]))
    fl = {a: 1 for a in I.RE}
    vf = {w: (1 if w in I.RV else 0) for w in I.V}
    for (x, y) in arcs:
        if (x, y) in I.N4:
            a = (x[0], y[0])
            fl[a] = fl.get(a, 0) + 1
        elif (x, y) in I.N2:
            a = (y[0], x[0])
            fl[a] = fl.get(a, 0) - 1
        elif (x, y) in I.N1:
            vf[x[0]] -= 1
        elif (x, y) in I.N3:
            vf[x[0]] += 1
        else:
            return None, None
    if any(f < 0 or f > 1 for f in fl.values()) or any(f not in (0, 1) for f in vf.values()):
        return None, None
    used = {a for a, f in fl.items() if f == 1}
    nxt, prv = {}, {}
    for (a, b) in used:
        if a in nxt or b in prv:
            return None, None
        nxt[a] = b
        prv[b] = a
    L, seen = [], set()
    for s in sorted(I.st, key=repr):
        p = [s]
        while p[-1] in nxt:
            p.append(nxt[p[-1]])
            if len(p) > len(I.V) + 1:
                return None, None
        L.append(tuple(p))
        seen |= set(p)
    left = used - {a for p in L for a in path_arcs(p)}
    ncyc = 0
    rest = set(a for (a, b) in left)
    while rest:
        a = rest.pop()
        ncyc += 1
        b = nxt[a]
        while b != a:
            if b not in rest:
                return None, None
            rest.discard(b)
            b = nxt[b]
    # vertex flows: the vertices with flow 1 are exactly those on the new paths and cycles
    on = seen | {a for (a, b) in left} | {b for (a, b) in left}
    if on != {w for w in I.V if vf[w] == 1}:
        return None, None
    return L, ncyc


def check_converse(I, tag):
    """Per arc e=(u,v) of R outside G: Gamma-e has an st(R)-en(R)-linkage of order r if and only if
    N has a u^+-v^- path; and the exchange along the residual cycle yields such a linkage."""
    r = len(I.rows)
    for e in sorted(I.RE - I.GE, key=repr):
        u, v = e
        lk = max_linkage(I.V, I.E - {e}, I.st, I.en)[0] >= r
        path = I.bfs_path(I.p(u), I.m(v))
        check(lk == (path is not None), "residual path <=> linkage avoiding e (4393-4394)",
              lambda: "%s e=%s linkage=%s path=%s" % (tag, e, lk, path))
        if path is not None:
            count("residual u+-v- paths (non-minimal arcs)")
            L, ncyc = exchange(I, e, path)
            ok = (L is not None and len(L) == r and {p[0] for p in L} == I.st and {p[-1] for p in L} == I.en
                  and all(is_path(p, I.E - {e}) for p in L)
                  and len({w for p in L for w in p}) == sum(len(p) for p in L))
            check(ok, "residual cycle exchange gives a linkage of Gamma-e with the same terminal sets (4394)",
                  lambda: "%s e=%s path=%s L=%s" % (tag, e, path, L))
            if ok and ncyc:
                count("INFO exchanges that also leave a cycle of arcs (discarded)")
            if ok and sorted((p[0], p[-1]) for p in L) != sorted((p[0], p[-1]) for p in I.rows):
                count("exchanges that change the pairing of starts and ends")


def check_kk15(I, tag):
    r = len(I.rows)
    for e in sorted(I.RE - I.GE, key=repr):
        u, v = e
        R = I.rowof[u]
        P1 = set(R[:R.index(u) + 1])
        P2 = set(R[R.index(v):])
        k = max_linkage(I.V, I.E, P1, P2)[0]
        check(k <= r, "KK15 Lemma 2.15 restatement (4477): at most |R| disjoint P1-P2 paths",
              lambda: "%s e=%s k=%d r=%d" % (tag, e, k, r))
        if k == r:
            count("KK15 bound |R| attained")


def check_minimal_instance(I, rng, tag, all_separators=True):
    r = len(I.rows)
    count("G-minimal instances")
    for e in sorted(I.RE - I.GE, key=repr):
        u, v = e
        check(max_linkage(I.V, I.E - {e}, I.st, I.en)[0] < r, "step 1a (4353-4354)", tag)
        check(I.m(v) not in I.reach(I.p(u)), "sec_time_cuts.no_residual_path (4393); step 1 (4352)", tag)
        verts = sorted(I.V, key=repr)
        nsep = 0
        for k in range(0, r):
            for S in itertools.combinations(verts, k):
                S = set(S)
                if is_separator(I.V, I.E - {e}, I.st, I.en, S):
                    nsep += 1
                    check_step1(I, e, S, tag)
        check(nsep >= 1, "step 1b (4355): a separator with at most r-1 vertices exists (Menger)", tag)
    check_chain(I, rng, tag)
    check_kk15(I, tag)


# ----------------------------------------------------------------------------------------------
# instance families
# ----------------------------------------------------------------------------------------------

def make_minimal(rows, GV, GE):
    """Repeated rerouting: while some arc e of R outside G admits an st(R)-en(R)-linkage of order r
    in D(R u G)-e, replace R by such a linkage."""
    rows = [tuple(r) for r in rows]
    steps = 0
    while True:
        I = Instance(rows, GV, GE)
        r = len(rows)
        for e in sorted(I.RE - I.GE, key=repr):
            val, L = max_linkage(I.V, I.E - {e}, I.st, I.en)
            if val >= r:
                assert {p[0] for p in L} == I.st and {p[-1] for p in L} == I.en and len(L) == r
                assert len(set(a for p in L for a in path_arcs(p)) - I.GE) < len(I.RE - I.GE)
                rows = L
                steps += 1
                break
        else:
            return rows, steps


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
    r = rng.randint(1, min(5, n))
    m = rng.randint(r, n)
    rowverts = verts[:m]
    cuts = sorted(rng.sample(range(1, m), r - 1)) if r > 1 else []
    bounds = [0] + cuts + [m]
    rows = [tuple(rowverts[bounds[i]:bounds[i + 1]]) for i in range(r)]
    GV = set(verts[m:]) | set(v for v in rowverts if rng.random() < 0.5)
    GE = set()
    pr = rng.choice([0.08, 0.15, 0.25, 0.35])
    for a in verts:
        for b in verts:
            if a != b and rng.random() < pr:
                GE.add((a, b))
    for row in rows:
        for a in path_arcs(row):
            if rng.random() < 0.2:
                GE.add(a)
    return rows, GV, GE


# ----------------------------------------------------------------------------------------------
# figures
# ----------------------------------------------------------------------------------------------

def report(items, label):
    for what, good in items:
        print("  %-84s %s" % (what, "PASS" if good else "FAIL"))
        check(good, label, what)


def test_fig_separator_cut(rng):
    print("fig:separator-cut (lines 4281-4343, caption 4334-4341)")
    R1 = ("s1", "y1", "u", "v", "y2", "t1")
    R2 = ("s2", "c", "x2", "d", "t2")
    R3 = ("s3", "g", "x3", "h", "t3")
    GE = {("y1", "x2"), ("c", "x3"), ("h", "g"), ("d", "y2")}
    I = Instance([R1, R2, R3], set(), GE)
    e = ("u", "v")
    S = {"x2", "x3"}
    Vm = I.V - S
    Em = {(a, b) for (a, b) in I.E if a in Vm and b in Vm and (a, b) != e}
    Z = reach_in(Vm, Em, I.st - S)
    shaded = {"s1", "y1", "u", "s2", "c", "s3", "g"}
    xR = {R1: "v", R2: "x2", R3: "x3"}
    Om = {I.m(w) for w in Z} | {I.p(w) for w in Z} | {I.m(w) for w in S}
    leaveZ = [(a, b) for (a, b) in I.E if a in Z and b not in Z]
    items = [
        ("R is a linkage with the three rows, G has four arcs", len(GE) == 4 and len(I.RV) == 16),
        ("R is G-minimal", I.minimal()),
        ("e=(u,v) is an arc of R_1 and not of G", e in I.RE and e not in GE and I.rowof["u"] == R1),
        ("S is an st(R)-en(R)-separator in Gamma-e", is_separator(I.V, I.E - {e}, I.st, I.en, S)),
        ("S has one vertex on each row other than R_e", all(len(S & set(R)) == 1 for R in (R2, R3)) and not S & set(R1)),
        ("Z (reachable from st(R)\\S in Gamma-e-S) is the shaded set", Z == shaded),
        ("every row R meets Z in the vertices that precede x_R (x_{R1}=v)",
         all({w for w in R if w in Z} == set(R[:R.index(xR[R])]) for R in (R1, R2, R3))),
        ("apart from e, every arc of Gamma leaving Z ends in S", all(b in S for (a, b) in leaveZ if (a, b) != e) and e in leaveZ),
        ("(h,g) is an arc of G that enters Z", ("h", "g") in GE and "h" not in Z and "g" in Z),
        ("Omega is a cut", I.is_cut(Om)),
        ("Bef(Omega) = Z and X(Omega) = S", I.bef(Om) == Z and I.xset(Om) == S),
        ("Omega contains u+ but not v-", I.p("u") in Om and I.m("v") not in Om),
        ("all of Gamma is drawn: 16 vertices, 13 row arcs and 4 arcs of G", len(I.V) == 16 and len(I.E) == 17),
    ]
    report(items, "fig:separator-cut")
    check_minimal_instance(I, rng, "fig:separator-cut")


def test_fig_residual_cycle(rng):
    print("fig:residual-cycle (lines 4396-4474, caption 4462-4472)")
    R1 = ("s1", "u", "v", "t1")
    R2 = ("s2", "x", "y", "z", "t2")
    GE = {("u", "z"), ("x", "v")}
    I = Instance([R1, R2], set(), GE)
    e = ("u", "v")
    m, p = I.m, I.p
    path = [p("u"), m("z"), p("y"), m("y"), p("x"), m("v")]
    types = [I.N4, I.N2, I.N1, I.N2, I.N4]
    allT = [I.N1, I.N2, I.N3, I.N4]
    arcs = list(zip(path, path[1:]))
    typed = all(a in t and sum(a in T for T in allT) == 1 for a, t in zip(arcs, types))
    Vm = set(I.V)
    Em = I.E - {e}
    reach_u = reach_in(Vm, Em, {"u"})
    newL = [("s1", "u", "z", "t2"), ("s2", "x", "v", "t1")]
    L, ncyc = exchange(I, e, path)
    removed = I.RE - {a for q in newL for a in path_arcs(q)}
    added = {a for q in newL for a in path_arcs(q)} - I.RE
    freed = I.RV - {w for q in newL for w in q}
    back_rows = {(y[0], x[0]) for (x, y) in arcs + [(m("v"), p("u"))] if (x, y) in I.N2}
    fwd_G = {(x[0], y[0]) for (x, y) in arcs if (x, y) in I.N4}
    items = [
        ("e=(u,v) is not an arc of G", e not in GE),
        ("Gamma-e contains no u-v-path", "v" not in reach_u),
        ("u+,z-,y+,y-,x+,v- is a path of N with arc types (N4),(N2),(N1),(N2),(N4)",
         len(set(path)) == len(path) and typed),
        ("(v-,u+) is an arc of type (N2), closing a cycle", (m("v"), p("u")) in I.N2 and sum((m("v"), p("u")) in T for T in allT) == 1),
        ("the cycle follows G forward on (u,z),(x,v) and the rows backward on e,(x,y),(y,z)",
         fwd_G == {("u", "z"), ("x", "v")} and back_rows == {e, ("x", "y"), ("y", "z")}),
        ("exchanging removes e,(x,y),(y,z), frees y, adds (u,z),(x,v)",
         removed == {e, ("x", "y"), ("y", "z")} and freed == {"y"} and added == {("u", "z"), ("x", "v")}),
        ("the exchange along the cycle gives exactly {(s1,u,z,t2),(s2,x,v,t1)}",
         L is not None and sorted(L) == sorted(newL) and ncyc == 0),
        ("this is a linkage in Gamma-e with the same starts and ends, ends exchanged",
         all(is_path(q, I.E - {e}) for q in newL) and len({w for q in newL for w in q}) == 8
         and {q[0] for q in newL} == I.st and {q[-1] for q in newL} == I.en
         and dict((q[0], q[-1]) for q in newL) == {"s1": "t2", "s2": "t1"}),
        ("R is not G-minimal", not I.minimal()),
        ("the residual path runs backward along the other row R_2",
         any((x, y) in I.N2 and I.rowof[x[0]] == R2 for (x, y) in arcs)),
        ("all of Gamma is drawn: 9 vertices, 7 row arcs and 2 arcs of G", len(I.V) == 9 and len(I.E) == 9),
    ]
    report(items, "fig:residual-cycle")
    check_converse(I, "fig:residual-cycle")


def g_paths_inner_disjoint(I, u, v):
    """u-v-paths of G with no inner vertex on a row."""
    adj = {w: sorted(b for (a, b) in I.GE if a == w) for w in I.GV}
    out = []
    if u not in adj:
        return out
    stack = [(u,)]
    while stack:
        pth = stack.pop()
        if pth[-1] == v and len(pth) >= 2:
            out.append(pth)
            continue
        for w in adj[pth[-1]]:
            if w not in pth and (w == v or w not in I.RV):
                stack.append(pth + (w,))
    return out


def info_examples():
    print("INFO examples for line 4394 (an expository sentence, not a claim used later) and for the previous")
    print("wording of line 4480")
    # line 4394: the exchange along a residual cycle may leave, besides the new linkage, a cycle
    I = Instance([(0, 1, 2, 3)], set(), {(0, 3), (2, 1)})
    e = (0, 1)
    path = I.bfs_path(I.p(0), I.m(1))
    L, ncyc = exchange(I, e, path)
    print("  line 4394: R = {(0,1,2,3)}, G = {(0,3),(2,1)}, e = (0,1); shortest u+-v- path in N: %s"
          % ", ".join("%s%s" % x for x in path))
    print("    exchange gives the linkage %s and %d leftover cycle (1,2,1); the linkage avoids e: %s"
          % (L, ncyc, all(is_path(q, I.E - {e}) for q in L)))
    check(L == [(0, 3)] and ncyc == 1, "INFO example line 4394")
    # previous wording of line 4480: X(Omega_a) of the chain cut need not be a separator of Gamma-e
    I = Instance([("a", "b"), ("c", "d")], set(), set())
    order = [("a", "-"), ("a", "+"), ("b", "-"), ("b", "+"), ("c", "-"), ("c", "+"), ("d", "-"), ("d", "+")]
    pos = {x: i + 1 for i, x in enumerate(order)}
    ok_order = all(pos[x] > pos[y] for (x, y) in I.EN) and len(I.strong_components()) == 8
    Om2 = set(order[:2])
    sep = is_separator(I.V, I.E - {("a", "b")}, I.st, I.en, I.xset(Om2))
    print("  line 4480 (previous wording): R = {(a,b),(c,d)}, G empty, R is G-minimal: %s;" % I.minimal())
    print("    valid order a-,a+,b-,b+,c-,c+,d-,d+: %s;" % ok_order)
    print("    for e = (a,b) the chain cut Omega_2 = {a-,a+} separates a+ from b-, X(Omega_2) = %s,"
          % sorted(I.xset(Om2)))
    print("    which is a separator of Gamma-e: %s (the path c,d remains)" % sep)
    check(I.minimal() and ok_order and not sep and I.is_cut(Om2), "INFO example line 4480")


def main():
    print("tools/%s: %s" % (__file__.split("/")[-1], __doc__.strip().splitlines()[0]))
    print("(deterministic: fixed seeds; the saved output was produced with pypy3)")
    print()
    rng = random.Random(4343)
    test_fig_separator_cut(rng)
    test_fig_residual_cycle(rng)
    info_examples()

    print("Edge cases")
    edge = [
        ([], set(), set(), "empty linkage and empty G (V(N) empty, M = 0)"),
        ([], {0, 1}, {(0, 1)}, "empty linkage, G one arc"),
        ([(0,)], set(), set(), "one trivial row"),
        ([(0, 1)], set(), set(), "r = 1 (separator S empty)"),
        ([(0, 1, 2)], {0, 2}, {(2, 0)}, "r = 1, arc of G backward"),
        ([(0, 1), (2, 3)], set(), set(), "two rows, G empty (example for the previous wording of line 4480)"),
        ([(0, 1), (2,)], {0, 1, 2}, {(0, 2), (2, 1)}, "trivial row on a detour"),
        ([(0, 1, 2)], {0, 1}, {(0, 1)}, "arc of R that is also an arc of G"),
        ([(0, 1, 2), (3, 4, 5)], {1, 4, 6}, {(1, 4), (4, 6), (6, 1)}, "G-cycle through an extra vertex"),
    ]
    for rows, GV, GE, name in edge:
        before = len(FAILS)
        I = Instance(rows, GV, GE)
        if I.minimal():
            check_minimal_instance(I, rng, "edge:" + name)
        check_converse(I, "edge:" + name)
        print("  %-72s minimal=%-5s %s" % (name, I.minimal(), "PASS" if len(FAILS) == before else "FAIL"))

    print("Exhaustive: all instances with at most 4 vertices (rows up to relabelling, all arc sets of G)")
    for n in range(0, 5):
        pairs = [(a, b) for a in range(n) for b in range(n) if a != b]
        nmin = 0
        for rows in shapes(n):
            for gm in range(1 << len(pairs)):
                GE = {pairs[i] for i in range(len(pairs)) if gm >> i & 1}
                I = Instance(rows, set(range(n)), GE)
                tag = "n=%d rows=%s G=%s" % (n, rows, sorted(GE))
                check_converse(I, tag)
                if I.minimal():
                    nmin += 1
                    check_minimal_instance(I, rng, tag)
                else:
                    count("non-minimal instances")
        print("  n=%d: %d G-minimal instances; failures so far %d" % (n, nmin, len(FAILS)))

    print("Random instances with 5 to 11 vertices (seeded), made G-minimal by rerouting")
    for it in range(25000):
        n = rng.randint(5, 11)
        rows, GV, GE = random_instance(rng, n)
        I0 = Instance(rows, GV, GE)
        tag = "random#%d" % it
        check_converse(I0, tag + " (before rerouting)")
        if not I0.minimal():
            count("non-minimal instances")
        rows2, steps = make_minimal(rows, GV, GE)
        count("rerouting steps", steps)
        I = Instance(rows2, GV, GE)
        check(I.minimal(), "repeated rerouting ends with a G-minimal linkage", tag)
        check_minimal_instance(I, rng, tag)
        check_converse(I, tag)
        # internally disjoint u-v-paths of G give u+-v- paths in N (fig:residual-cycle, last sentences)
        for (u, v) in sorted(I0.RE - I0.GE, key=repr):
            for Q in g_paths_inner_disjoint(I0, u, v)[:5]:
                check(I0.m(v) in I0.reach(I0.p(u)), "u-v-path of G internally disjoint from rows gives a u+-v- path", tag)
                count("internally disjoint u-v-paths of G tested")

    print()
    print("Counts:")
    for k in sorted(COUNTS):
        print("  %-72s %d" % (k, COUNTS[k]))
    print()
    groups = [("lem:chain-of-cuts (4345-4391), all steps", ("lem:chain-of-cuts", "step 1", "component order", "Bef(Omega)", "arcs of Gamma-e")),
              ("sec_time_cuts.no_residual_path (4393)", ("sec_time_cuts.no_residual_path",)),
              ("residual path <=> rerouting avoiding e, constructive exchange (4394)", ("residual",)),
              ("KK15 Lemma 2.15 restatement (4476-4478)", ("KK15",)),
              ("fig:separator-cut (4334-4341)", ("fig:separator-cut",)),
              ("fig:residual-cycle (4462-4472)", ("fig:residual-cycle", "u-v-path of G")),
              ("rerouting terminates in a G-minimal linkage", ("repeated rerouting",))]
    for name, prefixes in groups:
        bad = [f for f in FAILS if f[0].startswith(prefixes)]
        print("%-80s %s" % (name, "PASS" if not bad else "FAIL (%d)" % len(bad)))
    print("INFO (previous wording of line 4480, 'arranges the separators'; the revised sentence is the conclusion")
    print("  of lem:chain-of-cuts): the cut Omega_a of the chain separating u+ from v- need not have")
    print("  X(Omega_a) an st(R)-en(R)-separator of Gamma-e; occurrences counted above.")
    if FAILS:
        print("RESULT: FAIL (%d failures)" % len(FAILS))
        sys.exit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
