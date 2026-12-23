#!/usr/bin/env python3
"""Computational test of the readings of the previous wording of line 4480 of paper/main.tex
(Section 4.2, sec:time-cuts).

Previous wording of line 4480: "lem:chain-of-cuts arranges the separators of all arcs of R outside G in
one nested chain of cuts, so that a single clock serves all these arcs."  The separators are those of
lines 4476-4478 (after [KawarabayashiK15, Lemma 2.15]): st(R)-en(R)-separators of Gamma - e,
Gamma = D(R u G).  The revised sentence reads "By lem:chain-of-cuts, one nested chain of cuts separates
the tail of every arc of R outside G from its head, so that a single clock serves all these arcs.",
which is reading (1) below, the conclusion of the lemma.
For a G-minimal linkage R, an arc e = (u,v) of E(R) minus E(G) and a cut Omega of the residual digraph N,
say that Omega SERVES e if u^+ in Omega, v^- not in Omega, and X(Omega) is an st(R)-en(R)-separator of
Gamma - e.  The section "Line 4480" of Paper.Checks (lean/Paper/Checks/Time.lean) distinguishes three
readings of the previous wording:

  (1) loose: the chain separates u^+ from v^- for every such arc (the conclusion of the lemma, and the
      revised wording);
  (2) literal, about the chain the lemma gives: EVERY chain as in the lemma (in particular every chain
      the proof builds from an order of the strong components of N, lines 4385-4386) has, for every
      such arc, a cut that serves it;
  (3) literal, existential: SOME nested chain of cuts has, for every such arc, a cut that serves it.

What is checked (each line of the output says which):
  * the example of Paper.Checks (R = {(a,b),(c,d)}, G empty; the Lean refutation
    Paper.Checks.lem_chain_of_cuts_literal_chain_fails and the Lean instance
    Paper.Checks.lem_chain_of_cuts_literal_chain_exists): reading (2) fails, reading (3) holds;
  * the example of an earlier test (rows (3,2), (4,0,1,5), G = {(2,1),(5,3)}): the least cuts that serve
    the two arcs are not nested, yet a chain serving both exists (so (3) does not follow from taking
    least cuts);
  * random G-minimal instances (seeded; 3 to 14 vertices, 1 to 5 rows of at most 6 vertices, random G
    with up to twice as many arcs as vertices, made G-minimal by rerouting): reading (1)
    (v^- is not reachable from u^+ in N, step 1 of the proof), whether reading (2) fails (some order of
    the strong components gives a chain with an arc that no cut of the chain serves), and whether
    reading (3) holds (search over all maximal chains of cuts, that is, all orders of the strong
    components; every chain of cuts extends to a maximal one);
  * an observation used in the discussion of the review (not a claim of the paper): for a cut Omega with
    u^+ in Omega and v^- not in Omega, X(Omega) separates st(R) from en(R) in Gamma - e if and only if
    every row other than the row of e meets X(Omega).

Method: cuts of N are the unions of strong components closed under the arcs of N (no arc leaves), that
is, the down-sets of the condensation; maximal chains of cuts add one strong component at a time.
Reading (3) is decided by a breadth-first search over pairs (cut, set of arcs served so far), keeping
for each cut only the maximal served sets; reading (2) fails for an arc e iff the full vertex set of N
is reachable from the empty cut through cuts that do not serve e.  Searches above a state limit are
reported as inconclusive.  Deterministic: fixed seeds, results combined in seed order.
Exit status 1 if a check on the explicit examples fails, if reading (1) fails, or if reading (3) has a
counterexample.
"""
import random
import sys
from collections import deque
from multiprocessing import Pool

STATE_LIMIT = 200000


def path_arcs(p):
    return [(p[i], p[i + 1]) for i in range(len(p) - 1)]


# ----------------------------------------------------------------------------------------------
# maximum number of vertex-disjoint X-Y-paths (unit capacities on the split graph), with paths
# ----------------------------------------------------------------------------------------------

def max_linkage(V, E, X, Y):
    S, T = ("S",), ("T",)
    cap = {}
    orig = {}

    def add(a, b):
        cap.setdefault(a, {})
        cap.setdefault(b, {})
        orig.setdefault(a, {})
        cap[a][b] = cap[a].get(b, 0) + 1
        orig[a][b] = orig[a].get(b, 0) + 1
        cap[b].setdefault(a, 0)

    for v in sorted(V):
        add((v, 0), (v, 1))
    for (a, b) in sorted(E):
        add((a, 1), (b, 0))
    for x in sorted(X):
        add(S, (x, 0))
    for y in sorted(Y):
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

    def f(a, b):
        o = orig.get(a, {}).get(b, 0)
        return o - cap[a][b] if o else 0

    paths = []
    for node in sorted(orig[S]):
        if f(S, node) == 1:
            v = node[0]
            p = [v]
            cur = (v, 1)
            while not (T in orig.get(cur, {}) and f(cur, T) == 1):
                b = [w for w in sorted(orig[cur], key=repr) if w != T and f(cur, w) == 1][0][0]
                p.append(b)
                cur = (b, 1)
            paths.append(tuple(p))
    return flow, paths


def separates(V, E, X, Y, S):
    """S meets every X-Y-path of the digraph (V, E)."""
    adj = {v: [] for v in V}
    for (a, b) in E:
        adj[a].append(b)
    start = [x for x in X if x not in S]
    seen = set(start)
    st = list(start)
    while st:
        x = st.pop()
        for y in adj[x]:
            if y not in S and y not in seen:
                seen.add(y)
                st.append(y)
    return not any(y in seen for y in Y)


# ----------------------------------------------------------------------------------------------
# an instance: rows, G, the residual digraph and its strong components
# ----------------------------------------------------------------------------------------------

class Instance:
    def __init__(self, rows, GV, GE):
        self.rows = [tuple(r) for r in rows]
        self.GE = set(GE)
        self.RV = set(v for r in self.rows for v in r)
        self.RE = set(a for r in self.rows for a in path_arcs(r))
        self.V = sorted(self.RV | set(GV) | {v for a in GE for v in a})
        self.E = self.RE | self.GE
        self.st = [r[0] for r in self.rows]
        self.en = [r[-1] for r in self.rows]
        self.rowof = {a: r for r in self.rows for a in path_arcs(r)}
        self.B = sorted(self.RE - self.GE)
        # residual digraph N on V x {0 = -, 1 = +}
        self.NV = [(v, s) for v in self.V for s in (0, 1)]
        succ = {x: [] for x in self.NV}
        for v in self.RV:
            succ[(v, 1)].append((v, 0))                       # (N1)
        for (a, b) in self.RE:
            succ[(b, 0)].append((a, 1))                       # (N2)
        for v in self.V:
            if v not in self.RV:
                succ[(v, 0)].append((v, 1))                   # (N3)
        for (a, b) in self.GE:
            succ[(a, 1)].append((b, 0))                       # (N4)
        for x in succ:
            succ[x].sort()
        self.succ = succ

    def minimal(self):
        r = len(self.rows)
        for e in self.B:
            if max_linkage(self.V, self.E - {e}, self.st, self.en)[0] >= r:
                return False, e
        return True, None

    def reach(self, x):
        seen = {x}
        st = [x]
        while st:
            a = st.pop()
            for b in self.succ[a]:
                if b not in seen:
                    seen.add(b)
                    st.append(b)
        return seen

    def components(self):
        """Strong components of N (Tarjan, iterative) and the successor masks of the condensation."""
        index, low, onst, stack, comps = {}, {}, set(), [], []
        counter = [0]
        for v0 in self.NV:
            if v0 in index:
                continue
            work = [(v0, 0)]
            index[v0] = low[v0] = counter[0]
            counter[0] += 1
            stack.append(v0)
            onst.add(v0)
            while work:
                v, i = work[-1]
                if i < len(self.succ[v]):
                    work[-1] = (v, i + 1)
                    w = self.succ[v][i]
                    if w not in index:
                        index[w] = low[w] = counter[0]
                        counter[0] += 1
                        stack.append(w)
                        onst.add(w)
                        work.append((w, 0))
                    elif w in onst:
                        low[v] = min(low[v], index[w])
                else:
                    work.pop()
                    if work:
                        u = work[-1][0]
                        low[u] = min(low[u], low[v])
                    if low[v] == index[v]:
                        comp = []
                        while True:
                            w = stack.pop()
                            onst.discard(w)
                            comp.append(w)
                            if w == v:
                                break
                        comps.append(sorted(comp))
        cid = {x: i for i, c in enumerate(comps) for x in c}
        succmask = [0] * len(comps)
        for x in self.NV:
            for y in self.succ[x]:
                if cid[x] != cid[y]:
                    succmask[cid[x]] |= 1 << cid[y]
        return comps, cid, succmask

    def xset(self, Om):
        return {v for v in self.V if (v, 0) in Om and (v, 1) not in Om}


class Chains:
    """Maximal chains of cuts of N for one instance, with the served arcs of each cut."""

    def __init__(self, inst):
        self.inst = inst
        self.comps, self.cid, self.succmask = inst.components()
        self.m = len(self.comps)
        self.full = (1 << self.m) - 1
        self.nb = len(inst.B)
        self.allserved = (1 << self.nb) - 1
        self.cache = {}
        self.fact_checks = 0
        self.fact_fails = []

    def members(self, mask):
        Om = set()
        for c in range(self.m):
            if mask >> c & 1:
                Om.update(self.comps[c])
        return Om

    def served(self, mask):
        """Bit j is set iff the cut `mask` serves the j-th arc of B; also checks the observation."""
        if mask in self.cache:
            return self.cache[mask]
        inst = self.inst
        Om = self.members(mask)
        X = inst.xset(Om)
        res = 0
        for j, (u, v) in enumerate(inst.B):
            if (u, 1) in Om and (v, 0) not in Om:
                sep = separates(inst.V, inst.E - {(u, v)}, inst.st, inst.en, X)
                rows_met = all(any(w in X for w in r) for r in inst.rows if r != inst.rowof[(u, v)])
                self.fact_checks += 1
                if sep != rows_met and len(self.fact_fails) < 3:
                    self.fact_fails.append((inst.rows, sorted(inst.GE), sorted(Om), (u, v)))
                if sep:
                    res |= 1 << j
        self.cache[mask] = res
        return res

    def next_masks(self, mask):
        for c in range(self.m):
            if not (mask >> c & 1) and (self.succmask[c] & ~mask) == 0:
                yield mask | (1 << c)

    def exists_chain(self):
        """Reading (3): some maximal chain serves every arc. Returns True, False or None (limit)."""
        best = {0: [0]}
        dq = deque([0])
        states = 0
        while dq:
            mask = dq.popleft()
            for got in best[mask]:
                if mask == self.full and got == self.allserved:
                    return True
            for nm in self.next_masks(mask):
                s = self.served(nm)
                for got in best[mask]:
                    g = got | s
                    lst = best.get(nm)
                    if lst is None:
                        best[nm] = [g]
                        dq.append(nm)
                        states += 1
                    elif not any((g | h) == h for h in lst):
                        best[nm] = [h for h in lst if (h | g) != g] + [g]
                        states += 1
                    if states > STATE_LIMIT:
                        return None
        return any(g == self.allserved for g in best.get(self.full, []))

    def failing_order(self, j):
        """Reading (2) fails for arc j: the full cut is reachable through cuts not serving arc j."""
        seen = {0}
        dq = deque([0])
        while dq:
            mask = dq.popleft()
            if mask == self.full:
                return True
            for nm in self.next_masks(mask):
                if nm not in seen and not (self.served(nm) >> j & 1):
                    seen.add(nm)
                    if len(seen) > STATE_LIMIT:
                        return None
                    dq.append(nm)
        return False

    def order_serves(self, order):
        """For an explicit order of the vertices of N (singleton components), check that it is an
        order as in the proof (every prefix is a cut) and return the arcs its chain serves."""
        inst = self.inst
        got = set()
        prefix = set()
        for x in order:
            prefix.add(x)
            for a in prefix:
                for b in inst.succ[a]:
                    if b not in prefix:
                        return None
            X = inst.xset(prefix)
            for (u, v) in inst.B:
                if (u, 1) in prefix and (v, 0) not in prefix and \
                        separates(inst.V, inst.E - {(u, v)}, inst.st, inst.en, X):
                    got.add((u, v))
        return got

    def least_serving_cuts(self):
        """All cuts (down-sets), and for each arc the intersection of the cuts that serve it."""
        seen = {0}
        st = [0]
        while st:
            mask = st.pop()
            for nm in self.next_masks(mask):
                if nm not in seen:
                    seen.add(nm)
                    st.append(nm)
        least = {}
        for j in range(self.nb):
            serving = [mk for mk in seen if self.served(mk) >> j & 1]
            if not serving:
                least[j] = None
                continue
            inter = self.full
            for mk in serving:
                inter &= mk
            least[j] = (inter, inter in serving)
        return least


# ----------------------------------------------------------------------------------------------
# random G-minimal instances
# ----------------------------------------------------------------------------------------------

def random_instance(rng):
    n = rng.randint(3, 14)
    verts = list(range(n))
    rng.shuffle(verts)
    r = rng.randint(1, 5)
    rows, idx = [], 0
    for _ in range(r):
        if idx >= n:
            break
        L = rng.randint(1, min(6, n - idx))
        rows.append(verts[idx:idx + L])
        idx += L
    extra = verts[idx:]
    GV = set(extra[:rng.randint(0, len(extra))])
    pool = [v for row in rows for v in row] + sorted(GV)
    GE = set()
    if len(pool) >= 2:
        for _ in range(rng.randint(0, 2 * len(pool))):
            a, b = rng.sample(pool, 2)
            GE.add((a, b))
    return rows, GV, GE


def make_minimal(rows, GV, GE):
    """Reroute until G-minimal: replace R by a linkage of order |R| of D(R u G) - e with the same
    starts and ends; each step strictly decreases |E(R) minus E(G)|."""
    while True:
        inst = Instance(rows, GV, GE)
        ok, e = inst.minimal()
        if ok:
            return inst
        flow, paths = max_linkage(inst.V, inst.E - {e}, inst.st, inst.en)
        rows = [list(p) for p in paths]


def trial(seed):
    rng = random.Random(seed)
    rows, GV, GE = random_instance(rng)
    inst = make_minimal(rows, GV, GE)
    if not inst.B:
        return ("noarc",)
    # reading (1): v^- not reachable from u^+ in N
    l1 = all((v, 0) not in inst.reach((u, 1)) for (u, v) in inst.B)
    ch = Chains(inst)
    if ch.m > 40:
        return ("big",)
    l3 = ch.exists_chain()
    l2fail = False
    l2inc = False
    for j in range(ch.nb):
        res = ch.failing_order(j)
        if res is None:
            l2inc = True
        elif res:
            l2fail = True
            break
    return ("ok", l1, l3, l2fail, l2inc, len(inst.rows), ch.nb, ch.fact_checks, ch.fact_fails,
            (inst.rows, sorted(inst.GE)) if l3 is False or not l1 else None)


# ----------------------------------------------------------------------------------------------
# main
# ----------------------------------------------------------------------------------------------

FAILS = []


def report(label, cond):
    print(f"  {label:<92} {'PASS' if cond else 'FAIL'}")
    if not cond:
        FAILS.append(label)


def explicit_examples():
    print("Example of Paper.Checks (section Line 4480): R = {(a,b),(c,d)} = {(0,1),(2,3)}, G empty")
    inst = Instance([[0, 1], [2, 3]], set(), set())
    report("R is G-minimal", inst.minimal()[0])
    ch = Chains(inst)
    report("the strong components of N are the 8 single vertices", ch.m == 8)
    o1 = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)]
    got1 = ch.order_serves(o1)
    report("a^-,a^+,b^-,b^+,c^-,c^+,d^-,d^+ is an order as in the proof (every prefix is a cut)",
           got1 is not None)
    report("  ... and no cut of its chain serves e = (a,b): reading (2) fails", got1 is not None
           and (0, 1) not in got1)
    o2 = [(2, 0), (0, 0), (0, 1), (2, 1), (1, 0), (3, 0), (1, 1), (3, 1)]
    got2 = ch.order_serves(o2)
    report("c^-,a^-,a^+,c^+,b^-,d^-,b^+,d^+ is an order as in the proof", got2 is not None)
    report("  ... and its chain serves both arcs (Omega_3 for (a,b), Omega_5 for (c,d)): reading (3)",
           got2 == {(0, 1), (2, 3)})
    report("the search finds a chain serving both arcs", ch.exists_chain() is True)
    report("the search finds an order whose chain serves no cut for (a,b)", ch.failing_order(0) is True)

    print("Example of an earlier test: rows (3,2), (4,0,1,5), G = {(2,1),(5,3)}")
    inst = Instance([[3, 2], [4, 0, 1, 5]], set(), {(2, 1), (5, 3)})
    report("R is G-minimal", inst.minimal()[0])
    ch = Chains(inst)
    least = ch.least_serving_cuts()
    ok = all(least[j] is not None and least[j][1] for j in range(ch.nb))
    report("every arc of R outside G is served by some cut, and by a least such cut", ok)
    if ok:
        ms = [least[j][0] for j in range(ch.nb)]
        nested = all((a & b) == a or (a & b) == b for a in ms for b in ms)
        report("the least serving cuts of the arcs are not nested", not nested)
    report("a chain serving all arcs exists nevertheless (reading (3))", ch.exists_chain() is True)


def main():
    lo, hi = 0, 100000
    if len(sys.argv) >= 3:
        lo, hi = int(sys.argv[1]), int(sys.argv[2])
    print("tools/time_chain_literal_4479.py: the readings of the previous wording of line 4480")
    print("(lem:chain-of-cuts 'arranges the separators'; the revised wording is reading (1))")
    print("(deterministic: fixed seeds; the saved output was produced with pypy3)")
    print()
    explicit_examples()
    print()
    stats = {"noarc": 0, "big": 0, "tested": 0, "l1_fail": 0, "l3_true": 0, "l3_false": 0,
             "l3_inconclusive": 0, "l2_fails": 0, "l2_inconclusive_only": 0, "fact_checks": 0,
             "fact_fails": 0}
    by_rows = {}
    examples = []
    fact_examples = []
    with Pool(6) as pool:
        for res in pool.imap(trial, range(lo, hi), chunksize=50):
            if res[0] != "ok":
                stats[res[0]] += 1
                continue
            _, l1, l3, l2fail, l2inc, r, nb, fc, ff, ex = res
            stats["tested"] += 1
            by_rows[r] = by_rows.get(r, 0) + 1
            if not l1:
                stats["l1_fail"] += 1
            if l3 is True:
                stats["l3_true"] += 1
            elif l3 is False:
                stats["l3_false"] += 1
            else:
                stats["l3_inconclusive"] += 1
            if l2fail:
                stats["l2_fails"] += 1
            elif l2inc:
                stats["l2_inconclusive_only"] += 1
            stats["fact_checks"] += fc
            stats["fact_fails"] += len(ff)
            if ex is not None and len(examples) < 5:
                examples.append(ex)
            if ff and len(fact_examples) < 3:
                fact_examples.extend(ff)
    print(f"Random instances: seeds {lo}..{hi - 1}, 3 to 14 vertices of Gamma, 1 to 5 rows, random G,")
    print("made G-minimal by rerouting; instances without an arc of R outside G are skipped")
    print(f"  G-minimal instances with an arc of R outside G: {stats['tested']} "
          f"(by number of rows: {dict(sorted(by_rows.items()))}); skipped: {stats['noarc']} without such "
          f"an arc, {stats['big']} with more than 40 strong components")
    report(f"reading (1): v^- not reachable from u^+ in N for every arc (step 1), {stats['tested']} instances",
           stats["l1_fail"] == 0)
    report(f"reading (3): a chain serving every arc exists in {stats['l3_true']} instances; "
           f"no counterexample", stats["l3_false"] == 0)
    print(f"  INFO reading (3): {stats['l3_inconclusive']} instances inconclusive (state limit {STATE_LIMIT})")
    print(f"  INFO reading (2): in {stats['l2_fails']} of {stats['tested']} instances some order of the strong "
          f"components gives a chain (one the proof may build)")
    print(f"       with an arc that no cut of the chain serves; inconclusive for {stats['l2_inconclusive_only']}")
    print(f"  INFO observation (not a claim of the paper): {stats['fact_checks']} checks of 'X(Omega) separates "
          f"Gamma - e iff every other row meets X(Omega)',")
    print(f"       {stats['fact_fails']} exceptions")
    for ex in fact_examples:
        print("       exception:", ex)
    for ex in examples:
        print("  COUNTEREXAMPLE (rows, G):", ex)
    print()
    print("Conclusion: reading (1) is the lemma (proved in Lean) and what the revised line 4480 says; reading (2)")
    print("is false (refuted in Lean on the example); reading (3) holds on every instance searched to the end,")
    print("but the paper does not prove it, and the revised wording no longer suggests it.")
    print("RESULT:", "PASS" if not FAILS else "FAIL " + "; ".join(FAILS))
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    main()
