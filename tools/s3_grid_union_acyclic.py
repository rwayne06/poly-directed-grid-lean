#!/usr/bin/env python3
"""Acyclic grids (def:s3-grid, main.tex lines 8109-8120) and the claim of line 8123.

Line 8123: "In [ReedRST96], the union of the grid is also required to be acyclic, which follows from
conditions (W1)-(W3)."  Lean: Paper.Statements.def_s3_grid.union_acyclic: every acyclic grid in the
sense of the whole definition (IsAcyclicGrid F K U Z) has an acyclic union (gridUnion K U Z, the
union of the rows and the columns, line 8118).

The conditions are implemented literally, as in lean/Paper/Defs/Stage3.lean:
  base   K >= 1; the rows U_1..U_K and the columns Z_1..Z_K are paths of the host digraph F
         (non-empty lists without repetition whose consecutive entries are arcs of F); the rows are
         pairwise disjoint, and so are the columns (GridBase);
  (W1)   for all x, y in [K], the subgraph U_x cap Z_y (common vertices AND common arcs) is a path,
         that is, the digraph of a non-empty list without repetition (GridW1, IsPathDigraph);
  (W2)   for all x and y < y', the row U_x meets Z_y before Z_y' (MeetsBefore: Z_y cap U_x and
         Z_y' cap U_x are paths with disjoint vertex sets, and every vertex of the first precedes
         every vertex of the second on U_x);
  (W3)   the same with rows and columns exchanged.
The union is the digraph formed by the vertices and arcs of all rows and columns.  It is acyclic if
it has no cycle; this is decided by a topological order, and every cycle found is checked to be a
cycle in the sense of Section 3.1 (at least two distinct vertices, consecutive vertices and the last
and first vertex joined by arcs of the union).

Part A (exhaustive).  F is the complete digraph on n vertices (two opposite arcs between any two
  vertices, so F has many cycles), and every path of F is a candidate row or column.  Since all
  conditions are invariant under renaming the vertices, the rows are fixed up to renaming
  (U_1 = 0, 1, ..., U_2 = next vertices, ...), and all columns are enumerated; the number of grids on
  the labelled vertex set [n] is also printed.  K = 1 and K = 2, for n <= 8.
Part B (random, fixed seed), K = 1..4.  Rows and columns are assembled from random cells (1-3
  vertices), private gaps and tails (0-2 vertices), so that the grid has the general form allowed by
  the definition; then 0-3 random mutations are applied (a vertex moved into another row or column, a
  vertex deleted, a segment reversed, two neighbours swapped, a vertex of one path inserted into
  another), and the result is kept if it satisfies the conditions (a mutated instance is often no
  longer a grid).  The host F is the union plus random extra arcs, one of which reverses an arc of
  the union, so that F has a cycle.  (Random rows and columns without this structure are almost never
  grids for K >= 2; the small grids without structure are those of Part A.)
  For every grid found: the union is acyclic, and the potential of the Lean proof
  (lean/Paper/Proofs/Stage3aUnion.lean) behaves as the proof says: with rho, kappa, pi as there,
  along every arc uv of a column Z_y, kappa(u) = kappa(v) = 2y and rho(u) <= rho(v), with
  pi(u) < pi(v) if rho(u) = rho(v); symmetrically along the arcs of rows; hence (rho + kappa, pi)
  increases strictly in the lexicographic order along every arc of the union.
Part C (controls: the conditions that the claim needs).
  C1 the arc part of (W1) dropped: "U_x cap Z_y is a path" replaced, in (W1) and in the path
     conditions of (W2) and (W3), by its vertex part "U_x and Z_y have a common vertex";
  C2 the arc part of (W1) dropped, keeping the vertex structure of a path: the common vertices of
     U_x and Z_y form a non-empty segment of U_x and a non-empty segment of Z_y (in any order);
     with C1 and C2 the enumerations of Parts A and B find grids with a cyclic union, so the test
     detects cycles, and the claim depends on the common arcs required by (W1);
  C3 the rows not disjoint: the instance U_1 = (r11, a, r12), U_2 = (r21, r22, a), Z_1 = (r11, r21),
     Z_2 = (r12, r22) satisfies (W1)-(W3) and every other condition except the disjointness of the
     rows, and its union has the cycle a, r12, r22; so the hypothesis of the claim is the whole
     definition, not only (W1)-(W3).
"""
import itertools
import math
import random
import sys

SEED = 8122
FAILS = []


def report(name, ok, detail=""):
    print(("PASS" if ok else "FAIL") + "  " + name + (("  [" + detail + "]") if detail else ""))
    if not ok:
        FAILS.append(name)


# ---------------------------------------------------------------- digraphs of paths, intersections
def arcs_of(P):
    return set(zip(P, P[1:]))


def is_path_digraph(verts, arcs):
    """IsPathDigraph: the digraph (verts, arcs) is listGraph Y for a non-empty list Y without
    repetition."""
    if not verts or len(arcs) != len(verts) - 1:
        return False
    succ, has_pred = {}, set()
    for a, b in arcs:
        if a not in verts or b not in verts or a in succ or b in has_pred:
            return False
        succ[a] = b
        has_pred.add(b)
    starts = [x for x in verts if x not in has_pred]
    if len(starts) != 1:
        return False
    x, seen = starts[0], 1
    while x in succ:
        x = succ[x]
        seen += 1
        if seen > len(verts):
            return False
    return seen == len(verts)


def cell_literal(P, Q):
    """(W1) as stated: the subgraph intersection of the paths P and Q is a path."""
    return is_path_digraph(set(P) & set(Q), arcs_of(P) & arcs_of(Q))


def cell_vertex(P, Q):
    """Control C1: only the vertex part, P and Q have a common vertex."""
    return bool(set(P) & set(Q))


def is_segment(P, S):
    idx = sorted(i for i, x in enumerate(P) if x in S)
    return bool(idx) and idx[-1] - idx[0] + 1 == len(idx)


def cell_segment(P, Q):
    """Control C2: the common vertices form a non-empty segment of P and of Q (arcs ignored)."""
    S = set(P) & set(Q)
    return bool(S) and is_segment(P, S) and is_segment(Q, S)


def precedes(Q, u, v):
    """Precedes Q u v: u != v and u occurs at a smaller index of Q than v."""
    if u == v:
        return False
    iu = [i for i, x in enumerate(Q) if x == u]
    iv = [j for j, x in enumerate(Q) if x == v]
    return any(i < j for i in iu for j in iv)


def meets_before(Q, X, X2, cellok):
    """MeetsBefore Q (listGraph X) (listGraph X2), with the path conditions given by cellok."""
    if not (cellok(X, Q) and cellok(X2, Q)):
        return False
    A, B = set(X) & set(Q), set(X2) & set(Q)
    if A & B:
        return False
    return all(precedes(Q, u, v) for u in A for v in B)


def is_path_in(F_arcs, F_verts, P):
    return (len(P) > 0 and len(set(P)) == len(P) and all(x in F_verts for x in P)
            and all(e in F_arcs for e in zip(P, P[1:])))


def is_grid(K, U, Z, cellok, F=None, rows_disjoint=True):
    """IsAcyclicGrid F K U Z (U, Z: dicts on 1..K), with (W1) given by cellok; F = None means that F
    is the union of the rows and columns (the paths are then paths of F automatically)."""
    if K < 1:
        return False
    for P in list(U.values()) + list(Z.values()):
        if not P or len(set(P)) != len(P):
            return False
        if F is not None and not is_path_in(F[1], F[0], P):
            return False
    idx = range(1, K + 1)
    if rows_disjoint and any(set(U[x]) & set(U[x2]) for x in idx for x2 in idx if x < x2):
        return False
    if any(set(Z[y]) & set(Z[y2]) for y in idx for y2 in idx if y < y2):
        return False
    if not all(cellok(U[x], Z[y]) for x in idx for y in idx):
        return False
    if not all(meets_before(U[x], Z[y], Z[y2], cellok) for x in idx for y in idx for y2 in idx
               if y < y2):
        return False
    return all(meets_before(Z[y], U[x], U[x2], cellok) for y in idx for x in idx for x2 in idx
               if x < x2)


def union_of(K, U, Z):
    V, A = set(), set()
    for P in list(U.values()) + list(Z.values()):
        V |= set(P)
        A |= arcs_of(P)
    return V, A


def find_cycle(V, A):
    """None if (V, A) is acyclic (topological order), otherwise a cycle as a list of vertices."""
    succ = {x: [] for x in V}
    indeg = {x: 0 for x in V}
    for a, b in sorted(A, key=repr):
        succ[a].append(b)
        indeg[b] += 1
    stack = sorted((x for x in V if indeg[x] == 0), key=repr)
    done = 0
    while stack:
        x = stack.pop()
        done += 1
        for y in succ[x]:
            indeg[y] -= 1
            if indeg[y] == 0:
                stack.append(y)
    if done == len(V):
        return None
    # every remaining vertex has a remaining predecessor: walk backwards until a vertex repeats
    rest = {x for x in V if indeg[x] > 0}
    pred = {}
    for a, b in sorted(A, key=repr):
        if a in rest and b in rest and b not in pred:
            pred[b] = a
    x = min(rest, key=repr)
    seen = []
    while x not in seen:
        seen.append(x)
        x = pred[x]
    cyc = seen[seen.index(x):]
    cyc.reverse()
    return cyc


def is_cycle(A, C):
    """IsCycle (Section 3.1): at least 2 distinct vertices, consecutive arcs, and the closing arc."""
    return (len(C) >= 2 and len(set(C)) == len(C) and all(e in A for e in zip(C, C[1:]))
            and (C[-1], C[0]) in A)


def potential_ok(K, U, Z):
    """The potential of the Lean proof of def_s3_grid.union_acyclic (Proofs/Stage3aUnion.lean)."""
    rowof, colof, posU, posZ = {}, {}, {}, {}
    for x in range(1, K + 1):
        for i, v in enumerate(U[x]):
            rowof[v], posU[v] = x, i
    for y in range(1, K + 1):
        for i, v in enumerate(Z[y]):
            colof[v], posZ[v] = y, i

    def rho(v):
        if v in rowof:
            return 2 * rowof[v]
        Zy = Z[colof[v]]
        return 2 * sum(1 for x in range(1, K + 1)
                       if any(w in rowof and rowof[w] == x and posZ[w] < posZ[v] for w in Zy)) + 1

    def kappa(v):
        if v in colof:
            return 2 * colof[v]
        Ux = U[rowof[v]]
        return 2 * sum(1 for y in range(1, K + 1)
                       if any(w in colof and colof[w] == y and posU[w] < posU[v] for w in Ux)) + 1

    def pi(v):
        return posU[v] if v in rowof else posZ[v]

    for y in range(1, K + 1):
        for u, v in zip(Z[y], Z[y][1:]):
            if not (kappa(u) == kappa(v) == 2 * y and rho(u) <= rho(v)):
                return False
            if rho(u) == rho(v) and not pi(u) < pi(v):
                return False
            if not (rho(u) + kappa(u), pi(u)) < (rho(v) + kappa(v), pi(v)):
                return False
    for x in range(1, K + 1):
        for u, v in zip(U[x], U[x][1:]):
            if not (rho(u) == rho(v) == 2 * x and kappa(u) <= kappa(v)):
                return False
            if kappa(u) == kappa(v) and not pi(u) < pi(v):
                return False
            if not (rho(u) + kappa(u), pi(u)) < (rho(v) + kappa(v), pi(v)):
                return False
    return True


class Tally:
    def __init__(self):
        self.valid = 0
        self.cyclic = 0
        self.pot_bad = 0
        self.example = None
        self.bad_cycle = 0

    def add(self, K, U, Z, potential=False):
        self.valid += 1
        V, A = union_of(K, U, Z)
        cyc = find_cycle(V, A)
        if cyc is not None:
            self.cyclic += 1
            if not is_cycle(A, cyc):
                self.bad_cycle += 1
            if self.example is None:
                self.example = (dict(U), dict(Z), cyc)
        if potential and not potential_ok(K, U, Z):
            self.pot_bad += 1


def fmt_example(ex):
    if ex is None:
        return "none"
    U, Z, cyc = ex
    return "U = %s, Z = %s, cycle %s" % ([list(U[k]) for k in sorted(U)],
                                         [list(Z[k]) for k in sorted(Z)], list(cyc))


# ---------------------------------------------------------------- Part A: exhaustive enumeration
def all_paths(n):
    for r in range(1, n + 1):
        yield from itertools.permutations(range(n), r)


def falling(n, r):
    return math.factorial(n) // math.factorial(n - r)


def enum_K1(n, cellok, tally, potential):
    """K = 1: U_1 = (0, ..., a-1), Z_1 any path of the complete digraph on [n]; returns the number of
    grids on the labelled vertex set [n]."""
    labelled = 0
    paths = list(all_paths(n))
    for a in range(1, n + 1):
        U = {1: tuple(range(a))}
        cnt = 0
        for Zp in paths:
            Z = {1: Zp}
            if cellok(U[1], Zp):          # (W2), (W3) are void for K = 1; the base holds
                cnt += 1
                tally.add(1, U, Z, potential)
        labelled += cnt * falling(n, a)
    return labelled


def enum_K2(n, cellok, tally, potential):
    """K = 2: U_1 = (0, ..., a-1), U_2 = (a, ..., a+b-1); all pairs of disjoint paths (Z_1, Z_2) of
    the complete digraph on [n]; returns the number of grids on the labelled vertex set [n]."""
    labelled = 0
    paths = list(all_paths(n))
    for a in range(1, n + 1):
        for b in range(1, n - a + 1):
            U = {1: tuple(range(a)), 2: tuple(range(a, a + b))}
            # columns: (W1) for both rows and (W3) for this column
            cand = []
            for Zp in paths:
                if cellok(U[1], Zp) and cellok(U[2], Zp) and meets_before(Zp, U[1], U[2], cellok):
                    mask = 0
                    for v in Zp:
                        mask |= 1 << v
                    cand.append((Zp, mask))
            cnt = 0
            for Z1, m1 in cand:
                for Z2, m2 in cand:
                    if m1 & m2:
                        continue
                    if meets_before(U[1], Z1, Z2, cellok) and meets_before(U[2], Z1, Z2, cellok):
                        Z = {1: Z1, 2: Z2}
                        cnt += 1
                        tally.add(2, U, Z, potential)
            labelled += cnt * falling(n, a + b)
    return labelled


# ---------------------------------------------------------------- Part B: random grids
def random_structured(K, rng):
    nxt = [0]

    def fresh(m):
        out = list(range(nxt[0], nxt[0] + m))
        nxt[0] += m
        return out
    cell = {(x, y): fresh(rng.randint(1, 3)) for x in range(1, K + 1) for y in range(1, K + 1)}
    U, Z = {}, {}
    for x in range(1, K + 1):
        P = fresh(rng.randint(0, 2))
        for y in range(1, K + 1):
            P += cell[(x, y)]
            if y < K:
                P += fresh(rng.randint(0, 2))
        U[x] = P + fresh(rng.randint(0, 2))
    for y in range(1, K + 1):
        P = fresh(rng.randint(0, 2))
        for x in range(1, K + 1):
            P += cell[(x, y)]
            if x < K:
                P += fresh(rng.randint(0, 2))
        Z[y] = P + fresh(rng.randint(0, 2))
    # rename the vertices at random
    perm = list(range(nxt[0]))
    rng.shuffle(perm)
    U = {x: [perm[v] for v in P] for x, P in U.items()}
    Z = {y: [perm[v] for v in P] for y, P in Z.items()}
    before = ({x: tuple(P) for x, P in U.items()}, {y: tuple(P) for y, P in Z.items()})
    for _ in range(rng.choice([0, 0, 1, 1, 2, 3])):
        mutate(K, U, Z, rng)
    after = ({x: tuple(P) for x, P in U.items()}, {y: tuple(P) for y, P in Z.items()})
    return after[0], after[1], after != before


def mutate(K, U, Z, rng):
    paths = [U[x] for x in range(1, K + 1)] + [Z[y] for y in range(1, K + 1)]
    P = rng.choice(paths)
    kind = rng.randrange(5)
    if kind == 0:                                    # move a vertex of P into another path
        Q = rng.choice(paths)
        if len(P) > 1 and Q is not P:
            v = P.pop(rng.randrange(len(P)))
            if v not in Q:
                Q.insert(rng.randrange(len(Q) + 1), v)
    elif kind == 1 and len(P) > 1:                   # delete a vertex
        P.pop(rng.randrange(len(P)))
    elif kind == 2 and len(P) > 1:                   # reverse a segment
        i = rng.randrange(len(P))
        j = rng.randrange(i, len(P)) + 1
        P[i:j] = P[i:j][::-1]
    elif kind == 3 and len(P) > 1:                   # swap two neighbours
        i = rng.randrange(len(P) - 1)
        P[i], P[i + 1] = P[i + 1], P[i]
    elif kind == 4:                                  # insert a vertex of another path into P
        Q = rng.choice(paths)
        if Q is not P:
            v = rng.choice(Q)
            if v not in P:
                P.insert(rng.randrange(len(P) + 1), v)


def host_with_cycle(K, U, Z, rng):
    """F = union plus random arcs; one of them reverses an arc of the union (a cycle of F)."""
    V, A = union_of(K, U, Z)
    A = set(A)
    vs = sorted(V)
    if A:
        a, b = rng.choice(sorted(A))
        A.add((b, a))
    for _ in range(rng.randint(0, len(vs))):
        a, b = rng.choice(vs), rng.choice(vs)
        if a != b:
            A.add((a, b))
    return set(V), A


# ---------------------------------------------------------------- main
def main():
    print("def:s3-grid (lines 8109-8120) and line 8123: the union of an acyclic grid is acyclic "
          "(seed %d)" % SEED)
    print()
    print("-- Part A: exhaustive, F = complete digraph on n vertices, rows fixed up to renaming")
    for n in range(1, 9):
        t = Tally()
        lab = enum_K1(n, cell_literal, t, True)
        report("K = 1, n = %d: every acyclic grid has an acyclic union; potential of the proof as stated"
               % n, t.cyclic == 0 and t.pot_bad == 0 and t.valid > 0,
               "%d grids (%d on the labelled vertex set [n]), cyclic unions: %d, potential violations: %d"
               % (t.valid, lab, t.cyclic, t.pot_bad))
    for n in range(4, 9):
        t = Tally()
        lab = enum_K2(n, cell_literal, t, True)
        report("K = 2, n = %d: every acyclic grid has an acyclic union; potential of the proof as stated"
               % n, t.cyclic == 0 and t.pot_bad == 0 and t.valid > 0,
               "%d grids (%d on the labelled vertex set [n]), cyclic unions: %d, potential violations: %d"
               % (t.valid, lab, t.cyclic, t.pot_bad))
    t = Tally()
    enum_K2(3, cell_literal, t, True)
    report("K = 2, n = 3: no acyclic grid (four cells need four vertices)", t.valid == 0,
           "%d grids" % t.valid)

    print()
    print("-- Part B: random acyclic grids, K = 1..4")
    rng = random.Random(SEED)
    samples = {1: 20000, 2: 60000, 3: 60000, 4: 40000}
    for K in (1, 2, 3, 4):
        t = Tally()
        mutated_valid = 0
        host_cyclic = 0
        multi = 0
        for _ in range(samples[K]):
            U, Z, changed = random_structured(K, rng)
            F = host_with_cycle(K, U, Z, rng)
            if is_grid(K, U, Z, cell_literal, F=F):
                t.add(K, U, Z, True)
                if changed:
                    mutated_valid += 1
                if find_cycle(*F) is not None:
                    host_cyclic += 1
                if any(len(set(U[x]) & set(Z[y])) >= 2 for x in U for y in Z):
                    multi += 1
        report("K = %d: every acyclic grid found has an acyclic union; potential as stated" % K,
               t.cyclic == 0 and t.pot_bad == 0 and t.valid > 0,
               "%d samples, %d acyclic grids (changed by a mutation: %d; host F with a cycle: %d; "
               "with a cell of >= 2 vertices: %d), cyclic unions: %d, potential violations: %d"
               % (samples[K], t.valid, mutated_valid, host_cyclic, multi, t.cyclic, t.pot_bad))

    print()
    print("-- Part C: controls")
    for name, cellok in (("C1 (W1) reduced to 'U_x and Z_y have a common vertex'", cell_vertex),
                         ("C2 (W1) reduced to 'the common vertices form a segment of U_x and of Z_y'",
                          cell_segment)):
        tot_cyc, lit_viol, bad = 0, 0, 0
        lines = []
        for K, n in ((1, 2), (1, 3), (1, 4), (2, 4), (2, 5)):
            t = Tally()
            (enum_K1 if K == 1 else enum_K2)(n, cellok, t, False)
            tot_cyc += t.cyclic
            bad += t.bad_cycle
            lines.append("K = %d, n = %d: %d of %d cyclic" % (K, n, t.cyclic, t.valid))
            if K == 1 and n == 2:
                first = t.example
        report(name + ", exhaustive: cyclic unions found", tot_cyc > 0 and bad == 0,
               "; ".join(lines) + "; first example: " + fmt_example(first))
        rngc = random.Random(SEED + (1 if cellok is cell_vertex else 2))
        t = Tally()
        for K in (2, 3):
            for _ in range(20000):
                U, Z, _ = random_structured(K, rngc)
                if is_grid(K, U, Z, cellok):
                    t.add(K, U, Z, False)
                    V, A = union_of(K, U, Z)
                    if find_cycle(V, A) is not None and is_grid(K, U, Z, cell_literal):
                        lit_viol += 1
        report(name + ", random structured and mutated grids, K = 2, 3: cyclic unions found, none of "
               "them an acyclic grid", t.cyclic > 0 and lit_viol == 0 and t.bad_cycle == 0,
               "%d grids for the reduced condition, %d with a cyclic union; example: %s"
               % (t.valid, t.cyclic, fmt_example(t.example)))

    # C3: the disjointness of the rows is needed
    r11, a, r12, r21, r22 = "r11", "a", "r12", "r21", "r22"
    U = {1: (r11, a, r12), 2: (r21, r22, a)}
    Z = {1: (r11, r21), 2: (r12, r22)}
    w123 = is_grid(2, U, Z, cell_literal, rows_disjoint=False)
    full = is_grid(2, U, Z, cell_literal)
    V, A = union_of(2, U, Z)
    cyc = [a, r12, r22]
    report("C3 rows not disjoint: U_1 = (r11, a, r12), U_2 = (r21, r22, a), Z_1 = (r11, r21), "
           "Z_2 = (r12, r22) satisfy (W1)-(W3) and the other conditions, the rows share a, and the "
           "union has the cycle a, r12, r22",
           w123 and not full and is_cycle(A, cyc) and find_cycle(V, A) is not None)

    # semantics of the intersection
    report("intersection semantics: U = (0, 1), Z = (1, 0): common vertices 0, 1 but no common arc, "
           "so U cap Z is not a path (and the union has the cycle 0, 1)",
           not cell_literal((0, 1), (1, 0)) and cell_segment((0, 1), (1, 0))
           and is_cycle(arcs_of((0, 1)) | arcs_of((1, 0)), [0, 1]))
    report("intersection semantics: U = (0, 1, 2), Z = (0, 3, 2): common vertices 0, 2, no common arc,"
           " not a path; U = (5, 0, 1, 6), Z = (7, 0, 1, 8): the path 0, 1",
           not cell_literal((0, 1, 2), (0, 3, 2)) and cell_literal((5, 0, 1, 6), (7, 0, 1, 8)))
    report("K = 0 is not an acyclic grid (K >= 1 is part of the definition)",
           not is_grid(0, {}, {}, cell_literal))

    print()
    if FAILS:
        print("RESULT: FAIL (%d): %s" % (len(FAILS), "; ".join(FAILS)))
        return 1
    print("RESULT: all checks PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
