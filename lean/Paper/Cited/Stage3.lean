import Paper.Defs.Stage3

/-!
# Cited results of Section 13, first part: [ErdosSzekeres35, (8)] and [ReedRST96, (4.6)]

Each is stated as its source states it. The paper's restatements (`lem:erdos-szekeres`,
`prop:rrst-column`) are claims of `Paper.Statements` (file `Statements/Stage3a.lean`), to be proved from
these.
-/

namespace Paper.Cited

open Paper.Defs

/-- [ErdosSzekeres35] P. Erdős and G. Szekeres, "A combinatorial problem in geometry", Compositio Math. 2
(1935) 463-470; copy consulted: the Numdam scan of the published
version, formula (8), printed p. 468 (PDF p. 7), quoted from the page image. The source states:

"Similarly let f(i, k) denote the minimum number of points out of which it is impossible to select
either i monotonously increasing or k monotonously decreasing points. We have then
f(i, k) = (i−1)(k−1) + 1. (8) The proof is similar to the previous one. It is not difficult to see,
that this limit is exact i. e. we can give (i−1)(k−1) points such that it is impossible to selcet out
of them the desired number of monotonously increasing or decreasing ordinates."

Setting of the second proof (printed p. 467, PDF p. 6): "Let us consider the first quarter of the plane,
whose points are determined by coordinates (x, y). We choose n points with monotonously increasing
abscissae. ... If two ordinates are equal, the case may equally be regarded as increasing or decreasing.
Let us denote by f(n, n) the minimum number of the points out of which we can select n monotonously
increasing or decreasing ordinates."

Readings. (1) The source writes "impossible" in the definition of `f(i, k)`; this is a misprint for
"possible" (compare the definition of `f(n, n)` on p. 467, "out of which we can select", and the
exactness sentence, which says that `(i−1)(k−1)` points do not suffice): `f(i, k)` is the least number
`n` such that from any `n` points one can select `i` points with monotonously increasing or `k` points with
monotonously decreasing ordinates. (2) The points have increasing abscissae, so they form a sequence
`y : Fin n → ℝ` of ordinates; selecting points is choosing a subsequence (strictly increasing indices).
(3) "Monotonously increasing" allows equal ordinates ("may equally be regarded as increasing or
decreasing"): `Monotone` and `Antitone`. (4) `i, k ≥ 1` (positive integers; for `i = 0` the formula is
meaningless). (5) "The first quarter of the plane": the open or the closed quadrant. To stay no stronger
than the source under either reading, the first part (every `(i−1)(k−1)+1` points allow the selection) is
stated for positive ordinates and the exactness part (some `(i−1)(k−1)` points do not) for non-negative
ordinates. Together the two parts say `f(i, k) = (i−1)(k−1)+1`: any longer sequence contains the first
`(i−1)(k−1)+1` terms, and a shorter one is a prefix of the exact example. -/
def ErdosSzekeres35_eq_8 : Prop :=
  ∀ i k : ℕ, 1 ≤ i → 1 ≤ k →
    (∀ y : Fin ((i - 1) * (k - 1) + 1) → ℝ, (∀ c, 0 < y c) →
      (∃ c : Fin i → Fin ((i - 1) * (k - 1) + 1), StrictMono c ∧ Monotone (y ∘ c)) ∨
      (∃ c : Fin k → Fin ((i - 1) * (k - 1) + 1), StrictMono c ∧ Antitone (y ∘ c))) ∧
    (∃ y : Fin ((i - 1) * (k - 1)) → ℝ, (∀ c, 0 ≤ y c) ∧
      (¬ ∃ c : Fin i → Fin ((i - 1) * (k - 1)), StrictMono c ∧ Monotone (y ∘ c)) ∧
      (¬ ∃ c : Fin k → Fin ((i - 1) * (k - 1)), StrictMono c ∧ Antitone (y ∘ c)))

/-- [ReedRST96] B. Reed, N. Robertson, P. Seymour, R. Thomas, "Packing directed circuits",
Combinatorica 16 (1996) 535-554; copy consulted: the preprint ("August
1995, revised 6 June 1996"), statement (4.6), printed p. 22 (PDF p. 24). The source states:

"(4.6) Let r ≥ 1 be an integer, and let p = ½ r(r + 1). Let G have no directed circuit, and let
P_1, …, P_p be disjoint paths in G. Let Q be a path in G meeting all of P_1, …, P_p. There is a path R in G
so that R ∩ P_i is a path for at least r values of i (1 ≤ i ≤ p)."

The source's definitions, formalized in `Paper.Defs` (`RRSTDigraph` and its notions): p. 1, "All graphs
and digraphs in this paper are finite, and may have loops or multiple edges"; p. 2, "A path (all paths in
this paper are 'directed paths') has at least one vertex, and no 'repeated' vertices." A path in `G` is a
subdigraph of `G` (vertex set and edge set) that is a path (`RRSTDigraph.IsPath`); `R ∩ P_i` is the
subdigraph with the common vertices and the common edges (`RRSTSub.inter`), and "is a path" is
`IsPathShape`; "directed circuit" (not defined in the source) is a closed directed path of length at
least `1`, a loop included (`HasDirectedCircuit`).

Readings. "Disjoint" paths are vertex-disjoint; "meeting" means having a common vertex; the `p` paths are
`P 1, …, P p`; "for at least `r` values of `i`" is a set `I ⊆ [p]` of at least `r` indices; `½ r(r+1)` is
an integer, so `r * (r + 1) / 2` in `ℕ` is exact. -/
def ReedRST96_4_6 : Prop :=
  ∀ (V E : Type) [DecidableEq V] [DecidableEq E] (G : RRSTDigraph V E) (r : ℕ), 1 ≤ r →
    ¬ G.HasDirectedCircuit →
    ∀ P : ℕ → RRSTSub V E,
      (∀ i ∈ Finset.Icc 1 (r * (r + 1) / 2), G.IsPath (P i)) →
      (∀ i ∈ Finset.Icc 1 (r * (r + 1) / 2), ∀ j ∈ Finset.Icc 1 (r * (r + 1) / 2), i ≠ j →
        Disjoint (P i).verts (P j).verts) →
      ∀ Q : RRSTSub V E, G.IsPath Q →
        (∀ i ∈ Finset.Icc 1 (r * (r + 1) / 2), ¬ Disjoint Q.verts (P i).verts) →
        ∃ R : RRSTSub V E, G.IsPath R ∧
          ∃ I ⊆ Finset.Icc 1 (r * (r + 1) / 2), r ≤ I.card ∧ ∀ i ∈ I, G.IsPathShape (R.inter (P i))

end Paper.Cited
