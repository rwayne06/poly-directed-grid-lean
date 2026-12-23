import Paper.Defs.PrelimWL

/-!
# Cited results of Sections 3.3-3.7, in the form of their sources

The paper's restatements are claims of `Paper.Statements` (`lem_consecutive`, `prop_linked_path`,
`prop_rst_lower`, `prop_dtw_bidirected`), to be proved from the statements below. Each docstring quotes
the source verbatim and names the copy consulted. The sources' digraphs and
graphs may have loops and multiple edges. The statements that hold for all digraphs or graphs
(CLMS22, CLNS26, Johnson2001) are made for the paper's digraphs and for finite simple graphs, a
special case, which weakens them. The existential statement of RST94 is made for the source's graphs
with loops and multiple edges (`Paper.Defs.RST94`), since restricting its witnesses to simple graphs
would strengthen it. Where a source's definitions differ from the paper's, the source's definitions
are used (`Paper.Defs.CLMS22`, `Paper.Defs.CLNS26`, `Paper.Defs.JRST`, `Paper.Defs.RST94`), and the
paper's claims relating them are statements of `Paper.Statements` (`rem_clms.*`,
`prop_dtw_bidirected.jrst_dtw`, `prop_rst_lower.simplify_tw`, `prop_rst_lower.simplify_minor`).
Running times of algorithms are not formalized: "there is an algorithm that outputs `X` or `Y`" is
stated as "`X` or `Y` exists".
-/

namespace Paper.Cited

open Paper.Defs

/-- Source of `lem:consecutive`. Hatzel, Kreutzer, Milani, Muzi, "Cycles of well-linked sets I",
Lemma 8.4; copy consulted: arXiv v3, p. 49:

"Lemma 8.4. Let `(𝒮 := (S_0, …, S_ℓ), 𝒫 := (𝒫_0, …, 𝒫_{ℓ−1}))` be a path of well-linked sets of width
`w` and length `ℓ`. Then for every `0 ≤ i < j ≤ ℓ`, for each `A′ ∈ {A(S_i), B(S_i)}` and for each
`B′ ∈ {B(S_j), A(S_j)}` we have that `A′` is well-linked to `B′` in `(𝒮, 𝒫)[i, j]`."

Formalization: only the combination `A′ = A(S_i)`, `B′ = B(S_j)`, which is the one the source's proof
treats ("We show the case where `A′ = A(S_i)` and `B′ = B(S_j)`. The other cases follow analogously") and
the only one the paper uses. This is weaker than the source, as required: the source's statement as a
whole is false (its case `A′ = B(S_i)`, `B′ = A(S_{i+1})` fails for `w ≥ 2`, as the paper's footnote to
line 3731 shows; claim `Paper.Statements.lem_consecutive.source_false_exists`), so it must not be an
assumption. The source's Definition 8.1 (path of well-linked sets) and Definition 2.6 (well-linked to)
are the paper's `def:wl-path` and `def:linked` (`IsWLPath`, `WellLinkedTo`); `(𝒮,𝒫)[i,j]` is the path
`((S_i, …, S_j), (𝒫_i, …, 𝒫_{j−1}))` of Definition 8.1, and well-linkedness "in" it is in its union,
the part `p.part i j`. -/
def HKMM26a_lem_8_4 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ : ℕ), IsWLPath D p w 0 ℓ →
    ∀ i j, i < j → j ≤ ℓ → WellLinkedTo (p.part i j) (p.A i) (p.B j)

/-- Source of `prop:linked-path` (first theorem; see `rem:clms`). Campos, Lopes, Maia, Sau, "Adapting
the Directed Grid Theorem into an FPT Algorithm", Theorem 2.17; copy consulted:
arXiv v2, p. 13:

"Theorem 2.17. Let `D` be a digraph and `k` be a non-negative integer. There is an algorithm running in
time `2^{O(k log k)} · n^{O(1)}` that either produces a nice arboreal decomposition of `D` of width at
most `3k − 2` or outputs a `(k − 1, k − 1)`-linked set `T` with `T = 2k − 1`."

Formalization: the existential content (no running time): `D` has a nice arboreal decomposition
(`CLMS22.IsNiceArborealDecomp`, Definitions 2.3-2.4) whose width (`CLMS22.IsWidth`, Definition 2.5) is
at most `3k − 2`, or a set `T ⊆ V(D)` with `|T| = 2k − 1` (reading of the misprint "`T = 2k − 1`",
settled by the source's proof, p. 23: "we have `|T| = 2k − 1` and we terminate the algorithm outputting
`T`") that is `(k−1, k−1)`-linked (`CLMS22.IsKRLinked`, Definition 2.16). Restrictions, which weaken the
source: `D` has a vertex (the source's arboreal decompositions need a non-empty bag at the root, and its
proof starts from the bag `V(D)`; for the empty digraph neither outcome exists), and `k ≥ 2` (Definition
2.16 requires `r = k − 1` to be positive; the paper uses `k = g(N) ≥ 5`). With these restrictions the
natural-number subtractions `2k − 1` and `k − 1` are exact. -/
def CLMS22_thm_2_17 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (k : ℕ), D.verts.Nonempty → 2 ≤ k →
    (∃ R X W, CLMS22.IsNiceArborealDecomp D R X W ∧
      ∃ k₀ : ℤ, CLMS22.IsWidth R X W k₀ ∧ k₀ ≤ 3 * (k : ℤ) - 2) ∨
    ∃ T, T ⊆ D.verts ∧ T.card = 2 * k - 1 ∧ CLMS22.IsKRLinked D T (k - 1) (k - 1)

/-- Source of `prop:linked-path` (second theorem; see `rem:clms`). CLMS22, Theorem 2.23; copy
consulted: arXiv v2, p. 16:

"Theorem 2.23 (Second main contribution). Let `g(k) = (k + 1)(⌊k/2⌋ + 1) − 1`, `D` be a digraph and `T`
be a `(g(k) − 1, g(k) − 1)`-linked set in `D` with `|T| = 2g(k) − 1`. There is an algorithm running in time
`2^{O(k² log k)} · n^{O(1)}` that finds in `D` a bramble `𝓑` of order `g(k)`, a path `P` that is a hitting
set of `𝓑`, and a well-linked set `A` of order `k` such that `A ⊆ V(P)`."

Formalization: the existential content (no running time), without the bramble: there are a path `P` of
`D` and a set `A` that is well-linked in the sense of CLMS22, Definition 2.8 (`CLMS22.IsWellLinked`)
with `|A| = k` ("of order `k`": "The order of a well-linked set `A` is `|A|`", Definition 2.8) and
`A ⊆ V(P)`. Dropping the bramble and the hitting-set property weakens the source; the paper uses only
`P` and `A`. Restriction `k ≥ 2` (weakening; for `k ≤ 1` the source's `(g(k)−1, g(k)−1)`-linkedness with
`r = g(k) − 1 ≤ 0` is outside Definition 2.16); then `g(k) ≥ 5` and the subtractions `2g(k) − 1`,
`g(k) − 1` are exact. `g` is `clmsG`. -/
def CLMS22_thm_2_23 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (k : ℕ), 2 ≤ k →
    ∀ T, T.card = 2 * clmsG k - 1 → CLMS22.IsKRLinked D T (clmsG k - 1) (clmsG k - 1) →
    ∃ (P : List V) (A : Finset V), IsPath D P ∧ CLMS22.IsWellLinked D A ∧ A.card = k ∧
      A ⊆ P.toFinset

/-- The combination named in `prop:linked-path` and `rem:clms` ("This is the combination stated in
[CLNS26, Proposition 3.5]"). Campos, Lopes, Nogueira, Sau, "Polynomial directed treewidth forces a large
bramble with congestion two", Proposition 3.5; copy consulted:
arXiv v1, printed pp. 14-15:

"Proposition 3.5 ([4, Theorem 2.17 + Theorem 2.23]). Given `k ∈ ℕ`, let
`w_{3.5}(k) = 3(k + 1)(⌊k/2⌋ + 1) − 5 = O(k²)`. There exists an algorithm running in
`2^{O(k²·log k)} · n^{O(1)}` time that receives as input a digraph `D` and outputs either (a) An arboreal
decomposition of `D` of width at most `w_{3.5}(k)`; or (b) A path `P` in `D` and a well-linked set `A` of
size `k` such that `A ⊆ V(P)`."

Formalization: the existential content. CLNS26 does not define arboreal decompositions ("we refer the
reader to [Johnson2001, KawarabayashiK15, CLMS22] for the formal definition"); those of its reference
[4] = CLMS22 are used (`CLMS22.IsArborealDecomp`, `CLMS22.IsWidth`); "well-linked" is CLNS26,
Definition 3.4 (`CLNS26.IsWellLinked`). Restriction (weakening): `D` has a vertex (for the empty digraph
neither outcome exists). The width bound is computed in `ℤ`. The paper's proof of `prop:linked-path`
goes through CLMS22 (`rem:clms`); this statement is recorded as the source named for the combination,
and no proof uses it as a hypothesis (it is not one of the assumptions on which the validation rests;
the sentence "This is the combination stated in [CLNS26, Proposition 3.5]" is a statement about the
literature). -/
def CLNS26_prop_3_5 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (k : ℕ), D.verts.Nonempty →
    (∃ R X W, CLMS22.IsArborealDecomp D R X W ∧ ∃ k₀ : ℤ, CLMS22.IsWidth R X W k₀ ∧
      k₀ ≤ 3 * ((k : ℤ) + 1) * (((k / 2 : ℕ) : ℤ) + 1) - 5) ∨
    ∃ (P : List V) (A : Finset V), IsPath D P ∧ CLNS26.IsWellLinked D A ∧ A.card = k ∧
      A ⊆ P.toFinset

/-- Source of `prop:rst-lower`. Robertson, Seymour, Thomas, "Quickly excluding a planar graph", JCTB 62
(1994), Section 1; copy consulted: the published version (scanned, read as
an image), printed p. 326 (PDF p. 4):

"By a probabilistic argument based on girth considerations (a slight variant on a construction of
Erdös [2]), we have proved the existence of graphs which have no `g × g` grid minor and have tree-width
at least proportional to `g² log g`."

Formalization (the reading "for all sufficiently large `g`" of "at least proportional to", weaker than
"for every `g ≥ 2`"; the source gives neither a range of `g` nor a proof, as the paper notes at line 4012).
The source settles that the bound is eventual: the sentence contrasts this lower bound with the upper bound
(1.6), stated "For `g ≥ 1`", and continues "We suspect that `O(g² log g)` is closer to the right answer than
the bound of (1.6)", so "at least proportional to `g² log g`" is the order of growth of the extremal
function of `g`, a bound for all large `g`. A reading "for infinitely many `g`" is not a plausible reading
of an order of growth (it would also not give `prop:rst-lower` for every `k ≥ 2`, the paper's remark at
lines 4012-4014): there are `c > 0` and `g₀` such that for every
`g ≥ g₀` with `g ≥ 1` some graph with no `g × g` grid minor has tree-width at least `c g² log g`
(`RST94.HasRSTMultigraph c g`). The graphs, tree-width and minors are those of the source, with its
definitions (`Paper.Defs.RST94`): "In this paper, all graphs are finite and may have loops or multiple
edges" (p. 323), so the witnesses are finite graphs with loops and multiple edges allowed; tree-width is
defined by the tree-decompositions (i)-(ii) of p. 323 and the width of p. 324 (`RST94.tw`); a minor is a
graph that "can be obtained from a subgraph of `G` by contracting edges" (p. 323), and a `g × g` grid
minor is a minor isomorphic to "the simple graph with `g²` vertices `{(i,j) : 1 ≤ i, j ≤ g}`, where `(i,j)`
and `(i′,j′)` are adjacent if `|i′ − i| + |j′ − j| = 1`" (p. 324; `gridGraph g`, indices from `0`;
`RST94.HasGridMinor`). The restriction `g ≥ 1` weakens the statement and excludes the degenerate empty
grid. For `g = 1` the claim fails for the trivial reason `log 1 = 0` (it would ask for a graph of
tree-width at least `0`, hence with a vertex, without a `1 × 1` grid minor; every graph with a vertex has
one, in the source's terms as well), so every threshold `g₀` that witnesses the statement is at least
`2`; the source states no range of `g`, and the paper's restatement uses `k ≥ 2`. The base of the logarithm is not specified; the natural logarithm is used, another base only
changes `c`. The paper's restatement for simple graphs, `prop:rst-lower`, follows with the tacit claims
`Paper.Statements.prop_rst_lower.simplify_tw` and `.simplify_minor` (the simplification of a witness is
a simple graph with the same tree-width and without a `g × g` grid minor in Diestel's sense). -/
def RST94_sec_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ g₀ : ℕ, ∀ g : ℕ, g₀ ≤ g → 1 ≤ g → RST94.HasRSTMultigraph c g

/-- Source of `prop:dtw-bidirected`. Johnson, Robertson, Seymour, Thomas, "Directed tree-width", JCTB 82
(2001), (2.1); copy consulted: the published version, p. 142:

"(2.1) Let `G` be a graph, and let `D` be the directed graph obtained from `G` by replacing every edge
with two directed edges directed in opposite directions. Then the tree-width of `D` is equal to the
tree-width of `G`."

Definitions of the source: the tree-width of a digraph is defined on p. 140 (`JRST.IsTreeWidth`, with
the source's arborescences, `r > e`, arboreal decompositions (D1)-(D2) and width); the tree-width of a
graph on pp. 138-139: "A tree-decomposition of a graph `G` is a pair `(T, W)`, where `T` is a tree and
`W = (W_t : t ∈ V(T))` is a family of subsets of `V(G)`, satisfying (W1) `⋃_{t ∈ V(T)} W_t = V(G)`, and
every edge of `G` has both ends in some `W_t`; and (W2) if `t, t′, t″ ∈ V(T)` and `t′` lies on the path
from `t` to `t″`, then `W_t ∩ W_{t″} ⊆ W_{t′}`. The width of a tree-decomposition is
`max(|W_t| − 1 : t ∈ V(T))`, and the tree-width of `G` is the minimum width of a tree-decomposition of
`G`", which is Diestel's definition, formalized by `tw`.

Formalization: for every finite simple graph `G` with at least one vertex (the source's graphs "are
finite and may have loops and multiple edges", p. 138; simple graphs are a special case), the
tree-width of `↔G` (`bidirected G`) in the sense of the source is `tw G`. The restriction to graphs with
a vertex is a weakening: the source's tree-width of the null digraph is undefined (it has no arboreal
decomposition). -/
def Johnson2001_2_1 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W], Nonempty W → ∀ G : SimpleGraph W,
    JRST.IsTreeWidth (bidirected G) (tw G)

end Paper.Cited
