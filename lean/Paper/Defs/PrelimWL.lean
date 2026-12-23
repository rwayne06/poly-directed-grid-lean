import Paper.Defs.WellLinked
import Paper.Defs.Expansion
import Paper.Defs.DTW
import Paper.Defs.Butterfly
import Paper.Defs.Undirected
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section-specific definitions for Sections 3.3-3.7

(`sec:prelim-wl`, `sec:prelim-parts`, `sec:prelim-expansions`, `sec:prelim-dtw`, `sec:prelim-grid`,
lines 3458-4040 of `main.tex`.)

Besides the paper's local notions (consistent restriction, reversal and index shift of a path of
well-linked sets, the alternating concatenation of `lem:s3-parts`, the objects built in the proof of
`lem:read-path`, the digraphs of the figures `fig:normal` and `fig:butterfly`, the data of a
cylindrical grid), this file formalizes the definitions of the cited works that the paper relates to
its own (`rem:clms`: CLMS22 and CLNS26; `prop:dtw-bidirected`: Johnson, Robertson, Seymour and
Thomas 2001; `prop:rst-lower`: the graphs with loops and multiple edges, tree-width and grid minors of
Robertson, Seymour and Thomas 1994), so that the cited results can be stated with the definitions of
their sources.
-/

namespace Paper.Defs

variable {V : Type} [DecidableEq V]

/-! ## Paths and cycles of well-linked sets (Section 3.3) -/

/-- Section 3.3: the union `⋃_{h=a}^{b} V(S_h)` of the vertex sets of the clusters `S_a, …, S_b`
(used for "the clusters" of a path of well-linked sets with clusters `S_a, …, S_b`). -/
def clusterVerts (p : WLData V) (a b : ℕ) : Finset V :=
  (Finset.Icc a b).biUnion (fun h => (p.S h).verts)

/-- `obs:wl-basic` (i), line 3518, and `def:wl-cycle`, line 3556: a path `R` "meets `X` only in its
end vertices": every vertex of `R` in `X` is the first or the last vertex of `R`. -/
def MeetsOnlyInEnds (R : List V) (X : Finset V) : Prop :=
  ∀ v ∈ R, v ∈ X → StartsAt R v ∨ EndsAt R v

/-- `obs:wl-basic` (i), line 3518: "pairwise disjoint clusters with interfaces as in `def:wl-path`",
that is, the first two items of `def:wl-path` (lines 3491-3492) without the linkages: `w ≥ 1`,
pairwise disjoint subgraphs `S_a, …, S_b` of `D`, and for each `i`, disjoint sets
`A(S_i), B(S_i) ⊆ V(S_i)` of size `w` with `A(S_i)` well-linked to `B(S_i)` in `S_i`. These are the
first five conjuncts of `IsWLPath`, with the same wording. -/
def IsWLClusters (D : Digraph V) (p : WLData V) (w a b : ℕ) : Prop :=
  1 ≤ w ∧ a ≤ b ∧
  (∀ i, a ≤ i → i ≤ b → (p.S i).IsSubgraph D) ∧
  (∀ i j, a ≤ i → i ≤ b → a ≤ j → j ≤ b → i ≠ j → VDisjoint (p.S i) (p.S j)) ∧
  (∀ i, a ≤ i → i ≤ b →
    p.A i ⊆ (p.S i).verts ∧ p.B i ⊆ (p.S i).verts ∧ Disjoint (p.A i) (p.B i) ∧
    (p.A i).card = w ∧ (p.B i).card = w ∧ WellLinkedTo (p.S i) (p.A i) (p.B i))

example (D : Digraph V) (p : WLData V) (w a b : ℕ) (h : IsWLPath D p w a b) :
    IsWLClusters D p w a b :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- Line 3507: "For a linkage `𝓦`, we write `D((𝓢,𝓟) ∪ 𝓦)` for the union of `D(𝓢,𝓟)` and of the paths
of `𝓦`." For a path of well-linked sets with clusters `S_a, …, S_b`, whose union `D(𝓢,𝓟)` is
`p.part a b`. -/
def WLData.unionWith (p : WLData V) (a b : ℕ) (W : Finset (List V)) : Digraph V :=
  (p.part a b).union (linkGraph W)

/-- Lines 3563-3564: "We also write `(𝓢,𝓟)` for a cycle of well-linked sets, where
`𝓢 = (S_0, …, S_{ℓ-1})` and `𝓟 = (𝓟_0, …, 𝓟_{ℓ-1})`. We write `D(𝓢,𝓟)` for its union, that is, the
union of its clusters and of the paths of `𝓟_0, …, 𝓟_{ℓ-1}`." -/
def WLData.cycleUnion (p : WLData V) (ℓ : ℕ) : Digraph V :=
  (Digraph.biUnion (Finset.range ℓ) p.S).union (linkGraph ((Finset.range ℓ).biUnion p.P))

/-- Lines 3510-3512: "We sometimes number the clusters of a path of well-linked sets of length `b-a`
as `S_a, …, S_b` ... All definitions and results on paths of well-linked sets in this section apply
to such paths after shifting the indices." `p.shift a` renumbers the data so that index `i` refers to
the original index `i + a` (clusters `S_a, …, S_b` become `S_0, …, S_{b-a}`). -/
def WLData.shift (p : WLData V) (a : ℕ) : WLData V where
  S i := p.S (i + a)
  A i := p.A (i + a)
  B i := p.B (i + a)
  P i := p.P (i + a)

/-- `rem:restrict` (lines 3530-3535): "Let `(𝓢,𝓟)` be a path of well-linked sets of width `w` and
length `ℓ` ... and let `1 ≤ w' ≤ w`. Choose, independently of each other, sets `A' ⊆ A(S_0)` and
`B' ⊆ B(S_ℓ)` of size `w'` and, for `0 ≤ i < ℓ`, linkages `𝓟'_i ⊆ 𝓟_i` of order `w'`. Let
`A'(S_0) = A'` and `B'(S_ℓ) = B'`, and let `B'(S_i) = st(𝓟'_i)` and `A'(S_{i+1}) = en(𝓟'_i)` for
`0 ≤ i < ℓ`. Then the clusters `S_0, …, S_ℓ` with the interfaces `A'(S_i)` and `B'(S_i)` and the
linkages `𝓟'_0, …, 𝓟'_{ℓ-1}` form a path of well-linked sets of width `w'` and length `ℓ`, which we
call a consistent restriction of `(𝓢,𝓟)` to width `w'`."

Formalization: `IsConsistentRestriction p q w w' a b` says that the data `q` (on the indices
`a, …, b`, by the index-shift convention of lines 3510-3512) arise from `p` by such choices: same
clusters, `1 ≤ w' ≤ w`, `q.A a ⊆ p.A a` and `q.B b ⊆ p.B b` of size `w'`, and for `a ≤ i < b`,
`q.P i ⊆ p.P i` of order `w'` with `q.B i = st(q.P i)` and `q.A (i+1) = en(q.P i)`. That the result
is a path of well-linked sets is the claim `rem_restrict` of `Paper.Statements`, not part of this
definition. For `a = b` only the outer interfaces are chosen. -/
def IsConsistentRestriction (p q : WLData V) (w w' a b : ℕ) : Prop :=
  1 ≤ w' ∧ w' ≤ w ∧
  (∀ i, a ≤ i → i ≤ b → q.S i = p.S i) ∧
  q.A a ⊆ p.A a ∧ (q.A a).card = w' ∧ q.B b ⊆ p.B b ∧ (q.B b).card = w' ∧
  ∀ i, a ≤ i → i < b →
    q.P i ⊆ p.P i ∧ (q.P i).card = w' ∧ q.B i = starts (q.P i) ∧ q.A (i + 1) = ends (q.P i)

/-- `lem:reverse` (lines 3543-3545): "Suppose that we reverse every cluster and every joining path of
a path of well-linked sets, reverse the order of its clusters, and exchange the two interfaces of
each cluster."

Formalization (reading, fixed from the wording "reverse the order of its clusters"): for the
clusters `S_a, …, S_b`, the reversed path has the clusters `S'_h = (S_{a+b-h})^rev`, the interfaces
`A(S'_h) = B(S_{a+b-h})` and `B(S'_h) = A(S_{a+b-h})`, and the linkages
`𝓟'_h = (𝓟_{a+b-1-h})^rev` for `a ≤ h < b` (the reversed joining paths, `linkRev`). The linkage
`𝓟'_h` then runs from `B(S'_h) = A(S_{a+b-h})` to `A(S'_{h+1}) = B(S_{a+b-h-1})`. For `a ≤ h ≤ b`
the index `a + b - h` lies in `[a, b]`, and for `a ≤ h < b` the index `a + b - 1 - h` lies in
`[a, b-1]`, so no natural-number subtraction is truncated there. -/
def WLData.reverse (p : WLData V) (a b : ℕ) : WLData V where
  S h := (p.S (a + b - h)).rev
  A h := p.B (a + b - h)
  B h := p.A (a + b - h)
  P h := linkRev (p.P (a + b - 1 - h))

/-- Lines 3576-3578, the form of a cycle of well-linked sets in [HKMM26b, Definition 3.15] as the
paper describes it: "in [HKMM26b, Definition 3.15], the conditions of our `def:wl-path` are required
for all `ℓ` clusters and all `ℓ` linkages, with indices read modulo `ℓ`."

The source: Hatzel, Kreutzer, Milani, Muzi, "Cycles of well-linked sets II", Definition 3.15; copy
consulted: arXiv v1, p. 17 (LaTeX source
`src/journal-final.tex`): "A cycle of well-linked sets of width `w` and length `ℓ` is a tuple `(𝒮, 𝒫)`
such that • `𝒮` is a sequence of `ℓ` pairwise disjoint subgraphs `(S_0, …, S_{ℓ−1})`, which are called
clusters, • for every `0 ≤ i < ℓ` there are disjoint sets `A(S_i), B(S_i) ⊆ V(S_i)` of size `w` such that
`A(S_i)` is well-linked to `B(S_i)` in `S_i`, • `𝒫` is a sequence of `ℓ` pairwise disjoint linkages
`(𝒫_0, 𝒫_1, …, 𝒫_{ℓ−1})` such that, for every `0 ≤ i < ℓ`, `𝒫_i` is a `B(S_i)`-`A(S_{(i+1 mod ℓ)})`-linkage
of order `w` which is internally disjoint from `S_i` and `S_{i+1}` and is disjoint from every
`S ∈ 𝒮 ∖ {S_i, S_{i+1}}`. […]" (the definition ends with the sentence "As before, we call `(𝒮, 𝒫)`
strict if in every cluster `S_i` every vertex `v ∈ V(S_i)` is contained in an `A(S_i)`-`B(S_i)`-path.",
which defines *strict* cycles; they are not used here.)

Formalization: `w ≥ 1`, `ℓ ≥ 1` (as in `def:wl-path` and `def:wl-cycle`); the clusters
`S_0, …, S_{ℓ-1}` are subgraphs of `D` and, with their interfaces, satisfy the first two items of
`def:wl-path`; the linkages `𝓟_0, …, 𝓟_{ℓ-1}` are pairwise disjoint (their vertex sets are disjoint), and
each `𝓟_i` is a `B(S_i)`-`A(S_{(i+1) mod ℓ})`-linkage of order `w` in `D` whose paths are internally
disjoint from `S_i` and `S_{(i+1) mod ℓ}` and disjoint from all other clusters. Reading: the source
writes "mod `ℓ`" only in `A(S_{(i+1 mod ℓ)})`; the indices of `S_{i+1}` in "internally disjoint from
`S_i` and `S_{i+1}`" and in `𝒮 ∖ {S_i, S_{i+1}}` are also read modulo `ℓ`, as the paper says ("with
indices read modulo `ℓ`", line 3577); this is the only meaning for `i = ℓ−1`, since `S_ℓ` is not a
cluster. -/
def IsWLCycleMod (D : Digraph V) (p : WLData V) (w ℓ : ℕ) : Prop :=
  1 ≤ w ∧ 1 ≤ ℓ ∧
  (∀ i, i < ℓ → (p.S i).IsSubgraph D) ∧
  (∀ i j, i < ℓ → j < ℓ → i ≠ j → VDisjoint (p.S i) (p.S j)) ∧
  (∀ i, i < ℓ →
    p.A i ⊆ (p.S i).verts ∧ p.B i ⊆ (p.S i).verts ∧ Disjoint (p.A i) (p.B i) ∧
    (p.A i).card = w ∧ (p.B i).card = w ∧ WellLinkedTo (p.S i) (p.A i) (p.B i)) ∧
  (∀ i j, i < ℓ → j < ℓ → i ≠ j → Disjoint (linkVerts (p.P i)) (linkVerts (p.P j))) ∧
  (∀ i, i < ℓ →
    IsXYLinkage D (p.B i) (p.A ((i + 1) % ℓ)) (p.P i) ∧ (p.P i).card = w ∧
    ∀ Q ∈ p.P i, InternallyDisjoint Q (p.S i) ∧ InternallyDisjoint Q (p.S ((i + 1) % ℓ)) ∧
      ∀ h, h < ℓ → h ≠ i → h ≠ (i + 1) % ℓ → Disjoint Q.toFinset (p.S h).verts)

/-! ## The alternating concatenation of `lem:s3-parts` (iii) (Section 3.4) -/

/-- `lem:s3-parts` (iii), lines 3687-3691: the walk `Q_c · Q_{c+1} ⋯ Q_{c+n}` formed by consecutive
pieces, as in `obs:concat` (lines 3370-3378), for a sequence of pieces `piece c, piece (c+1), …`:
`concatFrom piece c n` concatenates `n + 1` consecutive pieces, starting with `piece c`, with the common
end vertices taken once (`concat`, Section 3.1). For `c = 1` this is the iterated concatenation
`concatPieces` of `Paper.Defs.Prelim` (`obs:concat`): `concatFrom piece 1 n = concatPieces piece (n+1)`
(both are left-nested; a fact about the definitions, used through a `Paper.Lib` lemma). -/
def concatFrom (piece : ℕ → List V) (c : ℕ) : ℕ → List V
  | 0 => piece c
  | n + 1 => concat (concatFrom piece c n) (piece (c + n + 1))

/-- `lem:s3-parts` (iii), lines 3687-3691: `concatRange piece c c' = piece c · piece (c+1) ⋯ piece c'`,
the walk `Q = L_1 · M_1 ⋯ M_{m-1} · L_m` for `c = 1`, `c' = 2m-1`, and its subwalk
`Q_{μ,ν} = L_μ · M_μ ⋯ M_{ν-1} · L_ν` for `c = 2μ-1`, `c' = 2ν-1` (for `c ≤ c'`; the value for `c' < c`
is `piece c` and is not used). -/
def concatRange (piece : ℕ → List V) (c c' : ℕ) : List V := concatFrom piece c (c' - c)

/-- `lem:s3-parts` (iii), line 3687: the sequence of linkages `𝓛_1, 𝓜_1, 𝓛_2, …, 𝓜_{m-1}, 𝓛_m`,
numbered `1, 2, …, 2m-1` as in `obs:concat` (`𝓠_1, …, 𝓠_r` with `r = 2m-1`): the odd position
`2μ-1` holds `𝓛_μ` and the even position `2μ` holds `𝓜_μ`. -/
def altSeq (L M : ℕ → Finset (List V)) (c : ℕ) : Finset (List V) :=
  if c % 2 = 1 then L ((c + 1) / 2) else M (c / 2)

/-- `lem:s3-parts` (iii), lines 3688-3691: "a path `Q = L_1 · M_1 ⋯ M_{m-1} · L_m` of this linkage,
with pieces `L_μ ∈ 𝓛_μ` and `M_μ ∈ 𝓜_μ`". `IsAltPieces L M m piece` says that `piece (2μ-1) ∈ 𝓛_μ`
for `1 ≤ μ ≤ m`, `piece (2μ) ∈ 𝓜_μ` for `1 ≤ μ < m`, and consecutive pieces match: the last vertex of
`piece c` is the first vertex of `piece (c+1)` for `1 ≤ c < 2m-1` (in `obs:concat`, `Q_{c+1}` is the
path of `𝓠_{c+1}` that starts at `en(Q_c)`). The path itself is `concatRange piece 1 (2m-1)`, and
`Q_{μ,ν} = L_μ · M_μ ⋯ M_{ν-1} · L_ν` is `concatRange piece (2μ-1) (2ν-1)`. For `m ≥ 1` this is the
sequence of pieces of `obs:concat` for the linkages `altSeq L M 1, …, altSeq L M (2m-1)`:
`IsAltPieces L M m piece ↔ IsPieceSeq (altSeq L M) (2m-1) piece` (`IsPieceSeq` of `Paper.Defs.Prelim`;
a fact about the definitions, used through a `Paper.Lib` lemma). -/
def IsAltPieces (L M : ℕ → Finset (List V)) (m : ℕ) (piece : ℕ → List V) : Prop :=
  (∀ μ, 1 ≤ μ → μ ≤ m → piece (2 * μ - 1) ∈ L μ) ∧
  (∀ μ, 1 ≤ μ → μ < m → piece (2 * μ) ∈ M μ) ∧
  (∀ c, 1 ≤ c → c < 2 * m - 1 → ∃ x, EndsAt (piece c) x ∧ StartsAt (piece (c + 1)) x)

/-- `lem:s3-parts` (iii), line 3687: "the alternating concatenation of `𝓛_1, 𝓜_1, 𝓛_2, …, 𝓜_{m-1},
𝓛_m`, in the sense of `obs:concat`". Formalization: the set of all walks
`L_1 · M_1 ⋯ M_{m-1} · L_m` built from pieces as in `IsAltPieces`. Under the hypotheses of
`obs:concat` (distinct paths of a linkage have distinct starts) each path of `𝓛_1` begins exactly one
such sequence, the one obtained in `obs:concat` by taking as next piece the path that starts at the
end of the current one, so this set is the concatenation of `obs:concat`: by the relations stated in
the docstrings of `concatFrom` and `IsAltPieces`, for `m ≥ 1` it is the set
`{concatPieces q (2m-1) | IsPieceSeq (altSeq L M) (2m-1) q}` of `obs_concat` (`Paper.Defs.Prelim`,
`Paper.Statements.obs_concat`) for the linkages `altSeq L M 1, …, altSeq L M (2m-1)`. -/
def altConcatSet (L M : ℕ → Finset (List V)) (m : ℕ) : Set (List V) :=
  {Q | ∃ piece, IsAltPieces L M m piece ∧ Q = concatRange piece 1 (2 * m - 1)}

/-- The hypotheses of `lem:s3-parts` (iii), lines 3681-3686, for a path of well-linked sets with
clusters `S_a, …, S_b` (the paper writes `S_0, …, S_ℓ`; index shift, lines 3510-3512): "Let `m ≥ 1`,
`s ≥ 0`, and let `[α_1,β_1], …, [α_m,β_m]` be non-empty consecutive intervals in `[0,ℓ]`, with
`α_{μ+1} = β_μ + 1` for `1 ≤ μ < m`. Choose linkages `𝓛_μ` of order `s` in `D_{α_μ,β_μ}`, possibly
containing trivial paths, and sublinkages `𝓜_μ ⊆ 𝓟_{β_μ}` such that `st(𝓜_μ) = en(𝓛_μ)`,
`en(𝓜_μ) = st(𝓛_{μ+1})` (`1 ≤ μ < m`)."

Formalization: `α, β : ℕ → ℕ` are used at `1, …, m`; "in `[0,ℓ]`" is `a ≤ α_1` and `β_m ≤ b` (with
non-emptiness `α_μ ≤ β_μ` and consecutiveness, every interval lies in `[a,b]`); "a linkage of order `s`
in `D_{α_μ,β_μ}`" is a linkage of the digraph `p.part (α μ) (β μ)` with `s` paths (trivial paths are
allowed by the definition of a linkage). -/
def IsPartsConcatSetup (p : WLData V) (a b m s : ℕ) (α β : ℕ → ℕ)
    (L M : ℕ → Finset (List V)) : Prop :=
  1 ≤ m ∧ a ≤ α 1 ∧ β m ≤ b ∧
  (∀ μ, 1 ≤ μ → μ ≤ m → α μ ≤ β μ) ∧
  (∀ μ, 1 ≤ μ → μ < m → α (μ + 1) = β μ + 1) ∧
  (∀ μ, 1 ≤ μ → μ ≤ m → IsLinkage (p.part (α μ) (β μ)) (L μ) ∧ (L μ).card = s) ∧
  (∀ μ, 1 ≤ μ → μ < m →
    M μ ⊆ p.P (β μ) ∧ starts (M μ) = ends (L μ) ∧ ends (M μ) = starts (L (μ + 1)))

/-! ## Expansions and `H(w,ℓ)` (Section 3.5) -/

/-- Proof of `lem:read-path`, line 3779: "let `U` be their union", the union of the subgraphs `Z_v`
(`v ∈ V(H)`) and of the paths `R_{uv}` (`uv ∈ E(H)`) of an `H`-expansion. -/
def expansionUnion {W : Type} [DecidableEq W] (H : Digraph W) (Z : W → Digraph V)
    (R : W × W → List V) : Digraph V :=
  (Digraph.biUnion H.verts Z).union (Digraph.biUnion H.arcs (fun e => listGraph (R e)))

/-- `def:Hwl`: the set `I_j` of `H(w,ℓ)`, the vertices `(j, false, i)` with `0 ≤ i < w` (see
`Paper.Defs.Hwl`). Reading: `def:Hwl` takes arbitrary pairwise disjoint sets `I_j`, `O_j` of size `w`
and arbitrary bijections `χ_j : O_j → I_{j+1}`; the formalization fixes the vertices `(j, false, i)`
(in `I_j`) and `(j, true, i)` (in `O_j`) and lets `χ_j(j, true, i) = (j+1, false, σ_j(i))` for a
permutation `σ_j` of `Fin w`. Every choice of the sets and bijections gives a digraph isomorphic to
`Hwl w ℓ σ` for some `σ` (label `I_j` and `O_j` by `0, …, w−1`; then `χ_j` is a permutation of the
labels), and the statements quantify over all `σ` ("All statements below hold for every choice of
these bijections", line 3756); the notions applied to `H(w,ℓ)` (expansions, `k_H`) are invariant under
isomorphism. -/
def HwlI (w j : ℕ) : Finset (ℕ × Bool × ℕ) := (Finset.range w).image (fun i => (j, false, i))

/-- `def:Hwl`: the set `O_j` of `H(w,ℓ)`, the vertices `(j, true, i)` with `0 ≤ i < w`. -/
def HwlO (w j : ℕ) : Finset (ℕ × Bool × ℕ) := (Finset.range w).image (fun i => (j, true, i))

/-- `def:Hwl`, first class of arcs: "the arcs `uv` with `u ∈ I_j` and `v ∈ O_j`, for `0 ≤ j ≤ ℓ`". -/
def HwlArcsIn (w ℓ : ℕ) : Finset ((ℕ × Bool × ℕ) × (ℕ × Bool × ℕ)) :=
  ((Finset.range (ℓ + 1)) ×ˢ (Finset.range w ×ˢ Finset.range w)).image
    (fun t => ((t.1, false, t.2.1), (t.1, true, t.2.2)))

/-- `def:Hwl`, second class of arcs: "the arcs `vχ_j(v)` with `v ∈ O_j`, for `0 ≤ j < ℓ`", where
`χ_j(j, true, i) = (j+1, false, σ_j(i))`. -/
def HwlArcsChi (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w)) :
    Finset ((ℕ × Bool × ℕ) × (ℕ × Bool × ℕ)) :=
  ((Finset.range ℓ) ×ˢ (Finset.univ : Finset (Fin w))).image
    (fun t => ((t.1, true, (t.2 : ℕ)), (t.1 + 1, false, ((σ t.1 t.2 : Fin w) : ℕ))))

/-- `def:Hwl`, third class of arcs: "the arcs `vu` with `v ∈ O_ℓ` and `u ∈ I_0`". -/
def HwlArcsRet (w ℓ : ℕ) : Finset ((ℕ × Bool × ℕ) × (ℕ × Bool × ℕ)) :=
  (Finset.range w ×ˢ Finset.range w).image (fun t => ((ℓ, true, t.1), (0, false, t.2)))

example (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w)) :
    HwlArcs w ℓ σ = HwlArcsIn w ℓ ∪ HwlArcsChi w ℓ σ ∪ HwlArcsRet w ℓ := rfl

/-- Proof of `lem:read-path`, line 3780: "For `0 ≤ j ≤ ℓ`, let `S_j` be the union of the subgraphs
`Z_v` with `v ∈ I_j ∪ O_j` and of the paths `R_{ab}` with `a ∈ I_j` and `b ∈ O_j`." Here `Z` and `R`
are the subgraphs and paths of an `H(w,ℓ)`-expansion (indexed by the vertices and arcs of `Hwl`). -/
def readCluster (Z : ℕ × Bool × ℕ → Digraph V) (R : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → List V)
    (w j : ℕ) : Digraph V :=
  (Digraph.biUnion (HwlI w j ∪ HwlO w j) Z).union
    (Digraph.biUnion (HwlI w j ×ˢ HwlO w j) (fun e => listGraph (R e)))

/-- Proof of `lem:read-path`, line 3784: "`𝓟_j = {R_{bχ_j(b)} | b ∈ O_j}`" (for `j < ℓ`), with
`χ_j(j, true, i) = (j+1, false, σ_j(i))`. -/
def readLinkage (R : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → List V) (w : ℕ)
    (σ : ℕ → Equiv.Perm (Fin w)) (j : ℕ) : Finset (List V) :=
  (Finset.univ : Finset (Fin w)).image
    (fun (i : Fin w) => R ((j, true, (i : ℕ)), (j + 1, false, ((σ j i : Fin w) : ℕ))))

/-- Proof of `lem:read-path`, lines 3780-3787: the path of well-linked sets read off an
`H(w,ℓ)`-expansion: clusters `S_j = readCluster Z R w j`, linkages `𝓟_j = readLinkage R w σ j`,
"`B(S_j) = st(𝓟_j)`, `A(S_{j+1}) = en(𝓟_j)`" for `j < ℓ`, and the outer interfaces `A(S_0) = A₀`,
`B(S_ℓ) = Bℓ`, which the proof "choose[s] arbitrarily such that `A(S_0)` has one vertex in each
subgraph `Z_v` with `v ∈ I_0`, and `B(S_ℓ)` has one vertex in each subgraph `Z_v` with `v ∈ O_ℓ`"
(that condition is `HasOneIn`, a hypothesis of the statements that use this definition). -/
def readPath (Z : ℕ × Bool × ℕ → Digraph V) (R : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → List V)
    (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w)) (A₀ Bℓ : Finset V) : WLData V where
  S j := readCluster Z R w j
  A j := if j = 0 then A₀ else ends (readLinkage R w σ (j - 1))
  B j := if j = ℓ then Bℓ else starts (readLinkage R w σ j)
  P j := readLinkage R w σ j

/-- Proof of `lem:read-path`, lines 3787-3788: a vertex set `X` "has one vertex in each subgraph
`Z_v` with `v ∈ T`". Reading: `X` consists of exactly one vertex of each `Z_v`, `v ∈ T` (it lies in
their union and meets each of them in exactly one vertex); this is what makes `X` an interface of
size `w` when `|T| = w` and the `Z_v` are disjoint. -/
def HasOneIn {W : Type} [DecidableEq W] (X : Finset V) (Z : W → Digraph V) (T : Finset W) : Prop :=
  X ⊆ T.biUnion (fun v => (Z v).verts) ∧ ∀ v ∈ T, (X ∩ (Z v).verts).card = 1

/-! ## Directed treewidth (Section 3.6) -/

/-- `fig:normal` (a), lines 3880 and 3833-3848: the arborescence `Y` of the figure, with root `r = 0`,
the arc `e = (0, 2)` with head `z = 2`, the out-neighbours `y_1 = 3` and `y_2 = 4` of `z`, and the
other vertices `1, 5, 6` (the left child of the root and its two children). -/
def figNormalY : Digraph ℕ where
  verts := {0, 1, 2, 3, 4, 5, 6}
  arcs := {(0, 1), (0, 2), (2, 3), (2, 4), (1, 5), (1, 6)}
  arcs_sub := by decide
  loopless := by decide

/-- `rem:clms`, line 3906: "let `g(N) = (N+1)(⌊N/2⌋+1) - 1`, as in [CLMS22, Theorem 2.23]" (there
written `g(k) = (k+1)(⌊k/2⌋+1) - 1`). Natural-number valued: `⌊N/2⌋` is `N / 2` in `ℕ`, and the
subtraction is not truncated since `(N+1)(⌊N/2⌋+1) ≥ 1`. -/
def clmsG (N : ℕ) : ℕ := (N + 1) * (N / 2 + 1) - 1

namespace CLMS22

/-! ### Definitions of CLMS22 (Campos, Lopes, Maia, Sau 2022; arXiv:2007.07738v2), used in the
statements of its Theorems 2.17 and 2.23 and related to the paper's notions in `rem:clms`.
CLMS22 allows loops and multiple edges (Section 2.1, p. 7); here its notions are applied to the
paper's digraphs, where a walk is determined by its sequence of vertices. -/

/-- CLMS22, Section 2.1 (p. 7): "A digraph `D` is strongly connected if, for every pair of vertices
`u, v ∈ V(D)`, there is a walk from `u` to `v` and a walk from `v` to `u` in `D`." (No non-emptiness
requirement, unlike the paper's `IsStronglyConnected`.) -/
def IsStronglyConnected (F : Digraph V) : Prop :=
  ∀ u ∈ F.verts, ∀ v ∈ F.verts, ∃ W, IsWalk F W ∧ StartsAt W u ∧ EndsAt W v

/-- CLMS22, Section 2.1 (p. 7): "A strong component of `D` is a maximal induced subdigraph of `D`
that is strongly connected". `IsStrongComponent D X` says that `D[X]` is one. -/
def IsStrongComponent (D : Digraph V) (X : Finset V) : Prop :=
  X ⊆ D.verts ∧ IsStronglyConnected (D.induce X) ∧
    ∀ Y, X ⊂ Y → Y ⊆ D.verts → ¬ IsStronglyConnected (D.induce Y)

/-- CLMS22, Definition 2.2 (p. 8): "Let `D` be a digraph, `Z ⊆ V(D)`, and `S ⊆ V(D) \ Z`. We say that
`S` is `Z`-guarded if there is no directed walk in `D \ Z` with first and last vertices in `S` that
uses a vertex of `D \ (Z ∪ S)`." Here `D \ Z` is `D.deleteVerts Z`. -/
def IsGuarded (D : Digraph V) (Z S : Finset V) : Prop :=
  Z ⊆ D.verts ∧ S ⊆ D.verts \ Z ∧
  ¬ ∃ W, IsWalk (D.deleteVerts Z) W ∧ (∃ x ∈ S, StartsAt W x) ∧ (∃ y ∈ S, EndsAt W y) ∧
    ∃ u ∈ W, u ∉ Z ∪ S

/-- CLMS22, Section 2.3 (p. 8): "By an arborescence `R` with root `r_0`, we mean an orientation of a
tree such that `R` contains a path from `r_0` to every other vertex of the tree."

Formalization: there is a tree `T` (Mathlib's `SimpleGraph.IsTree`) on `V(R)` such that two vertices
are adjacent in `T` iff `R` has an arc between them, and no two arcs of `R` join the same two vertices
in opposite directions (each edge of `T` gets exactly one direction); `r_0 ∈ V(R)` and every other
vertex is reachable from `r_0` by a path of `R`. Arborescences have vertices in `ℕ`, as in
`IsArborealDecomp`. -/
def IsArborescence (R : Digraph ℕ) (r₀ : ℕ) : Prop :=
  (∃ T : SimpleGraph R.verts, T.IsTree ∧
    ∀ a b : R.verts, T.Adj a b ↔ ((a.1, b.1) ∈ R.arcs ∨ (b.1, a.1) ∈ R.arcs)) ∧
  (∀ e ∈ R.arcs, (e.2, e.1) ∉ R.arcs) ∧ r₀ ∈ R.verts ∧
  ∀ v ∈ R.verts, v ≠ r₀ → ∃ P, IsPath R P ∧ StartsAt P r₀ ∧ EndsAt P v

/-- CLMS22, Section 2.3 (p. 8): "Let `R` be an arborescence, `r ∈ V(R)`, `e ∈ E(R)`, and `r'` be the
head of `e`. We say that `r > e` if there is a path from `r'` to `r` in `R`." -/
def GtArc (R : Digraph ℕ) (r : ℕ) (e : ℕ × ℕ) : Prop :=
  ∃ P, IsPath R P ∧ StartsAt P e.2 ∧ EndsAt P r

open scoped Classical in
/-- The set `⋃ {W_r : r ∈ V(R), r > e}` of CLMS22, Definitions 2.3 and 2.4. -/
noncomputable def belowUnion (R : Digraph ℕ) (W : ℕ → Finset V) (e : ℕ × ℕ) : Finset V :=
  (R.verts.filter (fun r => GtArc R r e)).biUnion W

/-- CLMS22, Definition 2.3 (p. 8): "An arboreal decomposition `β` of a digraph `D` is a triple
`(R, 𝒳, 𝒲)` where `R` is an arborescence, `𝒳 = {X_e : e ∈ E(R)}`, `𝒲 = {W_r : r ∈ V(R)}`, and `𝒳, 𝒲`
are collections of sets of vertices of `D` (called bags) such that (i) `𝒲` is a partition of `V(D)`
into non-empty sets, and (ii) if `e ∈ E(R)`, then `⋃{W_r : r ∈ V(R) and r > e}` is `X_e`-guarded."

Formalization: `𝒲` is read as an indexed family (the sets `W_r` for distinct `r` are disjoint), as in
Johnson et al. 2001 and the paper; `X, W` are functions whose values on arcs, respectively vertices,
of `R` are used. -/
def IsArborealDecomp (D : Digraph V) (R : Digraph ℕ) (X : ℕ × ℕ → Finset V) (W : ℕ → Finset V) :
    Prop :=
  (∃ r₀, IsArborescence R r₀) ∧
  (∀ e ∈ R.arcs, X e ⊆ D.verts) ∧
  (∀ r ∈ R.verts, (W r).Nonempty ∧ W r ⊆ D.verts) ∧
  (∀ r ∈ R.verts, ∀ r' ∈ R.verts, r ≠ r' → Disjoint (W r) (W r')) ∧
  (∀ v ∈ D.verts, ∃ r ∈ R.verts, v ∈ W r) ∧
  (∀ e ∈ R.arcs, IsGuarded D (X e) (belowUnion R W e))

/-- CLMS22, Definition 2.4 (p. 9): "We say that an arboreal decomposition `(R, 𝒳, 𝒲)` of a digraph
`D` is nice if (iii) for every `e ∈ E(R)`, `⋃{W_r : r ∈ V(R), r > e}` induces a strong component of
`D \ X_e`, and (iv) if `r ∈ V(R)` and `r_1, …, r_ℓ` are the out-neighbors of `r` in `R`, then
`(⋃_{1 ≤ i ≤ ℓ} W_{r_i}) ∩ (⋃_{e ∼ r} X_e) = ∅`." Here `e ∼ r` means that `r` is the head or the
tail of `e` (p. 8). -/
def IsNiceArborealDecomp (D : Digraph V) (R : Digraph ℕ) (X : ℕ × ℕ → Finset V)
    (W : ℕ → Finset V) : Prop :=
  IsArborealDecomp D R X W ∧
  (∀ e ∈ R.arcs, IsStrongComponent (D.deleteVerts (X e)) (belowUnion R W e)) ∧
  (∀ r ∈ R.verts, Disjoint ((R.verts.filter (fun r' => (r, r') ∈ R.arcs)).biUnion W)
    ((R.arcs.filter (fun e => e.1 = r ∨ e.2 = r)).biUnion X))

/-- CLMS22, Definition 2.5 (p. 10): "For a vertex `r ∈ V(R)`, we denote by `width(r)` the size of the
set `W_r ∪ (⋃_{e ∼ r} X_e)`." -/
def vtxWidth (R : Digraph ℕ) (X : ℕ × ℕ → Finset V) (W : ℕ → Finset V) (r : ℕ) : ℕ :=
  (W r ∪ (R.arcs.filter (fun e => e.1 = r ∨ e.2 = r)).biUnion X).card

/-- CLMS22, Definition 2.5 (p. 10): "The width of `(R, 𝒳, 𝒲)` is the least integer `k` such that, for
all `r ∈ V(R)`, `width(r) ≤ k + 1`." `IsWidth R X W k` says that `k` is this least integer. -/
def IsWidth (R : Digraph ℕ) (X : ℕ × ℕ → Finset V) (W : ℕ → Finset V) (k : ℤ) : Prop :=
  (∀ r ∈ R.verts, (vtxWidth R X W r : ℤ) ≤ k + 1) ∧
  ∀ k' : ℤ, (∀ r ∈ R.verts, (vtxWidth R X W r : ℤ) ≤ k' + 1) → k ≤ k'

/-- CLMS22, Definition 2.5 (p. 10): "The directed tree-width of `D`, denoted by `dtw(D)`, is the least
integer `k` such that `D` has an arboreal decomposition of width `k`." `IsDtw D k` says that `k` is
this least integer (no value is defined when `D` has no arboreal decomposition). -/
def IsDtw (D : Digraph V) (k : ℤ) : Prop :=
  (∃ R X W, IsArborealDecomp D R X W ∧ IsWidth R X W k) ∧
  ∀ k' : ℤ, (∃ R X W, IsArborealDecomp D R X W ∧ IsWidth R X W k') → k ≤ k'

/-- CLMS22, Definition 2.8 (p. 11): "Let `D` be a digraph and `A ⊆ V(D)`. We say that `A` is
well-linked in `D` if, for all disjoint `X, Y ⊆ A` with `|X| = |Y|`, there are `|X|` vertex-disjoint
paths from `X` to `Y` in `D`." Formalization: "`|X|` vertex-disjoint paths from `X` to `Y`" is a set
of `|X|` pairwise disjoint `X`-`Y`-paths of `D`, i.e. an `X`-`Y`-linkage (`IsXYLinkage`) with `|X|`
paths. -/
def IsWellLinked (D : Digraph V) (A : Finset V) : Prop :=
  A ⊆ D.verts ∧
  ∀ X ⊆ A, ∀ Y ⊆ A, Disjoint X Y → X.card = Y.card →
    ∃ P : Finset (List V), P.card = X.card ∧ IsXYLinkage D X Y P

/-- CLMS22, Definition 2.16 (p. 12): "Let `D` be a digraph, `T ⊆ V(D)`, and `r` be a positive integer.
A `(T,r)`-balanced separator is a set of vertices `Z ⊆ V(D)` such that every strong component of
`D \ Z` contains at most `r` vertices of `T`." -/
def IsBalancedSep (D : Digraph V) (T : Finset V) (r : ℕ) (Z : Finset V) : Prop :=
  Z ⊆ D.verts ∧ ∀ X, IsStrongComponent (D.deleteVerts Z) X → (X ∩ T).card ≤ r

/-- CLMS22, Definition 2.16 (p. 12): "If the minimum size of a `(T,r)`-balanced separator is at least
`k+1`, we say that `T` is `(k,r)`-linked." Formalization: `T ⊆ V(D)`, `r` positive (as required in
the definition), and every `(T,r)`-balanced separator has at least `k+1` vertices (the minimum
exists, since `V(D)` is a `(T,r)`-balanced separator). -/
def IsKRLinked (D : Digraph V) (T : Finset V) (k r : ℕ) : Prop :=
  T ⊆ D.verts ∧ 0 < r ∧ ∀ Z, IsBalancedSep D T r Z → k + 1 ≤ Z.card

end CLMS22

namespace CLNS26

/-- CLNS26 (Campos, Lopes, Nogueira, Sau 2026; arXiv:2610.13270v1), Definition 3.4 (printed p. 14):
"Let `D` be a digraph and `X ⊆ V(D)`. We say that `X` is well-linked if, for all disjoint
`A, B ⊆ X` with `|A| = |B|`, there are `|A|` disjoint paths from `A` to `B` in `D`." -/
def IsWellLinked (D : Digraph V) (X : Finset V) : Prop :=
  X ⊆ D.verts ∧
  ∀ A ⊆ X, ∀ B ⊆ X, Disjoint A B → A.card = B.card →
    ∃ P : Finset (List V), P.card = A.card ∧ IsXYLinkage D A B P

end CLNS26

namespace JRST

/-! ### Definitions of Johnson, Robertson, Seymour, Thomas, "Directed tree-width", JCTB 82 (2001)
(published version), Section 2, p. 140, used in the statement
of its (2.1). The source allows loops and multiple edges; here its notions are applied to the
paper's digraphs. Its `Z`-normal sets ("a set `S ⊆ V(D) - Z` is `Z`-normal if there is no directed
walk in `D\Z` with first and last vertices in `S` that uses a vertex of `D\(Z ∪ S)`") are worded as
the paper's `IsNormal`, which is used for them. -/

/-- Johnson2001, p. 140: "By an arborescence we mean a directed graph `R` such that `R` has a vertex
`r_0`, called the root of `R`, with the property that for every vertex `r ∈ V(R)` there is a unique
directed walk from `r_0` to `r`." -/
def IsArborescence (R : Digraph ℕ) (r₀ : ℕ) : Prop :=
  r₀ ∈ R.verts ∧ ∀ r ∈ R.verts, ∃! W : List ℕ, IsWalk R W ∧ StartsAt W r₀ ∧ EndsAt W r

/-- Johnson2001, p. 140: "If `r, r' ∈ V(R)` we write `r' > r` if `r' ≠ r` and there exists a directed
walk in `R` with initial vertex `r` and terminal vertex `r'`. If `e ∈ E(R)` we write `r' > e` if either
`r' = r` or `r' > r`, where `r` is the head of `e`." `GtArc R r' e` is `r' > e`. -/
def GtArc (R : Digraph ℕ) (r' : ℕ) (e : ℕ × ℕ) : Prop :=
  r' = e.2 ∨ (r' ≠ e.2 ∧ ∃ W, IsWalk R W ∧ StartsAt W e.2 ∧ EndsAt W r')

open scoped Classical in
/-- The set `⋃{W_r : r ∈ V(R), r > e}` of Johnson2001, (D2). -/
noncomputable def belowUnion (R : Digraph ℕ) (W : ℕ → Finset V) (e : ℕ × ℕ) : Finset V :=
  (R.verts.filter (fun r => GtArc R r e)).biUnion W

/-- Johnson2001, p. 140: "An arboreal decomposition of a digraph `D` is a triple `(R, X, W)`, where
`R` is an arborescence and `X = (X_e : e ∈ E(R))` and `W = (W_r : r ∈ V(R))` are sets of vertices of
`D` that satisfy (D1) `(W_r : r ∈ V(R))` is a partition of `V(D)` into nonempty sets, and (D2) if
`e ∈ E(R)`, then `⋃{W_r : r ∈ V(R), r > e}` is `X_e`-normal." -/
def IsArborealDecomp (D : Digraph V) (R : Digraph ℕ) (X : ℕ × ℕ → Finset V) (W : ℕ → Finset V) :
    Prop :=
  (∃ r₀, IsArborescence R r₀) ∧
  (∀ e ∈ R.arcs, X e ⊆ D.verts) ∧
  (∀ r ∈ R.verts, (W r).Nonempty ∧ W r ⊆ D.verts) ∧
  (∀ r ∈ R.verts, ∀ r' ∈ R.verts, r ≠ r' → Disjoint (W r) (W r')) ∧
  (∀ v ∈ D.verts, ∃ r ∈ R.verts, v ∈ W r) ∧
  (∀ e ∈ R.arcs, IsNormal D (X e) (belowUnion R W e))

/-- Johnson2001, p. 140: "The width of `(R, X, W)` is the least integer `w` such that, for all
`r ∈ V(R)`, `|W_r ∪ ⋃_{e∼r} X_e| ≤ w + 1`" ("`e ∼ r` to mean that `e` is incident with `r`").
`IsWidth R X W w` says that `w` is this least integer. -/
def IsWidth (R : Digraph ℕ) (X : ℕ × ℕ → Finset V) (W : ℕ → Finset V) (w : ℤ) : Prop :=
  (∀ r ∈ R.verts, ((W r ∪ (R.arcs.filter (fun e => e.1 = r ∨ e.2 = r)).biUnion X).card : ℤ) ≤ w + 1) ∧
  ∀ w' : ℤ, (∀ r ∈ R.verts,
    ((W r ∪ (R.arcs.filter (fun e => e.1 = r ∨ e.2 = r)).biUnion X).card : ℤ) ≤ w' + 1) → w ≤ w'

/-- Johnson2001, p. 140: "The tree-width of `D` is the least integer `w` such that `D` has an arboreal
decomposition of width `w`." `IsTreeWidth D w` says that `w` is this least integer. -/
def IsTreeWidth (D : Digraph V) (w : ℤ) : Prop :=
  (∃ R X W, IsArborealDecomp D R X W ∧ IsWidth R X W w) ∧
  ∀ w' : ℤ, (∃ R X W, IsArborealDecomp D R X W ∧ IsWidth R X W w') → w ≤ w'

end JRST

/-! ## Butterfly minors and the cylindrical grid (Section 3.7) -/

/-- `par:butterfly-compose`, line 3975: "Allowing deletions of vertices and arcs between butterfly
contractions". `ButterflyOps F G` says that `G` arises from `F` by a finite sequence of operations,
each of which passes to a subgraph (deletions of vertices and arcs) or butterfly contracts an arc
that satisfies the degree condition of `def:butterfly` in the digraph at hand. -/
inductive ButterflyOps : Digraph V → Digraph V → Prop
  | refl (F : Digraph V) : ButterflyOps F F
  | del (F F' G : Digraph V) : F'.IsSubgraph F → ButterflyOps F' G → ButterflyOps F G
  | contr (F G : Digraph V) (u v : V) (h : (u, v) ∈ F.arcs) :
      IsContractibleArc F u v → ButterflyOps (contract F u v h) G → ButterflyOps F G

/-- `par:butterfly-compose`, line 3975: the notion of `def:butterfly` with deletions allowed between
butterfly contractions: a digraph isomorphic to `M` arises from `D` by a finite sequence of deletions
and butterfly contractions. -/
def IsButterflyMinorOps {W : Type} (M : Digraph W) (D : Digraph V) : Prop :=
  ∃ G, ButterflyOps D G ∧ IsIso G M

/-- `fig:butterfly`, left (lines 3935-3950): the digraph `F` with vertices `a = 0, b = 1, c = 2,
d = 3, e = 4, u = 5, v = 6` and the arcs `au, bu, cu, cv, uv, vd, ev`. -/
def figButterflyF : Digraph ℕ where
  verts := {0, 1, 2, 3, 4, 5, 6}
  arcs := {(0, 5), (1, 5), (2, 5), (2, 6), (5, 6), (6, 3), (4, 6)}
  arcs_sub := by decide
  loopless := by decide

/-- `fig:butterfly`, right (lines 3954-3966): the digraph obtained by butterfly contracting `uv`, with
vertices `a = 0, b = 1, c = 2, d = 3, e = 4` and the new vertex `x = 7`, and the arcs
`ax, bx, cx, xd, ex`. -/
def figButterflyRes : Digraph ℕ where
  verts := {0, 1, 2, 3, 4, 7}
  arcs := {(0, 7), (1, 7), (2, 7), (7, 3), (4, 7)}
  arcs_sub := by decide
  loopless := by decide

/-- `def:cyl-grid` with the cycles, paths and vertices `v_{i,j}` named: `IsCylGridData F k C P v` is
the body of `Paper.Defs.IsCylGrid` (word for word) for the given `C_1, …, C_k`, `P_1, …, P_{2k}` and
`v_{i,j}`, so that `IsCylGrid F k ↔ 2 ≤ k ∧ ∃ C P v, IsCylGridData F k C P v` (checked by `Iff.rfl`
below). Used for the facts after the definition (lines 3994-3998), which speak about these data. -/
def IsCylGridData (F : Digraph V) (k : ℕ) (C P : ℕ → Digraph V) (v : ℕ → ℕ → V) : Prop :=
  F = Digraph.union (Digraph.biUnion (Finset.Icc 1 k) C) (Digraph.biUnion (Finset.Icc 1 (2 * k)) P) ∧
  (∀ i ∈ Finset.Icc 1 k, ∃ c, IsCycle F c ∧ C i = cycleGraph c) ∧
  (∀ j ∈ Finset.Icc 1 (2 * k), ∃ q, IsPath F q ∧ P j = listGraph q) ∧
  (∀ i ∈ Finset.Icc 1 k, ∀ i' ∈ Finset.Icc 1 k, i ≠ i' → VDisjoint (C i) (C i')) ∧
  (∀ j ∈ Finset.Icc 1 (2 * k), ∀ j' ∈ Finset.Icc 1 (2 * k), j ≠ j' → VDisjoint (P j) (P j')) ∧
  (∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 (2 * k), (C i).verts ∩ (P j).verts = {v i j}) ∧
  (∀ i ∈ Finset.Icc 1 k,
    (C i).verts = (Finset.Icc 1 (2 * k)).image (v i) ∧
    (C i).arcs = (Finset.Icc 1 (2 * k - 1)).image (fun j => (v i j, v i (j + 1))) ∪
      {(v i (2 * k), v i 1)}) ∧
  (∀ j ∈ Finset.Icc 1 (2 * k),
    (P j).verts = (Finset.Icc 1 k).image (fun i => v i j) ∧
    (P j).arcs = if j % 2 = 1 then (Finset.Icc 1 (k - 1)).image (fun i => (v i j, v (i + 1) j))
      else (Finset.Icc 1 (k - 1)).image (fun i => (v (i + 1) j, v i j)))

example (F : Digraph V) (k : ℕ) : IsCylGrid F k ↔ 2 ≤ k ∧ ∃ C P v, IsCylGridData F k C P v :=
  Iff.rfl

/-- `prop:rst-lower` (line 4009): "some undirected graph of treewidth at least `ck² log k` has no
`k × k` grid as a minor". `HasRSTGraph c k` says that there is a finite simple graph `U` (Mathlib's
`SimpleGraph` on a finite type, Diestel's graphs, line 4003) with `tw(U) ≥ c k² log k` that does not
have the `k × k` grid (`gridGraph k`) as a minor (`IsMinor`, Diestel's minors). Reading: `log` is the
natural logarithm (`Real.log`); the base is not specified, and another base `> 1` only changes the
constant `c` of the statements that use this predicate (they quantify `c` existentially). The graphs
of the source [RST94] may have loops and multiple edges; the source's form of the claim is
`RST94.HasRSTMultigraph`, and the passage to simple graphs is the claim
`Paper.Statements.prop_rst_lower.simplify_tw` / `.simplify_minor`. Degenerate values: `HasRSTGraph c 1`
is false for every `c`, because `log 1 = 0`: it asks for `tw(U) ≥ 0`, so `U` has a vertex, and then
`U` has the `1 × 1` grid as a minor. The paper uses the predicate only for `k ≥ 2`. -/
def HasRSTGraph (c : ℝ) (k : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (U : SimpleGraph W),
    c * ((k : ℝ) ^ 2 * Real.log k) ≤ (tw U : ℝ) ∧ ¬ IsMinor (gridGraph k) U

namespace RST94

/-! ### Definitions of RST94 (Robertson, Seymour, Thomas, "Quickly excluding a planar graph", JCTB 62
(1994), Section 1, pp. 323-324; published version), used in the
statement of its Section 1 claim (`Paper.Cited.RST94_sec_1`). RST94, p. 323: "In this paper, all
graphs are finite and may have loops or multiple edges." A graph in this sense is given by a finite
vertex type `W`, a finite edge type `E` and the map `ends : E → Sym2 W` that sends each edge to the
unordered pair of its ends (a loop at `v` has `ends e = s(v, v)`; parallel edges are distinct elements
of `E` with the same ends). -/

/-- RST94, p. 323: "A tree-decomposition of a graph `G` is a pair `(T, W)`, where `T` is a tree and
`W = (W_t : t ∈ V(T))` is a family of subsets of `V(G)`, such that (i) `⋃_{t ∈ V(T)} W_t = V(G)`, and
for every edge `e ∈ E(G)` there exists `t ∈ V(T)` such that `W_t` contains both ends of `e` (ii) if
`t, t′, t″ ∈ V(T)` and `t′` lies on the path of `T` between `t` and `t″` then `W_t ∩ W_{t″} ⊆ W_{t′}`."

Formalization: as for `Paper.Defs.IsTreeDecomp` (Diestel's form): the tree has vertex type `Fin n`
(the tree is a graph, hence finite, and every finite tree is isomorphic to one of these); "`t′` lies
on the path of `T` between `t` and `t″`" is: `t′` lies on every path of `T` from `t` to `t″` (in a tree
there is exactly one); "`W_t` contains both ends of `e`" is: every vertex of `ends e` lies in `W_t`. -/
def IsTreeDecomp {W E : Type} [DecidableEq W] (ends : E → Sym2 W) {n : ℕ} (T : SimpleGraph (Fin n))
    (bag : Fin n → Finset W) : Prop :=
  T.IsTree ∧ (∀ v : W, ∃ t, v ∈ bag t) ∧ (∀ e : E, ∃ t, ∀ v ∈ ends e, v ∈ bag t) ∧
  ∀ t₁ t₂ t₃ : Fin n, (∀ p : T.Walk t₁ t₃, p.IsPath → t₂ ∈ p.support) →
    bag t₁ ∩ bag t₃ ⊆ bag t₂

/-- RST94, p. 324: "The width of `(T, W)` is `max_{t ∈ V(T)}(|W_t| − 1)`, and the tree-width of `G` is
the minimum width of a tree-decomposition of `G`." Formalization: integer-valued, as `Paper.Defs.tw`:
the infimum in `ℤ` of the integers `k` such that some tree-decomposition has all bags of size at most
`k + 1` (the one-bag decomposition exists since `W` is finite, and widths are at least `-1`, so the
infimum is the minimum). -/
noncomputable def tw {W E : Type} [Fintype W] [DecidableEq W] (ends : E → Sym2 W) : ℤ :=
  sInf {k : ℤ | ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Finset W),
    IsTreeDecomp ends T bag ∧ ∀ t, ((bag t).card : ℤ) - 1 ≤ k}

/-- RST94, p. 323: "A graph `H` is a minor of a graph `G` if `H` can be obtained from a subgraph of `G`
by contracting edges."; p. 324: the `g × g` grid is "the simple graph with `g²` vertices
`{(i,j) : 1 ≤ i, j ≤ g}`, where `(i,j)` and `(i′,j′)` are adjacent if `|i′ − i| + |j′ − j| = 1`"; p. 326:
"graphs which have no `g × g` grid minor" (in (1.6): "no minor isomorphic to the `g × g` grid").

Formalization: `HasGridMinor ends g` says that some graph obtained from a subgraph of `G` by contracting
edges is isomorphic to the `g × g` grid (`gridGraph g`, indices from `0`). A subgraph is given by a set
`V′` of vertices and a set `E′` of edges with all ends in `V′`. Contracting the edges of a set
`F ⊆ E′` (one after the other, in any order: contracting an edge identifies its two ends and removes
the edge; a loop is removed) gives the graph whose vertices are the classes of `V′` under the
equivalence relation generated by the edges of `F`, and whose edges are the edges of `E′ \ F`, each with
the classes of its ends as ends (reading of "contracting edges"). An isomorphism of this graph onto the
grid is given by the map `π` that sends each vertex of `V′` to the grid vertex of its class: `π` maps `V′`
onto the grid vertices; its fibres in `V′` are exactly the classes (the two ends of an edge of `F` lie in
the same fibre, and two vertices of `V′` in the same fibre are joined by a walk of edges of `F`); and
`e ↦ π(ends e)` is a bijection of `E′ \ F` onto the edges of the grid (since the grid is simple, the
bijection of edges of an isomorphism is determined by the bijection of vertices; it excludes loops and
parallel edges in the contracted graph). Degenerate case: for `g = 0` and `W` non-empty no map `π`
exists; the statements use this predicate only for `g ≥ 1`. -/
def HasGridMinor {W E : Type} (ends : E → Sym2 W) (g : ℕ) : Prop :=
  ∃ (V' : Set W) (E' F : Set E) (π : W → Fin g × Fin g),
    F ⊆ E' ∧ (∀ e ∈ E', ∀ v ∈ ends e, v ∈ V') ∧ Set.SurjOn π V' Set.univ ∧
    (∀ e ∈ F, ∀ u ∈ ends e, ∀ v ∈ ends e, π u = π v) ∧
    (∀ u ∈ V', ∀ v ∈ V', π u = π v →
      Relation.ReflTransGen (fun x y => ∃ e ∈ F, ends e = s(x, y)) u v) ∧
    Set.BijOn (fun e => Sym2.map π (ends e)) (E' \ F) (gridGraph g).edgeSet

/-- The claim of RST94, Section 1, p. 326, for one value of `g` ("the existence of graphs which have no
`g × g` grid minor and have tree-width at least proportional to `g² log g`", with the constant of
proportionality `c`): there is a graph in the sense of RST94 (finite, loops and multiple edges allowed)
whose tree-width (`RST94.tw`) is at least `c g² log g` and which has no `g × g` grid minor
(`RST94.HasGridMinor`). The logarithm is the natural one (`Real.log`); the base is not specified, and
another base only changes `c`. Degenerate values: `HasRSTMultigraph c 1` is false for every `c`, for the
trivial reason `log 1 = 0`: it asks for tree-width at least `0`, so the graph has a vertex, and every
graph with a vertex has a `1 × 1` grid minor (`V′` one vertex, `E′ = F = ∅`). This holds in the source's
own terms as well; see `Paper.Cited.RST94_sec_1` for its effect on the threshold `g₀`. -/
def HasRSTMultigraph (c : ℝ) (g : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (E : Type) (_ : Fintype E) (ends : E → Sym2 W),
    c * ((g : ℝ) ^ 2 * Real.log g) ≤ (tw ends : ℝ) ∧ ¬ HasGridMinor ends g

/-- The simplification of a graph in the sense of RST94: the simple graph on the same vertices in which
two distinct vertices are adjacent iff some edge has them as its ends (loops are removed and parallel
edges merged). Not a notion of the paper or of RST94; used to pass from the source's graphs to the
paper's simple graphs (`Paper.Statements.prop_rst_lower.simplify_tw`, `.simplify_minor`). -/
def simplification {W E : Type} (ends : E → Sym2 W) : SimpleGraph W :=
  SimpleGraph.fromRel (fun u v => ∃ e, ends e = s(u, v))

end RST94

end Paper.Defs
