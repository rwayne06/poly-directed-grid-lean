import Paper.Defs.Stage3
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.SymmDiff
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Stage 3, second part: reference labels, pairing tables, patterns, words, long pairs, buffers,
the rooted grid and the closing of the grid (Section 13, `sec:s3-pairing` to the end of the proof of
`thm:stage3`, main.tex lines 8819-9889)

Conventions.
* Labels are natural numbers, `[N] = {1, …, N}` is `Finset.Icc 1 N` (Section 3.1: `[s] = [1,s]`).
* A bijection `φ : X → Y` between finite sets of labels is an equivalence `↥X ≃ ↥Y` of the subtypes.
  The composite `ψ ∘ φ` is `φ.trans ψ` (apply `φ` first), the inverse `φ⁻¹` is `φ.symm`.
* Permutations of `[n]` are `Equiv.Perm (Fin n)`, with `[n]` represented by `Fin n = {0, …, n-1}`; the
  product `σ * τ` of Mathlib is the composite `σ ∘ τ`, which is the paper's convention
  (`def:s3-patterns`: "composition from right to left, `(στ)(c) = σ(τ(c))`").
* Ordered vertex sets are lists without repetition, as in `Paper.Defs.Stage3` (`IsOrderOf`).
* Clusters of the path of `def:s3-oneshift-refs` are indexed `1, …, m` (`IsWLPath D P N 1 m`), as in the
  paper.
-/

namespace Paper.Defs

/-! ### Label sets -/

/-- A `p`-set (lines 8918-8920, "bijections ... between `p`-subsets of `[N]`"; line 9144, "every `p`-set
`Y ⊆ [N]`"): a subset of `[N] = {1, …, N}` with exactly `p` elements. -/
def IsPSet (N p : ℕ) (X : Finset ℕ) : Prop := X ⊆ Finset.Icc 1 N ∧ X.card = p

/-! ### Reference labels and local orders (`def:s3-oneshift-refs`) -/

/-- `def:s3-oneshift-refs` (lines 8839-8849), the data: "Let `(𝓢,𝓟)` be a path of well-linked sets of
width `N ≥ 1`, with clusters `S₁, …, S_m`, each of which has one-shift routing, and with linkages
`𝓟₁, …, 𝓟_{m-1}`. In each `S_i`, we fix orders `a^i_1 < ⋯ < a^i_N` of `A(S_i)` and `b^i_1 < ⋯ < b^i_N` of
`B(S_i)` that witness one-shift routing (see `def:s3-ordered`), and we choose a linkage `𝓛_i` that
realizes the identity matching `a^i_c ↦ b^i_c` ... Let `R¹, …, R^N` be the resulting reference paths of
`def:s3-temporal`. We call the integer `λ` the label of `R^λ`."

Fields: the ambient digraph `D`; the path `P` (clusters `P.S 1, …, P.S m`, interfaces `P.A i`, `P.B i`,
linkages `P.P 1, …, P.P (m-1)`, as in `IsWLPath D P N 1 m`); the width `N` and the number `m` of
clusters; the orders `ordA i = [a^i_1, …, a^i_N]` and `ordB i = [b^i_1, …, b^i_N]` (ordered vertex sets
are lists, as in `def:s3-ordered`, `IsOrderOf`); the linkages `L i = 𝓛_i`; and the labelling
`ref λ = R^λ` (`λ ∈ [N]`). The conditions on these data are `S3Refs.IsSetting`. All the choices
(orders, linkages, labelling) are data, so every claim made "in the setting of `def:s3-oneshift-refs`" is
quantified over all of them. -/
structure S3Refs (V : Type) where
  /-- The ambient digraph `D`. -/
  D : Digraph V
  /-- The path of well-linked sets, with clusters indexed `1, …, m`. -/
  P : WLData V
  /-- The width `N`. -/
  N : ℕ
  /-- The number `m` of clusters. -/
  m : ℕ
  /-- `ordA i = [a^i_1, …, a^i_N]`, the fixed order of `A(S_i)`. -/
  ordA : ℕ → List V
  /-- `ordB i = [b^i_1, …, b^i_N]`, the fixed order of `B(S_i)`. -/
  ordB : ℕ → List V
  /-- `L i = 𝓛_i`, the linkage of `S_i` that realizes the identity matching. -/
  L : ℕ → Finset (List V)
  /-- `ref λ = R^λ`, the reference path with label `λ`. -/
  ref : ℕ → List V

namespace S3Refs

variable {V : Type} [DecidableEq V] (s : S3Refs V)

/-- `def:s3-oneshift-refs` (lines 8839-8844), the conditions on the data (see `S3Refs`):
* `N ≥ 1`, and `P` is a path of well-linked sets of width `N` in `D` with clusters `S₁, …, S_m` and
  linkages `𝓟₁, …, 𝓟_{m-1}` (`IsWLPath D P N 1 m`, which includes `1 ≤ m`);
* for every `i ∈ [m]`, `ordA i` and `ordB i` are orders of `A(S_i)` and `B(S_i)` "that witness one-shift
  routing" (`IsOrderOf`, `HasOneShiftRouting` of `def:s3-ordered`); in particular every cluster has
  one-shift routing (`ClusterHasOneShiftRouting`);
* for every `i ∈ [m]`, `𝓛_i` is "a linkage that realizes the identity matching `a^i_c ↦ b^i_c`": a
  linkage of `S_i` with `N` paths that contains, for every pair `(a^i_c, b^i_c)` (the pairs of the lists
  `ordA i` and `ordB i` zipped), a path from `a^i_c` to `b^i_c`;
* "Let `R¹, …, R^N` be the resulting reference paths of `def:s3-temporal`": the labelling
  `λ ↦ ref λ` is a bijection from `[N]` onto the set `references P L 1 m` of `def:s3-temporal`(i) (the
  concatenation of `𝓛₁, 𝓟₁, 𝓛₂, …, 𝓟_{m-1}, 𝓛_m`). The labelling is arbitrary (the text fixes none). -/
def IsSetting : Prop :=
  1 ≤ s.N ∧ IsWLPath s.D s.P s.N 1 s.m ∧
  (∀ i ∈ Finset.Icc 1 s.m,
    IsOrderOf (s.ordA i) (s.P.A i) ∧ IsOrderOf (s.ordB i) (s.P.B i) ∧
    HasOneShiftRouting (s.P.S i) (s.ordA i) (s.ordB i) ∧
    IsLinkage (s.P.S i) (s.L i) ∧ (s.L i).card = s.N ∧
    ∀ e ∈ ((s.ordA i).zip (s.ordB i)).toFinset, ∃ Q ∈ s.L i, StartsAt Q e.1 ∧ EndsAt Q e.2) ∧
  Set.BijOn s.ref (Finset.Icc 1 s.N : Set ℕ) (references s.P s.L 1 s.m : Set (List V))

/-- `def:s3-oneshift-refs` (line 8845): "the segment `R^λ_i` of `R^λ` in `S_i`" (`def:s3-temporal`(i):
`R_i = R ∩ S_i`), as `refSegment` of `def:s3-temporal`: the vertices of `R^λ` in `S_i`, in their order
along `R^λ`. -/
def seg (x i : ℕ) : List V := refSegment (s.ref x) (s.P.S i)

/-- `def:s3-oneshift-refs` (line 8845): "let `a_i(λ) = st(R^λ_i)`": the first vertex of the segment.
Formalization: the first entry of `seg λ i`; the value `default` (hence `[Inhabited V]`) is taken only if
the segment is empty, which does not happen in the setting (the segments are the paths of `𝓛_i`; in a
setting `V` is non-empty since `N ≥ 1`). -/
def a [Inhabited V] (i x : ℕ) : V := (s.seg x i).headD default

/-- `def:s3-oneshift-refs` (line 8845): "and `b_i(λ) = en(R^λ_i)`": the last entry of the segment (the
value `default` only for an empty segment, as for `a`). -/
def b [Inhabited V] (i x : ℕ) : V := (s.seg x i).getLastD default

/-- `def:s3-oneshift-refs` (line 8846): "For `X ⊆ [N]`, we write `a_i(X) = {a_i(λ) | λ ∈ X}`". -/
def aSet [Inhabited V] (i : ℕ) (X : Finset ℕ) : Finset V := X.image (s.a i)

/-- `def:s3-oneshift-refs` (line 8846): "... and `b_i(X) = {b_i(λ) | λ ∈ X}`". -/
def bSet [Inhabited V] (i : ℕ) (X : Finset ℕ) : Finset V := X.image (s.b i)

/-- `def:s3-oneshift-refs` (line 8847): "The local order `<_i` is the order of the labels induced by their
entrance vertices: `λ <_i λ'` if and only if `a_i(λ)` precedes `a_i(λ')` in the order of `A(S_i)`."
Formalization: `a_i(λ)` precedes `a_i(λ')` in the list `ordA i` (core `Precedes`: distinct, and at a
smaller index). That `<_i` is a linear order of the labels `[N]` is the claim
`def_s3_oneshift_refs.local_order`. -/
def lt [Inhabited V] (i x y : ℕ) : Prop := Precedes (s.ordA i) (s.a i x) (s.a i y)

open scoped Classical in
/-- Line 8852: "Let `pos_i(λ)` be the position of `λ` in `<_i`." Formalization: one more than the number
of labels `μ ∈ [N]` with `μ <_i λ`, so that positions are `1, …, N` (`[N] = [1,N]`, Section 3.1). -/
noncomputable def pos [Inhabited V] (i x : ℕ) : ℕ :=
  ((Finset.Icc 1 s.N).filter (fun y => s.lt i y x)).card + 1

/-- `def:s3-oneshift-refs` (line 8848): "An interval `[g,h]` is the set of consecutive cluster indices
`g, g+1, …, h`, where `1 ≤ g ≤ h ≤ m`." `IsInterval g h` states the condition `1 ≤ g ≤ h ≤ m`. -/
def IsInterval (g h : ℕ) : Prop := 1 ≤ g ∧ g ≤ h ∧ h ≤ s.m

/-- Lines 8991-8992 and 9147: two labels "that are consecutive in the local order of" the cluster
`S_i`. Formalization: their positions in `<_i` differ by one, in either order (the proof of
`lem:s3-short-words`, lines 9154-9155, treats both `u <_{j'} v` and `v <_{j'} u`). -/
def Consec [Inhabited V] (i x y : ℕ) : Prop := s.pos i x + 1 = s.pos i y ∨ s.pos i y + 1 = s.pos i x

/-! ### Realized bijections, fibers (`def:s3-pairing-table`) -/

/-- `def:s3-pairing-table` (lines 8859-8861): "let `[g,h]` be an interval, and let `X, Y ⊆ [N]` with
`|X| = |Y|`. A bijection `φ : X → Y` is realized in `[g,h]` if `D_{g,h}` contains a linkage
`{Q_x | x ∈ X}` in which `Q_x` is an `a_g(x)`-`b_h(φ(x))`-path for every `x ∈ X`."

Formalization: a bijection `X → Y` between finite sets of labels is an equivalence `↥X ≃ ↥Y`; the
linkage is given by a family `Q x` of paths of the part `D_{g,h}` (`WLData.part`), pairwise vertex-disjoint
for distinct `x`, with `Q x` from `a_g(x)` to `b_h(φ(x))`. The hypotheses `1 ≤ g ≤ h ≤ m` and
`X, Y ⊆ [N]` of the definition are hypotheses of the statements that use it. For `X = ∅` the empty
bijection is realized (by the empty linkage). -/
def IsRealized [Inhabited V] (g h : ℕ) {X Y : Finset ℕ} (φ : ↥X ≃ ↥Y) : Prop :=
  ∃ Q : ↥X → List V,
    (∀ x, IsPath (s.P.part g h) (Q x) ∧ StartsAt (Q x) (s.a g x) ∧ EndsAt (Q x) (s.b h (φ x))) ∧
    ∀ x x', x ≠ x' → Disjoint (Q x).toFinset (Q x').toFinset

open scoped Classical in
/-- `def:s3-pairing-table` (lines 8862-8863): "The fiber `Φ_{g,h}(X,Y)` is the set of all bijections
`X → Y` that are realized in `[g,h]`, and its rank is `|X|`. The collection of the fibers of `[g,h]` is
its pairing table." (The pairing table is the function `fun X Y => fiber g h X Y`.) -/
noncomputable def fiber [Inhabited V] (g h : ℕ) (X Y : Finset ℕ) : Finset (↥X ≃ ↥Y) :=
  Finset.univ.filter (fun φ => s.IsRealized g h φ)

/-- `lem:s3-growth` (line 9184) and the proof of `thm:s3-extraction` (line 9411): "the maximum size of a
rank-`p` fiber of `[g,h]`": the maximum of `|Φ_{g,h}(X,Y)|` over all pairs of `p`-sets `X, Y ⊆ [N]`.
Formalization: a supremum over the finite set of such pairs; it is `0` when there is no `p`-set
(`N < p`), a case that the statements using it exclude (`N ≥ p`). -/
noncomputable def maxFiber [Inhabited V] (g h p : ℕ) : ℕ :=
  (((Finset.Icc 1 s.N).powersetCard p) ×ˢ ((Finset.Icc 1 s.N).powersetCard p)).sup
    (fun XY => (s.fiber g h XY.1 XY.2).card)

/-! ### Words (`def:s3-words`) -/

/-- `def:s3-words` (lines 8918-8921): "let `p ≥ 1` be an integer with `N ≥ p`, and let `F = [g,h]` be an
interval. A word of length `l ≥ 0` in `F` is a composite `f = f_l ∘ ⋯ ∘ f₁` of bijections
`f_c : X_{c-1} → X_c` between `p`-subsets of `[N]`, each of which is realized in `F` or is the inverse of
a bijection realized in `F`. The word of length `0` is the identity of `X₀`."

Formalization: `IsWord s p g h X Y f l` says that `f : X → Y` is a word of length `l` in `[g,h]`, by
induction on `l`: the identity of a `p`-set `X₀` has length `0`, and if `f : X → Y` is a word of length
`l` and `e : Y → Z` is a bijection onto a `p`-set `Z` that is realized in `[g,h]` or whose inverse is,
then `e ∘ f` (`f.trans e`) is a word of length `l + 1`. Composition is from right to left (`f₁` is applied
first). A bijection may be a word of several lengths. The standing hypotheses `p ≥ 1`, `N ≥ p`,
`1 ≤ g ≤ h ≤ m` are hypotheses of the statements. -/
inductive IsWord [Inhabited V] (s : S3Refs V) (p g h : ℕ) : (X Y : Finset ℕ) → (↥X ≃ ↥Y) → ℕ → Prop
  | nil (X : Finset ℕ) : IsPSet s.N p X → IsWord s p g h X X (Equiv.refl _) 0
  | snoc {X Y Z : Finset ℕ} (f : ↥X ≃ ↥Y) (l : ℕ) (e : ↥Y ≃ ↥Z) :
      IsWord s p g h X Y f l → IsPSet s.N p Z →
      (s.IsRealized g h e ∨ s.IsRealized g h e.symm) → IsWord s p g h X Z (f.trans e) (l + 1)

/-- "`f` is a word of length at most `L` in `[g,h]`" (`lem:s3-normalization`, `lem:s3-short-words`,
`lem:s3-growth`): `f` is a word of some length `l ≤ L` in `[g,h]` (`IsWord`). -/
def IsWordLE [Inhabited V] (p g h : ℕ) {X Y : Finset ℕ} (f : ↥X ≃ ↥Y) (L : ℕ) : Prop :=
  ∃ l ≤ L, s.IsWord p g h X Y f l

/-! ### Long pairs (`def:s3-long-pair`) -/

/-- `def:s3-long-pair` (lines 8991-8996): "let `p ≥ 2` be an integer, let `F` be an interval, and let
`j ∈ F`. A long pair of `(F,j)` consists of two labels `λ, λ'` that are consecutive in the local order of
some cluster of `F` and satisfy `p - 1 ≤ pos_j(λ) ≤ pos_j(λ') - 2 ≤ N - p`."

Formalization: `IsLongPair p g h j λ λ'` for `F = [g,h]`; labels lie in `[N]`; consecutive in `<_i` for
some `i ∈ [g,h]` (`Consec`, either order); the displayed chain is written without subtraction:
`p ≤ pos_j(λ) + 1`, `pos_j(λ) + 2 ≤ pos_j(λ')` and `pos_j(λ') + p ≤ N + 2`. The chain orders the two
labels by `<_j` (`λ` first); "has a long pair" (`HasLongPair`) quantifies over both labels. -/
def IsLongPair [Inhabited V] (p g h j x y : ℕ) : Prop :=
  x ∈ Finset.Icc 1 s.N ∧ y ∈ Finset.Icc 1 s.N ∧ (∃ i, g ≤ i ∧ i ≤ h ∧ s.Consec i x y) ∧
  p ≤ s.pos j x + 1 ∧ s.pos j x + 2 ≤ s.pos j y ∧ s.pos j y + p ≤ s.N + 2

/-- "`(F,j)` has a long pair" (lines 9108, 9143, 9396): there are labels `λ, λ'` forming a long pair of
`([g,h], j)` (`IsLongPair`). -/
def HasLongPair [Inhabited V] (p g h j : ℕ) : Prop := ∃ x y, s.IsLongPair p g h j x y

/-- Proof of `lem:s3-window` (line 9113): "we let `Λ = {1, …, p-2} ∪ {N-p+3, …, N}`", where the labels
are identified with their positions in `<_j`. Formalization: the labels `λ ∈ [N]` whose position
`pos_j(λ)` is at most `p - 2` or at least `N - p + 3` (written without subtraction). -/
noncomputable def lamLabels [Inhabited V] (j p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 s.N).filter (fun x => s.pos j x + 2 ≤ p ∨ s.N + 3 ≤ s.pos j x + p)

/-- Proof of `lem:s3-normalization` (line 8977): "the last `p` positions" of `<_j`: the labels `λ ∈ [N]`
with `pos_j(λ) ≥ N - p + 1` (written `N < pos_j(λ) + p`). -/
noncomputable def lastLabels [Inhabited V] (j p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 s.N).filter (fun x => s.N < s.pos j x + p)

/-- The hypotheses of `lem:s3-window` (lines 9107-9108), in the setting of `def:s3-oneshift-refs`: "let
`w ≥ p ≥ 2` be integers with `N ≥ 4(4p-7)(w-1)`, let `F = [g,h]` be an interval of at least `4p-3`
clusters, and let `j ∈ F`. Suppose that `(F,j)` has no long pair." (The number of clusters of `[g,h]` is
`h + 1 - g`; `4p - 7` and `4p - 3` are not truncated for `p ≥ 2`.) Used for the steps of the proof. -/
def WindowHyp [Inhabited V] (w p g h j : ℕ) : Prop :=
  2 ≤ p ∧ p ≤ w ∧ 4 * (4 * p - 7) * (w - 1) ≤ s.N ∧ s.IsInterval g h ∧ 4 * p - 3 ≤ h + 1 - g ∧
  g ≤ j ∧ j ≤ h ∧ ¬ s.HasLongPair p g h j

/-- `lem:s3-window` (line 9109): "distinct labels `λ_1, …, λ_{2w-1}`": `lam t = λ_t ∈ [N]` for
`t ∈ [2w-1]`, injective on `[2w-1]`. -/
def IsWindowLabels (w : ℕ) (lam : ℕ → ℕ) : Prop :=
  (∀ t ∈ Finset.Icc 1 (2 * w - 1), lam t ∈ Finset.Icc 1 s.N) ∧
  Set.InjOn lam (Finset.Icc 1 (2 * w - 1) : Set ℕ)

/-- Proof of `lem:s3-window` (line 9124): "we select clusters `j_1 < ⋯ < j_p` whose local orders list
them in this order", where "them" are `λ_1, …, λ_{2w-1}`, consecutive in these local orders (line 9123,
"the vertices of the segment are consecutive"). Formalization: `js e = j_e` for `e ∈ [p]`, strictly
increasing, in `[g,h]`, and `pos_{j_e}(λ_{t+1}) = pos_{j_e}(λ_t) + 1` for `t ∈ [2w-2]`. -/
def IsWindowClusters [Inhabited V] (w p g h : ℕ) (lam js : ℕ → ℕ) : Prop :=
  StrictMonoOn js (Set.Icc 1 p) ∧ (∀ e ∈ Finset.Icc 1 p, g ≤ js e ∧ js e ≤ h) ∧
  ∀ e ∈ Finset.Icc 1 p, ∀ t ∈ Finset.Icc 1 (2 * w - 2),
    s.pos (js e) (lam (t + 1)) = s.pos (js e) (lam t) + 1

/-- The hypotheses of `lem:s3-growth` (lines 9182-9184), in the setting of `def:s3-oneshift-refs`: "let
`p ≥ 1` be an integer with `N ≥ p`, let `1 ≤ g ≤ h < h' ≤ m`, and let `L ≥ 1` be an integer such that every
permutation of every `p`-set is a word of length at most `L` in `[h+1, h']`. Let `a ≥ 1` be a real number,
and suppose that some `p`-set `X` satisfies `|Φ_{g,h}(X,Y)| ≥ a` for every `p`-set `Y`." Here `X` is this
source set ("Let `X` be the source set of the hypothesis", line 9268). Used for the steps of the proof. -/
def GrowthHyp [Inhabited V] (p g h h' L : ℕ) (a : ℝ) (X : Finset ℕ) : Prop :=
  1 ≤ p ∧ p ≤ s.N ∧ 1 ≤ g ∧ g ≤ h ∧ h < h' ∧ h' ≤ s.m ∧ 1 ≤ L ∧
  (∀ Y : Finset ℕ, IsPSet s.N p Y → ∀ γ : Equiv.Perm ↥Y, s.IsWordLE p (h + 1) h' γ L) ∧
  1 ≤ a ∧ IsPSet s.N p X ∧ ∀ Y : Finset ℕ, IsPSet s.N p Y → a ≤ ((s.fiber g h X Y).card : ℝ)

/-- The setting of the proof of `thm:s3-extraction` (lines 9303-9308 and 9387): "Let `w ≥ p ≥ 2` be
integers ... Let `(𝓢,𝓟)` be a path of well-linked sets of width `N` in `D` with `2Q` clusters
`S_1, …, S_{2Q}`, each of which has one-shift routing. ... Choose references and local orders as in
`def:s3-oneshift-refs`." Together with `IsSetting`: the setting has width `N = bufferN p w` and
`m = 2Q = 2 · bufferQ p` clusters. Used for the steps of the proof. -/
def ExtrHyp (w p : ℕ) : Prop := 2 ≤ p ∧ p ≤ w ∧ s.N = bufferN p w ∧ s.m = 2 * bufferQ p

end S3Refs

/-! ### Permutation patterns (`def:s3-patterns`) -/

/-- `def:s3-patterns` (lines 8900-8903): "For an integer `n ≥ 1`, let `𝔖_n` be the group of all
permutations of `[n]`, with composition from right to left, `(στ)(c) = σ(τ(c))`, and with identity `ι`.
... Let `X` and `Y` be sets of the same finite size `r ≥ 1`, each with a linear order, listed as
`x₁ < ⋯ < x_r` and `y₁ < ⋯ < y_r`, and let `f : X → Y` be a bijection. The pattern of `f` is the
permutation `pat(f) = σ ∈ 𝔖_r` with `f(x_c) = y_{σ(c)}` for all `c ∈ [r]`."

Formalization: `𝔖_r` is `Equiv.Perm (Fin r)`, whose product `σ * τ` is `σ ∘ τ` (right to left, as in the
paper) and whose identity `1` is `ι`; `[r]` is represented by `Fin r = {0, …, r-1}` (the index `c` of the
paper is `c - 1` here). An ordered set of size `r` is given by its listing `ex : Fin r ≃ X`
(`ex c = x_{c+1}`). Then `pat ex ey f = ey⁻¹ ∘ f ∘ ex`, so that `f (ex c) = ey (pat ex ey f c)`. The
hypothesis `r ≥ 1` is a hypothesis of the statements. -/
def pat {α β : Type} {r : ℕ} (ex : Fin r ≃ α) (ey : Fin r ≃ β) (f : α ≃ β) : Equiv.Perm (Fin r) :=
  (ex.trans f).trans ey.symm

/-- `def:s3-patterns` (line 8904): "When the orders of `X` and `Y` are given by a linear order `≺` of a
set containing both". Here the linear order of a set of labels is given by a key `key : ℕ → ℕ` (for the
local order `<_j`, the positions `pos_j`), and `IsListingBy key e` says that the listing
`e : Fin r ≃ X` lists `X` in increasing order of the key (`x₁ ≺ ⋯ ≺ x_r`). -/
def IsListingBy (key : ℕ → ℕ) {X : Finset ℕ} {r : ℕ} (e : Fin r ≃ ↥X) : Prop :=
  StrictMono (fun c => key (e c))

/-- `def:s3-patterns` (line 8904): "we write `pat_≺(f)`". `IsPatBy key f σ` says that `σ = pat_≺(f)`, where
`≺` is the order given by `key` (`IsListingBy`): for the listings of `X` and `Y` in this order,
`pat ex ey f = σ`. (When `key` is injective on `X` and on `Y`, these listings exist and are unique.) -/
def IsPatBy (key : ℕ → ℕ) {X Y : Finset ℕ} {r : ℕ} (f : ↥X ≃ ↥Y) (σ : Equiv.Perm (Fin r)) : Prop :=
  ∀ (ex : Fin r ≃ ↥X) (ey : Fin r ≃ ↥Y), IsListingBy key ex → IsListingBy key ey → pat ex ey f = σ

/-- (P1) (line 8913), "every increasing bijection": for ordered sets given by listings `ex`, `ey`,
`f : X → Y` is increasing if `x_c < x_{c'}` implies `f(x_c) < f(x_{c'})`, i.e. the index of `f (ex c)` in
the listing `ey` increases with `c`. -/
def IsIncrList {α β : Type} {r : ℕ} (ex : Fin r ≃ α) (ey : Fin r ≃ β) (f : α ≃ β) : Prop :=
  ∀ c c' : Fin r, c < c' → ey.symm (f (ex c)) < ey.symm (f (ex c'))

/-- `lem:s3-normalization` (line 8931): "the bijection `X → Y` that is increasing for `<_j`": for the order
given by `key` (here `pos_j`), `f` is increasing if `key x < key x'` implies `key (f x) < key (f x')`. -/
def IsIncrBy (key : ℕ → ℕ) {X Y : Finset ℕ} (f : ↥X ≃ ↥Y) : Prop :=
  ∀ x x' : ↥X, key x < key x' → key (f x) < key (f x')

/-- `def:s3-patterns` (line 8901): "For distinct `x, y ∈ [n]`, we write `(x y)` for the transposition
that exchanges `x` and `y`." `adjTransp p s` is the adjacent transposition `(s s+1)` of `𝔖_p` for
`s ∈ [p-1]`, in the paper's numbering `[p] = {1, …, p}`; with `[p]` represented by `Fin p`, it exchanges
`s - 1` and `s`. Outside `1 ≤ s ≤ p - 1` its value is the junk value `ι` (not used). -/
def adjTransp (p s : ℕ) : Equiv.Perm (Fin p) :=
  if h : 1 ≤ s ∧ s < p then Equiv.swap ⟨s - 1, by omega⟩ ⟨s, h.2⟩ else 1

/-! ### Paths of local orders and segments (`sec:s3-proper`) -/

/-- Line 9014: "For a linear order `≺` of `[N]` with `λ₁ ≺ ⋯ ≺ λ_N`, the path of `≺` is the undirected
path on `[N]` with the edges `{λ_c, λ_{c+1}}` for `c ∈ [N-1]`." Formalization: the order is given by its
position function `key` (`key λ_c = c`, as `pos_i` for `<_i`); the path is represented by its edge set,
the unordered pairs `{λ, λ'}` of labels in `[N]` with `key λ' = key λ + 1`. -/
def orderPathEdges (N : ℕ) (key : ℕ → ℕ) : Finset (Sym2 ℕ) :=
  ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun e => key e.2 = key e.1 + 1)).image
    (fun e => s(e.1, e.2))

/-- Proof of `lem:s3-window` (line 9119): "the segments `{c, c+1, …, c+2w-2}`, for `c ∈ [N-2w+2]`, which
are the subpaths of the path of `<_j` with `2w-1` vertices", the labels being identified with their
positions in `<_j` (given by `key = pos_j`). `segEdges N key c w` is the edge set of the segment starting
at position `c`: the edges `{λ, λ'}` of the path of `<_j` with `c ≤ key λ` and `key λ' ≤ c + 2w - 2`
(written `key λ' + 2 ≤ c + 2w`). A segment "is a subpath of the path" of another order `<_{j'}` if all
its edges are edges of that path: `segEdges N (pos j) c w ⊆ orderPathEdges N (pos j')`. -/
def segEdges (N : ℕ) (key : ℕ → ℕ) (c w : ℕ) : Finset (Sym2 ℕ) :=
  ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun e => key e.2 = key e.1 + 1 ∧ c ≤ key e.1 ∧ key e.2 + 2 ≤ c + 2 * w)).image
    (fun e => s(e.1, e.2))

/-- Proof of `lem:s3-window` (lines 9126-9130): the tokens after `k` of the `r` moves. The tokens are
`λ_{i_1}, …, λ_{i_r}`, moved "to their targets `λ_{o_1}, …, λ_{o_r}` from right to left", so that after `k`
moves the tokens `e ≤ r - k` are still at their sources `λ_{i_e}` and the tokens `e > r - k` are at their
targets `λ_{o_e}`. Here `lam t = λ_t`, `ι e = i_e`, `o e = o_e`, with 1-based indices `e ∈ [r]`. -/
def winTok (lam ι o : ℕ → ℕ) (r k : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 r).filter (fun e => e + k ≤ r)).image (fun e => lam (ι e)) ∪
  ((Finset.Icc 1 r).filter (fun e => r < e + k)).image (fun e => lam (o e))

/-! ### Growth (`sec:s3-growth`) -/

/-- Proof of `lem:s3-growth` (line 9270): "For a bijection `β : Y → Z`, let
`β𝓑_Y = {β ∘ φ | φ ∈ 𝓑_Y}`". For a set `B` of bijections `X → Y`, `compSet β B` is the set of the
composites `β ∘ φ` (`φ.trans β`), `φ ∈ B`. -/
def compSet {X Y Z : Finset ℕ} (β : ↥Y ≃ ↥Z) (B : Finset (↥X ≃ ↥Y)) : Finset (↥X ≃ ↥Z) :=
  B.image (fun φ => φ.trans β)

/-! ### Layout of the proof of `thm:s3-extraction` -/

/-- Proof of `thm:s3-extraction` (lines 9391-9393): in the half `H = [g, g+Q-1]`, "we start with
`J₀ = {g+1}`. For `i = 1, …, M`, we append one cluster to `J_{i-1}` to form `J'_i`, and then we append a
block `F_i` of `T` consecutive clusters to `J'_i` to form `J_i`." Hence `J_i = [g+1, extJEnd g T i]` with
`extJEnd g T i = g + 1 + i(T+1)`; `J'_i = [g+1, extJEnd g T (i-1) + 1]`; `F_i = [extJEnd g T (i-1) + 2,
extJEnd g T i]`; and "`j_i` the first index of `F_i`" is `extJEnd g T (i-1) + 2`. -/
def extJEnd (g T i : ℕ) : ℕ := g + 1 + i * (T + 1)

/-! ### Blocks of `lem:anchored-grid` -/

/-- Proof of `lem:anchored-grid` (lines 9496-9497): "We partition its clusters into alternating buffer and
active blocks `B₀, A₁, B₁, …, A_q, B_q`, where every `A_i` has `ℓ_A` clusters, every `B_i` has `ℓ_B`
clusters". Blocks are numbered `ν = 1, …, 2q+1` in path order (`ν = 2i+1` is `B_i`, `ν = 2i` is `A_i`);
`agSize lA lB ν` is the nominal number of clusters of block `ν`. -/
def agSize (lA lB ν : ℕ) : ℕ := if ν % 2 = 1 then lB else lA

/-- Proof of `lem:anchored-grid` (lines 9496-9498): "one cluster is reserved as a joint between any two
consecutive blocks". With clusters `S₀, …, S_ℓ`, block `ν` starts at index
`α_ν = Σ_{μ < ν} (size_μ + 1)` (so `α₁ = 0` and `α_{ν+1} = β_ν + 2`). -/
def agStart (lA lB ν : ℕ) : ℕ := ∑ μ ∈ Finset.Ico 1 ν, (agSize lA lB μ + 1)

/-- Proof of `lem:anchored-grid` (lines 9496-9498): block `ν` ends at `β_ν = α_ν + size_ν - 1`, except the
last block `B_q` (`ν = 2q+1`), which ends at `ℓ`: "Any excess clusters at the end are included in `B_q`,
so that `B₀` and `B_q` retain the outer interfaces of `(𝓢,𝓟)`." -/
def agEnd (lA lB q ℓ ν : ℕ) : ℕ := if ν = 2 * q + 1 then ℓ else agStart lA lB ν + agSize lA lB ν - 1

/-! ### The coordinate construction of `lem:close-grid` -/

/-- Proof of `lem:close-grid` (line 9813): "Let `c_i = q + i(k+1)` for `0 ≤ i ≤ k`". -/
def cgC (q k i : ℕ) : ℕ := q + i * (k + 1)

/-- Proof of `lem:close-grid` (line 9813): "and let `y_i = 2k + 1 + i(k+1)` for `0 ≤ i < k`". -/
def cgY (k i : ℕ) : ℕ := 2 * k + 1 + i * (k + 1)

/-- Proof of `lem:close-grid` (lines 9811-9812 and 9818-9826): a horizontal piece of a staircase ("it
follows rows rightward"), namely the row `r` of the ordinary grid from the column `a` to the column `b`
(vertices `v_{r,h} = (r, h)`, `a ≤ h ≤ b`), in this order. -/
def hPiece (r a b : ℕ) : List (ℕ × ℕ) := (List.range' a (b + 1 - a)).map (fun h => (r, h))

/-- Proof of `lem:close-grid` (lines 9811-9812 and 9818-9826): a vertical piece of a staircase (a jump:
"switches to rows with successively larger indices by vertical segments"), namely the column `h` of the
ordinary grid below the row `r` down to the row `r'` (vertices `(t, h)` for `r < t ≤ r'`), in this order. -/
def vPiece (h r r' : ℕ) : List (ℕ × ℕ) := (List.range' (r + 1) (r' - r)).map (fun t => (t, h))

/-- Proof of `lem:close-grid` (lines 9811-9812): "We call a walk in this grid a staircase if it follows
rows rightward and switches to rows with successively larger indices by vertical segments, its jumps, at
increasing columns." `stair K r c rows jumps` is the staircase that starts at `v_{r,c}`, follows its row
rightward to the first jump column `j₁`, descends along the column `j₁` to the next row `r₁`, continues on
`r₁` from the column `j₁ + 1`, and so on, and finally follows its last row to the column `K`. (The lists
`rows` and `jumps` of the later rows and of the jump columns have equal lengths in all uses.) -/
def stair (K : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List (ℕ × ℕ)
  | r, c, r' :: rs, j :: js => hPiece r c j ++ vPiece j r r' ++ stair K r' (j + 1) rs js
  | r, c, _, _ => hPiece r c K

/-- Proof of `lem:close-grid` (lines 9818-9823), the rows after the first: for `s ≤ k`, `Q_s` "follows the
successive rows `x_s, c₀+s, c₁+s, …, c_{k-1}+s, x'_s`"; for `s > k`, it "jumps to row `x'_s`". -/
def stairRows (q k : ℕ) (x' : ℕ → ℕ) (s : ℕ) : List ℕ :=
  if s ≤ k then (List.range k).map (fun i => cgC q k i + s) ++ [x' s] else [x' s]

/-- Proof of `lem:close-grid` (lines 9818-9826), the jump columns: for `s ≤ k`, "jumps at the columns
`2k+1-s, y₀+k+1-s, …, y_{k-1}+k+1-s`"; for `s > k`, it "jumps to row `x'_s` at column `2k+1-s`". -/
def stairJumps (k s : ℕ) : List ℕ :=
  if s ≤ k then (2 * k + 1 - s) :: (List.range k).map (fun i => cgY k i + k + 1 - s)
  else [2 * k + 1 - s]

/-- Proof of `lem:close-grid` (lines 9818-9823): the staircase `Q_s` (`s ∈ [2k]`), which starts at
`v_{x_s,1}` and ends at `v_{x'_s,K}`, with the rows `stairRows` and the jump columns `stairJumps`. -/
def cgQ (K q k : ℕ) (x x' : ℕ → ℕ) (s : ℕ) : List (ℕ × ℕ) :=
  stair K (x s) 1 (stairRows q k x' s) (stairJumps k s)

/-- Proof of `lem:close-grid` (lines 9837-9840): for `0 ≤ i < k`,
"`P_{2i+1} = Z_{y_i}[v_{c_i+1,y_i}, v_{c_i+k,y_i}]`" (the column `y_i` from the row `c_i + 1` down to the
row `c_i + k`) and "`P_{2i+2} = U_{c_{i+1}}[v_{c_{i+1},y_i+1}, v_{c_{i+1},y_i+k}]`" (the row `c_{i+1}`
from the column `y_i + 1` to the column `y_i + k`). Indexed by `j ∈ [2k]`. -/
def cgP (q k j : ℕ) : List (ℕ × ℕ) :=
  if j % 2 = 1 then (List.range' (cgC q k (j / 2) + 1) k).map (fun r => (r, cgY k (j / 2)))
  else (List.range' (cgY k (j / 2 - 1) + 1) k).map (fun h => (cgC q k (j / 2), h))

/-- Proof of `lem:close-grid` (lines 9854-9857): "In the increasing case, let `C_s = Q_s ∪ R_s` for
`s ∈ [k]`. In the decreasing case, let `C_s = Q_s ∪ R_s ∪ Q_{2k+1-s} ∪ R_{2k+1-s}`." As a cyclic list of
vertices (core `IsCycle`, whose closing arc is the last return arc): `Q_s` in the increasing case and
`Q_s` followed by `Q_{2k+1-s}` in the decreasing case (`incr` selects the case). -/
def cgCycle (K q k : ℕ) (x x' : ℕ → ℕ) (incr : Bool) (s : ℕ) : List (ℕ × ℕ) :=
  if incr then cgQ K q k x x' s else cgQ K q k x x' s ++ cgQ K q k x x' (2 * k + 1 - s)

/-- Proof of `lem:close-grid` (lines 9796-9798): "the ordinary grid with the vertices `v_{r,h}` for
`1 ≤ r,h ≤ K`, the horizontal arcs `v_{r,h} v_{r,h+1}`, and the vertical arcs `v_{r,h} v_{r+1,h}`,
together with return arcs. The return arcs join the ends of the last `q` rows, at column `K`, to the
starts of the first `q` rows, at column `1`, with the same pairing as `𝓡`."

Formalization: `v_{r,h} = (r, h)`; the pairing is a map `π` (the return arc from the end of row `x'`,
`K - q < x' ≤ K`, goes to the start of row `π x'`). Candidate arcs whose ends are not vertices, or loops,
are filtered out; for `K ≥ 2` and `π` mapping `(K-q, K]` into `[1, K]` nothing is removed. -/
def ordGrid (K q : ℕ) (π : ℕ → ℕ) : Digraph (ℕ × ℕ) where
  verts := Finset.Icc 1 K ×ˢ Finset.Icc 1 K
  arcs := ((((Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun t => t.2 < K)).image
        (fun t => ((t.1, t.2), (t.1, t.2 + 1))) ∪
      ((Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun t => t.1 < K)).image
        (fun t => ((t.1, t.2), (t.1 + 1, t.2))) ∪
      ((Finset.Icc 1 K).filter (fun x => K < x + q)).image (fun x => ((x, K), (π x, 1)))).filter
      (fun e => e.1 ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K ∧ e.2 ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K ∧
        e.1 ≠ e.2))
  arcs_sub := fun _ he => ⟨(Finset.mem_filter.1 he).2.1, (Finset.mem_filter.1 he).2.2.1⟩
  loopless := fun _ he => (Finset.mem_filter.1 he).2.2.2

/-! ### Figures -/

/-- The token move `x ↦ t` (fixing every other label), used to describe the moves drawn in
`fig:s3-tokens` (lines 8934-8969). -/
def moveFn (x t : ℕ) : ℕ → ℕ := fun y => if y = x then t else y

/-! ### Polynomials in `K` (`lem:anchored-grid`) -/

/-- "`f` is a polynomial in `K` of degree `d`" (`lem:anchored-grid`, line 9477, and the degree table of its
proof, lines 9482-9489), for a parameter `f` defined on the integers `K ≥ 2`: there is a polynomial with
integer coefficients of degree `d` whose value at every integer `K ≥ 2` is `f(K)`.

Reading: the coefficient ring is not stated; all parameters of `lem:anchored-grid` are built from `K` and
integer constants by sums, products and exact subtractions, so they have integer coefficients, and this is
the convention of all of Section 13 (`thm_stage3.degrees`, `lem_s3_assembly.param_degrees`), so that the
degree claims compose (`eq:s3-thresholds`, lines 8073-8077, defines `w₃(k) = W(11k²)` and
`ℓ₃(k) = C(11k²) + 1`, and line 9875 derives their degrees from those of `W` and `C`).
A polynomial with integer coefficients is in particular one with rational coefficients, so the rational
reading also holds. Such a polynomial is unique (it is determined by its values at infinitely many points),
so its degree is well defined. Agreement with the natural-number valued `f` also shows that no subtraction
in the definition of `f` is truncated. -/
def IsPolyOfDegree (f : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ P : Polynomial ℤ, P.natDegree = d ∧ ∀ K : ℕ, 2 ≤ K → P.eval (K : ℤ) = (f K : ℤ)

/-- Proof of `lem:anchored-grid` (lines 9482-9489): "the following degrees in `K` ... Since all leading
coefficients are positive": `f` is a polynomial in `K` of degree `d` with integer coefficients (as in
`IsPolyOfDegree`) whose leading coefficient is positive. -/
def IsPolyOfDegreePos (f : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ P : Polynomial ℤ, P.natDegree = d ∧ 0 < P.leadingCoeff ∧
    ∀ K : ℕ, 2 ≤ K → P.eval (K : ℤ) = (f K : ℤ)

/-! ### The setting of `lem:close-grid` -/

section CloseGrid

variable {V : Type} [DecidableEq V]

/-- `lem:close-grid` (line 9777): the rows `U_x` with `K - q < x ≤ K` (the last `q` rows), written
without subtraction. -/
def retRows (K q : ℕ) : Finset ℕ := (Finset.Icc 1 K).filter (fun x => K < x + q)

/-- `lem:close-grid` (line 9777): "`{en(U_x) | K-q < x ≤ K}`", the ends of the last `q` rows. -/
def lastRowEnds (K q : ℕ) (U : ℕ → List V) : Finset V :=
  (retRows K q).biUnion (fun x => (U x).getLast?.toFinset)

/-- `lem:close-grid` (line 9777): "`{st(U_x) | x ∈ [q]}`", the starts of the first `q` rows. -/
def firstRowStarts (q : ℕ) (U : ℕ → List V) : Finset V :=
  (Finset.Icc 1 q).biUnion (fun x => (U x).head?.toFinset)

/-- `lem:close-grid` (lines 9776-9777): "Let `U_1, …, U_K` and `Z_1, …, Z_K` be the rows and the columns of
an acyclic grid of size `K` (see `def:s3-grid`) in a digraph `F`, and let `Δ₀` be the union of this grid.
Let `𝓡` be a linkage of order `q` in `F` from `{en(U_x) | K-q < x ≤ K}` to `{st(U_x) | x ∈ [q]}` whose
paths have no inner vertex in `Δ₀`." (`Δ₀ = gridUnion K U Z`; "no inner vertex in `Δ₀`" is
`InternallyDisjoint`.) -/
def IsCloseGridInput (F : Digraph V) (K q : ℕ) (U Z : ℕ → List V) (R : Finset (List V)) : Prop :=
  IsAcyclicGrid F K U Z ∧ IsXYLinkage F (lastRowEnds K q U) (firstRowStarts q U) R ∧ R.card = q ∧
  ∀ Q ∈ R, InternallyDisjoint Q (gridUnion K U Z)

/-- `lem:close-grid` (line 9778): "the union of `Δ₀` and of the paths of `𝓡`". -/
def retUnion (K : ℕ) (U Z : ℕ → List V) (R : Finset (List V)) : Digraph V :=
  (gridUnion K U Z).union (linkGraph R)

/-- Proof of `lem:close-grid` (line 9797): "with the same pairing as `𝓡`". `IsRetPairing K q U R π` says
that, for every one of the last `q` rows `U_{x'}`, `π x' ∈ [q]` and `𝓡` has a path from `en(U_{x'})` to
`st(U_{π x'})`. -/
def IsRetPairing (K q : ℕ) (U : ℕ → List V) (R : Finset (List V)) (π : ℕ → ℕ) : Prop :=
  ∀ x' ∈ retRows K q, π x' ∈ Finset.Icc 1 q ∧
    ∃ Q ∈ R, Q.head? = (U x').getLast? ∧ Q.getLast? = (U (π x')).head?

/-- Proof of `lem:close-grid` (lines 9783-9789), the state after the first normalization: "We delete from
each column the parts before its first and after its last meeting with a row. ... we contract every common
path of a row and a column to a single vertex, which we call the crossing of this row and this column."
Formalization: every row `U_x` and column `Z_y` have exactly one common vertex, and every column starts
on the first row and ends on the last row. -/
def IsCrossingForm (K : ℕ) (U Z : ℕ → List V) : Prop :=
  (∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, ∃ v, (U x).toFinset ∩ (Z y).toFinset = {v}) ∧
  ∀ y ∈ Finset.Icc 1 K, (∃ v ∈ U 1, StartsAt (Z y) v) ∧ ∃ v ∈ U K, EndsAt (Z y) v

/-- Proof of `lem:close-grid` (lines 9790-9792), the state after the second normalization: "we contract the
part of each row before its first crossing into its first crossing, ... and the part after its last
crossing into its last crossing". Formalization: `IsCrossingForm`, and moreover every row starts on the
first column and ends on the last column. -/
def IsRowCrossingForm (K : ℕ) (U Z : ℕ → List V) : Prop :=
  IsCrossingForm K U Z ∧ ∀ x ∈ Finset.Icc 1 K, (∃ v ∈ Z 1, StartsAt (U x) v) ∧ ∃ v ∈ Z K, EndsAt (U x) v

end CloseGrid

/-- Proof of `lem:close-grid` (lines 9802-9808): "we obtain indices
`x_1 < ⋯ < x_{2k} ≤ q < K - q < x'_1 < ⋯ < x'_{2k}` and return arcs `R_s` from `v_{x'_s,K}` either to
`v_{x_s,1}` for every `s`, or to `v_{x_{2k+1-s},1}` for every `s`. We call these two cases the increasing
case and the decreasing case". Formalization: for the pairing `π` of the return arcs, `incr = true` is the
increasing case and `incr = false` the decreasing case; `q < K - q` is written `2q < K`. -/
def IsMonotoneReturns (K q k : ℕ) (π : ℕ → ℕ) (x x' : ℕ → ℕ) (incr : Bool) : Prop :=
  StrictMonoOn x (Set.Icc 1 (2 * k)) ∧ StrictMonoOn x' (Set.Icc 1 (2 * k)) ∧ 2 * q < K ∧
  (∀ s ∈ Finset.Icc 1 (2 * k), 1 ≤ x s ∧ x s ≤ q ∧ K < x' s + q ∧ x' s ≤ K) ∧
  ∀ s ∈ Finset.Icc 1 (2 * k), π (x' s) = if incr then x s else x (2 * k + 1 - s)

/-- Proof of `lem:close-grid` (lines 9846-9848): the common vertex `v_{s,j}` of the cycle `C_s` (through
its staircase `Q_s`, `s ≤ k`) and the path `P_j`: `v_{c_i+s, y_i}` for `j = 2i+1` and
`v_{c_{i+1}, y_i+k+1-s}` for `j = 2i+2` ("`V(P_{2i+1}) ∩ V(Q_s) = {v_{c_i+s,y_i}}`,
`V(P_{2i+2}) ∩ V(Q_s) = {v_{c_{i+1},y_i+k+1-s}}`"). -/
def cgV (q k s j : ℕ) : ℕ × ℕ :=
  if j % 2 = 1 then (cgC q k (j / 2) + s, cgY k (j / 2))
  else (cgC q k (j / 2), cgY k (j / 2 - 1) + k + 1 - s)

/-- Proof of `lem:close-grid` (line 9865): "the union of the cycles `C_s` and of the paths `P_j`". -/
def cgUnion (K q k : ℕ) (x x' : ℕ → ℕ) (incr : Bool) : Digraph (ℕ × ℕ) :=
  (Digraph.biUnion (Finset.Icc 1 k) (fun s => cycleGraph (cgCycle K q k x x' incr s))).union
    (Digraph.biUnion (Finset.Icc 1 (2 * k)) (fun j => listGraph (cgP q k j)))

/-- Section 3.1, line 3290, as used at line 9865 ("the union of the cycles `C_s` and of the paths `P_j`
is a subdivision of `G_k`"): "A subdivision of a digraph `F` arises from `F` by replacing every arc `uv`
by a path from `u` to `v`, where these paths have pairwise disjoint sets of inner vertices and no inner
vertex in `V(F)`."

`IsSubdivisionOf F D` says that the digraph `D` itself is a subdivision of `F` (up to the names of the
vertices): there are an injective map `φ` from `V(F)` to `V(D)` and, for each arc `uv` of `F`, a path
`P uv` of `D` from `φ u` to `φ v`, such that the sets of inner vertices of these paths are pairwise
disjoint and contain no vertex `φ x` (these are the conditions of the core `HasSubdivision`), and such
that `D` consists exactly of the vertices `φ x` and of the vertices and arcs of these paths (the last two
equations). The core `HasSubdivision F D` ("a subdivision of `F` in a digraph", line 3291) asks only
that such paths exist in `D`, so that `D` may have further vertices and arcs. -/
def IsSubdivisionOf {V W : Type} [DecidableEq V] [DecidableEq W] (F : Digraph W) (D : Digraph V) :
    Prop :=
  ∃ (φ : W → V) (P : W × W → List V),
    Set.InjOn φ F.verts ∧ (∀ x ∈ F.verts, φ x ∈ D.verts) ∧
    (∀ e ∈ F.arcs, IsPath D (P e) ∧ StartsAt (P e) (φ e.1) ∧ EndsAt (P e) (φ e.2)) ∧
    (∀ e ∈ F.arcs, ∀ f ∈ F.arcs, e ≠ f → Disjoint (innerVerts (P e)) (innerVerts (P f))) ∧
    (∀ e ∈ F.arcs, ∀ x ∈ F.verts, φ x ∉ innerVerts (P e)) ∧
    D.verts = F.verts.image φ ∪ F.arcs.biUnion (fun e => (P e).toFinset) ∧
    D.arcs = F.arcs.biUnion (fun e => (listGraph (P e)).arcs)

/-- The position (from `1`) of a label in a list that enumerates a local order, used for the sample
orders of `fig:s3-window` (lines 9016-9104). -/
def listPos (l : List ℕ) (x : ℕ) : ℕ := l.idxOf x + 1

/-- `item:s3-join-restr` (line 8883): "`φ(X')`", the image of `X' ⊆ X` under a bijection `φ : X → Y`
(the images `φ(x)` of the elements `x ∈ X` that lie in `X'`). -/
def equivImage {X Y : Finset ℕ} (φ : ↥X ≃ ↥Y) (X' : Finset ℕ) : Finset ℕ :=
  (Finset.filter (fun x : ↥X => x.1 ∈ X') X.attach).image (fun x => (φ x : ℕ))

/-- `lem:s3-window` (line 9109): "indices `1 ≤ i_1 < ⋯ < i_r ≤ w ≤ o_1 < ⋯ < o_r ≤ 2w-1`", with
`ι e = i_e` and `o e = o_e` for `e ∈ [r]` (for `r = 0` the condition is empty). -/
def IsWindowIndices (w r : ℕ) (ι o : ℕ → ℕ) : Prop :=
  StrictMonoOn ι (Set.Icc 1 r) ∧ StrictMonoOn o (Set.Icc 1 r) ∧
  ∀ e ∈ Finset.Icc 1 r, 1 ≤ ι e ∧ ι e ≤ w ∧ w ≤ o e ∧ o e ≤ 2 * w - 1

/-- `thm:s3-extraction` (lines 9309-9310), its conclusion: "there are sets `A* ⊆ A(S_1)` and
`B* ⊆ B(S_{2Q})` of size `w`, and linear orders of `A*` and of `B*`, for which `A*` and `B*` have
increasing linkage through rank `p` in `D(𝓢,𝓟)`. Moreover, `A*` is well-linked to `B*` in `D(𝓢,𝓟)`."
For the path with clusters `P.S a, …, P.S b` (union `P.part a b`, outer interfaces `A(S_a)`, `B(S_b)`);
the orders are lists (`IsOrderOf`), and "increasing linkage through rank `p`" is
`HasIncrLinkageThrough` of `def:s3-ordered`(i). Also used for the buffers of `lem:anchored-grid`
(lines 9612-9613). -/
def HasBufferSets {V : Type} [DecidableEq V] (P : WLData V) (a b w p : ℕ) : Prop :=
  ∃ As Bs : Finset V, As ⊆ P.A a ∧ Bs ⊆ P.B b ∧ As.card = w ∧ Bs.card = w ∧
    (∃ oa ob : List V, IsOrderOf oa As ∧ IsOrderOf ob Bs ∧ HasIncrLinkageThrough (P.part a b) oa ob p) ∧
    WellLinkedTo (P.part a b) As Bs

/-- `fig:s3-tokens` (lines 8961-8968): "Each gray arc is one token move, and its shaded interval contains no
other token". `IsFreeMove T x t T'` says that the token set `T'` arises from `T` by moving the token
`x ∈ T` forward to the position `t ≥ x` (labels are identified with their positions in `<_j`), and that no
other token of `T` lies in the interval `[x, t]`. -/
def IsFreeMove (T : Finset ℕ) (x t : ℕ) (T' : Finset ℕ) : Prop :=
  x ∈ T ∧ x ≤ t ∧ (∀ y ∈ T, y ≠ x → y < x ∨ t < y) ∧ T' = insert t (T.erase x)

end Paper.Defs
