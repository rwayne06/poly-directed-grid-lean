import Paper.Defs.PrelimWL

/-!
# Claims of Sections 3.3 and 3.4 (`sec:prelim-wl`, `sec:prelim-parts`, lines 3458-3736)

Linked sets and well-linkedness, paths and cycles of well-linked sets, their parts, and the
well-linkedness of interfaces along a path (`lem:consecutive`).

Convention for all statements on paths of well-linked sets (reading, fixed from lines 3510-3512,
"We sometimes number the clusters of a path of well-linked sets of length `b-a` as `S_a, …, S_b` ...
All definitions and results on paths of well-linked sets in this section apply to such paths after
shifting the indices"): every result stated in the paper for clusters `S_0, …, S_ℓ` is stated here for
clusters `S_a, …, S_b` (`IsWLPath D p w a b`); the paper's wording is the case `a = 0`, `b = ℓ`. The
union `D(𝓢,𝓟)` of such a path is `p.part a b`, and its part `D_{i,j}` is `p.part i j`.
-/

namespace Paper.Statements

open Paper.Defs

/-! ## Section 3.3: linked sets, paths and cycles of well-linked sets -/

/-- Section 3.3, line 3469: "We remark that [CLMS22] call a linked set a well-linked set, although a
linked set need not be well-linked to itself." The mathematical claim (the attribution is a statement
about the literature): there is a digraph `D` and a set `X ⊆ V(D)` that is a linked set in `D` but is
not well-linked to itself in `D`. -/
def sec_prelim_wl.linked_not_self_wl : Prop :=
  ∃ (V : Type) (_ : DecidableEq V) (D : Digraph V) (X : Finset V),
    X ⊆ D.verts ∧ IsLinkedSet D X ∧ ¬ WellLinkedTo D X X

/-- `obs:linked` (i) (lines 3474-3477): "Let `F ⊆ F'` be digraphs and let `X, Y ⊆ V(F)`. (i) Subsets.
If `X` is well-linked to `Y` in `F`, then every subset of `X` is well-linked to every subset of `Y` in
`F`. Moreover, every subset of a linked set in `F` is a linked set in `F`."

Formalization: the supergraph `F'` of the preamble plays no role in (i) and is omitted; the linked set
of the second sentence is `X`. -/
def obs_linked.i : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (X Y : Finset V), X ⊆ F.verts → Y ⊆ F.verts →
    (WellLinkedTo F X Y → ∀ X' ⊆ X, ∀ Y' ⊆ Y, WellLinkedTo F X' Y') ∧
    (IsLinkedSet F X → ∀ X' ⊆ X, IsLinkedSet F X')

/-- `obs:linked` (ii) (lines 3474, 3478-3479): "Let `F ⊆ F'` be digraphs and let `X, Y ⊆ V(F)`.
(ii) Supergraphs. If `X` is well-linked to `Y` in `F`, then `X` is well-linked to `Y` in `F'`. Moreover,
every linked set in `F` is a linked set in `F'`." (`F ⊆ F'`: `F` is a subgraph of `F'`.) -/
def obs_linked.ii : Prop :=
  ∀ (V : Type) [DecidableEq V] (F F' : Digraph V) (X Y : Finset V), F.IsSubgraph F' →
    X ⊆ F.verts → Y ⊆ F.verts →
    (WellLinkedTo F X Y → WellLinkedTo F' X Y) ∧ (IsLinkedSet F X → IsLinkedSet F' X)

/-- `obs:linked` (iii) (lines 3474, 3480): "Let `X, Y ⊆ V(F)`. (iii) Reversal. The set `X` is
well-linked to `Y` in `F` if and only if `Y` is well-linked to `X` in `F^rev`." (The supergraph `F'` of
the preamble plays no role and is omitted.) -/
def obs_linked.iii : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (X Y : Finset V), X ⊆ F.verts → Y ⊆ F.verts →
    (WellLinkedTo F X Y ↔ WellLinkedTo F.rev Y X)

/-- Lines 3510-3512: "We sometimes number the clusters of a path of well-linked sets of length `b-a` as
`S_a, …, S_b` for integers `a ≤ b` ... Then the linkages are `𝓟_a, …, 𝓟_{b-1}`, and `𝓟_i` runs from
`B(S_i)` to `A(S_{i+1})`. All definitions and results on paths of well-linked sets in this section
apply to such paths after shifting the indices."

Formalization: shifting the indices by `a` (`WLData.shift`) turns a path of well-linked sets with
clusters `S_a, …, S_b` into one with clusters `S_0, …, S_{b-a}` and back; goodness is preserved; and the
parts correspond (`D_{i,j}` of the shifted path is `D_{i+a,j+a}` of the original one). The subtraction
`b - a` is not truncated since `a ≤ b`. -/
def sec_prelim_wl.index_shift : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b : ℕ),
    (IsWLPath D p w a b ↔ a ≤ b ∧ IsWLPath D (p.shift a) w 0 (b - a)) ∧
    (IsGoodWLPath D p w a b ↔ a ≤ b ∧ IsGoodWLPath D (p.shift a) w 0 (b - a)) ∧
    ∀ i j, (p.shift a).part i j = p.part (i + a) (j + a)

/-- `obs:wl-basic` (i), first two sentences (lines 3518-3519): "For pairwise disjoint clusters with
interfaces as in `def:wl-path`, a `B(S_i)`-`A(S_{i+1})`-path `R` is internally disjoint from `S_i` and
`S_{i+1}` and disjoint from all other clusters if and only if it meets the clusters only in its end
vertices. In this case, `V(R) ∩ V(S_i) = {st(R)}` and `V(R) ∩ V(S_{i+1}) = {en(R)}`."

Formalization: the clusters `S_a, …, S_b` with their interfaces satisfy the first two items of
`def:wl-path` (`IsWLClusters`; the linkages are not needed); `a ≤ i < b`; `R` is a path of `D` from
`B(S_i)` to `A(S_{i+1})`; "the clusters" are `S_a, …, S_b`, whose vertices form `clusterVerts p a b`. -/
def obs_wl_basic.i : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b : ℕ),
    IsWLClusters D p w a b → ∀ i, a ≤ i → i < b → ∀ R, IsPath D R →
    IsXYPath (p.B i) (p.A (i + 1)) R →
    ((InternallyDisjoint R (p.S i) ∧ InternallyDisjoint R (p.S (i + 1)) ∧
        ∀ h, a ≤ h → h ≤ b → h ≠ i → h ≠ i + 1 → Disjoint R.toFinset (p.S h).verts) ↔
      MeetsOnlyInEnds R (clusterVerts p a b)) ∧
    (MeetsOnlyInEnds R (clusterVerts p a b) →
      (∀ x, StartsAt R x → R.toFinset ∩ (p.S i).verts = {x}) ∧
      (∀ y, EndsAt R y → R.toFinset ∩ (p.S (i + 1)).verts = {y}))

/-- `obs:wl-basic` (i), last sentence (line 3520), for a path of well-linked sets `(𝓢,𝓟)` of width `w`
in `D` (the observation's standing hypothesis, line 3516): "In particular, every path of `𝓟_i` meets
the clusters only in its end vertices." -/
def obs_wl_basic.i_particular : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b : ℕ),
    IsWLPath D p w a b → ∀ i, a ≤ i → i < b → ∀ R ∈ p.P i, MeetsOnlyInEnds R (clusterVerts p a b)

/-- `obs:wl-basic` (ii) (lines 3516, 3521): "Let `(𝓢,𝓟)` be a path of well-linked sets of width `w` and
length `ℓ` in `D`. For `0 ≤ i ≤ j ≤ ℓ`, the clusters `S_i, …, S_j` with their interfaces and the
linkages `𝓟_i, …, 𝓟_{j-1}` form a path of well-linked sets of width `w` and length `j-i`."

Formalization: with clusters `S_a, …, S_b`, for `a ≤ i ≤ j ≤ b` the same data restricted to the indices
`i, …, j` form a path of well-linked sets in `D` (numbered `S_i, …, S_j`, of length `j - i`). This is
also the claim of `def:part` (line 3591) that "these clusters and linkages form a path of well-linked
sets of length `j-i`, which we call the path from `S_i` to `S_j`". -/
def obs_wl_basic.ii : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b : ℕ),
    IsWLPath D p w a b → ∀ i j, a ≤ i → i ≤ j → j ≤ b → IsWLPath D p w i j

/-- `obs:wl-basic` (iii) (lines 3522-3524): "Let `F` be a subgraph of `D`. Every path of well-linked
sets in `F` is also one in `D`, and every path of well-linked sets in `D` whose union lies in `F` is also
one in `F`. Moreover, if a path of well-linked sets in `F` is good in `F`, then it is good in `D`."

Formalization: "whose union lies in `F`" is: the union `D(𝓢,𝓟) = p.part a b` is a subgraph of `F`. -/
def obs_wl_basic.iii : Prop :=
  ∀ (V : Type) [DecidableEq V] (D F : Digraph V) (p : WLData V) (w a b : ℕ), F.IsSubgraph D →
    (IsWLPath F p w a b → IsWLPath D p w a b) ∧
    (IsWLPath D p w a b → (p.part a b).IsSubgraph F → IsWLPath F p w a b) ∧
    (IsGoodWLPath F p w a b → IsGoodWLPath D p w a b)

/-- `rem:restrict` (lines 3530-3535): "Let `(𝓢,𝓟)` be a path of well-linked sets of width `w` and
length `ℓ` ... and let `1 ≤ w' ≤ w`. [Choices of `A'`, `B'`, `𝓟'_i`, see `IsConsistentRestriction`.]
Then the clusters `S_0, …, S_ℓ` with the interfaces `A'(S_i)` and `B'(S_i)` and the linkages
`𝓟'_0, …, 𝓟'_{ℓ-1}` form a path of well-linked sets of width `w'` and length `ℓ`, which we call a
consistent restriction of `(𝓢,𝓟)` to width `w'`. Its union is a subgraph of `D(𝓢,𝓟)`, and it is good if
`(𝓢,𝓟)` is good."

Formalization: for a path `p` of well-linked sets in `D` with clusters `S_a, …, S_b`, every `q` obtained
by such choices (`IsConsistentRestriction p q w w' a b`, which includes `1 ≤ w' ≤ w`) is a path of
well-linked sets of width `w'` in `D` with the same index range, `q.part a b` is a subgraph of
`p.part a b`, and if `p` is good in `D` then so is `q`. -/
def rem_restrict : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p q : WLData V) (w w' a b : ℕ),
    IsWLPath D p w a b → IsConsistentRestriction p q w w' a b →
    IsWLPath D q w' a b ∧ (q.part a b).IsSubgraph (p.part a b) ∧
    (IsGoodWLPath D p w a b → IsGoodWLPath D q w' a b)

/-- `rem:restrict` (line 3532), the possibility of the choices: "Choose, independently of each other,
sets `A' ⊆ A(S_0)` and `B' ⊆ B(S_ℓ)` of size `w'` and, for `0 ≤ i < ℓ`, linkages `𝓟'_i ⊆ 𝓟_i` of order
`w'`. Let `A'(S_0) = A'` and `B'(S_ℓ) = B'`, and let `B'(S_i) = st(𝓟'_i)` and `A'(S_{i+1}) = en(𝓟'_i)`."
(Used later as "Consistent restrictions exist by `rem:restrict`", line 5363, and with prescribed outer
interfaces, line 6955.)

Formalization: the choices are possible (tacit: `|A(S_a)| = |B(S_b)| = |𝓟_i| = w ≥ w'`), so a
consistent restriction exists; and for every independent choice of `A'`, `B'` and the `𝓟'_i`, there is
a consistent restriction `q` with exactly these outer interfaces and linkages. -/
def rem_restrict.exists : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w w' a b : ℕ),
    IsWLPath D p w a b → 1 ≤ w' → w' ≤ w →
    (∃ (A' B' : Finset V) (P' : ℕ → Finset (List V)),
      A' ⊆ p.A a ∧ A'.card = w' ∧ B' ⊆ p.B b ∧ B'.card = w' ∧
      ∀ i, a ≤ i → i < b → P' i ⊆ p.P i ∧ (P' i).card = w') ∧
    (∃ q : WLData V, IsConsistentRestriction p q w w' a b) ∧
    ∀ A' B' : Finset V, A' ⊆ p.A a → A'.card = w' → B' ⊆ p.B b → B'.card = w' →
    ∀ P' : ℕ → Finset (List V), (∀ i, a ≤ i → i < b → P' i ⊆ p.P i ∧ (P' i).card = w') →
    ∃ q : WLData V, IsConsistentRestriction p q w w' a b ∧ q.A a = A' ∧ q.B b = B' ∧
      ∀ i, a ≤ i → i < b → q.P i = P' i

/-- Justification of `rem:restrict`, line 3538, first part: "Indeed, these choices retain the
disjointness conditions".

Formalization: for a path `p` of well-linked sets in `D` with clusters `S_a, …, S_b` and a consistent
restriction `q` of it (`IsConsistentRestriction`), `q` satisfies the disjointness conditions of
`def:wl-path`: its clusters (the original ones) are pairwise disjoint; its interfaces are subsets of
the original ones (`A'(S_i) ⊆ A(S_i)`, `B'(S_i) ⊆ B(S_i)`), hence disjoint; its linkages are pairwise
disjoint; and every path of `𝓟'_i` is internally disjoint from `S_i` and `S_{i+1}` and disjoint from
all other clusters. (The second part of the justification, "by `obs:linked`, well-linkedness is
inherited by subsets", is `obs_linked.i`.) -/
def rem_restrict.step_disjoint : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p q : WLData V) (w w' a b : ℕ),
    IsWLPath D p w a b → IsConsistentRestriction p q w w' a b →
    (∀ i j, a ≤ i → i ≤ b → a ≤ j → j ≤ b → i ≠ j → VDisjoint (q.S i) (q.S j)) ∧
    (∀ i, a ≤ i → i ≤ b → q.A i ⊆ p.A i ∧ q.B i ⊆ p.B i ∧ Disjoint (q.A i) (q.B i)) ∧
    (∀ i j, a ≤ i → i < b → a ≤ j → j < b → i ≠ j →
      Disjoint (linkVerts (q.P i)) (linkVerts (q.P j))) ∧
    ∀ i, a ≤ i → i < b → ∀ Q ∈ q.P i,
      InternallyDisjoint Q (q.S i) ∧ InternallyDisjoint Q (q.S (i + 1)) ∧
      ∀ h, a ≤ h → h ≤ b → h ≠ i → h ≠ i + 1 → Disjoint Q.toFinset (q.S h).verts

/-- `lem:reverse` (lines 3543-3547): "Suppose that we reverse every cluster and every joining path of a
path of well-linked sets, reverse the order of its clusters, and exchange the two interfaces of each
cluster. Then we obtain a path of well-linked sets in `D^rev` with the same width and length, whose
union is the reverse of the original union. This path is good if and only if the original path is
good."

Formalization: the reversed path is `p.reverse a b` (see `WLData.reverse` for the indexing, the only
one compatible with "reverse the order of its clusters"); its union `(p.reverse a b).part a b` equals
the digraph `(p.part a b)^rev`; goodness is in `D^rev` for the reversed path and in `D` for the
original one. -/
def lem_reverse : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b : ℕ),
    IsWLPath D p w a b →
    IsWLPath D.rev (p.reverse a b) w a b ∧ (p.reverse a b).part a b = (p.part a b).rev ∧
    (IsGoodWLPath D.rev (p.reverse a b) w a b ↔ IsGoodWLPath D p w a b)

/-- Justification of `lem:reverse`, line 3547, first part: "These claims hold because reversal preserves
disjointness".

Formalization: for a path `p` of well-linked sets in `D` with clusters `S_a, …, S_b`, the reversed data
`p.reverse a b` (see `WLData.reverse`) satisfy the disjointness conditions of `def:wl-path`: the
reversed clusters are pairwise disjoint, the two exchanged interfaces of each cluster are disjoint, the
reversed linkages are pairwise disjoint, and every reversed joining path of `𝓟'_h` is internally
disjoint from `S'_h` and `S'_{h+1}` and disjoint from all other reversed clusters. (The second part of
the justification, "by `obs:linked` (iii), reverses every well-linkedness relation", is
`obs_linked.iii`.) -/
def lem_reverse.step_disjoint : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b : ℕ), IsWLPath D p w a b →
    (∀ i j, a ≤ i → i ≤ b → a ≤ j → j ≤ b → i ≠ j →
      VDisjoint ((p.reverse a b).S i) ((p.reverse a b).S j)) ∧
    (∀ i, a ≤ i → i ≤ b → Disjoint ((p.reverse a b).A i) ((p.reverse a b).B i)) ∧
    (∀ i j, a ≤ i → i < b → a ≤ j → j < b → i ≠ j →
      Disjoint (linkVerts ((p.reverse a b).P i)) (linkVerts ((p.reverse a b).P j))) ∧
    ∀ i, a ≤ i → i < b → ∀ Q ∈ (p.reverse a b).P i,
      InternallyDisjoint Q ((p.reverse a b).S i) ∧ InternallyDisjoint Q ((p.reverse a b).S (i + 1)) ∧
      ∀ h, a ≤ h → h ≤ b → h ≠ i → h ≠ i + 1 → Disjoint Q.toFinset ((p.reverse a b).S h).verts

/-- Line 3562: "Note that a path of length `ℓ` has `ℓ+1` clusters, whereas a cycle of length `ℓ` has `ℓ`
clusters."

Formalization, for the clusters themselves (not only their indices): for a path of well-linked sets
with clusters `S_a, …, S_b` (length `ℓ = b - a`, see the convention of this file), the set of its
clusters `{S_i | a ≤ i ≤ b}` has `b - a + 1` elements; for a cycle of well-linked sets of length `ℓ`
(clusters `S_0, …, S_{ℓ-1}`, `def:wl-cycle`), the set `{S_i | i < ℓ}` has `ℓ` elements. Counting the
clusters as a set (`Set.ncard` of the image of the index range) makes the claim say that distinct
indices give distinct clusters (they are pairwise disjoint and non-empty, since their interfaces have
size `w ≥ 1`). The subtraction `b - a` is not truncated, as `a ≤ b` in `IsWLPath`. -/
def sec_prelim_wl.cluster_count : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w : ℕ),
    (∀ a b, IsWLPath D p w a b → (p.S '' Set.Icc a b).ncard = b - a + 1) ∧
    (∀ ℓ, IsWLCycle D p w ℓ → (p.S '' Set.Iio ℓ).ncard = ℓ)

/-- `rem:cycle` (lines 3568-3570): "In a cycle of well-linked sets of length `ℓ`, with indices of
clusters and linkages read modulo `ℓ`, the linkages `𝓟_0, …, 𝓟_{ℓ-1}` are pairwise disjoint, and every
path of `𝓟_i` is internally disjoint from `S_i` and `S_{i+1}` and disjoint from all other clusters."

Formalization: "pairwise disjoint" linkages have disjoint vertex sets; `S_{i+1}` is `S_{(i+1) mod ℓ}`;
"all other clusters" are the `S_h`, `h < ℓ`, other than `S_i` and `S_{(i+1) mod ℓ}`. -/
def rem_cycle : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ : ℕ), IsWLCycle D p w ℓ →
    (∀ i j, i < ℓ → j < ℓ → i ≠ j → Disjoint (linkVerts (p.P i)) (linkVerts (p.P j))) ∧
    ∀ i, i < ℓ → ∀ Q ∈ p.P i,
      InternallyDisjoint Q (p.S i) ∧ InternallyDisjoint Q (p.S ((i + 1) % ℓ)) ∧
      ∀ h, h < ℓ → h ≠ i → h ≠ (i + 1) % ℓ → Disjoint Q.toFinset (p.S h).verts

/-- Justification of `rem:cycle`, line 3572: "Indeed, the linkages `𝓟_0, …, 𝓟_{ℓ-2}` satisfy these
conditions by `def:wl-path`." (The conditions of `rem_cycle`, restricted to `i, j ≤ ℓ - 2`; for these
`i`, `(i+1) mod ℓ = i+1`.) -/
def rem_cycle.step_path_linkages : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ : ℕ), IsWLCycle D p w ℓ →
    (∀ i j, i < ℓ - 1 → j < ℓ - 1 → i ≠ j → Disjoint (linkVerts (p.P i)) (linkVerts (p.P j))) ∧
    ∀ i, i < ℓ - 1 → ∀ Q ∈ p.P i,
      InternallyDisjoint Q (p.S i) ∧ InternallyDisjoint Q (p.S ((i + 1) % ℓ)) ∧
      ∀ h, h < ℓ → h ≠ i → h ≠ (i + 1) % ℓ → Disjoint Q.toFinset (p.S h).verts

/-- Justification of `rem:cycle`, line 3573: "By `def:wl-cycle`, a path of the return linkage meets the
clusters and the paths of `𝓟_0, …, 𝓟_{ℓ-2}` at most in its start, which lies in `B(S_{ℓ-1})`, and in
its end, which lies in `A(S_0)`." -/
def rem_cycle.step_return_meets : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ : ℕ), IsWLCycle D p w ℓ →
    ∀ R ∈ p.P (ℓ - 1), ∀ v ∈ R,
      (v ∈ clusterVerts p 0 (ℓ - 1) ∨ v ∈ (Finset.range (ℓ - 1)).biUnion (fun h => linkVerts (p.P h))) →
      (StartsAt R v ∧ v ∈ p.B (ℓ - 1)) ∨ (EndsAt R v ∧ v ∈ p.A 0)

/-- Justification of `rem:cycle`, line 3574, the reason "all interfaces are pairwise disjoint", for a
path of well-linked sets (here the path `S_0, …, S_{ℓ-1}` of a cycle): the interfaces of distinct
clusters are disjoint (they lie in disjoint clusters), and `A(S_i) ∩ B(S_i) = ∅`. -/
def rem_cycle.step_interfaces : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b : ℕ), IsWLPath D p w a b →
    ∀ i j, a ≤ i → i ≤ b → a ≤ j → j ≤ b →
      Disjoint (p.A i) (p.B j) ∧ (i ≠ j → Disjoint (p.A i) (p.A j) ∧ Disjoint (p.B i) (p.B j))

/-- Justification of `rem:cycle`, line 3574: "These two vertices [the start and the end of a path of the
return linkage] lie on no path `R` of `𝓟_0, …, 𝓟_{ℓ-2}`, since `R` meets the clusters only in its end
vertices (`obs:wl-basic` (i)), its ends lie in interfaces other than `B(S_{ℓ-1})` and `A(S_0)`, and all
interfaces are pairwise disjoint." -/
def rem_cycle.step_ends_off_paths : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ : ℕ), IsWLCycle D p w ℓ →
    ∀ R ∈ p.P (ℓ - 1), ∀ x y, StartsAt R x → EndsAt R y →
      ∀ h, h < ℓ - 1 → ∀ R' ∈ p.P h, x ∉ R' ∧ y ∉ R'

/-- Justification of `rem:cycle`, line 3575: "Hence, the return linkage is disjoint from the other
linkages, and its paths are internally disjoint from `S_{ℓ-1}` and `S_0` and disjoint from all other
clusters." -/
def rem_cycle.step_conclude : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ : ℕ), IsWLCycle D p w ℓ →
    (∀ h, h < ℓ - 1 → Disjoint (linkVerts (p.P (ℓ - 1))) (linkVerts (p.P h))) ∧
    ∀ R ∈ p.P (ℓ - 1), InternallyDisjoint R (p.S (ℓ - 1)) ∧ InternallyDisjoint R (p.S 0) ∧
      ∀ h, h < ℓ → h ≠ ℓ - 1 → h ≠ 0 → Disjoint R.toFinset (p.S h).verts

/-- Lines 3576-3578: "We remark that, in [HKMM26b, Definition 3.15], the conditions of our
`def:wl-path` are required for all `ℓ` clusters and all `ℓ` linkages, with indices read modulo `ℓ`.
For the linkages, these are the conditions of `rem:cycle`. `def:wl-cycle` is the equivalent form noted
after the cited definition."

Formalization of the mathematical claim (the attribution is a statement about the literature):
`def:wl-cycle` (`IsWLCycle`) is equivalent to the form with all conditions of `def:wl-path` read modulo
`ℓ` (`IsWLCycleMod`). -/
def def_wl_cycle.equiv_source : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ : ℕ),
    IsWLCycle D p w ℓ ↔ IsWLCycleMod D p w ℓ

/-! ## Section 3.4: parts of a path of well-linked sets -/

/-- `def:part` (line 3592): "In particular, `D_{i,i} = S_i` and `D_{0,ℓ} = D(𝓢,𝓟)`."

Formalization: for a path of well-linked sets with clusters `S_a, …, S_b`, `D_{i,i} = S_i` for
`a ≤ i ≤ b` (equality of digraphs). The second equality is definitional here: the union `D(𝓢,𝓟)` is
`p.part a b` (see `WLData.part`). -/
def def_part.special : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b : ℕ),
    IsWLPath D p w a b → ∀ i, a ≤ i → i ≤ b → p.part i i = p.S i

/-- Proof of `lem:s3-parts`, line 3700: "We first note that the clusters are pairwise disjoint, and that
the joining paths, that is, the paths of `𝓟_0, …, 𝓟_{ℓ-1}`, are pairwise disjoint and meet the clusters
only in their end vertices, by `def:wl-path` and `obs:wl-basic` (i)."

Formalization: two different joining paths (of the same or of different linkages) are disjoint, and
every joining path meets the clusters `S_a, …, S_b` only in its end vertices (the clusters are pairwise
disjoint by `IsWLPath` itself). -/
def lem_s3_parts.step_joining : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b : ℕ), IsWLPath D p w a b →
    (∀ g h, a ≤ g → g < b → a ≤ h → h < b → ∀ R ∈ p.P g, ∀ R' ∈ p.P h, R ≠ R' →
      Disjoint R.toFinset R'.toFinset) ∧
    (∀ g, a ≤ g → g < b → ∀ R ∈ p.P g, MeetsOnlyInEnds R (clusterVerts p a b))

/-- Proof of `lem:s3-parts`, line 3701: "Hence, the vertex set of a part `D_{i,j}` is the disjoint union
of the vertex sets of the clusters `S_i, …, S_j` and of the sets of inner vertices of the paths of
`𝓟_i, …, 𝓟_{j-1}`."

Formalization: the equality of vertex sets, and the disjointness of the pieces: the inner vertices of a
joining path avoid all clusters, and the inner vertex sets of two different joining paths are disjoint
(the clusters are pairwise disjoint by `IsWLPath`). -/
def lem_s3_parts.step_vertex_description : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b : ℕ), IsWLPath D p w a b →
    (∀ i j, a ≤ i → i ≤ j → j ≤ b →
      (p.part i j).verts =
        clusterVerts p i j ∪ (Finset.Ico i j).biUnion (fun g => (p.P g).biUnion innerVerts)) ∧
    (∀ g, a ≤ g → g < b → ∀ R ∈ p.P g, Disjoint (innerVerts R) (clusterVerts p a b)) ∧
    (∀ g h, a ≤ g → g < b → a ≤ h → h < b → ∀ R ∈ p.P g, ∀ R' ∈ p.P h, R ≠ R' →
      Disjoint (innerVerts R) (innerVerts R'))

/-- `lem:s3-parts` (i) (lines 3676, 3678): "Let `(𝓢,𝓟)` be a path of well-linked sets with clusters
`S_0, …, S_ℓ` and linkages `𝓟_0, …, 𝓟_{ℓ-1}`, and let `D_{i,j}` denote its parts. (i) Parts with
disjoint index intervals are disjoint, and `V(D_{i,j}) ∩ V(D_{j,j'}) = V(S_j)` for
`0 ≤ i ≤ j ≤ j' ≤ ℓ`."

Formalization: the index intervals `[i,j]` and `[i',j']` (inside `[a,b]`) are disjoint iff `j < i'` or
`j' < i`; "disjoint" parts have no common vertex. -/
def lem_s3_parts.i : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b : ℕ), IsWLPath D p w a b →
    (∀ i j i' j', a ≤ i → i ≤ j → j ≤ b → a ≤ i' → i' ≤ j' → j' ≤ b → (j < i' ∨ j' < i) →
      VDisjoint (p.part i j) (p.part i' j')) ∧
    (∀ i j j', a ≤ i → i ≤ j → j ≤ j' → j' ≤ b →
      (p.part i j).verts ∩ (p.part j j').verts = (p.S j).verts)

/-- `lem:s3-parts` (ii) (lines 3679-3680): "A path `R ∈ 𝓟_g` meets `D_{i,g}` only in `st(R)` and
`D_{g+1,j}` only in `en(R)`, for all `0 ≤ i ≤ g < g+1 ≤ j ≤ ℓ`. It avoids every part `D_{a,b}` with
`b < g` or `a > g+1`, and every other joining path."

Formalization: the clusters are `S_a, …, S_b`, so the paper's part `D_{a,b}` is written `D_{c,d}` here;
"meets `X` only in `st(R)`" is: every vertex of `R` in `X` is the first vertex of `R`; "every other
joining path" is every path `R' ≠ R` of any of the linkages. -/
def lem_s3_parts.ii : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b : ℕ), IsWLPath D p w a b →
    ∀ g, a ≤ g → g < b → ∀ R ∈ p.P g,
      (∀ i, a ≤ i → i ≤ g → ∀ v ∈ R, v ∈ (p.part i g).verts → StartsAt R v) ∧
      (∀ j, g + 1 ≤ j → j ≤ b → ∀ v ∈ R, v ∈ (p.part (g + 1) j).verts → EndsAt R v) ∧
      (∀ c d, a ≤ c → c ≤ d → d ≤ b → (d < g ∨ g + 1 < c) →
        Disjoint R.toFinset (p.part c d).verts) ∧
      (∀ h, a ≤ h → h < b → ∀ R' ∈ p.P h, R' ≠ R → Disjoint R.toFinset R'.toFinset)

/-- Proof of `lem:s3-parts` (iii), lines 3705-3711: "we first show that the linkages
`𝓛_1, 𝓜_1, 𝓛_2, …, 𝓜_{m-1}, 𝓛_m` satisfy the hypotheses of `obs:concat`. Indeed, they all have order
`s`. Moreover, consecutive linkages in this sequence meet exactly in their matching end vertices, by
(ii), and all other pairs are disjoint, by (i) and (ii)."

Formalization: the sequence is `altSeq L M 1, …, altSeq L M (2m-1)`, and the conclusion is the
hypothesis of `obs:concat` (line 3371, `IsConcatenable` of `Paper.Defs.Prelim` with `r = 2m-1 ≥ 1`),
in the digraph `D_{α_1,β_m}` in which the lemma places the concatenation: linkages of `D_{α_1,β_m}`
(every `𝓛_μ` lies in `D_{α_μ,β_μ} ⊆ D_{α_1,β_m}`, and every `𝓜_μ ⊆ 𝓟_{β_μ}` with `α_1 ≤ β_μ < β_m`) of
the same order `s`, with `en(𝓠_c) = st(𝓠_{c+1})` and `V(𝓠_c) ∩ V(𝓠_{c+1}) = en(𝓠_c)` for
`1 ≤ c < 2m-1`, and `V(𝓠_c) ∩ V(𝓠_{c'}) = ∅` whenever `|c - c'| ≥ 2`. -/
def lem_s3_parts.step_concat_hyp : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b m s : ℕ) (α β : ℕ → ℕ)
    (L M : ℕ → Finset (List V)), IsWLPath D p w a b → IsPartsConcatSetup p a b m s α β L M →
    (∀ c, 1 ≤ c → c ≤ 2 * m - 1 →
      IsLinkage (p.part (α 1) (β m)) (altSeq L M c) ∧ (altSeq L M c).card = s) ∧
    (∀ c, 1 ≤ c → c < 2 * m - 1 →
      ends (altSeq L M c) = starts (altSeq L M (c + 1)) ∧
      linkVerts (altSeq L M c) ∩ linkVerts (altSeq L M (c + 1)) = ends (altSeq L M c)) ∧
    (∀ c c', 1 ≤ c → c ≤ 2 * m - 1 → 1 ≤ c' → c' ≤ 2 * m - 1 → (c + 2 ≤ c' ∨ c' + 2 ≤ c) →
      Disjoint (linkVerts (altSeq L M c)) (linkVerts (altSeq L M c')))

/-- `lem:s3-parts` (iii), first assertion (lines 3681-3687): "[hypotheses, see `IsPartsConcatSetup`].
Then the alternating concatenation of `𝓛_1, 𝓜_1, 𝓛_2, …, 𝓜_{m-1}, 𝓛_m`, in the sense of `obs:concat`,
is a linkage of order `s` in `D_{α_1,β_m}` from `st(𝓛_1)` to `en(𝓛_m)` that uses each path of these
linkages exactly once."

Formalization: there is a finite set `R` whose elements are exactly the alternating concatenations
`L_1 · M_1 ⋯ M_{m-1} · L_m` (`altConcatSet`, which is the concatenation of `obs:concat`, see its
docstring); `R` is an `st(𝓛_1)`-`en(𝓛_m)`-linkage of the digraph `D_{α_1,β_m}` with `s` paths; and every
path of `𝓛_μ` (resp. `𝓜_μ`) is the piece `L_μ` (resp. `M_μ`) of exactly one path of `R`. -/
def lem_s3_parts.iii_concat : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b m s : ℕ) (α β : ℕ → ℕ)
    (L M : ℕ → Finset (List V)), IsWLPath D p w a b → IsPartsConcatSetup p a b m s α β L M →
    ∃ R : Finset (List V), (∀ Q, Q ∈ R ↔ Q ∈ altConcatSet L M m) ∧
      IsXYLinkage (p.part (α 1) (β m)) (starts (L 1)) (ends (L m)) R ∧ R.card = s ∧
      (∀ μ, 1 ≤ μ → μ ≤ m → ∀ L' ∈ L μ, ∃! Q, Q ∈ R ∧
        ∃ piece, IsAltPieces L M m piece ∧ Q = concatRange piece 1 (2 * m - 1) ∧
          piece (2 * μ - 1) = L') ∧
      (∀ μ, 1 ≤ μ → μ < m → ∀ M' ∈ M μ, ∃! Q, Q ∈ R ∧
        ∃ piece, IsAltPieces L M m piece ∧ Q = concatRange piece 1 (2 * m - 1) ∧
          piece (2 * μ) = M')

/-- Proof of `lem:s3-parts` (iii), line 3715: "Now let `Q` be a path of this linkage. Its pieces from
`L_μ` through `L_ν` form the subpath `Q_{μ,ν} ⊆ D_{α_μ,β_ν}`."

Formalization: for pieces as in `IsAltPieces` and `1 ≤ μ ≤ ν ≤ m`, the walk
`Q_{μ,ν} = concatRange piece (2μ-1) (2ν-1)` is a contiguous part (`List.IsInfix`) of
`Q = concatRange piece 1 (2m-1)`, and the subgraph formed by `Q_{μ,ν}` is a subgraph of
`D_{α_μ,β_ν}`. -/
def lem_s3_parts.step_pieces_in_part : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b m s : ℕ) (α β : ℕ → ℕ)
    (L M : ℕ → Finset (List V)), IsWLPath D p w a b → IsPartsConcatSetup p a b m s α β L M →
    ∀ piece, IsAltPieces L M m piece → ∀ μ ν, 1 ≤ μ → μ ≤ ν → ν ≤ m →
      concatRange piece (2 * μ - 1) (2 * ν - 1) <:+: concatRange piece 1 (2 * m - 1) ∧
      (listGraph (concatRange piece (2 * μ - 1) (2 * ν - 1))).IsSubgraph (p.part (α μ) (β ν))

/-- Proof of `lem:s3-parts` (iii), line 3716: "By (i) and (ii), every other piece of `Q` avoids this
part, except possibly in the first or the last vertex of `Q_{μ,ν}`."

Formalization: for `1 ≤ μ ≤ ν ≤ m` and a piece `piece c` with `1 ≤ c ≤ 2m-1` outside the range
`2μ-1, …, 2ν-1`, every vertex of that piece in `D_{α_μ,β_ν}` is the first or the last vertex of
`Q_{μ,ν}`. -/
def lem_s3_parts.step_other_pieces_avoid : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b m s : ℕ) (α β : ℕ → ℕ)
    (L M : ℕ → Finset (List V)), IsWLPath D p w a b → IsPartsConcatSetup p a b m s α β L M →
    ∀ piece, IsAltPieces L M m piece → ∀ μ ν, 1 ≤ μ → μ ≤ ν → ν ≤ m →
      ∀ c, 1 ≤ c → c ≤ 2 * m - 1 → (c < 2 * μ - 1 ∨ 2 * ν - 1 < c) →
      ∀ x ∈ piece c, x ∈ (p.part (α μ) (β ν)).verts →
        StartsAt (concatRange piece (2 * μ - 1) (2 * ν - 1)) x ∨
        EndsAt (concatRange piece (2 * μ - 1) (2 * ν - 1)) x

/-- `lem:s3-parts` (iii), second assertion (lines 3688-3693): "For a path `Q = L_1 · M_1 ⋯ M_{m-1} · L_m`
of this linkage, with pieces `L_μ ∈ 𝓛_μ` and `M_μ ∈ 𝓜_μ`, and for `1 ≤ μ ≤ ν ≤ m`, let
`Q_{μ,ν} = L_μ · M_μ ⋯ M_{ν-1} · L_ν`. Then `Q ∩ D_{α_μ,β_ν} = Q_{μ,ν}` as subgraphs. In particular,
`Q ∩ D_{α_μ,β_μ} = L_μ`."

Formalization: the paths of the linkage are the walks `concatRange piece 1 (2m-1)` for pieces as in
`IsAltPieces` (`lem_s3_parts.iii_concat`); "as subgraphs" is equality of digraphs (vertices and arcs),
`∩` is `Digraph.inter`, and a path is regarded as the subgraph `listGraph`. -/
def lem_s3_parts.iii_inter : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b m s : ℕ) (α β : ℕ → ℕ)
    (L M : ℕ → Finset (List V)), IsWLPath D p w a b → IsPartsConcatSetup p a b m s α β L M →
    ∀ piece, IsAltPieces L M m piece →
      (∀ μ ν, 1 ≤ μ → μ ≤ ν → ν ≤ m →
        (listGraph (concatRange piece 1 (2 * m - 1))).inter (p.part (α μ) (β ν)) =
          listGraph (concatRange piece (2 * μ - 1) (2 * ν - 1))) ∧
      (∀ μ, 1 ≤ μ → μ ≤ m →
        (listGraph (concatRange piece 1 (2 * m - 1))).inter (p.part (α μ) (β μ)) =
          listGraph (piece (2 * μ - 1)))

/-- `lem:s3-parts` (iii), third assertion (line 3694): "For `1 ≤ μ ≤ ν < μ' ≤ ν' ≤ m`, every vertex of
`Q_{μ,ν}` precedes every vertex of `Q_{μ',ν'}` on `Q`." -/
def lem_s3_parts.iii_order : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b m s : ℕ) (α β : ℕ → ℕ)
    (L M : ℕ → Finset (List V)), IsWLPath D p w a b → IsPartsConcatSetup p a b m s α β L M →
    ∀ piece, IsAltPieces L M m piece →
      ∀ μ ν μ' ν', 1 ≤ μ → μ ≤ ν → ν < μ' → μ' ≤ ν' → ν' ≤ m →
        ∀ x ∈ concatRange piece (2 * μ - 1) (2 * ν - 1),
        ∀ y ∈ concatRange piece (2 * μ' - 1) (2 * ν' - 1),
          Precedes (concatRange piece 1 (2 * m - 1)) x y

/-- Proof of `lem:s3-parts` (iii), line 3719: "Finally, the vertices `u` and `v` of the last assertion lie
on `L_μ` and on `L_ν`, respectively, since `Q ∩ D_{α_μ,β_μ} = L_μ` and `Q ∩ D_{α_ν,β_ν} = L_ν`."

Formalization: for pieces as in `IsAltPieces`, the path `Q = concatRange piece 1 (2m-1)` and
`1 ≤ μ ≤ m`, every vertex of `Q` in `D_{α_μ,β_μ}` is a vertex of the piece `L_μ = piece (2μ-1)`. The
step is stated for one index; the proof of the last assertion applies it to `u` with `μ` and to `v`
with `ν`. -/
def lem_s3_parts.step_uv_on_pieces : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b m s : ℕ) (α β : ℕ → ℕ)
    (L M : ℕ → Finset (List V)), IsWLPath D p w a b → IsPartsConcatSetup p a b m s α β L M →
    ∀ piece, IsAltPieces L M m piece → ∀ μ, 1 ≤ μ → μ ≤ m →
      ∀ u ∈ concatRange piece 1 (2 * m - 1), u ∈ (p.part (α μ) (β μ)).verts → u ∈ piece (2 * μ - 1)

/-- Proof of `lem:s3-parts` (iii), line 3720: "Hence, by the asserted ordering, `u` precedes `v` on `Q`,
and `Q[u,v]` is a subpath of `Q_{μ,ν}`."

Formalization: for `1 ≤ μ < ν ≤ m`, `u` on `L_μ = piece (2μ-1)` and `v` on `L_ν = piece (2ν-1)`, `u`
precedes `v` on `Q = concatRange piece 1 (2m-1)`, and the list `Q[u,v] = subpath Q u v` is a contiguous
part (`List.IsInfix`) of `Q_{μ,ν} = concatRange piece (2μ-1) (2ν-1)`, that is, a subpath of `Q_{μ,ν}`. -/
def lem_s3_parts.step_subpath_in_Q : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b m s : ℕ) (α β : ℕ → ℕ)
    (L M : ℕ → Finset (List V)), IsWLPath D p w a b → IsPartsConcatSetup p a b m s α β L M →
    ∀ piece, IsAltPieces L M m piece → ∀ μ ν, 1 ≤ μ → μ < ν → ν ≤ m →
      ∀ u ∈ piece (2 * μ - 1), ∀ v ∈ piece (2 * ν - 1),
        Precedes (concatRange piece 1 (2 * m - 1)) u v ∧
        subpath (concatRange piece 1 (2 * m - 1)) u v <:+: concatRange piece (2 * μ - 1) (2 * ν - 1)

/-- `lem:s3-parts` (iii), last assertion (line 3695): "Thus, for `μ < ν`, vertices
`u ∈ V(Q) ∩ V(D_{α_μ,β_μ})` and `v ∈ V(Q) ∩ V(D_{α_ν,β_ν})` occur on `Q` in this order, and
`Q[u,v] ⊆ D_{α_μ,β_ν}`."

Formalization: "occur on `Q` in this order" is `u` precedes `v` on `Q` (they are distinct, as the two
parts are disjoint); `Q[u,v]` is `subpath Q u v`, regarded as a subgraph. -/
def lem_s3_parts.iii_subpath : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b m s : ℕ) (α β : ℕ → ℕ)
    (L M : ℕ → Finset (List V)), IsWLPath D p w a b → IsPartsConcatSetup p a b m s α β L M →
    ∀ piece, IsAltPieces L M m piece → ∀ μ ν, 1 ≤ μ → μ < ν → ν ≤ m →
      ∀ u ∈ concatRange piece 1 (2 * m - 1), u ∈ (p.part (α μ) (β μ)).verts →
      ∀ v ∈ concatRange piece 1 (2 * m - 1), v ∈ (p.part (α ν) (β ν)).verts →
        Precedes (concatRange piece 1 (2 * m - 1)) u v ∧
        (listGraph (subpath (concatRange piece 1 (2 * m - 1)) u v)).IsSubgraph
          (p.part (α μ) (β ν))

/-- `fig:parts-concat` (caption, lines 3660-3667): "The alternating concatenation of `lem:s3-parts` (iii)
on a path of well-linked sets of width `3` and length `ℓ = 4`, with the `m = 3` intervals
`[α_1,β_1] = [0,1]`, `[α_2,β_2] = [2,2]`, and `[α_3,β_3] = [3,4]`, and with `s = 2`. ... Each part
`D_{α_μ,β_μ}` (gray) is the union of its clusters and of the paths of the linkages between them, here
`𝓟_0` and `𝓟_3`. The linkages `𝓟_1 = 𝓟_{β_1}` and `𝓟_2 = 𝓟_{β_2}` meet these parts only in their end
vertices. The linkages `𝓛_μ` (orange) lie in their parts, and the sublinkages `𝓜_1 ⊆ 𝓟_1` and
`𝓜_2 ⊆ 𝓟_2` (blue) join them at interface vertices. ... The part `D_{α_2,β_3} = D_{2,4}` (marked by the
brace) contains the parts `D_{α_2,β_2}` and `D_{α_3,β_3}` and also the linkage `𝓟_2` between them. The
path `Q = L_1 · M_1 · L_2 · M_2 · L_3` meets this part exactly in `Q_{2,3} = L_2 · M_2 · L_3`."

Formalization: for every path of well-linked sets of width 3 with clusters `S_0, …, S_4` and every
choice of `𝓛_μ`, `𝓜_μ` as in `lem:s3-parts` (iii) with these intervals and `s = 2`: the three parts are
the stated unions; every path of `𝓟_1` and of `𝓟_2` meets the union of the three parts only in its end
vertices; `𝓜_μ` starts in `B(S_{β_μ})` and ends in `A(S_{α_{μ+1}})` ("join them at interface vertices");
`D_{2,4}` contains `D_{2,2}`, `D_{3,4}` and the paths of `𝓟_2`; and `Q ∩ D_{2,4} = Q_{2,3}`. The
statements about colours and the schematic drawing are not claims. -/
def fig_parts_concat : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (α β : ℕ → ℕ)
    (L M : ℕ → Finset (List V)), IsWLPath D p 3 0 4 →
    α 1 = 0 → β 1 = 1 → α 2 = 2 → β 2 = 2 → α 3 = 3 → β 3 = 4 →
    IsPartsConcatSetup p 0 4 3 2 α β L M →
    p.part 0 1 = ((p.S 0).union (p.S 1)).union (linkGraph (p.P 0)) ∧
    p.part 2 2 = p.S 2 ∧
    p.part 3 4 = ((p.S 3).union (p.S 4)).union (linkGraph (p.P 3)) ∧
    (∀ g, (g = 1 ∨ g = 2) → ∀ R ∈ p.P g,
      MeetsOnlyInEnds R ((p.part 0 1).verts ∪ (p.part 2 2).verts ∪ (p.part 3 4).verts)) ∧
    (∀ μ, (μ = 1 ∨ μ = 2) → starts (M μ) ⊆ p.B (β μ) ∧ ends (M μ) ⊆ p.A (α (μ + 1))) ∧
    (p.part 2 2).IsSubgraph (p.part 2 4) ∧ (p.part 3 4).IsSubgraph (p.part 2 4) ∧
    (linkGraph (p.P 2)).IsSubgraph (p.part 2 4) ∧
    ∀ piece, IsAltPieces L M 3 piece →
      (listGraph (concatRange piece 1 5)).inter (p.part 2 4) = listGraph (concatRange piece 3 5)

/-- `lem:consecutive` (lines 3726-3729), cited from [HKMM26a, Lemma 8.4]: "Let `(𝓢,𝓟)` be a path of
well-linked sets with clusters `S_0, …, S_ℓ`, and let `0 ≤ i ≤ j ≤ ℓ`. Then `A(S_i)` is well-linked to
`B(S_j)` in the part `D_{i,j}` from `S_i` to `S_j`."

Formalization: a path of well-linked sets of some width `w` in some digraph `D` (with clusters
`S_a, …, S_b`); "well-linked in the part `D_{i,j}`" is well-linkedness in the digraph `p.part i j`. -/
def lem_consecutive : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b : ℕ), IsWLPath D p w a b →
    ∀ i j, a ≤ i → i ≤ j → j ≤ b → WellLinkedTo (p.part i j) (p.A i) (p.B j)

/-- Line 3736: "For `i = j`, the assertion [of `lem:consecutive`] is part of `def:wl-path`, since
`D_{i,i} = S_i`." -/
def lem_consecutive.case_eq : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b : ℕ), IsWLPath D p w a b →
    ∀ i, a ≤ i → i ≤ b → WellLinkedTo (p.part i i) (p.A i) (p.B i)

/-- Footnote to line 3731 (lines 3734-3735), first conclusion: "suppose that, for `h ∈ {i, i+1}`, the
cluster `S_h` has the vertex set `A(S_h) ∪ B(S_h)` and all arcs from `A(S_h)` to `B(S_h)`, and that every
path of `𝓟_i` is a single arc. Then each vertex of `B(S_i)` reaches only one vertex of `A(S_{i+1})` in
`D_{i,i+1}`".

Formalization: a path of well-linked sets with clusters `S_a, …, S_b` and `a ≤ i < b`; "the vertex set
`A(S_h) ∪ B(S_h)` and all arcs from `A(S_h)` to `B(S_h)`" is read as: `V(S_h) = A(S_h) ∪ B(S_h)` and
`E(S_h) = A(S_h) × B(S_h)`; "a single arc" is a path with two vertices; "reaches only one vertex" is
read as "exactly one": every vertex `x` of `B(S_i)` reaches some vertex of `A(S_{i+1})` in `D_{i,i+1}`
(the end of its path in `𝓟_i`), and two vertices of `A(S_{i+1})` reachable from `x` in `D_{i,i+1}` are
equal. (Only the second half is used for the conclusion that `B(S_i)` is not well-linked to
`A(S_{i+1})`.) -/
def lem_consecutive.source_false_case.reach : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b i : ℕ), IsWLPath D p w a b →
    a ≤ i → i < b →
    (∀ h, (h = i ∨ h = i + 1) →
      (p.S h).verts = p.A h ∪ p.B h ∧ (p.S h).arcs = p.A h ×ˢ p.B h) →
    (∀ Q ∈ p.P i, Q.length = 2) →
    ∀ x ∈ p.B i, (∃ y ∈ p.A (i + 1), Reachable (p.part i (i + 1)) x y) ∧
      ∀ y ∈ p.A (i + 1), ∀ y' ∈ p.A (i + 1),
        Reachable (p.part i (i + 1)) x y → Reachable (p.part i (i + 1)) x y' → y = y'

/-- Footnote to line 3731 (lines 3733-3735): "For `B(S_i)` and `A(S_{i+1})`, the lemma's assertion does
not hold in general when the width is at least `2`. For instance, suppose that [the configuration of
`lem_consecutive.source_false_case.reach`]. Then each vertex of `B(S_i)` reaches only one vertex of
`A(S_{i+1})` in `D_{i,i+1}`, so `B(S_i)` is not well-linked to `A(S_{i+1})` there."

Formalization of the second conclusion: in this configuration, if `w ≥ 2`, then `B(S_i)` is not
well-linked to `A(S_{i+1})` in `D_{i,i+1}`. -/
def lem_consecutive.source_false_case : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w a b i : ℕ), IsWLPath D p w a b →
    2 ≤ w → a ≤ i → i < b →
    (∀ h, (h = i ∨ h = i + 1) →
      (p.S h).verts = p.A h ∪ p.B h ∧ (p.S h).arcs = p.A h ×ˢ p.B h) →
    (∀ Q ∈ p.P i, Q.length = 2) →
    ¬ WellLinkedTo (p.part i (i + 1)) (p.B i) (p.A (i + 1))

/-- Footnote to line 3731 (line 3733): "For `B(S_i)` and `A(S_{i+1})`, the lemma's assertion [the case
`A' = B(S_i)`, `B' = A(S_j)`, `j = i+1`, of HKMM26a, Lemma 8.4] does not hold in general when the width
is at least `2`." Formalization: for every `w ≥ 2` there is a path of well-linked sets of width `w` and
length `1` in which `B(S_0)` is not well-linked to `A(S_1)` in `D_{0,1}`. -/
def lem_consecutive.source_false_exists : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∃ (V : Type) (_ : DecidableEq V) (D : Digraph V) (p : WLData V),
    IsWLPath D p w 0 1 ∧ ¬ WellLinkedTo (p.part 0 1) (p.B 0) (p.A 1)

end Paper.Statements
