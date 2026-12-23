import Paper.Defs.Digraph

/-!
# Well-linkedness, linked sets, paths and cycles of well-linked sets, parts
(Sections 3.3 and 3.4, `sec:prelim-wl`, `sec:prelim-parts`)
-/

namespace Paper.Defs

variable {V : Type} [DecidableEq V]

/-- `def:linked` (first half): "Let `X, Y ⊆ V(D)`. We say that `X` is well-linked to `Y` in `D` if
for all `X' ⊆ X` and `Y' ⊆ Y` with `|X'| = |Y'|` there is an `X'`-`Y'`-linkage of order `|X'|` in `D`."

Formalization: the definition does not itself require `X, Y ⊆ V(D)`; the paper only uses the notion
for such sets, and every statement that uses it supplies these inclusions (for instance through the
interfaces of a cluster). -/
def WellLinkedTo (D : Digraph V) (X Y : Finset V) : Prop :=
  ∀ X' ⊆ X, ∀ Y' ⊆ Y, X'.card = Y'.card → ∃ R, IsXYLinkage D X' Y' R ∧ R.card = X'.card

/-- `def:linked` (second half): "We say that `X` is a linked set in `D` if for all disjoint
`X₁, X₂ ⊆ X` with `|X₁| = |X₂|` there is an `X₁`-`X₂`-linkage of order `|X₁|` in `D`."

Formalization: as for `WellLinkedTo`, the inclusion `X ⊆ V(D)` (the paper's "Let `X, Y ⊆ V(D)`") is not
part of the definition; the statements that use the notion supply it where needed. (It matters only for
sets of size at most one: a linked set with two or more vertices lies in `V(D)`, since each of its vertices
is the end of a path of `D`.) -/
def IsLinkedSet (D : Digraph V) (X : Finset V) : Prop :=
  ∀ X₁ ⊆ X, ∀ X₂ ⊆ X, Disjoint X₁ X₂ → X₁.card = X₂.card →
    ∃ R, IsXYLinkage D X₁ X₂ R ∧ R.card = X₁.card

/-- The data of a path (or cycle) of well-linked sets: clusters `S i`, interfaces `A i = A(S_i)` and
`B i = B(S_i)`, and joining linkages `P i = 𝓟_i`, indexed by natural numbers. Only the indices in the
range given to `IsWLPath` (or `IsWLCycle`) matter. -/
structure WLData (V : Type) where
  /-- The clusters `S_i`. -/
  S : ℕ → Digraph V
  /-- The interfaces `A(S_i)`. -/
  A : ℕ → Finset V
  /-- The interfaces `B(S_i)`. -/
  B : ℕ → Finset V
  /-- The linkages `𝓟_i`, from `B(S_i)` to `A(S_{i+1})`. -/
  P : ℕ → Finset (List V)

/-- `def:wl-path`: "Let `w ≥ 1` and `ℓ ≥ 0` be integers. A path of well-linked sets of width `w` and
length `ℓ` in `D` consists of
* pairwise disjoint subgraphs `S₀, …, S_ℓ` of `D`, called the clusters;
* for each `i ∈ {0, …, ℓ}`, disjoint sets `A(S_i), B(S_i) ⊆ V(S_i)` of size `w` such that `A(S_i)`
  is well-linked to `B(S_i)` in `S_i`; and
* pairwise disjoint linkages `𝓟₀, …, 𝓟_{ℓ-1}`, where `𝓟_i` is a `B(S_i)`-`A(S_{i+1})`-linkage of
  order `w` that is internally disjoint from `S_i` and `S_{i+1}` and disjoint from all other clusters."

and, after the definition, "We sometimes number the clusters of a path of well-linked sets of length
`b - a` as `S_a, …, S_b` for integers `a ≤ b` ... Then the linkages are `𝓟_a, …, 𝓟_{b-1}`".

Formalization: `IsWLPath D p w a b` says that the clusters `p.S a, …, p.S b`, their interfaces and
the linkages `p.P a, …, p.P (b-1)` form a path of well-linked sets of width `w` and length `b - a` in
`D` (with `a ≤ b`). "Disjoint linkages" means that their vertex sets `V(𝓟_i)` are disjoint; "a linkage
internally disjoint from a subgraph" means that each of its paths is. The condition `1 ≤ w` is the
paper's standing hypothesis "Let `w ≥ 1`". -/
def IsWLPath (D : Digraph V) (p : WLData V) (w a b : ℕ) : Prop :=
  1 ≤ w ∧ a ≤ b ∧
  (∀ i, a ≤ i → i ≤ b → (p.S i).IsSubgraph D) ∧
  (∀ i j, a ≤ i → i ≤ b → a ≤ j → j ≤ b → i ≠ j → VDisjoint (p.S i) (p.S j)) ∧
  (∀ i, a ≤ i → i ≤ b →
    p.A i ⊆ (p.S i).verts ∧ p.B i ⊆ (p.S i).verts ∧ Disjoint (p.A i) (p.B i) ∧
    (p.A i).card = w ∧ (p.B i).card = w ∧ WellLinkedTo (p.S i) (p.A i) (p.B i)) ∧
  (∀ i j, a ≤ i → i < b → a ≤ j → j < b → i ≠ j → Disjoint (linkVerts (p.P i)) (linkVerts (p.P j))) ∧
  (∀ i, a ≤ i → i < b →
    IsXYLinkage D (p.B i) (p.A (i + 1)) (p.P i) ∧ (p.P i).card = w ∧
    ∀ Q ∈ p.P i, InternallyDisjoint Q (p.S i) ∧ InternallyDisjoint Q (p.S (i + 1)) ∧
      ∀ h, a ≤ h → h ≤ b → h ≠ i → h ≠ i + 1 → Disjoint Q.toFinset (p.S h).verts)

/-- `def:wl-path`: "Such a path is good if `B(S_ℓ)` is well-linked to `A(S₀)` in `D`." For clusters
numbered `S_a, …, S_b`: `B(S_b)` is well-linked to `A(S_a)` in `D`. -/
def IsGoodWLPath (D : Digraph V) (p : WLData V) (w a b : ℕ) : Prop :=
  IsWLPath D p w a b ∧ WellLinkedTo D (p.B b) (p.A a)

/-- `def:part` and `def:wl-path`: the union `D(𝓢,𝓟)` of the clusters `S_i, …, S_j` and of the paths of
`𝓟_i, …, 𝓟_{j-1}`; for `0 ≤ i ≤ j ≤ ℓ` this is the part `D_{i,j}` "from `S_i` to `S_j`", and
`D_{0,ℓ} = D(𝓢,𝓟)`. -/
def WLData.part (p : WLData V) (i j : ℕ) : Digraph V :=
  (Digraph.biUnion (Finset.Icc i j) p.S).union (linkGraph ((Finset.Ico i j).biUnion p.P))

/-- Section 3.3: "a path of well-linked sets of width `w` and length `ℓ`" exists in `D`, with clusters
`S₀, …, S_ℓ`. -/
def HasWLPath (D : Digraph V) (w ℓ : ℕ) : Prop := ∃ p : WLData V, IsWLPath D p w 0 ℓ

/-- Section 3.3: `D` contains "a good path of well-linked sets of width `w` and length `ℓ`". -/
def HasGoodWLPath (D : Digraph V) (w ℓ : ℕ) : Prop := ∃ p : WLData V, IsGoodWLPath D p w 0 ℓ

/-- `def:wl-cycle`: "Let `w ≥ 1` and `ℓ ≥ 1` be integers. A cycle of well-linked sets of width `w` and
length `ℓ` in `D` consists of a path of well-linked sets of width `w` and length `ℓ - 1` in `D` and of
one further linkage. The path has the `ℓ` clusters `S₀, …, S_{ℓ-1}` and the linkages
`𝓟₀, …, 𝓟_{ℓ-2}`, and the further linkage is a `B(S_{ℓ-1})`-`A(S₀)`-linkage `𝓟_{ℓ-1}` of order `w` in
`D`. We call `𝓟_{ℓ-1}` the return linkage, and we require that its paths meet the path of
well-linked sets only in their own end vertices, that is, that every `R ∈ 𝓟_{ℓ-1}` satisfies
`V(R) ∩ (⋃_{h=0}^{ℓ-1} V(S_h) ∪ ⋃_{h=0}^{ℓ-2} V(𝓟_h)) ⊆ {st(R), en(R)}`."

Formalization: `1 ≤ ℓ`, `p` restricted to the indices `0, …, ℓ-1` is a path of well-linked sets of
width `w` (clusters `p.S 0, …, p.S (ℓ-1)`, linkages `p.P 0, …, p.P (ℓ-2)`), and `p.P (ℓ-1)` is the
return linkage. "`v ∈ {st(R), en(R)}`" is written with `StartsAt`/`EndsAt`. -/
def IsWLCycle (D : Digraph V) (p : WLData V) (w ℓ : ℕ) : Prop :=
  1 ≤ ℓ ∧ IsWLPath D p w 0 (ℓ - 1) ∧
  IsXYLinkage D (p.B (ℓ - 1)) (p.A 0) (p.P (ℓ - 1)) ∧ (p.P (ℓ - 1)).card = w ∧
  ∀ R ∈ p.P (ℓ - 1), ∀ v ∈ R, v ∈ (p.part 0 (ℓ - 1)).verts → StartsAt R v ∨ EndsAt R v

/-- Section 3.3: `D` contains "a cycle of well-linked sets of width `w` and length `ℓ`". -/
def HasWLCycle (D : Digraph V) (w ℓ : ℕ) : Prop := ∃ p : WLData V, IsWLCycle D p w ℓ

end Paper.Defs
