import Paper.Statements.PrelimWL
import Paper.Lib.Linkages
import Paper.Lib.Walks
import Paper.Cited.Prelim
import Mathlib.Tactic.IntervalCases

/-!
# Sanity checks for Sections 3.3-3.4 (`sec:prelim-wl`, `sec:prelim-parts`)

Non-vacuity witnesses for the claims of `Paper.Statements.PrelimWL` and for the cited
[HKMM26a, Lemma 8.4] (`Paper.Cited.HKMM26a_lem_8_4`): for each claim `∀ args, H₁ → … → Hₙ → C`, a
theorem `<name>_hyps : ∃ args, H₁ ∧ … ∧ Hₙ` with an explicit instance (the type of vertices is fixed to
a concrete type). Where the conclusion is itself a conjunction of implications, the antecedents of
these implications are witnessed as well.

The instances are paths and cycles of well-linked sets of any width `w ≥ 1` and length `ℓ`
(`PrelimBAux.lineD`, `PrelimBAux.linePath`, `PrelimBAux.lineCycle`): the clusters `S_i` have the vertices
`a_{i,j} = (i, false, j)` (the interface `A(S_i)`) and `b_{i,j} = (i, true, j)` (the interface `B(S_i)`),
`j < w`, and all arcs from `A(S_i)` to `B(S_i)`; the joining paths are the arcs `b_{i,j} a_{i+1,j}`; the
optional return arcs from `B(S_ℓ)` to `A(S_0)` make the path good. (This is `H(w,ℓ)` of `def:Hwl` with
identity bijections.)
-/

namespace Paper.Checks

open Paper.Defs

namespace PrelimBAux

variable {V : Type} [DecidableEq V]

/-! ## Decidability of the basic predicates on concrete lists (used by `decide`) -/

/-- `IsWalk` is decidable. -/
scoped instance decIsWalk (D : Digraph V) (W : List V) : Decidable (IsWalk D W) :=
  inferInstanceAs (Decidable (W ≠ [] ∧ (∀ v ∈ W, v ∈ D.verts) ∧
    W.IsChain (fun u v => (u, v) ∈ D.arcs)))

/-- `IsPath` is decidable. -/
scoped instance decIsPath (D : Digraph V) (W : List V) : Decidable (IsPath D W) :=
  inferInstanceAs (Decidable (IsWalk D W ∧ W.Nodup))

/-- `StartsAt` is decidable. -/
scoped instance decStartsAt (W : List V) (x : V) : Decidable (StartsAt W x) :=
  inferInstanceAs (Decidable (W.head? = some x))

/-- `EndsAt` is decidable. -/
scoped instance decEndsAt (W : List V) (x : V) : Decidable (EndsAt W x) :=
  inferInstanceAs (Decidable (W.getLast? = some x))

/-- `IsXYPath` is decidable. -/
scoped instance decIsXYPath (X Y : Finset V) (W : List V) : Decidable (IsXYPath X Y W) :=
  inferInstanceAs (Decidable ((∃ x ∈ X, StartsAt W x) ∧ ∃ y ∈ Y, EndsAt W y))

/-- A finite set of paths, any two distinct of which are disjoint, is a linkage. -/
theorem isLinkage_of_forall {D : Digraph V} {R : Finset (List V)} (h₁ : ∀ Q ∈ R, IsPath D Q)
    (h₂ : ∀ Q ∈ R, ∀ Q' ∈ R, Q ≠ Q' → Disjoint Q.toFinset Q'.toFinset) : IsLinkage D R :=
  ⟨h₁, fun Q hQ Q' hQ' hne => h₂ Q hQ Q' hQ' hne⟩

/-- `IsLinkage` is decidable. -/
scoped instance decIsLinkage (D : Digraph V) (R : Finset (List V)) : Decidable (IsLinkage D R) :=
  decidable_of_iff ((∀ Q ∈ R, IsPath D Q) ∧
      ∀ Q ∈ R, ∀ Q' ∈ R, Q ≠ Q' → Disjoint Q.toFinset Q'.toFinset)
    ⟨fun h => isLinkage_of_forall h.1 h.2, fun h => ⟨h.1, fun _ hQ _ hQ' hne => h.2 hQ hQ' hne⟩⟩

/-- `IsXYLinkage` is decidable. -/
scoped instance decIsXYLinkage (D : Digraph V) (X Y : Finset V) (R : Finset (List V)) :
    Decidable (IsXYLinkage D X Y R) :=
  inferInstanceAs (Decidable (IsLinkage D R ∧ ∀ Q ∈ R, IsXYPath X Y Q))

/-- `MeetsOnlyInEnds` is decidable. -/
scoped instance decMeetsOnlyInEnds (R : List V) (X : Finset V) : Decidable (MeetsOnlyInEnds R X) :=
  inferInstanceAs (Decidable (∀ v ∈ R, v ∈ X → StartsAt R v ∨ EndsAt R v))

/-- `IsSubgraph` is decidable. -/
scoped instance decIsSubgraph (F D : Digraph V) : Decidable (F.IsSubgraph D) :=
  inferInstanceAs (Decidable (F.verts ⊆ D.verts ∧ F.arcs ⊆ D.arcs))

/-- `VDisjoint` is decidable. -/
scoped instance decVDisjoint (F₁ F₂ : Digraph V) : Decidable (VDisjoint F₁ F₂) :=
  inferInstanceAs (Decidable (Disjoint F₁.verts F₂.verts))

/-- `InternallyDisjoint` is decidable. -/
scoped instance decInternallyDisjoint (Q : List V) (F : Digraph V) :
    Decidable (InternallyDisjoint Q F) :=
  inferInstanceAs (Decidable (Disjoint (innerVerts Q) F.verts))

/-- `Precedes` is decidable (the indices are bounded by the length of the list). -/
scoped instance decPrecedes (Q : List V) (u v : V) : Decidable (Precedes Q u v) :=
  decidable_of_iff (u ≠ v ∧ ∃ i < Q.length, ∃ j < Q.length, i < j ∧ Q[i]? = some u ∧ Q[j]? = some v)
    (by
      constructor
      · rintro ⟨h, i, -, j, -, hij, hi, hj⟩
        exact ⟨h, i, j, hij, hi, hj⟩
      · rintro ⟨h, i, j, hij, hi, hj⟩
        refine ⟨h, i, ?_, j, ?_, hij, hi, hj⟩
        · exact (List.getElem?_eq_some_iff.1 hi).1
        · exact (List.getElem?_eq_some_iff.1 hj).1)

/-! ## Small general facts -/

omit [DecidableEq V] in
/-- A single arc is a path. -/
theorem isPath_pair {D : Digraph V} {x y : V} (h : (x, y) ∈ D.arcs) : IsPath D [x, y] := by
  have h₁ := D.arcs_sub _ h
  have h₂ := D.loopless _ h
  refine ⟨⟨by simp, ?_, ?_⟩, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    exacts [h₁.1, h₁.2]
  · simpa using h
  · simpa using h₂

/-- A path with two vertices has no inner vertex. -/
theorem innerVerts_pair (x y : V) : innerVerts [x, y] = ∅ := by
  simp [innerVerts]

/-- Well-linkedness in a "complete bipartite" situation: if `A` and `B` are disjoint and `D` has all
arcs from `A` to `B`, then `A` is well-linked to `B` in `D` (pair the vertices of two subsets of the same
size by a bijection and use the arcs between them). -/
theorem wellLinkedTo_of_complete {D : Digraph V} {A B : Finset V} (hAB : Disjoint A B)
    (harc : ∀ a ∈ A, ∀ b ∈ B, (a, b) ∈ D.arcs) : WellLinkedTo D A B := by
  intro X' hX' Y' hY' hc
  let e := Finset.equivOfCardEq hc
  have hinj : Function.Injective (fun x : X' => [x.1, (e x).1]) := by
    intro x y h
    exact Subtype.ext (List.cons.inj h).1
  refine ⟨X'.attach.image (fun x => [x.1, (e x).1]), ⟨isLinkage_of_forall ?_ ?_, ?_⟩, ?_⟩
  · intro Q hQ
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hQ
    exact isPath_pair (harc _ (hX' x.2) _ (hY' (e x).2))
  · intro Q hQ Q' hQ' hne
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 hQ'
    have hxx : x ≠ x' := fun h => hne (h ▸ rfl)
    have hxx1 : x.1 ≠ x'.1 := fun h => hxx (Subtype.ext h)
    have hee : (e x).1 ≠ (e x').1 := fun h => hxx (e.injective (Subtype.ext h))
    have hab : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h =>
      Finset.disjoint_left.1 hAB ha (h ▸ hb)
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.mem_singleton] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with h | h
    · exact hxx1 h
    · exact hab _ (hX' x.2) _ (hY' (e x').2) h
    · exact hab _ (hX' x'.2) _ (hY' (e x).2) h.symm
    · exact hee h
  · intro Q hQ
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨⟨x.1, x.2, rfl⟩, ⟨(e x).1, (e x).2, rfl⟩⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]

/-- If `D` has arcs in both directions between any two distinct vertices of `X`, then `X` is a linked
set in `D`. -/
theorem isLinkedSet_of_complete {D : Digraph V} {X : Finset V}
    (h : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (x, y) ∈ D.arcs) : IsLinkedSet D X := by
  intro X₁ h₁ X₂ h₂ hd hc
  refine wellLinkedTo_of_complete hd (fun a ha b hb => h a (h₁ ha) b (h₂ hb) ?_) X₁ subset_rfl X₂
    subset_rfl hc
  rintro rfl
  exact Finset.disjoint_left.1 hd ha hb

/-! ## Paths and cycles of well-linked sets of any width and length -/

/-- The vertex type of the instances: `(i, false, j)` is `a_{i,j}`, `(i, true, j)` is `b_{i,j}`. -/
abbrev LV := ℕ × Bool × ℕ

/-- `A(S_i) = {a_{i,j} | j < w}`. -/
def lineA (w i : ℕ) : Finset LV := (Finset.range w).image (fun j => (i, false, j))

/-- `B(S_i) = {b_{i,j} | j < w}`. -/
def lineB (w i : ℕ) : Finset LV := (Finset.range w).image (fun j => (i, true, j))

/-- The arcs of the instance: all arcs `a_{i,j} b_{i,j'}` (`i ≤ ℓ`), the joining arcs
`b_{i,j} a_{i+1,j}` (`i < ℓ`), and, if `g`, all return arcs `b_{ℓ,j} a_{0,j'}`. -/
def lineArcs (w ℓ : ℕ) (g : Bool) : Finset (LV × LV) :=
  ((Finset.range (ℓ + 1)) ×ˢ (Finset.range w ×ˢ Finset.range w)).image
      (fun t => ((t.1, false, t.2.1), (t.1, true, t.2.2))) ∪
  ((Finset.range ℓ) ×ˢ Finset.range w).image (fun t => ((t.1, true, t.2), (t.1 + 1, false, t.2))) ∪
  (if g then (Finset.range w ×ˢ Finset.range w).image (fun t => ((ℓ, true, t.1), (0, false, t.2)))
    else ∅)

/-- The host digraph of the instances (see `lineArcs`); its vertices are `a_{i,j}`, `b_{i,j}` for
`i ≤ ℓ`, `j < w`. -/
def lineD (w ℓ : ℕ) (g : Bool) : Digraph LV where
  verts := (Finset.range (ℓ + 1)) ×ˢ (Finset.univ ×ˢ Finset.range w)
  arcs := lineArcs w ℓ g
  arcs_sub := by
    intro e he
    simp only [lineArcs, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, true_and] at he ⊢
    rcases he with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | he
    · exact ⟨⟨ht.1, ht.2.1⟩, ⟨ht.1, ht.2.2⟩⟩
    · exact ⟨⟨by simp only; omega, ht.2⟩, ⟨by simp only; omega, ht.2⟩⟩
    · split_ifs at he
      · simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range] at he
        obtain ⟨t, ht, rfl⟩ := he
        exact ⟨⟨by simp only; omega, ht.1⟩, ⟨by simp only; omega, ht.2⟩⟩
      · simp at he
  loopless := by
    intro e he
    simp only [lineArcs, Finset.mem_union, Finset.mem_image] at he
    rcases he with (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩) | he
    · simp
    · simp
    · split_ifs at he
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 he
        simp
      · simp at he

/-- The joining linkage `𝓟_i = {b_{i,j} a_{i+1,j} | j < w}`. -/
def lineJoin (w i : ℕ) : Finset (List LV) :=
  (Finset.range w).image (fun j => [(i, true, j), (i + 1, false, j)])

/-- The return linkage `{b_{i,j} a_{0,j} | j < w}` (used with `i = ℓ`). -/
def lineRet (w i : ℕ) : Finset (List LV) :=
  (Finset.range w).image (fun j => [(i, true, j), (0, false, j)])

/-- The cluster `S_i`: the subgraph of `lineD w ℓ g` induced by `A(S_i) ∪ B(S_i)`. -/
def lineS (w ℓ : ℕ) (g : Bool) (i : ℕ) : Digraph LV := (lineD w ℓ g).induce (lineA w i ∪ lineB w i)

/-- The path of well-linked sets of width `w` and length `ℓ` in `lineD w ℓ g`. -/
def linePath (w ℓ : ℕ) (g : Bool) : WLData LV where
  S := lineS w ℓ g
  A := lineA w
  B := lineB w
  P := lineJoin w

/-- The cycle of well-linked sets of width `w` and length `ℓ ≥ 1` in `lineD w (ℓ-1) true`: the path
`linePath w (ℓ-1) true` with the return linkage `𝓟_{ℓ-1} = {b_{ℓ-1,j} a_{0,j}}`. -/
def lineCycle (w ℓ : ℕ) : WLData LV where
  S := lineS w (ℓ - 1) true
  A := lineA w
  B := lineB w
  P i := if i = ℓ - 1 then lineRet w i else lineJoin w i

theorem mem_lineA {w i a c : ℕ} {b : Bool} : (a, b, c) ∈ lineA w i ↔ a = i ∧ b = false ∧ c < w := by
  simp only [lineA, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, hj⟩
  · rintro ⟨rfl, rfl, hc⟩
    exact ⟨c, hc, rfl, rfl, rfl⟩

theorem mem_lineB {w i a c : ℕ} {b : Bool} : (a, b, c) ∈ lineB w i ↔ a = i ∧ b = true ∧ c < w := by
  simp only [lineB, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, hj⟩
  · rintro ⟨rfl, rfl, hc⟩
    exact ⟨c, hc, rfl, rfl, rfl⟩

theorem mem_lineD_verts {w ℓ a c : ℕ} {g b : Bool} :
    (a, b, c) ∈ (lineD w ℓ g).verts ↔ a ≤ ℓ ∧ c < w := by
  simp only [lineD, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and]
  omega

theorem lineD_arc_cluster {w ℓ i j j' : ℕ} {g : Bool} (hi : i ≤ ℓ) (hj : j < w) (hj' : j' < w) :
    ((i, false, j), (i, true, j')) ∈ (lineD w ℓ g).arcs := by
  simp only [lineD, lineArcs, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_range]
  exact Or.inl (Or.inl ⟨(i, j, j'), ⟨by omega, hj, hj'⟩, rfl⟩)

theorem lineD_arc_join {w ℓ i j : ℕ} {g : Bool} (hi : i < ℓ) (hj : j < w) :
    ((i, true, j), (i + 1, false, j)) ∈ (lineD w ℓ g).arcs := by
  simp only [lineD, lineArcs, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_range]
  exact Or.inl (Or.inr ⟨(i, j), ⟨hi, hj⟩, rfl⟩)

theorem lineD_arc_ret {w ℓ j j' : ℕ} (hj : j < w) (hj' : j' < w) :
    ((ℓ, true, j), (0, false, j')) ∈ (lineD w ℓ true).arcs := by
  simp only [lineD, lineArcs, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, ite_true]
  exact Or.inr ⟨(j, j'), ⟨hj, hj'⟩, rfl⟩

theorem mem_lineS_verts {w ℓ i a c : ℕ} {g b : Bool} :
    (a, b, c) ∈ (lineS w ℓ g i).verts ↔ a = i ∧ i ≤ ℓ ∧ c < w := by
  simp only [lineS, Paper.Lib.Digraph.induce_verts, Finset.mem_inter, Finset.mem_union, mem_lineA,
    mem_lineB, mem_lineD_verts]
  cases b <;> simp <;> omega

theorem lineA_card (w i : ℕ) : (lineA w i).card = w := by
  rw [lineA, Finset.card_image_of_injective _ (fun x y h => by simpa using h), Finset.card_range]

theorem lineB_card (w i : ℕ) : (lineB w i).card = w := by
  rw [lineB, Finset.card_image_of_injective _ (fun x y h => by simpa using h), Finset.card_range]

theorem lineAB_disjoint (w i i' : ℕ) : Disjoint (lineA w i) (lineB w i') := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b, c⟩ h h'
  rw [mem_lineA] at h
  rw [mem_lineB] at h'
  rw [h.2.1] at h'
  exact Bool.false_ne_true h'.2.1

theorem lineS_wellLinked {w ℓ i : ℕ} {g : Bool} (hi : i ≤ ℓ) :
    WellLinkedTo (lineS w ℓ g i) (lineA w i) (lineB w i) := by
  apply wellLinkedTo_of_complete (lineAB_disjoint w i i)
  rintro ⟨a, b, c⟩ ha ⟨a', b', c'⟩ hb
  rw [mem_lineA] at ha
  rw [mem_lineB] at hb
  obtain ⟨rfl, rfl, hc⟩ := ha
  obtain ⟨rfl, rfl, hc'⟩ := hb
  rw [lineS, Paper.Lib.Digraph.mem_induce_arcs]
  refine ⟨lineD_arc_cluster hi hc hc', ?_, ?_⟩
  · exact Finset.mem_union_left _ (mem_lineA.2 ⟨rfl, rfl, hc⟩)
  · exact Finset.mem_union_right _ (mem_lineB.2 ⟨rfl, rfl, hc'⟩)

theorem lineJoin_card (w i : ℕ) : (lineJoin w i).card = w := by
  rw [lineJoin, Finset.card_image_of_injective _ (fun x y h => by simpa using h), Finset.card_range]

theorem lineRet_card (w i : ℕ) : (lineRet w i).card = w := by
  rw [lineRet, Finset.card_image_of_injective _ (fun x y h => by simpa using h), Finset.card_range]

/-- A linkage of single arcs `[(i, true, j), (i', false, j)]`, `j < w`, all of which are arcs of `D`,
is a `B(S_i)`-`A(S_{i'})`-linkage of `D`. -/
theorem isXYLinkage_pairs {D : Digraph LV} {w i i' : ℕ}
    (harc : ∀ j, j < w → ((i, true, j), (i', false, j)) ∈ D.arcs) :
    IsXYLinkage D (lineB w i) (lineA w i')
      ((Finset.range w).image (fun j => [(i, true, j), (i', false, j)])) := by
  refine ⟨isLinkage_of_forall ?_ ?_, ?_⟩
  · intro Q hQ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hQ
    exact isPath_pair (harc j (Finset.mem_range.1 hj))
  · intro Q hQ Q' hQ' hne
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hQ'
    have hjj : j ≠ j' := fun h => hne (h ▸ rfl)
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.mem_singleton] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with h | h <;> simp_all
  · intro Q hQ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hQ
    have hj' := Finset.mem_range.1 hj
    exact ⟨⟨_, mem_lineB.2 ⟨rfl, rfl, hj'⟩, rfl⟩, ⟨_, mem_lineA.2 ⟨rfl, rfl, hj'⟩, rfl⟩⟩

/-- The data `p` with the clusters, interfaces and joining linkages of `linePath w ℓ g`, on the indices
`a, …, b` with `a ≤ b ≤ ℓ`, form a path of well-linked sets of width `w ≥ 1` (clusters `S_a, …, S_b`) in
`lineD w ℓ g`. -/
theorem isWLPath_line_range {w ℓ a b : ℕ} {g : Bool} (p : WLData LV) (hw : 1 ≤ w) (hab : a ≤ b)
    (hb : b ≤ ℓ)
    (hS : ∀ i, p.S i = lineS w ℓ g i) (hA : ∀ i, p.A i = lineA w i) (hB : ∀ i, p.B i = lineB w i)
    (hP : ∀ i, i < b → p.P i = lineJoin w i) : IsWLPath (lineD w ℓ g) p w a b := by
  refine ⟨hw, hab, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _ _
    rw [hS]
    exact Paper.Lib.induce_isSubgraph _ _
  · intro i j _ _ _ _ hij
    rw [hS, hS, VDisjoint, Finset.disjoint_left]
    rintro ⟨a, b, c⟩ h1 h2
    rw [mem_lineS_verts] at h1 h2
    exact hij (h1.1.symm.trans h2.1)
  · intro i _ hi'
    have hi : i ≤ ℓ := le_trans hi' hb
    rw [hS, hA, hB]
    refine ⟨?_, ?_, lineAB_disjoint w i i, lineA_card w i, lineB_card w i, lineS_wellLinked hi⟩
    · rintro ⟨a, b, c⟩ h
      rw [mem_lineA] at h
      exact mem_lineS_verts.2 ⟨h.1, hi, h.2.2⟩
    · rintro ⟨a, b, c⟩ h
      rw [mem_lineB] at h
      exact mem_lineS_verts.2 ⟨h.1, hi, h.2.2⟩
  · intro i j _ hi _ hj hij
    rw [hP i hi, hP j hj, Finset.disjoint_left]
    intro v hv hv'
    rw [Paper.Lib.mem_linkVerts] at hv hv'
    obtain ⟨Q, hQ, hvQ⟩ := hv
    obtain ⟨Q', hQ', hvQ'⟩ := hv'
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hQ'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvQ hvQ'
    rcases hvQ with rfl | rfl <;> rcases hvQ' with h | h <;> simp_all
  · intro i _ hi'
    have hi : i < ℓ := lt_of_lt_of_le hi' hb
    rw [hP i hi', hB, hA]
    refine ⟨isXYLinkage_pairs (fun j hj => lineD_arc_join hi hj), lineJoin_card w i, ?_⟩
    intro Q hQ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ
    refine ⟨?_, ?_, ?_⟩
    · rw [InternallyDisjoint, innerVerts_pair]
      exact Finset.disjoint_empty_left _
    · rw [InternallyDisjoint, innerVerts_pair]
      exact Finset.disjoint_empty_left _
    · intro h _ _ hhi hhi1
      rw [hS, Finset.disjoint_left]
      rintro ⟨a, b, c⟩ hv hv'
      rw [mem_lineS_verts] at hv'
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq] at hv
      omega

/-- The case `a = 0`, `b = ℓ` of `isWLPath_line_range`. -/
theorem isWLPath_line {w ℓ : ℕ} {g : Bool} (p : WLData LV) (hw : 1 ≤ w)
    (hS : ∀ i, p.S i = lineS w ℓ g i) (hA : ∀ i, p.A i = lineA w i) (hB : ∀ i, p.B i = lineB w i)
    (hP : ∀ i, i < ℓ → p.P i = lineJoin w i) : IsWLPath (lineD w ℓ g) p w 0 ℓ :=
  isWLPath_line_range p hw (Nat.zero_le _) le_rfl hS hA hB hP

/-- `linePath w ℓ g`, on the indices `a ≤ b ≤ ℓ`, is a path of well-linked sets of width `w` in
`lineD w ℓ g`. -/
theorem linePath_isWLPath_range {w ℓ a b : ℕ} {g : Bool} (hw : 1 ≤ w) (hab : a ≤ b) (hb : b ≤ ℓ) :
    IsWLPath (lineD w ℓ g) (linePath w ℓ g) w a b :=
  isWLPath_line_range _ hw hab hb (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

/-- `linePath w ℓ g` is a path of well-linked sets of width `w` and length `ℓ` in `lineD w ℓ g`. -/
theorem linePath_isWLPath {w ℓ : ℕ} {g : Bool} (hw : 1 ≤ w) :
    IsWLPath (lineD w ℓ g) (linePath w ℓ g) w 0 ℓ :=
  isWLPath_line _ hw (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

/-- With the return arcs, `linePath w ℓ true` is good. -/
theorem linePath_isGood {w ℓ : ℕ} (hw : 1 ≤ w) :
    IsGoodWLPath (lineD w ℓ true) (linePath w ℓ true) w 0 ℓ := by
  refine ⟨linePath_isWLPath hw, ?_⟩
  apply wellLinkedTo_of_complete
  · rw [disjoint_comm]; exact lineAB_disjoint w 0 ℓ
  · rintro ⟨a, b, c⟩ ha ⟨a', b', c'⟩ hb
    simp only [linePath] at ha hb
    rw [mem_lineB] at ha
    rw [mem_lineA] at hb
    obtain ⟨rfl, rfl, hc⟩ := ha
    obtain ⟨rfl, rfl, hc'⟩ := hb
    exact lineD_arc_ret hc hc'

/-- `lineCycle w ℓ` is a cycle of well-linked sets of width `w ≥ 1` and length `ℓ ≥ 1` in
`lineD w (ℓ-1) true`. -/
theorem lineCycle_isWLCycle {w ℓ : ℕ} (hw : 1 ≤ w) (hℓ : 1 ≤ ℓ) :
    IsWLCycle (lineD w (ℓ - 1) true) (lineCycle w ℓ) w ℓ := by
  refine ⟨hℓ, ?_, ?_, ?_, ?_⟩
  · exact isWLPath_line _ hw (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun i hi => by simp [lineCycle, Nat.ne_of_lt hi])
  · simp only [lineCycle, ite_true]
    exact isXYLinkage_pairs (fun j hj => lineD_arc_ret hj hj)
  · simp only [lineCycle, ite_true]
    exact lineRet_card w _
  · intro R hR v hv _
    simp only [lineCycle, ite_true] at hR
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

end PrelimBAux

end Paper.Checks

namespace Paper.Checks

open Paper.Defs PrelimBAux
open scoped PrelimBAux

/-! ## The setups of `lem:s3-parts` (iii) used below -/

namespace PrelimBAux

/-- `lem:s3-parts` (iii) on `linePath 1 1 false` (clusters `S_0, S_1`, width `1`), with `m = 2`,
`s = 1`, the intervals `[0,0]` and `[1,1]`, `𝓛_1 = {a_{0,0} b_{0,0}}`, `𝓜_1 = 𝓟_0`,
`𝓛_2 = {a_{1,0} b_{1,0}}`. -/
def s3α : ℕ → ℕ := fun μ => μ - 1

/-- See `s3α`. -/
def s3L : ℕ → Finset (List LV) := fun μ =>
  if μ = 1 then {[(0, false, 0), (0, true, 0)]} else {[(1, false, 0), (1, true, 0)]}

/-- See `s3α`. -/
def s3M : ℕ → Finset (List LV) := fun _ => lineJoin 1 0

/-- The pieces `L_1, M_1, L_2` of the path `Q = L_1 · M_1 · L_2` (see `s3α`). -/
def s3piece : ℕ → List LV := fun c =>
  if c = 1 then [(0, false, 0), (0, true, 0)]
  else if c = 2 then [(0, true, 0), (1, false, 0)] else [(1, false, 0), (1, true, 0)]

set_option maxRecDepth 100000 in
theorem s3_setup : IsPartsConcatSetup (linePath 1 1 false) 0 1 2 1 s3α s3α s3L s3M := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro μ h1 h2; interval_cases μ <;> decide
  · intro μ h1 h2; interval_cases μ; decide
  · intro μ h1 h2; interval_cases μ <;> decide
  · intro μ h1 h2; interval_cases μ; decide

theorem s3_pieces : IsAltPieces s3L s3M 2 s3piece := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ h1 h2; interval_cases μ <;> decide
  · intro μ h1 h2; interval_cases μ; decide
  · intro c h1 h2
    interval_cases c
    · exact ⟨(0, true, 0), rfl, rfl⟩
    · exact ⟨(1, false, 0), rfl, rfl⟩

/-- `fig:parts-concat`: width `3`, clusters `S_0, …, S_4`, `m = 3` intervals `[0,1]`, `[2,2]`, `[3,4]`,
`s = 2`. -/
def figα : ℕ → ℕ := fun μ => if μ = 1 then 0 else if μ = 2 then 2 else 3

/-- See `figα`. -/
def figβ : ℕ → ℕ := fun μ => if μ = 1 then 1 else if μ = 2 then 2 else 4

/-- The linkages `𝓛_1 ⊆ D_{0,1}`, `𝓛_2 ⊆ D_{2,2}` (crossing), `𝓛_3 ⊆ D_{3,4}`, of order `2`. -/
def figL : ℕ → Finset (List LV) := fun μ =>
  if μ = 1 then {[(0, false, 0), (0, true, 0), (1, false, 0), (1, true, 0)],
                 [(0, false, 1), (0, true, 1), (1, false, 1), (1, true, 1)]}
  else if μ = 2 then {[(2, false, 0), (2, true, 1)], [(2, false, 1), (2, true, 0)]}
  else {[(3, false, 1), (3, true, 0), (4, false, 0), (4, true, 0)],
        [(3, false, 0), (3, true, 1), (4, false, 1), (4, true, 1)]}

/-- The sublinkages `𝓜_1 ⊆ 𝓟_1` and `𝓜_2 ⊆ 𝓟_2` of order `2`. -/
def figM : ℕ → Finset (List LV) := fun μ =>
  if μ = 1 then {[(1, true, 0), (2, false, 0)], [(1, true, 1), (2, false, 1)]}
  else {[(2, true, 0), (3, false, 0)], [(2, true, 1), (3, false, 1)]}

/-- The pieces of one path `Q = L_1 · M_1 · L_2 · M_2 · L_3` of the concatenation. -/
def figPiece : ℕ → List LV := fun c =>
  if c = 1 then [(0, false, 0), (0, true, 0), (1, false, 0), (1, true, 0)]
  else if c = 2 then [(1, true, 0), (2, false, 0)]
  else if c = 3 then [(2, false, 0), (2, true, 1)]
  else if c = 4 then [(2, true, 1), (3, false, 1)]
  else [(3, false, 1), (3, true, 0), (4, false, 0), (4, true, 0)]

set_option maxRecDepth 100000 in
theorem fig_setup : IsPartsConcatSetup (linePath 3 4 false) 0 4 3 2 figα figβ figL figM := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro μ h1 h2; interval_cases μ <;> decide
  · intro μ h1 h2; interval_cases μ <;> decide
  · intro μ h1 h2; interval_cases μ <;> decide
  · intro μ h1 h2; interval_cases μ <;> decide

theorem fig_pieces : IsAltPieces figL figM 3 figPiece := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ h1 h2; interval_cases μ <;> decide
  · intro μ h1 h2; interval_cases μ <;> decide
  · intro c h1 h2
    interval_cases c
    · exact ⟨(1, true, 0), rfl, rfl⟩
    · exact ⟨(2, false, 0), rfl, rfl⟩
    · exact ⟨(2, true, 1), rfl, rfl⟩
    · exact ⟨(3, false, 1), rfl, rfl⟩

end PrelimBAux

end Paper.Checks

namespace Paper.Checks

open Paper.Defs PrelimBAux
open scoped PrelimBAux

/-! ## Non-vacuity witnesses: Section 3.3

`sec_prelim_wl.linked_not_self_wl` is an existential claim and has no hypotheses. -/

/-- Hypotheses of `obs_linked.i`, with the antecedents of its two implications: the cluster `S_0` of
width `1` (the arc `a_{0,0} b_{0,0}`), `X = A(S_0)`, `Y = B(S_0)`. -/
theorem obs_linked_i_hyps : ∃ (F : Digraph LV) (X Y : Finset LV), X ⊆ F.verts ∧ Y ⊆ F.verts ∧
    WellLinkedTo F X Y ∧ IsLinkedSet F X :=
  ⟨lineS 1 0 false 0, lineA 1 0, lineB 1 0, by decide, by decide, lineS_wellLinked le_rfl,
    isLinkedSet_of_complete (by decide)⟩

/-- Hypotheses of `obs_linked.ii`, with the antecedents of its two implications: `F` is the cluster
`S_0` of the good path of width `1` and length `1` and `F'` is the host digraph (a directed `4`-cycle). -/
theorem obs_linked_ii_hyps : ∃ (F F' : Digraph LV) (X Y : Finset LV), F.IsSubgraph F' ∧
    X ⊆ F.verts ∧ Y ⊆ F.verts ∧ WellLinkedTo F X Y ∧ IsLinkedSet F X :=
  ⟨lineS 1 1 true 0, lineD 1 1 true, lineA 1 0, lineB 1 0, Paper.Lib.induce_isSubgraph _ _,
    by decide, by decide, lineS_wellLinked (by decide), isLinkedSet_of_complete (by decide)⟩

/-- Hypotheses of `obs_linked.iii`, with the antecedents of both directions of the equivalence: in the
bidirected `2`-cycle `a_{0,0} ⇄ b_{0,0}`, `X = A(S_0)` is well-linked to `Y = B(S_0)` and `Y` is
well-linked to `X` in the reverse. -/
theorem obs_linked_iii_hyps : ∃ (F : Digraph LV) (X Y : Finset LV), X ⊆ F.verts ∧ Y ⊆ F.verts ∧
    WellLinkedTo F X Y ∧ WellLinkedTo F.rev Y X :=
  ⟨lineD 1 0 true, lineA 1 0, lineB 1 0, by decide, by decide,
    wellLinkedTo_of_complete (lineAB_disjoint 1 0 0) (by decide),
    wellLinkedTo_of_complete (lineAB_disjoint 1 0 0).symm (by decide)⟩

/-- `sec_prelim_wl.index_shift` has no hypotheses; the left-hand sides of its first two equivalences
hold for small instances: a path whose clusters are numbered `S_1, S_2` (indices not starting at `0`),
and a good path with clusters `S_0, S_1, S_2`. -/
theorem sec_prelim_wl_index_shift_lhs :
    IsWLPath (lineD 1 2 false) (linePath 1 2 false) 1 1 2 ∧
    IsGoodWLPath (lineD 1 2 true) (linePath 1 2 true) 1 0 2 :=
  ⟨linePath_isWLPath_range le_rfl (by decide) le_rfl, linePath_isGood le_rfl⟩

/-- Hypotheses of `obs_wl_basic.i`, with the antecedent of its second part: the clusters of the path
of width `1` with clusters `S_1, S_2` (indices not starting at `0`), `i = 1`, and the joining arc
`R = b_{1,0} a_{2,0}`. -/
theorem obs_wl_basic_i_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b : ℕ),
    IsWLClusters D p w a b ∧ ∃ i, a ≤ i ∧ i < b ∧ ∃ R, IsPath D R ∧
      IsXYPath (p.B i) (p.A (i + 1)) R ∧ MeetsOnlyInEnds R (clusterVerts p a b) := by
  have h := linePath_isWLPath_range (w := 1) (ℓ := 2) (g := false) le_rfl (by decide : 1 ≤ 2) le_rfl
  refine ⟨lineD 1 2 false, linePath 1 2 false, 1, 1, 2, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
    1, le_rfl, by decide, [(1, true, 0), (2, false, 0)],
    isPath_pair (lineD_arc_join (by decide) (by decide)), by decide, by decide⟩

/-- Hypotheses of `obs_wl_basic.i_particular`. -/
theorem obs_wl_basic_i_particular_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b : ℕ),
    IsWLPath D p w a b ∧ ∃ i, a ≤ i ∧ i < b ∧ ∃ R, R ∈ p.P i :=
  ⟨lineD 2 2 false, linePath 2 2 false, 2, 0, 2, linePath_isWLPath_range (by decide) (by decide)
    le_rfl, 1, by decide, by decide, [(1, true, 0), (2, false, 0)], by decide⟩

/-- Hypotheses of `obs_wl_basic.ii` (a proper subrange `[1,2]` of `[0,2]`). -/
theorem obs_wl_basic_ii_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b : ℕ),
    IsWLPath D p w a b ∧ ∃ i j, a ≤ i ∧ i ≤ j ∧ j ≤ b :=
  ⟨lineD 1 2 false, linePath 1 2 false, 1, 0, 2, linePath_isWLPath le_rfl, 1, 2, by decide,
    by decide, le_rfl⟩

set_option maxRecDepth 100000 in
/-- Hypotheses of `obs_wl_basic.iii`, with the antecedents of its three implications (here `F = D`, the
host of the good path of width `1` and length `1`). -/
theorem obs_wl_basic_iii_hyps : ∃ (D F : Digraph LV) (p : WLData LV) (w a b : ℕ), F.IsSubgraph D ∧
    IsWLPath F p w a b ∧ IsWLPath D p w a b ∧ (p.part a b).IsSubgraph F ∧ IsGoodWLPath F p w a b :=
  ⟨lineD 1 1 true, lineD 1 1 true, linePath 1 1 true, 1, 0, 1, ⟨subset_rfl, subset_rfl⟩,
    linePath_isWLPath le_rfl, linePath_isWLPath le_rfl, by decide, linePath_isGood le_rfl⟩

/-- The consistent restriction to width `1` of the good path `linePath 2 1 true` of width `2`: the same
clusters, the interfaces and linkages of width `1`. -/
def PrelimBAux.restrict21 : WLData LV := ⟨(linePath 2 1 true).S, lineA 1, lineB 1, lineJoin 1⟩

set_option maxRecDepth 100000 in
theorem PrelimBAux.restrict21_isConsistentRestriction :
    IsConsistentRestriction (linePath 2 1 true) restrict21 2 1 0 1 := by
  refine ⟨le_rfl, by decide, fun _ _ _ => rfl, by decide, by decide, by decide, by decide, ?_⟩
  intro i _ hi
  interval_cases i
  decide

/-- Hypotheses of `rem_restrict`, with the antecedent of its last implication: a good path of width
`2` and its consistent restriction `restrict21` to width `1`. -/
theorem rem_restrict_hyps : ∃ (D : Digraph LV) (p q : WLData LV) (w w' a b : ℕ),
    IsWLPath D p w a b ∧ IsConsistentRestriction p q w w' a b ∧ IsGoodWLPath D p w a b :=
  ⟨lineD 2 1 true, linePath 2 1 true, restrict21, 2, 1, 0, 1, linePath_isWLPath (by decide),
    restrict21_isConsistentRestriction, linePath_isGood (by decide)⟩

/-- Hypotheses of `rem_restrict.exists` (`w = 2`, `w' = 1`). -/
theorem rem_restrict_exists_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w w' a b : ℕ),
    IsWLPath D p w a b ∧ 1 ≤ w' ∧ w' ≤ w :=
  ⟨lineD 2 1 true, linePath 2 1 true, 2, 1, 0, 1, linePath_isWLPath (by decide), le_rfl, by decide⟩

/-- Hypotheses of `lem_reverse` (the path is moreover good, so both sides of the equivalence of its
last part are satisfiable). -/
theorem lem_reverse_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b : ℕ),
    IsWLPath D p w a b ∧ IsGoodWLPath D p w a b :=
  ⟨lineD 2 1 true, linePath 2 1 true, 2, 0, 1, linePath_isWLPath (by decide),
    linePath_isGood (by decide)⟩

/-- Hypotheses of `rem_restrict.step_disjoint`: a path of width `2` and its consistent restriction
`restrict21` to width `1`. -/
theorem rem_restrict_step_disjoint_hyps : ∃ (D : Digraph LV) (p q : WLData LV) (w w' a b : ℕ),
    IsWLPath D p w a b ∧ IsConsistentRestriction p q w w' a b :=
  ⟨lineD 2 1 true, linePath 2 1 true, restrict21, 2, 1, 0, 1, linePath_isWLPath (by decide),
    restrict21_isConsistentRestriction⟩

/-- Hypotheses of `lem_reverse.step_disjoint` (width `2`, clusters `S_0, S_1`). -/
theorem lem_reverse_step_disjoint_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b : ℕ),
    IsWLPath D p w a b :=
  ⟨lineD 2 1 true, linePath 2 1 true, 2, 0, 1, linePath_isWLPath (by decide)⟩

/-- A cycle of well-linked sets of width `1` and length `3` (used for `rem:cycle`: with `ℓ = 3` every
range of indices in its statements is non-empty). -/
theorem PrelimBAux.cycle13 : IsWLCycle (lineD 1 2 true) (lineCycle 1 3) 1 3 :=
  lineCycle_isWLCycle le_rfl (by decide)

/-- Hypotheses of the two parts of `sec_prelim_wl.cluster_count`: a path of well-linked sets of width
`2` with clusters `S_1, S_2` (inside `linePath 2 3`, so `a = 1 > 0`), and a cycle of well-linked sets of
width `1` and length `3`. -/
theorem sec_prelim_wl_cluster_count_hyps :
    (∃ (D : Digraph LV) (p : WLData LV) (w a b : ℕ), IsWLPath D p w a b) ∧
    ∃ (D : Digraph LV) (p : WLData LV) (w ℓ : ℕ), IsWLCycle D p w ℓ :=
  ⟨⟨lineD 2 3 false, linePath 2 3 false, 2, 1, 2,
      linePath_isWLPath_range (by decide) (by decide) (by decide)⟩,
    ⟨_, _, 1, 3, cycle13⟩⟩

/-- Evaluation of `sec_prelim_wl.cluster_count` on the instances: the clusters `S_1, S_2` of
`linePath 2 3` are two distinct subgraphs (`S_1 ≠ S_2`, as their vertex sets differ). -/
theorem prelimWL_eval_cluster_distinct :
    (linePath 2 3 false).S 1 ≠ (linePath 2 3 false).S 2 := by
  intro h
  have := congrArg Digraph.verts h
  have h1 : ((1, false, 0) : LV) ∈ ((linePath 2 3 false).S 1).verts := by decide
  rw [this] at h1
  revert h1
  decide

/-- Hypotheses of `rem_cycle`, with a cluster `S_h` other than `S_i`, `S_{i+1 mod ℓ}` and a path of `𝓟_i`
(`ℓ = 3`, `i = 2`: the return linkage, `h = 1`). -/
theorem rem_cycle_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w ℓ : ℕ), IsWLCycle D p w ℓ ∧
    ∃ i h, i < ℓ ∧ h < ℓ ∧ h ≠ i ∧ h ≠ (i + 1) % ℓ ∧ ∃ Q, Q ∈ p.P i :=
  ⟨_, _, 1, 3, cycle13, 2, 1, by decide, by decide, by decide, by decide,
    [(2, true, 0), (0, false, 0)], by decide⟩

/-- Hypotheses of `rem_cycle.step_path_linkages`, with two different indices `i, j < ℓ - 1`. -/
theorem rem_cycle_step_path_linkages_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w ℓ : ℕ),
    IsWLCycle D p w ℓ ∧ ∃ i j, i < ℓ - 1 ∧ j < ℓ - 1 ∧ i ≠ j :=
  ⟨_, _, 1, 3, cycle13, 0, 1, by decide, by decide, by decide⟩

/-- Hypotheses of `rem_cycle.step_return_meets`, with a vertex of a return path in a cluster. -/
theorem rem_cycle_step_return_meets_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w ℓ : ℕ),
    IsWLCycle D p w ℓ ∧ ∃ R ∈ p.P (ℓ - 1), ∃ v ∈ R, v ∈ clusterVerts p 0 (ℓ - 1) :=
  ⟨_, _, 1, 3, cycle13, [(2, true, 0), (0, false, 0)], by decide, (2, true, 0), by decide,
    by decide⟩

/-- Hypotheses of `rem_cycle.step_interfaces`, with two different indices. -/
theorem rem_cycle_step_interfaces_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b : ℕ),
    IsWLPath D p w a b ∧ ∃ i j, a ≤ i ∧ i ≤ b ∧ a ≤ j ∧ j ≤ b ∧ i ≠ j :=
  ⟨lineD 2 1 false, linePath 2 1 false, 2, 0, 1, linePath_isWLPath (by decide), 0, 1, le_rfl,
    by decide, by decide, le_rfl, by decide⟩

/-- Hypotheses of `rem_cycle.step_ends_off_paths`. -/
theorem rem_cycle_step_ends_off_paths_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w ℓ : ℕ),
    IsWLCycle D p w ℓ ∧ ∃ R ∈ p.P (ℓ - 1), ∃ x y, StartsAt R x ∧ EndsAt R y ∧
      ∃ h, h < ℓ - 1 ∧ ∃ R', R' ∈ p.P h :=
  ⟨_, _, 1, 3, cycle13, [(2, true, 0), (0, false, 0)], by decide, (2, true, 0), (0, false, 0), rfl,
    rfl, 1, by decide, [(1, true, 0), (2, false, 0)], by decide⟩

/-- Hypotheses of `rem_cycle.step_conclude`, with an index `h < ℓ` other than `ℓ - 1` and `0`. -/
theorem rem_cycle_step_conclude_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w ℓ : ℕ),
    IsWLCycle D p w ℓ ∧ ∃ h, h < ℓ ∧ h ≠ ℓ - 1 ∧ h ≠ 0 :=
  ⟨_, _, 1, 3, cycle13, 1, by decide, by decide, by decide⟩

/-- `def_wl_cycle.equiv_source` has no hypotheses; its left-hand side holds for the cycle `cycle13`
(and for the edge cases of length `1` and `2`). -/
theorem def_wl_cycle_equiv_source_lhs :
    IsWLCycle (lineD 1 2 true) (lineCycle 1 3) 1 3 ∧ IsWLCycle (lineD 1 0 true) (lineCycle 1 1) 1 1 ∧
    IsWLCycle (lineD 2 1 true) (lineCycle 2 2) 2 2 :=
  ⟨cycle13, lineCycle_isWLCycle le_rfl le_rfl, lineCycle_isWLCycle (by decide) (by decide)⟩

/-! ## Non-vacuity witnesses: Section 3.4 -/

/-- Hypotheses of `def_part.special`. -/
theorem def_part_special_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b : ℕ),
    IsWLPath D p w a b ∧ ∃ i, a ≤ i ∧ i ≤ b :=
  ⟨lineD 1 1 false, linePath 1 1 false, 1, 0, 1, linePath_isWLPath le_rfl, 1, by decide, le_rfl⟩

/-- Hypotheses of `lem_s3_parts.step_joining`, with two different joining paths (width `2`). -/
theorem lem_s3_parts_step_joining_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b : ℕ),
    IsWLPath D p w a b ∧ ∃ g h, a ≤ g ∧ g < b ∧ a ≤ h ∧ h < b ∧ ∃ R ∈ p.P g, ∃ R' ∈ p.P h, R ≠ R' :=
  ⟨lineD 2 1 false, linePath 2 1 false, 2, 0, 1, linePath_isWLPath (by decide), 0, 0, le_rfl,
    by decide, le_rfl, by decide, [(0, true, 0), (1, false, 0)], by decide,
    [(0, true, 1), (1, false, 1)], by decide, by decide⟩

/-- Hypotheses of `lem_s3_parts.step_vertex_description`, with a part `D_{i,j}`, `i < j`. -/
theorem lem_s3_parts_step_vertex_description_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b : ℕ),
    IsWLPath D p w a b ∧ ∃ i j, a ≤ i ∧ i < j ∧ j ≤ b :=
  ⟨lineD 1 2 false, linePath 1 2 false, 1, 0, 2, linePath_isWLPath le_rfl, 0, 2, le_rfl, by decide,
    le_rfl⟩

/-- Hypotheses of `lem_s3_parts.i`, with two disjoint index intervals `[0,0]`, `[1,2]` and indices
`i ≤ j ≤ j'`. -/
theorem lem_s3_parts_i_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b : ℕ),
    IsWLPath D p w a b ∧ (∃ i j i' j', a ≤ i ∧ i ≤ j ∧ j ≤ b ∧ a ≤ i' ∧ i' ≤ j' ∧ j' ≤ b ∧
      (j < i' ∨ j' < i)) ∧ ∃ i j j', a ≤ i ∧ i ≤ j ∧ j ≤ j' ∧ j' ≤ b :=
  ⟨lineD 1 2 false, linePath 1 2 false, 1, 0, 2, linePath_isWLPath le_rfl,
    ⟨0, 0, 1, 2, le_rfl, le_rfl, by decide, by decide, by decide, le_rfl, Or.inl (by decide)⟩,
    0, 1, 2, le_rfl, by decide, by decide, le_rfl⟩

/-- Hypotheses of `lem_s3_parts.ii`, with a part `D_{c,d}` with `g + 1 < c` (length `2`, `g = 0`,
`c = d = 2`). -/
theorem lem_s3_parts_ii_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b : ℕ),
    IsWLPath D p w a b ∧ ∃ g, a ≤ g ∧ g < b ∧ (∃ R, R ∈ p.P g) ∧
      ∃ c d, a ≤ c ∧ c ≤ d ∧ d ≤ b ∧ (d < g ∨ g + 1 < c) :=
  ⟨lineD 1 2 false, linePath 1 2 false, 1, 0, 2, linePath_isWLPath le_rfl, 0, le_rfl, by decide,
    ⟨[(0, true, 0), (1, false, 0)], by decide⟩, 2, 2, by decide, le_rfl, le_rfl,
    Or.inr (by decide)⟩

/-- Hypotheses of `lem_s3_parts.step_concat_hyp` and `lem_s3_parts.iii_concat`: the setup `s3_setup`
(width `1`, `m = 2`, `s = 1`). -/
theorem lem_s3_parts_step_concat_hyp_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b m s : ℕ)
    (α β : ℕ → ℕ) (L M : ℕ → Finset (List LV)),
    IsWLPath D p w a b ∧ IsPartsConcatSetup p a b m s α β L M :=
  ⟨_, _, 1, 0, 1, 2, 1, s3α, s3α, s3L, s3M, linePath_isWLPath (g := false) le_rfl, s3_setup⟩

/-- Hypotheses of `lem_s3_parts.iii_concat` (as for `lem_s3_parts.step_concat_hyp`). -/
theorem lem_s3_parts_iii_concat_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b m s : ℕ)
    (α β : ℕ → ℕ) (L M : ℕ → Finset (List LV)),
    IsWLPath D p w a b ∧ IsPartsConcatSetup p a b m s α β L M :=
  lem_s3_parts_step_concat_hyp_hyps

/-- Hypotheses of `lem_s3_parts.step_pieces_in_part` and `lem_s3_parts.iii_inter`: the setup `s3_setup`
and the pieces `s3piece`, with `μ ≤ ν`. -/
theorem lem_s3_parts_step_pieces_in_part_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b m s : ℕ)
    (α β : ℕ → ℕ) (L M : ℕ → Finset (List LV)),
    IsWLPath D p w a b ∧ IsPartsConcatSetup p a b m s α β L M ∧
    ∃ piece, IsAltPieces L M m piece ∧ ∃ μ ν, 1 ≤ μ ∧ μ ≤ ν ∧ ν ≤ m :=
  ⟨_, _, 1, 0, 1, 2, 1, s3α, s3α, s3L, s3M, linePath_isWLPath (g := false) le_rfl, s3_setup,
    s3piece, s3_pieces, 1, 2, le_rfl, by decide, le_rfl⟩

/-- Hypotheses of `lem_s3_parts.iii_inter` (as for `lem_s3_parts.step_pieces_in_part`). -/
theorem lem_s3_parts_iii_inter_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b m s : ℕ)
    (α β : ℕ → ℕ) (L M : ℕ → Finset (List LV)),
    IsWLPath D p w a b ∧ IsPartsConcatSetup p a b m s α β L M ∧
    ∃ piece, IsAltPieces L M m piece ∧ ∃ μ ν, 1 ≤ μ ∧ μ ≤ ν ∧ ν ≤ m :=
  lem_s3_parts_step_pieces_in_part_hyps

set_option maxRecDepth 100000 in
/-- Hypotheses of `lem_s3_parts.step_other_pieces_avoid`, with a vertex of another piece in the part:
`μ = ν = 1`, the piece `c = 2` (`M_1`), whose first vertex `b_{0,0}` lies in `D_{0,0}`. -/
theorem lem_s3_parts_step_other_pieces_avoid_hyps : ∃ (D : Digraph LV) (p : WLData LV)
    (w a b m s : ℕ) (α β : ℕ → ℕ) (L M : ℕ → Finset (List LV)),
    IsWLPath D p w a b ∧ IsPartsConcatSetup p a b m s α β L M ∧
    ∃ piece, IsAltPieces L M m piece ∧ ∃ μ ν, 1 ≤ μ ∧ μ ≤ ν ∧ ν ≤ m ∧
      ∃ c, 1 ≤ c ∧ c ≤ 2 * m - 1 ∧ (c < 2 * μ - 1 ∨ 2 * ν - 1 < c) ∧
        ∃ x ∈ piece c, x ∈ (p.part (α μ) (β ν)).verts :=
  ⟨_, _, 1, 0, 1, 2, 1, s3α, s3α, s3L, s3M, linePath_isWLPath (g := false) le_rfl, s3_setup,
    s3piece, s3_pieces, 1, 1, le_rfl, le_rfl, by decide, 2, by decide, by decide, Or.inr (by decide),
    (0, true, 0), by decide, by decide⟩

/-- Hypotheses of `lem_s3_parts.iii_order`, with vertices `x ∈ Q_{1,1}` and `y ∈ Q_{2,2}`. -/
theorem lem_s3_parts_iii_order_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b m s : ℕ)
    (α β : ℕ → ℕ) (L M : ℕ → Finset (List LV)),
    IsWLPath D p w a b ∧ IsPartsConcatSetup p a b m s α β L M ∧
    ∃ piece, IsAltPieces L M m piece ∧ ∃ μ ν μ' ν', 1 ≤ μ ∧ μ ≤ ν ∧ ν < μ' ∧ μ' ≤ ν' ∧ ν' ≤ m ∧
      ∃ x ∈ concatRange piece (2 * μ - 1) (2 * ν - 1),
      ∃ y ∈ concatRange piece (2 * μ' - 1) (2 * ν' - 1), True :=
  ⟨_, _, 1, 0, 1, 2, 1, s3α, s3α, s3L, s3M, linePath_isWLPath (g := false) le_rfl, s3_setup,
    s3piece, s3_pieces, 1, 1, 2, 2, le_rfl, le_rfl, by decide, le_rfl, le_rfl, (0, false, 0),
    by decide, (1, true, 0), by decide, trivial⟩

set_option maxRecDepth 100000 in
/-- Hypotheses of `lem_s3_parts.iii_subpath`, with `u ∈ V(Q) ∩ V(D_{0,0})` and
`v ∈ V(Q) ∩ V(D_{1,1})`. -/
theorem lem_s3_parts_iii_subpath_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b m s : ℕ)
    (α β : ℕ → ℕ) (L M : ℕ → Finset (List LV)),
    IsWLPath D p w a b ∧ IsPartsConcatSetup p a b m s α β L M ∧
    ∃ piece, IsAltPieces L M m piece ∧ ∃ μ ν, 1 ≤ μ ∧ μ < ν ∧ ν ≤ m ∧
      (∃ u ∈ concatRange piece 1 (2 * m - 1), u ∈ (p.part (α μ) (β μ)).verts) ∧
      ∃ v ∈ concatRange piece 1 (2 * m - 1), v ∈ (p.part (α ν) (β ν)).verts :=
  ⟨_, _, 1, 0, 1, 2, 1, s3α, s3α, s3L, s3M, linePath_isWLPath (g := false) le_rfl, s3_setup,
    s3piece, s3_pieces, 1, 2, le_rfl, by decide, le_rfl, ⟨(0, false, 0), by decide, by decide⟩,
    (1, true, 0), by decide, by decide⟩

set_option maxRecDepth 100000 in
/-- Hypotheses of `lem_s3_parts.step_uv_on_pieces`, with a vertex `u = a_{0,0}` of `Q` in
`D_{α_1,β_1} = D_{0,0}`. -/
theorem lem_s3_parts_step_uv_on_pieces_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b m s : ℕ)
    (α β : ℕ → ℕ) (L M : ℕ → Finset (List LV)),
    IsWLPath D p w a b ∧ IsPartsConcatSetup p a b m s α β L M ∧
    ∃ piece, IsAltPieces L M m piece ∧ ∃ μ, 1 ≤ μ ∧ μ ≤ m ∧
      ∃ u ∈ concatRange piece 1 (2 * m - 1), u ∈ (p.part (α μ) (β μ)).verts :=
  ⟨_, _, 1, 0, 1, 2, 1, s3α, s3α, s3L, s3M, linePath_isWLPath (g := false) le_rfl, s3_setup,
    s3piece, s3_pieces, 1, le_rfl, by decide, (0, false, 0), by decide, by decide⟩

/-- Hypotheses of `lem_s3_parts.step_subpath_in_Q`, with `u = a_{0,0}` on `L_1` and `v = b_{1,0}` on
`L_2`. -/
theorem lem_s3_parts_step_subpath_in_Q_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b m s : ℕ)
    (α β : ℕ → ℕ) (L M : ℕ → Finset (List LV)),
    IsWLPath D p w a b ∧ IsPartsConcatSetup p a b m s α β L M ∧
    ∃ piece, IsAltPieces L M m piece ∧ ∃ μ ν, 1 ≤ μ ∧ μ < ν ∧ ν ≤ m ∧
      (∃ u, u ∈ piece (2 * μ - 1)) ∧ ∃ v, v ∈ piece (2 * ν - 1) :=
  ⟨_, _, 1, 0, 1, 2, 1, s3α, s3α, s3L, s3M, linePath_isWLPath (g := false) le_rfl, s3_setup,
    s3piece, s3_pieces, 1, 2, le_rfl, by decide, le_rfl, ⟨(0, false, 0), by decide⟩,
    (1, true, 0), by decide⟩

/-- Hypotheses of `fig_parts_concat` (width `3`, clusters `S_0, …, S_4`, the intervals `[0,1]`,
`[2,2]`, `[3,4]`, `s = 2`), with the antecedent `IsAltPieces` of its last part. -/
theorem fig_parts_concat_hyps : ∃ (D : Digraph LV) (p : WLData LV) (α β : ℕ → ℕ)
    (L M : ℕ → Finset (List LV)), IsWLPath D p 3 0 4 ∧
    α 1 = 0 ∧ β 1 = 1 ∧ α 2 = 2 ∧ β 2 = 2 ∧ α 3 = 3 ∧ β 3 = 4 ∧
    IsPartsConcatSetup p 0 4 3 2 α β L M ∧ ∃ piece, IsAltPieces L M 3 piece :=
  ⟨_, _, figα, figβ, figL, figM, linePath_isWLPath (g := false) (by decide), rfl, rfl, rfl, rfl,
    rfl, rfl, fig_setup, figPiece, fig_pieces⟩

/-- Hypotheses of `lem_consecutive` (`i < j`). -/
theorem lem_consecutive_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b : ℕ),
    IsWLPath D p w a b ∧ ∃ i j, a ≤ i ∧ i < j ∧ j ≤ b :=
  ⟨lineD 2 2 false, linePath 2 2 false, 2, 0, 2, linePath_isWLPath (by decide), 0, 2, le_rfl,
    by decide, le_rfl⟩

/-- Hypotheses of `lem_consecutive.case_eq`. -/
theorem lem_consecutive_case_eq_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b : ℕ),
    IsWLPath D p w a b ∧ ∃ i, a ≤ i ∧ i ≤ b :=
  ⟨lineD 2 1 false, linePath 2 1 false, 2, 0, 1, linePath_isWLPath (by decide), 1, by decide,
    le_rfl⟩

set_option maxRecDepth 100000 in
/-- The clusters of `linePath w 1 false` have exactly the vertices `A(S_h) ∪ B(S_h)` and the arcs
`A(S_h) × B(S_h)`, for `w = 1, 2` and `h = 0, 1`. -/
theorem PrelimBAux.line_cluster_shape (w : ℕ) (hw : w = 1 ∨ w = 2) : ∀ h, (h = 0 ∨ h = 0 + 1) →
    ((linePath w 1 false).S h).verts = (linePath w 1 false).A h ∪ (linePath w 1 false).B h ∧
    ((linePath w 1 false).S h).arcs = (linePath w 1 false).A h ×ˢ (linePath w 1 false).B h := by
  intro h hh
  rcases hw with rfl | rfl <;> rcases hh with rfl | rfl <;> decide

set_option maxRecDepth 100000 in
/-- Hypotheses of `lem_consecutive.source_false_case.reach`, with the antecedents of its conclusion
(width `2`, `x = b_{0,0}`, `y = y' = a_{1,0}`). -/
theorem lem_consecutive_source_false_case_reach_hyps : ∃ (D : Digraph LV) (p : WLData LV)
    (w a b i : ℕ), IsWLPath D p w a b ∧ a ≤ i ∧ i < b ∧
    (∀ h, (h = i ∨ h = i + 1) →
      (p.S h).verts = p.A h ∪ p.B h ∧ (p.S h).arcs = p.A h ×ˢ p.B h) ∧
    (∀ Q ∈ p.P i, Q.length = 2) ∧
    ∃ x ∈ p.B i, ∃ y ∈ p.A (i + 1), ∃ y' ∈ p.A (i + 1),
      Reachable (p.part i (i + 1)) x y ∧ Reachable (p.part i (i + 1)) x y' := by
  have hR : Reachable ((linePath 2 1 false).part 0 (0 + 1)) (0, true, 0) (1, false, 0) :=
    ⟨[(0, true, 0), (1, false, 0)], by decide, rfl, rfl⟩
  exact ⟨lineD 2 1 false, linePath 2 1 false, 2, 0, 1, 0, linePath_isWLPath (by decide), le_rfl,
    by decide, line_cluster_shape 2 (Or.inr rfl), by decide, (0, true, 0), by decide, (1, false, 0),
    by decide, (1, false, 0), by decide, hR, hR⟩

/-- Hypotheses of `lem_consecutive.source_false_case` (width `2`). -/
theorem lem_consecutive_source_false_case_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w a b i : ℕ),
    IsWLPath D p w a b ∧ 2 ≤ w ∧ a ≤ i ∧ i < b ∧
    (∀ h, (h = i ∨ h = i + 1) →
      (p.S h).verts = p.A h ∪ p.B h ∧ (p.S h).arcs = p.A h ×ˢ p.B h) ∧
    (∀ Q ∈ p.P i, Q.length = 2) :=
  ⟨lineD 2 1 false, linePath 2 1 false, 2, 0, 1, 0, linePath_isWLPath (by decide), le_rfl, le_rfl,
    by decide, line_cluster_shape 2 (Or.inr rfl), by decide⟩

/-- Hypothesis of `lem_consecutive.source_false_exists`. -/
theorem lem_consecutive_source_false_exists_hyps : ∃ w : ℕ, 2 ≤ w := ⟨2, le_rfl⟩

/-! ## Non-vacuity witness: the cited [HKMM26a, Lemma 8.4] -/

/-- Hypotheses of `Paper.Cited.HKMM26a_lem_8_4` (`i < j`). -/
theorem HKMM26a_lem_8_4_hyps : ∃ (D : Digraph LV) (p : WLData LV) (w ℓ : ℕ),
    IsWLPath D p w 0 ℓ ∧ ∃ i j, i < j ∧ j ≤ ℓ :=
  ⟨lineD 2 2 true, linePath 2 2 true, 2, 2, linePath_isWLPath (by decide), 0, 2, by decide, le_rfl⟩

/-! ## Evaluations of the definitions of Sections 3.3-3.4 on small inputs -/

set_option maxRecDepth 100000 in
/-- The union `D(𝓢,𝓟) = D_{0,1}` of the path of width `1` and length `1` without return arcs is its whole
host digraph `a_0 → b_0 → a_1 → b_1`; with the return arc `b_1 a_0`, the union misses that arc. -/
theorem prelimWL_eval_part_line :
    (linePath 1 1 false).part 0 1 = lineD 1 1 false ∧
    (linePath 1 1 true).part 0 1 ≠ lineD 1 1 true ∧
    clusterVerts (linePath 1 1 false) 0 1 = (lineD 1 1 false).verts := by
  refine ⟨Paper.Lib.Digraph.ext' (by decide) (by decide), fun h => ?_, by decide⟩
  have := congrArg Digraph.arcs h
  revert this
  decide

set_option maxRecDepth 100000 in
/-- The reversed path (`WLData.reverse`) of `a_0 → b_0 → a_1 → b_1`: its first cluster is `S_1^rev`
with `A = B(S_1) = {b_1}` and `B = A(S_1) = {a_1}`, and its linkage is `{a_1 b_0}`. The shift by `1` of
the path with clusters `S_1, S_2` starts with `S_1`. -/
theorem prelimWL_eval_reverse_shift :
    ((linePath 1 1 false).reverse 0 1).A 0 = {(1, true, 0)} ∧
    ((linePath 1 1 false).reverse 0 1).B 0 = {(1, false, 0)} ∧
    ((linePath 1 1 false).reverse 0 1).P 0 = {[(1, false, 0), (0, true, 0)]} ∧
    ((linePath 1 1 false).reverse 0 1).S 0 = ((linePath 1 1 false).S 1).rev ∧
    ((linePath 1 2 false).shift 1).A 0 = lineA 1 1 ∧
    ((linePath 1 2 false).shift 1).P 0 = lineJoin 1 1 :=
  ⟨by decide, by decide, by decide, rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- `MeetsOnlyInEnds`: a joining arc meets the clusters only in its ends; the walk `b_0 a_1 b_1` does
not (its inner vertex `a_1` is in `S_1`). -/
theorem prelimWL_eval_meetsOnlyInEnds :
    MeetsOnlyInEnds [(0, true, 0), (1, false, 0)] (clusterVerts (linePath 1 1 false) 0 1) ∧
    ¬ MeetsOnlyInEnds [(0, true, 0), (1, false, 0), (1, true, 0)]
      (clusterVerts (linePath 1 1 false) 0 1) := by decide

/-- The alternating concatenation on small inputs: `altSeq` places `𝓛_μ` at `2μ-1` and `𝓜_μ` at `2μ`;
`Q = L_1 · M_1 · L_2` of `s3piece` is the whole path `a_0 b_0 a_1 b_1`; for `fig:parts-concat`,
`Q = L_1 · M_1 · L_2 · M_2 · L_3` has `10` vertices and `Q_{2,3} = L_2 · M_2 · L_3`. -/
theorem prelimWL_eval_concat :
    altSeq s3L s3M 1 = s3L 1 ∧ altSeq s3L s3M 2 = s3M 1 ∧ altSeq s3L s3M 3 = s3L 2 ∧
    concatRange s3piece 1 3 = [(0, false, 0), (0, true, 0), (1, false, 0), (1, true, 0)] ∧
    concatRange s3piece 1 3 ∈ altConcatSet s3L s3M 2 ∧
    (concatRange figPiece 1 5).length = 10 ∧
    concatRange figPiece 3 5 =
      [(2, false, 0), (2, true, 1), (3, false, 1), (3, true, 0), (4, false, 0), (4, true, 0)] :=
  ⟨rfl, rfl, rfl, by decide, ⟨s3piece, s3_pieces, rfl⟩, by decide, by decide⟩

/-- Edge cases of `def:wl-cycle`: cycles of well-linked sets of width `1` and length `1` and `2`, and of
width `2` and length `2`; edge case of `def:wl-path`: paths of length `0`. -/
theorem prelimWL_eval_wl_edge_cases :
    IsWLCycle (lineD 1 0 true) (lineCycle 1 1) 1 1 ∧ IsWLCycle (lineD 1 1 true) (lineCycle 1 2) 1 2 ∧
    IsWLCycle (lineD 2 1 true) (lineCycle 2 2) 2 2 ∧
    IsGoodWLPath (lineD 1 0 true) (linePath 1 0 true) 1 0 0 ∧
    IsWLPath (lineD 3 0 false) (linePath 3 0 false) 3 0 0 :=
  ⟨lineCycle_isWLCycle le_rfl le_rfl, lineCycle_isWLCycle le_rfl (by decide),
    lineCycle_isWLCycle (by decide) (by decide), linePath_isGood le_rfl,
    linePath_isWLPath (by decide)⟩

/-! ## The witnesses fit the statements

Each example below applies a claim to the corresponding witness (all its hypotheses, and the
antecedents of its inner implications where they are witnessed), so that a mismatch between a witness
and the hypotheses of the claim would be a type error. -/

section Fit

open Paper.Statements

example (h : obs_linked.i) : True := by
  obtain ⟨F, X, Y, h1, h2, h3, h4⟩ := obs_linked_i_hyps
  have := (h _ F X Y h1 h2).1 h3; have := (h _ F X Y h1 h2).2 h4; trivial

example (h : obs_linked.ii) : True := by
  obtain ⟨F, F', X, Y, h0, h1, h2, h3, h4⟩ := obs_linked_ii_hyps
  have := (h _ F F' X Y h0 h1 h2).1 h3; have := (h _ F F' X Y h0 h1 h2).2 h4; trivial

example (h : obs_linked.iii) : True := by
  obtain ⟨F, X, Y, h1, h2, h3, h4⟩ := obs_linked_iii_hyps
  have := (h _ F X Y h1 h2).1 h3; have := (h _ F X Y h1 h2).2 h4; trivial

example (h : obs_wl_basic.i) : True := by
  obtain ⟨D, p, w, a, b, hc, i, h1, h2, R, hR, hxy, hm⟩ := obs_wl_basic_i_hyps
  have := (h _ D p w a b hc i h1 h2 R hR hxy).2 hm; trivial

example (h : obs_wl_basic.i_particular) : True := by
  obtain ⟨D, p, w, a, b, hp, i, h1, h2, R, hR⟩ := obs_wl_basic_i_particular_hyps
  have := h _ D p w a b hp i h1 h2 R hR; trivial

example (h : obs_wl_basic.ii) : True := by
  obtain ⟨D, p, w, a, b, hp, i, j, h1, h2, h3⟩ := obs_wl_basic_ii_hyps
  have := h _ D p w a b hp i j h1 h2 h3; trivial

example (h : obs_wl_basic.iii) : True := by
  obtain ⟨D, F, p, w, a, b, h0, h1, h2, h3, h4⟩ := obs_wl_basic_iii_hyps
  have := (h _ D F p w a b h0).1 h1; have := (h _ D F p w a b h0).2.1 h2 h3
  have := (h _ D F p w a b h0).2.2 h4; trivial

example (h : rem_restrict) : True := by
  obtain ⟨D, p, q, w, w', a, b, h1, h2, h3⟩ := rem_restrict_hyps
  have := (h _ D p q w w' a b h1 h2).2.2 h3; trivial

example (h : rem_restrict.exists) : True := by
  obtain ⟨D, p, w, w', a, b, h1, h2, h3⟩ := rem_restrict_exists_hyps
  have := h _ D p w w' a b h1 h2 h3; trivial

example (h : rem_restrict.step_disjoint) : True := by
  obtain ⟨D, p, q, w, w', a, b, h1, h2⟩ := rem_restrict_step_disjoint_hyps
  have := h _ D p q w w' a b h1 h2; trivial

example (h : lem_reverse) : True := by
  obtain ⟨D, p, w, a, b, h1, h2⟩ := lem_reverse_hyps
  have := (h _ D p w a b h1).2.2.2 h2; trivial

example (h : lem_reverse.step_disjoint) : True := by
  obtain ⟨D, p, w, a, b, h1⟩ := lem_reverse_step_disjoint_hyps
  have := h _ D p w a b h1; trivial

example (h : sec_prelim_wl.cluster_count) : True := by
  obtain ⟨⟨D, p, w, a, b, hp⟩, ⟨D', p', w', ℓ, hc⟩⟩ := sec_prelim_wl_cluster_count_hyps
  have := (h _ D p w).1 a b hp; have := (h _ D' p' w').2 ℓ hc; trivial

example (h : rem_cycle) : True := by
  obtain ⟨D, p, w, ℓ, hc, i, j, hi, hj, hji, hji', Q, hQ⟩ := rem_cycle_hyps
  have := ((h _ D p w ℓ hc).2 i hi Q hQ).2.2 j hj hji hji'; trivial

example (h : rem_cycle.step_path_linkages) : True := by
  obtain ⟨D, p, w, ℓ, hc, i, j, hi, hj, hij⟩ := rem_cycle_step_path_linkages_hyps
  have := (h _ D p w ℓ hc).1 i j hi hj hij; trivial

example (h : rem_cycle.step_return_meets) : True := by
  obtain ⟨D, p, w, ℓ, hc, R, hR, v, hv, hcl⟩ := rem_cycle_step_return_meets_hyps
  have := h _ D p w ℓ hc R hR v hv (Or.inl hcl); trivial

example (h : rem_cycle.step_interfaces) : True := by
  obtain ⟨D, p, w, a, b, hp, i, j, h1, h2, h3, h4, hij⟩ := rem_cycle_step_interfaces_hyps
  have := (h _ D p w a b hp i j h1 h2 h3 h4).2 hij; trivial

example (h : rem_cycle.step_ends_off_paths) : True := by
  obtain ⟨D, p, w, ℓ, hc, R, hR, x, y, hx, hy, j, hj, R', hR'⟩ := rem_cycle_step_ends_off_paths_hyps
  have := h _ D p w ℓ hc R hR x y hx hy j hj R' hR'; trivial

example (h : rem_cycle.step_conclude) : True := by
  obtain ⟨D, p, w, ℓ, hc, -⟩ := rem_cycle_step_conclude_hyps
  have := h _ D p w ℓ hc; trivial

example (h : def_part.special) : True := by
  obtain ⟨D, p, w, a, b, hp, i, h1, h2⟩ := def_part_special_hyps
  have := h _ D p w a b hp i h1 h2; trivial

example (h : lem_s3_parts.step_joining) : True := by
  obtain ⟨D, p, w, a, b, hp, g, j, h1, h2, h3, h4, R, hR, R', hR', hne⟩ :=
    lem_s3_parts_step_joining_hyps
  have := (h _ D p w a b hp).1 g j h1 h2 h3 h4 R hR R' hR' hne; trivial

example (h : lem_s3_parts.step_vertex_description) : True := by
  obtain ⟨D, p, w, a, b, hp, i, j, h1, h2, h3⟩ := lem_s3_parts_step_vertex_description_hyps
  have := (h _ D p w a b hp).1 i j h1 h2.le h3; trivial

example (h : lem_s3_parts.i) : True := by
  obtain ⟨D, p, w, a, b, hp, ⟨i, j, i', j', h1, h2, h3, h4, h5, h6, h7⟩, k, l, l', h8, h9, h10, h11⟩ :=
    lem_s3_parts_i_hyps
  have := (h _ D p w a b hp).1 i j i' j' h1 h2 h3 h4 h5 h6 h7
  have := (h _ D p w a b hp).2 k l l' h8 h9 h10 h11; trivial

example (h : lem_s3_parts.ii) : True := by
  obtain ⟨D, p, w, a, b, hp, g, h1, h2, ⟨R, hR⟩, c, d, h3, h4, h5, h6⟩ := lem_s3_parts_ii_hyps
  have := (h _ D p w a b hp g h1 h2 R hR).2.2.1 c d h3 h4 h5 h6; trivial

example (h : lem_s3_parts.step_concat_hyp) : True := by
  obtain ⟨D, p, w, a, b, m, s, α, β, L, M, hp, hs⟩ := lem_s3_parts_step_concat_hyp_hyps
  have := h _ D p w a b m s α β L M hp hs; trivial

example (h : lem_s3_parts.iii_concat) : True := by
  obtain ⟨D, p, w, a, b, m, s, α, β, L, M, hp, hs⟩ := lem_s3_parts_iii_concat_hyps
  have := h _ D p w a b m s α β L M hp hs; trivial

example (h : lem_s3_parts.step_pieces_in_part) : True := by
  obtain ⟨D, p, w, a, b, m, s, α, β, L, M, hp, hs, piece, hpc, μ, ν, h1, h2, h3⟩ :=
    lem_s3_parts_step_pieces_in_part_hyps
  have := h _ D p w a b m s α β L M hp hs piece hpc μ ν h1 h2 h3; trivial

example (h : lem_s3_parts.iii_inter) : True := by
  obtain ⟨D, p, w, a, b, m, s, α, β, L, M, hp, hs, piece, hpc, μ, ν, h1, h2, h3⟩ :=
    lem_s3_parts_iii_inter_hyps
  have := (h _ D p w a b m s α β L M hp hs piece hpc).1 μ ν h1 h2 h3; trivial

example (h : lem_s3_parts.step_other_pieces_avoid) : True := by
  obtain ⟨D, p, w, a, b, m, s, α, β, L, M, hp, hs, piece, hpc, μ, ν, h1, h2, h3, c, h4, h5, h6, x,
    hx, hxp⟩ := lem_s3_parts_step_other_pieces_avoid_hyps
  have := h _ D p w a b m s α β L M hp hs piece hpc μ ν h1 h2 h3 c h4 h5 h6 x hx hxp; trivial

example (h : lem_s3_parts.iii_order) : True := by
  obtain ⟨D, p, w, a, b, m, s, α, β, L, M, hp, hs, piece, hpc, μ, ν, μ', ν', h1, h2, h3, h4, h5, x,
    hx, y, hy, -⟩ := lem_s3_parts_iii_order_hyps
  have := h _ D p w a b m s α β L M hp hs piece hpc μ ν μ' ν' h1 h2 h3 h4 h5 x hx y hy; trivial

example (h : lem_s3_parts.iii_subpath) : True := by
  obtain ⟨D, p, w, a, b, m, s, α, β, L, M, hp, hs, piece, hpc, μ, ν, h1, h2, h3, ⟨u, hu, hu'⟩, v,
    hv, hv'⟩ := lem_s3_parts_iii_subpath_hyps
  have := h _ D p w a b m s α β L M hp hs piece hpc μ ν h1 h2 h3 u hu hu' v hv hv'; trivial

example (h : lem_s3_parts.step_uv_on_pieces) : True := by
  obtain ⟨D, p, w, a, b, m, s, α, β, L, M, hp, hs, piece, hpc, μ, h1, h2, u, hu, hu'⟩ :=
    lem_s3_parts_step_uv_on_pieces_hyps
  have := h _ D p w a b m s α β L M hp hs piece hpc μ h1 h2 u hu hu'; trivial

example (h : lem_s3_parts.step_subpath_in_Q) : True := by
  obtain ⟨D, p, w, a, b, m, s, α, β, L, M, hp, hs, piece, hpc, μ, ν, h1, h2, h3, ⟨u, hu⟩, v, hv⟩ :=
    lem_s3_parts_step_subpath_in_Q_hyps
  have := h _ D p w a b m s α β L M hp hs piece hpc μ ν h1 h2 h3 u hu v hv; trivial

example (h : fig_parts_concat) : True := by
  obtain ⟨D, p, α, β, L, M, hp, a1, b1, a2, b2, a3, b3, hs, piece, hpc⟩ := fig_parts_concat_hyps
  have := (h _ D p α β L M hp a1 b1 a2 b2 a3 b3 hs).2.2.2.2.2.2.2.2 piece hpc; trivial

example (h : lem_consecutive) : True := by
  obtain ⟨D, p, w, a, b, hp, i, j, h1, h2, h3⟩ := lem_consecutive_hyps
  have := h _ D p w a b hp i j h1 h2.le h3; trivial

example (h : lem_consecutive.case_eq) : True := by
  obtain ⟨D, p, w, a, b, hp, i, h1, h2⟩ := lem_consecutive_case_eq_hyps
  have := h _ D p w a b hp i h1 h2; trivial

example (h : lem_consecutive.source_false_case.reach) : True := by
  obtain ⟨D, p, w, a, b, i, hp, h1, h2, hcl, hlen, x, hx, y, hy, y', hy', hr, hr'⟩ :=
    lem_consecutive_source_false_case_reach_hyps
  have := (h _ D p w a b i hp h1 h2 hcl hlen x hx).1
  have := (h _ D p w a b i hp h1 h2 hcl hlen x hx).2 y hy y' hy' hr hr'; trivial

example (h : lem_consecutive.source_false_case) : True := by
  obtain ⟨D, p, w, a, b, i, hp, hw, h1, h2, hcl, hlen⟩ := lem_consecutive_source_false_case_hyps
  have := h _ D p w a b i hp hw h1 h2 hcl hlen; trivial

example (h : lem_consecutive.source_false_exists) : True := by
  obtain ⟨w, hw⟩ := lem_consecutive_source_false_exists_hyps
  have := h w hw; trivial

example (h : Paper.Cited.HKMM26a_lem_8_4) : True := by
  obtain ⟨D, p, w, ℓ, hp, i, j, h1, h2⟩ := HKMM26a_lem_8_4_hyps
  have := h _ D p w ℓ hp i j h1 h2; trivial

end Fit

end Paper.Checks
