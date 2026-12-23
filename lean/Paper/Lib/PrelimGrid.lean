import Paper.Defs.PrelimWL
import Paper.Lib.Linkages
import Paper.Lib.Paths

/-!
# Helper lemmas for the proofs of Sections 3.5-3.7 (`Paper.Proofs.PrelimGrid*`)

General facts used by the proofs of the claims of `Paper.Statements.PrelimGrid`; none of them states a
claim of the paper. The few helpers whose proof needs a claim of Section 3.1 take that claim as their
first argument `hC` (`isArborescence_ptY` and `isArborealDecomp_ptY`: `sec_prelim_digraphs.reach_self`;
`jrst_isArborescence_iff_inArb`: `sec_prelim_digraphs.reach_iff_walk`; `exp_union_sub`:
`sec_prelim_digraphs.path_subgraph`; `concat3_startsAt_endsAt`: `sec_prelim_digraphs.concat_wd`), so that every proof that uses them takes the claim as a
hypothesis. Contents:

* directed treewidth: the arboreal decomposition with one node, widths are non-negative, uniqueness of
  the least integers of the cited definitions;
* undirected graphs: connectivity of a union of connected sets glued along a connected graph, the
  underlying graph of a digraph, the arcs of `G_k`, tree-decompositions with one bag;
* butterfly minors: sequences of operations, isomorphisms (composition, restriction to subgraphs,
  commuting with butterfly contractions);
* the lists of the cycles and paths of `G_k` and their arcs;
* arborescences: in-degrees, the edges of the underlying graph, uniqueness of walks from the root;
* expansions and `H(w,ℓ)`: membership in `I_j`, `O_j` and the arc classes, the disjointness
  properties of an expansion, sets with one vertex in each subgraph, and linkages obtained by routing
  the pairs of a bijection.
-/

namespace Paper.Lib.PrelimGrid

section DirectedTreewidth

open Paper.Defs

variable {V : Type} [DecidableEq V]

/-- The arborescence with the single vertex `0` and no arc. -/
def ptY : Digraph ℕ := ⟨{0}, ∅, by simp, by simp⟩

/-- The one-vertex digraph is an arborescence (its root reaches itself: `hC`). -/
theorem isArborescence_ptY (hC : Paper.Statements.sec_prelim_digraphs.reach_self) :
    IsArborescence ptY 0 := by
  have hbot : underlyingGraph ptY = ⊥ := by
    ext a b
    rw [underlyingGraph, SimpleGraph.fromRel_adj, SimpleGraph.bot_adj, iff_false]
    simp [ptY]
  refine ⟨by simp [ptY], ?_, by simp [ptY], ?_⟩
  · rw [hbot]
    have hne : Nonempty (ptY.verts) := ⟨⟨0, by simp [ptY]⟩⟩
    refine ⟨(SimpleGraph.connected_iff _).2 ⟨fun a b => ?_, hne⟩, SimpleGraph.isAcyclic_bot⟩
    have ha := a.2; have hb := b.2
    simp only [ptY, Finset.mem_singleton] at ha hb
    have : a = b := Subtype.ext (ha.trans hb.symm)
    subst this; rfl
  · intro y hy
    simp only [ptY, Finset.mem_singleton] at hy
    subst hy
    exact Paper.Lib.Reachable.refl hC (by simp [ptY])

/-- Every digraph with a vertex has the arboreal decomposition with one node. -/
theorem isArborealDecomp_ptY (hC : Paper.Statements.sec_prelim_digraphs.reach_self) (D : Digraph V)
    (hD : D.verts.Nonempty) :
    IsArborealDecomp D ptY (fun _ => ∅) (fun _ => D.verts) := by
  refine ⟨⟨0, isArborescence_ptY hC⟩, by simp [ptY], fun _ _ => ⟨hD, subset_rfl⟩, ?_, ?_, ?_⟩
  · intro y hy y' hy' hne
    simp only [ptY, Finset.mem_singleton] at hy hy'
    exact absurd (hy.trans hy'.symm) hne
  · intro v hv; exact ⟨0, by simp [ptY], hv⟩
  · intro e he; simp [ptY] at he

/-- Every arboreal decomposition has width at least `0`. -/
theorem decompWidth_nonneg {D : Digraph V} {Y : Digraph ℕ} {Θ : ℕ × ℕ → Finset V}
    {Ω : ℕ → Finset V} (h : IsArborealDecomp D Y Θ Ω) : 0 ≤ decompWidth Y Θ Ω := by
  obtain ⟨r, hr⟩ := h.1
  have hrv := hr.2.2.1
  have : 1 ≤ Y.verts.sup
      (fun y => (Ω y ∪ (Y.arcs.filter (fun e => e.1 = y ∨ e.2 = y)).biUnion Θ).card) := by
    refine le_trans ?_ (Finset.le_sup hrv)
    have hne : (Ω r ∪ (Y.arcs.filter (fun e => e.1 = r ∨ e.2 = r)).biUnion Θ).Nonempty :=
      (h.2.2.1 r hrv).1.mono Finset.subset_union_left
    exact Nat.one_le_iff_ne_zero.2 (Finset.card_ne_zero.2 hne)
  unfold decompWidth
  omega

/-- A digraph with an arboreal decomposition has a vertex. -/
theorem IsArborealDecomp.verts_nonempty {D : Digraph V} {Y : Digraph ℕ} {Θ : ℕ × ℕ → Finset V}
    {Ω : ℕ → Finset V} (h : IsArborealDecomp D Y Θ Ω) : D.verts.Nonempty := by
  obtain ⟨r, hr⟩ := h.1
  obtain ⟨v, hv⟩ := (h.2.2.1 r hr.2.2.1).1
  exact ⟨v, (h.2.2.1 r hr.2.2.1).2 hv⟩

/-- The least integer of CLMS22, Definition 2.5, is unique. -/
theorem clms_isWidth_unique {R : Digraph ℕ} {X : ℕ × ℕ → Finset V} {W : ℕ → Finset V} {k k' : ℤ}
    (h : CLMS22.IsWidth R X W k) (h' : CLMS22.IsWidth R X W k') : k = k' :=
  le_antisymm (h.2 k' h'.1) (h'.2 k h.1)

/-- `dtw` of a digraph without vertices. -/
theorem dtw_eq_of_empty {D : Digraph V} (hD : D.verts = ∅) : dtw D = -1 := by
  simp [dtw, hD]

/-- A digraph with `dtw D ≥ 0` has a vertex. -/
theorem verts_nonempty_of_dtw {D : Digraph V} (h : 0 ≤ dtw D) : D.verts.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hD
  rw [dtw_eq_of_empty hD] at h
  omega

end DirectedTreewidth

section Undirected

open Paper.Defs

/-- Connectivity of a union of connected vertex sets `B₂ y`, `y ∈ B`, glued along a connected
induced subgraph `Y[B]`: if every edge `yy'` of `Y` gives an edge of `Z` between `B₂ y` and `B₂ y'`. -/
theorem induce_biUnion_connected {W₂ W₃ : Type} {Y : SimpleGraph W₂} {Z : SimpleGraph W₃}
    (B : Set W₂) (B₂ : W₂ → Set W₃) (hB : (Y.induce B).Connected)
    (h₂ : ∀ y ∈ B, (Z.induce (B₂ y)).Connected)
    (hadj : ∀ y y', Y.Adj y y' → ∃ a ∈ B₂ y, ∃ b ∈ B₂ y', Z.Adj a b) :
    (Z.induce (⋃ y ∈ B, B₂ y)).Connected := by
  set S := ⋃ y ∈ B, B₂ y with hS
  have hsub : ∀ y ∈ B, B₂ y ⊆ S := fun y hy x hx => Set.mem_biUnion hy hx
  -- reachability inside one patch
  have hin : ∀ y (hy : y ∈ B) a (ha : a ∈ B₂ y) b (hb : b ∈ B₂ y),
      (Z.induce S).Reachable ⟨a, hsub y hy ha⟩ ⟨b, hsub y hy hb⟩ := by
    intro y hy a ha b hb
    have := (h₂ y hy).preconnected ⟨a, ha⟩ ⟨b, hb⟩
    exact this.map (SimpleGraph.induceHomOfLE Z (hsub y hy)).toHom
  -- reachability between patches of adjacent indices
  have hstep : ∀ y (hy : y ∈ B) y' (hy' : y' ∈ B), Y.Adj y y' → ∀ a (ha : a ∈ B₂ y) b (hb : b ∈ B₂ y'),
      (Z.induce S).Reachable ⟨a, hsub y hy ha⟩ ⟨b, hsub y' hy' hb⟩ := by
    intro y hy y' hy' hyy' a ha b hb
    obtain ⟨a', ha', b', hb', hab⟩ := hadj y y' hyy'
    refine (hin y hy a ha a' ha').trans (SimpleGraph.Reachable.trans ?_ (hin y' hy' b' hb' b hb))
    exact SimpleGraph.Adj.reachable (by simpa using hab)
  have hreach : ∀ (y y' : B), (Y.induce B).Reachable y y' → ∀ a (ha : a ∈ B₂ y.1) b (hb : b ∈ B₂ y'.1),
      (Z.induce S).Reachable ⟨a, hsub y.1 y.2 ha⟩ ⟨b, hsub y'.1 y'.2 hb⟩ := by
    intro y y' hyy'
    rw [SimpleGraph.reachable_iff_reflTransGen] at hyy'
    induction hyy' with
    | refl => intro a ha b hb; exact hin y.1 y.2 a ha b hb
    | @tail y₁ y₂ _ hlast ih =>
      intro a ha b hb
      obtain ⟨⟨c, hc⟩⟩ := (h₂ y₁.1 y₁.2).nonempty
      exact (ih a ha c hc).trans (hstep y₁.1 y₁.2 y₂.1 y₂.2 (by simpa using hlast) c hc b hb)
  obtain ⟨y₀⟩ := hB.nonempty
  obtain ⟨a₀⟩ := (h₂ y₀.1 y₀.2).nonempty
  refine (SimpleGraph.connected_iff _).2 ⟨fun x x' => ?_, ⟨⟨a₀.1, hsub y₀.1 y₀.2 a₀.2⟩⟩⟩
  obtain ⟨x, hx⟩ := x
  obtain ⟨x', hx'⟩ := x'
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨y', hy', hxy'⟩ := Set.mem_iUnion₂.1 hx'
  exact hreach ⟨y, hy⟩ ⟨y', hy'⟩ (hB.preconnected _ _) x hxy x' hxy'

/-- The underlying graph of a digraph: adjacency. -/
theorem underlying_adj {X : Type} (F : Digraph X) (a b : F.verts) :
    (underlying F).Adj a b ↔ a ≠ b ∧ ((a.1, b.1) ∈ F.arcs ∨ (b.1, a.1) ∈ F.arcs) := by
  rw [underlying, SimpleGraph.fromRel_adj]

/-- An arc of a digraph gives an edge of its underlying graph. -/
theorem underlying_adj_of_arc {X : Type} {F : Digraph X} {a b : F.verts}
    (h : (a.1, b.1) ∈ F.arcs) : (underlying F).Adj a b := by
  rw [underlying_adj]
  refine ⟨fun hab => F.loopless _ h (by rw [hab]), Or.inl h⟩

theorem cyc_arc {k i j : ℕ} (hi : 1 ≤ i ∧ i ≤ k) (hj : 1 ≤ j ∧ j ≤ 2 * k - 1) :
    ((i, j), (i, j + 1)) ∈ cylGridArcs k := by
  unfold cylGridArcs
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
  exact Finset.mem_image.2 ⟨(i, j), by simp [hi, hj], rfl⟩

theorem ret_arc {k i : ℕ} (hi : 1 ≤ i ∧ i ≤ k) : ((i, 2 * k), (i, 1)) ∈ cylGridArcs k := by
  unfold cylGridArcs
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
  exact Finset.mem_image.2 ⟨i, by simp [hi], rfl⟩

theorem down_arc {k i j : ℕ} (hi : 1 ≤ i ∧ i ≤ k - 1) (hj : 1 ≤ j ∧ j ≤ 2 * k) (hodd : j % 2 = 1) :
    ((i, j), (i + 1, j)) ∈ cylGridArcs k := by
  unfold cylGridArcs
  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
  exact Finset.mem_image.2 ⟨(i, j), by simp [hi, hj, hodd], rfl⟩

theorem up_arc {k i j : ℕ} (hi : 1 ≤ i ∧ i ≤ k - 1) (hj : 1 ≤ j ∧ j ≤ 2 * k) (hev : j % 2 = 0) :
    ((i + 1, j), (i, j)) ∈ cylGridArcs k := by
  unfold cylGridArcs
  refine Finset.mem_union_right _ ?_
  exact Finset.mem_image.2 ⟨(i, j), by simp [hi, hj, hev], rfl⟩

/-- The least integer of Johnson et al. 2001 is unique. -/
theorem jrst_isTreeWidth_unique {V : Type} [DecidableEq V] {D : Digraph V} {k k' : ℤ}
    (h : JRST.IsTreeWidth D k) (h' : JRST.IsTreeWidth D k') : k = k' :=
  le_antisymm (h.2 k' h'.1) (h'.2 k h.1)

/-- A tree-decomposition has a node. -/
theorem IsTreeDecomp.nonempty {W : Type} [DecidableEq W] {G : SimpleGraph W} {n : ℕ}
    {T : SimpleGraph (Fin n)} {bag : Fin n → Finset W} (h : IsTreeDecomp G T bag) :
    Nonempty (Fin n) := h.1.1.nonempty

/-- The decomposition with one node and one bag. -/
theorem isTreeDecomp_single {W : Type} [DecidableEq W] [Fintype W] (G : SimpleGraph W) :
    IsTreeDecomp G (⊥ : SimpleGraph (Fin 1)) (fun _ => Finset.univ) :=
  ⟨SimpleGraph.IsTree.of_subsingleton, fun _ => ⟨0, Finset.mem_univ _⟩,
    fun _ _ _ => ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩, fun _ _ _ _ => by simp⟩

end Undirected

section Butterfly

open Paper.Defs

variable {V W X : Type} [DecidableEq V] [DecidableEq W]

/-- Butterfly contractions are sequences of operations. -/
theorem ButterflyContracts.toOps {F G : Digraph V} (h : ButterflyContracts F G) : ButterflyOps F G := by
  induction h with
  | refl F => exact ButterflyOps.refl F
  | step F G u v h hc _ ih => exact ButterflyOps.contr F G u v h hc ih

/-- Sequences of operations compose. -/
theorem ButterflyOps.trans' {F G H : Digraph V} (h₁ : ButterflyOps F G) (h₂ : ButterflyOps G H) :
    ButterflyOps F H := by
  induction h₁ with
  | refl F => exact h₂
  | del F F' G hF _ ih => exact ButterflyOps.del F F' H hF (ih h₂)
  | contr F G u v h hc _ ih => exact ButterflyOps.contr F H u v h hc (ih h₂)

omit [DecidableEq V] [DecidableEq W] in
/-- Isomorphisms compose. -/
theorem IsIso.trans' {A : Digraph V} {B : Digraph W} {C : Digraph X} (h₁ : IsIso A B)
    (h₂ : IsIso B C) : IsIso A C := by
  obtain ⟨f, hf, hfa⟩ := h₁
  obtain ⟨g, hg, hga⟩ := h₂
  refine ⟨g ∘ f, hg.comp hf, fun a ha b hb => ?_⟩
  rw [hfa a ha b hb, hga _ (hf.mapsTo ha) _ (hf.mapsTo hb)]
  rfl

omit [DecidableEq V] in
/-- The preimage of a subgraph under an isomorphism. -/
theorem IsIso.restrict {G : Digraph V} {M : Digraph W} {F : Digraph W} (h : IsIso G M)
    (hF : F.IsSubgraph M) : ∃ F' : Digraph V, F'.IsSubgraph G ∧ IsIso F' F := by
  classical
  obtain ⟨f, hf, hfa⟩ := h
  let F' : Digraph V :=
    { verts := G.verts.filter (fun x => f x ∈ F.verts)
      arcs := G.arcs.filter (fun e => (f e.1, f e.2) ∈ F.arcs)
      arcs_sub := by
        intro e he
        rw [Finset.mem_filter] at he
        have h1 := G.arcs_sub e he.1
        have h2 := F.arcs_sub _ he.2
        exact ⟨Finset.mem_filter.2 ⟨h1.1, h2.1⟩, Finset.mem_filter.2 ⟨h1.2, h2.2⟩⟩
      loopless := fun e he => G.loopless e (Finset.mem_filter.1 he).1 }
  refine ⟨F', ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩, f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    exact (Finset.mem_filter.1 hx).2
  · intro x hx y hy hxy
    exact hf.injOn (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hy).1 hxy
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hf.surjOn (hF.1 hy)
    exact ⟨x, Finset.mem_filter.2 ⟨hx, hy⟩, rfl⟩
  · intro a ha b hb
    have ha' := (Finset.mem_filter.1 ha).1
    have hb' := (Finset.mem_filter.1 hb).1
    simp only [F', Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · intro h'
      exact ⟨(hfa a ha' b hb').2 (hF.2 h'), h'⟩

/-- Butterfly contraction commutes with isomorphisms. -/
theorem IsIso.contract {A : Digraph V} {B : Digraph W} (f : V → W) (hf : Set.BijOn f A.verts B.verts)
    (hfa : ∀ a ∈ A.verts, ∀ b ∈ A.verts, ((a, b) ∈ A.arcs ↔ (f a, f b) ∈ B.arcs))
    {u v : V} (h : (u, v) ∈ A.arcs) (h' : (f u, f v) ∈ B.arcs) :
    (IsContractibleArc B (f u) (f v) → IsContractibleArc A u v) ∧
    IsIso (Paper.Defs.contract A u v h) (Paper.Defs.contract B (f u) (f v) h') := by
  have hu : u ∈ A.verts := (A.arcs_sub _ h).1
  have hv : v ∈ A.verts := (A.arcs_sub _ h).2
  have inj : ∀ x ∈ A.verts, ∀ y ∈ A.verts, f x = f y → x = y := fun x hx y hy hxy =>
    hf.injOn hx hy hxy
  have hm : ∀ x ∈ A.verts, f (mergeInto u v x) = mergeInto (f u) (f v) (f x) := by
    intro x hx
    unfold mergeInto
    by_cases hxv : x = v
    · simp [hxv]
    · have : f x ≠ f v := fun h => hxv (inj x hx v hv h)
      simp [hxv, this]
  have hmv : ∀ x ∈ A.verts, mergeInto u v x ∈ A.verts := by
    intro x hx; unfold mergeInto; split_ifs <;> assumption
  refine ⟨?_, f, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨-, hc | hc⟩
    · refine ⟨h, Or.inl fun e he he1 => ?_⟩
      have h1 := A.arcs_sub e he
      have := hc (f e.1, f e.2) ((hfa _ h1.1 _ h1.2).1 he) (by simp [he1])
      simp only [Prod.mk.injEq] at this
      exact Prod.ext he1 (inj _ h1.2 _ hv this.2)
    · refine ⟨h, Or.inr fun e he he2 => ?_⟩
      have h1 := A.arcs_sub e he
      have := hc (f e.1, f e.2) ((hfa _ h1.1 _ h1.2).1 he) (by simp [he2])
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (inj _ h1.1 _ hu this.1) he2
  · intro x hx
    simp only [Paper.Defs.contract, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe,
      Set.mem_singleton_iff] at hx ⊢
    exact ⟨hf.mapsTo hx.1, fun h => hx.2 (inj x hx.1 v hv h)⟩
  · intro x hx y hy hxy
    simp only [Paper.Defs.contract, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe] at hx hy
    exact inj x hx.1 y hy.1 hxy
  · intro y hy
    simp only [Paper.Defs.contract, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe,
      Set.mem_singleton_iff] at hy
    obtain ⟨x, hx, rfl⟩ := hf.surjOn hy.1
    refine ⟨x, ?_, rfl⟩
    simp only [Paper.Defs.contract, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe,
      Set.mem_singleton_iff]
    exact ⟨hx, fun h => hy.2 (by rw [h])⟩
  · intro a ha b hb
    have ha' := Finset.mem_of_mem_erase ha
    have hb' := Finset.mem_of_mem_erase hb
    simp only [Paper.Defs.contract, Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨⟨e, ⟨hne, he⟩, hee⟩, hab⟩
      have h1 := A.arcs_sub e he
      simp only [Prod.mk.injEq] at hee
      refine ⟨⟨(f e.1, f e.2), ⟨?_, (hfa _ h1.1 _ h1.2).1 he⟩, ?_⟩, ?_⟩
      · intro h''
        simp only [Prod.mk.injEq] at h''
        exact hne (Prod.ext (inj _ h1.1 _ hu h''.1) (inj _ h1.2 _ hv h''.2))
      · simp only [← hm _ h1.1, ← hm _ h1.2, hee.1, hee.2]
      · exact fun h'' => hab (inj _ ha' _ hb' h'')
    · rintro ⟨⟨e', ⟨hne, he'⟩, hee⟩, hab⟩
      have h1 := B.arcs_sub e' he'
      obtain ⟨x₁, hx₁, hfx₁⟩ := hf.surjOn h1.1
      obtain ⟨x₂, hx₂, hfx₂⟩ := hf.surjOn h1.2
      have hx : (x₁, x₂) ∈ A.arcs := (hfa _ hx₁ _ hx₂).2 (by rw [hfx₁, hfx₂]; exact he')
      simp only [Prod.mk.injEq] at hee
      refine ⟨⟨(x₁, x₂), ⟨?_, hx⟩, ?_⟩, ?_⟩
      · intro h''
        simp only [Prod.mk.injEq] at h''
        apply hne
        exact Prod.ext (by rw [← hfx₁, h''.1]) (by rw [← hfx₂, h''.2])
      · simp only [Prod.mk.injEq]
        refine ⟨inj _ (hmv _ hx₁) _ ha' ?_, inj _ (hmv _ hx₂) _ hb' ?_⟩
        · rw [hm _ hx₁, hfx₁, hee.1]
        · rw [hm _ hx₂, hfx₂, hee.2]
      · intro h''; subst h''; exact hab rfl

/-- Butterfly contractions can be transported along an isomorphism (to its source). -/
theorem IsIso.butterflyContracts {A : Digraph V} {B B₂ : Digraph W} (hAB : IsIso A B)
    (hB : ButterflyContracts B B₂) : ∃ A₂, ButterflyContracts A A₂ ∧ IsIso A₂ B₂ := by
  induction hB generalizing A with
  | refl B => exact ⟨A, ButterflyContracts.refl A, hAB⟩
  | step B B₂ u' v' h hc _ ih =>
    obtain ⟨f, hf, hfa⟩ := hAB
    have h1 := B.arcs_sub _ h
    obtain ⟨u, hu, rfl⟩ := hf.surjOn h1.1
    obtain ⟨v, hv, rfl⟩ := hf.surjOn h1.2
    have hA : (u, v) ∈ A.arcs := (hfa u hu v hv).2 h
    obtain ⟨hcA, hiso⟩ := IsIso.contract f hf hfa hA h
    obtain ⟨A₂, hA₂, hiso₂⟩ := ih hiso
    exact ⟨A₂, ButterflyContracts.step A A₂ u v hA (hcA hc) hA₂, hiso₂⟩

end Butterfly

section CylGridData

open Paper.Defs

variable {V : Type} [DecidableEq V]

/-- The four classes of arcs of `G_k`. -/
theorem mem_cylGridArcs {k : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)} :
    e ∈ cylGridArcs k ↔
      (∃ i j, (1 ≤ i ∧ i ≤ k) ∧ (1 ≤ j ∧ j ≤ 2 * k - 1) ∧ e = ((i, j), (i, j + 1))) ∨
      (∃ i, (1 ≤ i ∧ i ≤ k) ∧ e = ((i, 2 * k), (i, 1))) ∨
      (∃ i j, (1 ≤ i ∧ i ≤ k - 1) ∧ (1 ≤ j ∧ j ≤ 2 * k) ∧ j % 2 = 1 ∧ e = ((i, j), (i + 1, j))) ∨
      (∃ i j, (1 ≤ i ∧ i ≤ k - 1) ∧ (1 ≤ j ∧ j ≤ 2 * k) ∧ j % 2 = 0 ∧ e = ((i + 1, j), (i, j))) := by
  unfold cylGridArcs
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Prod.exists]
  constructor
  · rintro (((⟨i, j, h, rfl⟩ | ⟨i, h, rfl⟩) | ⟨i, j, h, rfl⟩) | ⟨i, j, h, rfl⟩)
    · exact Or.inl ⟨i, j, h.1, h.2, rfl⟩
    · exact Or.inr (Or.inl ⟨i, h, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, j, h.1.1, h.1.2, h.2, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, j, h.1.1, h.1.2, h.2, rfl⟩))
  · rintro (⟨i, j, h1, h2, rfl⟩ | ⟨i, h, rfl⟩ | ⟨i, j, h1, h2, h3, rfl⟩ | ⟨i, j, h1, h2, h3, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨i, j, ⟨h1, h2⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i, h, rfl⟩))
    · exact Or.inl (Or.inr ⟨i, j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩)
    · exact Or.inr ⟨i, j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩

/-- Membership of `v_{i,j}` in `C_i` and `P_j`. -/
theorem IsCylGridData.mem {F : Digraph V} {k : ℕ} {C P : ℕ → Digraph V} {v : ℕ → ℕ → V}
    (h : IsCylGridData F k C P v) {i j : ℕ} (hi : i ∈ Finset.Icc 1 k) (hj : j ∈ Finset.Icc 1 (2 * k)) :
    v i j ∈ (C i).verts ∧ v i j ∈ (P j).verts := by
  have := h.2.2.2.2.2.1 i hi j hj
  have hm : v i j ∈ (C i).verts ∩ (P j).verts := by rw [this]; exact Finset.mem_singleton_self _
  exact Finset.mem_inter.1 hm

end CylGridData

section CylGridLists

open Paper.Defs

/-- The pairs of consecutive entries of `g s, g (s+1), …, g (s+n-1)`. -/
theorem mem_listArcs_map_range' {α : Type} (g : ℕ → α) (s n : ℕ) (e : α × α) :
    e ∈ listArcs ((List.range' s n).map g) ↔ ∃ b, s ≤ b ∧ b + 1 < s + n ∧ e = (g b, g (b + 1)) := by
  induction n generalizing s with
  | zero => simp only [List.range'_zero, List.map_nil, listArcs_nil, List.not_mem_nil, false_iff,
      not_exists, not_and]; intro x h1 h2; omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
        listArcs_singleton, List.not_mem_nil, false_iff, not_exists, not_and]
      intro b h1 h2; omega
    | succ m =>
      rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, listArcs_cons_cons,
        List.mem_cons, ← List.map_cons, ← List.range'_succ, ih]
      constructor
      · rintro (rfl | ⟨b, h1, h2, rfl⟩)
        · exact ⟨s, le_rfl, by omega, rfl⟩
        · exact ⟨b, by omega, by omega, rfl⟩
      · rintro ⟨b, h1, h2, rfl⟩
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · left; subst h; rfl
        · right; exact ⟨b, by omega, by omega, rfl⟩

/-- The cycle `C_i` of `G_k`: the list `(i,1), …, (i,2k)`. -/
def cycL (k i : ℕ) : List (ℕ × ℕ) := (List.range' 1 (2 * k)).map (fun b => (i, b))

/-- The path `P_j` of `G_k`: `(1,j), …, (k,j)` for odd `j`, and the reverse for even `j`. -/
def pthL (k j : ℕ) : List (ℕ × ℕ) :=
  if j % 2 = 1 then (List.range' 1 k).map (fun a => (a, j))
  else ((List.range' 1 k).map (fun a => (a, j))).reverse

theorem mem_cycL {k i : ℕ} {x : ℕ × ℕ} : x ∈ cycL k i ↔ x.1 = i ∧ 1 ≤ x.2 ∧ x.2 ≤ 2 * k := by
  unfold cycL
  rw [List.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [List.mem_range'_1] at hb
    exact ⟨rfl, hb.1, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨x.2, by rw [List.mem_range'_1]; omega, by rw [← h1]⟩

theorem mem_pthL {k j : ℕ} {x : ℕ × ℕ} : x ∈ pthL k j ↔ x.2 = j ∧ 1 ≤ x.1 ∧ x.1 ≤ k := by
  have : x ∈ (List.range' 1 k).map (fun a => (a, j)) ↔ x.2 = j ∧ 1 ≤ x.1 ∧ x.1 ≤ k := by
    rw [List.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [List.mem_range'_1] at hb
      exact ⟨rfl, hb.1, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨x.1, by rw [List.mem_range'_1]; omega, by rw [← h1]⟩
  unfold pthL
  split_ifs
  · exact this
  · rw [List.mem_reverse]; exact this

theorem cycL_take {k i : ℕ} (hk : 1 ≤ k) : (cycL k i).take 1 = [(i, 1)] := by
  unfold cycL
  obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 1 := ⟨2 * k - 1, by omega⟩
  rw [hm, List.range'_succ, List.map_cons]
  simp

theorem cycL_getLast? {k i : ℕ} (hk : 1 ≤ k) : (cycL k i).getLast? = some (i, 2 * k) := by
  unfold cycL
  rw [List.getLast?_map, List.getLast?_range', ite_eq_right (by omega)]
  simp only [Option.map_some]
  congr 2
  omega

theorem cycL_head? {k i : ℕ} (hk : 1 ≤ k) : (cycL k i).head? = some (i, 1) := by
  unfold cycL
  rw [List.head?_map, List.head?_range', ite_eq_right (by omega)]
  rfl

theorem mem_listArcs_cycL {k i : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)} :
    e ∈ listArcs (cycL k i) ↔ ∃ b, 1 ≤ b ∧ b ≤ 2 * k - 1 ∧ e = ((i, b), (i, b + 1)) := by
  unfold cycL
  rw [mem_listArcs_map_range']
  constructor
  · rintro ⟨b, h1, h2, rfl⟩; exact ⟨b, h1, by omega, rfl⟩
  · rintro ⟨b, h1, h2, rfl⟩; exact ⟨b, h1, by omega, rfl⟩

theorem mem_listArcs_pthL {k j : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)} :
    e ∈ listArcs (pthL k j) ↔ ∃ a, 1 ≤ a ∧ a ≤ k - 1 ∧
      e = if j % 2 = 1 then ((a, j), (a + 1, j)) else ((a + 1, j), (a, j)) := by
  unfold pthL
  split_ifs with hj
  · rw [mem_listArcs_map_range']
    constructor
    · rintro ⟨b, h1, h2, rfl⟩; exact ⟨b, h1, by omega, rfl⟩
    · rintro ⟨b, h1, h2, rfl⟩; exact ⟨b, h1, by omega, rfl⟩
  · rw [mem_listArcs_reverse, mem_listArcs_map_range']
    constructor
    · rintro ⟨b, h1, h2, he⟩
      refine ⟨b, h1, by omega, ?_⟩
      rw [← Prod.swap_swap e, he]; rfl
    · rintro ⟨b, h1, h2, rfl⟩; exact ⟨b, h1, by omega, rfl⟩

theorem cycL_nodup (k i : ℕ) : (cycL k i).Nodup := by
  unfold cycL
  refine List.Nodup.map (fun a b h => ?_) List.nodup_range'
  simpa using h

theorem pthL_nodup (k j : ℕ) : (pthL k j).Nodup := by
  have : ((List.range' 1 k).map (fun a => (a, j))).Nodup :=
    List.Nodup.map (fun a b h => by simpa using h) List.nodup_range'
  unfold pthL
  split_ifs
  · exact this
  · exact List.nodup_reverse.2 this

theorem cycGraph_verts {k i : ℕ} (hk : 1 ≤ k) :
    (cycleGraph (cycL k i)).verts = (Finset.Icc 1 (2 * k)).image (fun j => (i, j)) := by
  ext x
  rw [cycleGraph, mem_listGraph_verts, cycL_take hk, List.mem_append, Finset.mem_image]
  constructor
  · rintro (h | h)
    · rw [mem_cycL] at h
      exact ⟨x.2, by simp; omega, by rw [← h.1]⟩
    · rw [List.mem_singleton] at h
      exact ⟨1, by simp; omega, h.symm⟩
  · rintro ⟨j, hj, rfl⟩
    left; rw [mem_cycL]; simp at hj; exact ⟨rfl, hj⟩

theorem cycGraph_arcs {k i : ℕ} (hk : 1 ≤ k) :
    (cycleGraph (cycL k i)).arcs =
      (Finset.Icc 1 (2 * k - 1)).image (fun j => ((i, j), (i, j + 1))) ∪ {((i, 2 * k), (i, 1))} := by
  ext e
  rw [cycleGraph, mem_listGraph_arcs, cycL_take hk, mem_listArcs_append, Finset.mem_union,
    Finset.mem_image, Finset.mem_singleton, mem_listArcs_cycL, cycL_getLast? hk]
  simp only [listArcs_singleton, List.not_mem_nil, List.head?_cons, Option.some.injEq, false_or]
  constructor
  · rintro ⟨⟨b, h1, h2, rfl⟩ | ⟨h1, h2⟩, -⟩
    · exact Or.inl ⟨b, by simp; omega, rfl⟩
    · exact Or.inr (Prod.ext h1.symm h2.symm)
  · rintro (⟨b, hb, rfl⟩ | rfl)
    · simp at hb
      exact ⟨Or.inl ⟨b, hb.1, hb.2, rfl⟩, by simp⟩
    · refine ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩
      simp only [ne_eq, Prod.mk.injEq, true_and]
      omega

theorem pthGraph_verts (k j : ℕ) :
    (listGraph (pthL k j)).verts = (Finset.Icc 1 k).image (fun i => (i, j)) := by
  ext x
  rw [mem_listGraph_verts, mem_pthL, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨x.1, by simp; omega, by rw [← h1]⟩
  · rintro ⟨i, hi, rfl⟩
    simp at hi; exact ⟨rfl, hi⟩

theorem pthGraph_arcs (k j : ℕ) :
    (listGraph (pthL k j)).arcs = if j % 2 = 1 then (Finset.Icc 1 (k - 1)).image (fun i => ((i, j), (i + 1, j)))
      else (Finset.Icc 1 (k - 1)).image (fun i => ((i + 1, j), (i, j))) := by
  ext e
  rw [mem_listGraph_arcs, mem_listArcs_pthL]
  split_ifs with hj
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨a, h1, h2, rfl⟩, -⟩; exact ⟨a, by simp; omega, rfl⟩
    · rintro ⟨a, ha, rfl⟩; simp at ha; exact ⟨⟨a, ha.1, ha.2, rfl⟩, by simp⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨a, h1, h2, rfl⟩, -⟩; exact ⟨a, by simp; omega, rfl⟩
    · rintro ⟨a, ha, rfl⟩; simp at ha; exact ⟨⟨a, ha.1, ha.2, rfl⟩, by simp⟩

end CylGridLists

section Arborescences

open Paper.Defs

variable {T : Type}

/-- A walk with at least two vertices ends with an arc. -/
theorem exists_last_arc {D : Digraph T} {W : List T} {y : T} (hW : IsWalk D W) (hy : EndsAt W y)
    (hlen : 2 ≤ W.length) : ∃ a W', W = W' ++ [y] ∧ IsWalk D W' ∧ EndsAt W' a ∧ (a, y) ∈ D.arcs := by
  obtain ⟨W', rfl⟩ : ∃ W', W = W' ++ [y] := ⟨_, EndsAt.eq_dropLast_append hy⟩
  have hne : W' ≠ [] := by rintro rfl; simp at hlen
  obtain ⟨a, ha⟩ := exists_endsAt hne
  refine ⟨a, W', rfl, IsWalk.infix hW (List.prefix_append _ _).isInfix hne, ha, ?_⟩
  apply IsWalk.mem_arcs hW
  rw [mem_listArcs_append]
  exact Or.inr (Or.inr ⟨ha, rfl⟩)

/-- A walk with one vertex. -/
theorem eq_singleton_of_length_one {W : List T} {y : T} (hy : EndsAt W y) (hlen : W.length = 1) :
    W = [y] := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
  simp [EndsAt] at hy
  rw [hy]

/-- Vertices reachable from a set closed under out-arcs stay in it. -/
theorem mem_of_walk_closed {D : Digraph T} {S : Finset T}
    (hS : ∀ e ∈ D.arcs, e.1 ∈ S → e.2 ∈ S) :
    ∀ (W : List T) (u y : T), IsWalk D W → StartsAt W u → EndsAt W y → u ∈ S → y ∈ S := by
  intro W
  induction W with
  | nil => intro u y hW; exact absurd rfl hW.1
  | cons a W ih =>
    intro u y hW hu hy huS
    have hau : a = u := by simpa [StartsAt] using hu
    subst hau
    cases W with
    | nil =>
      have : a = y := by simpa [EndsAt] using hy
      rw [← this]; exact huS
    | cons c W =>
      have hac : (a, c) ∈ D.arcs := (isWalk_cons_cons.1 hW).1
      exact ih c y (isWalk_cons_cons.1 hW).2 rfl ((endsAt_cons_of_ne_nil (by simp)).1 hy)
        (hS _ hac huS)

/-- Paths of a concrete digraph can be checked by `decide`. -/
theorem isPath_iff_listArcs {D : Digraph T} {Q : List T} :
    IsPath D Q ↔ (Q ≠ [] ∧ (∀ v ∈ Q, v ∈ D.verts) ∧ ∀ e ∈ listArcs Q, e ∈ D.arcs) ∧ Q.Nodup := by
  unfold IsPath; rw [isWalk_iff_listArcs]

variable [DecidableEq T]

/-- In-tree data of an arborescence: the root `r` reaches every vertex, has in-degree `0`, and every
other vertex has in-degree `1`. -/
def InArb (Y : Digraph T) (r : T) : Prop :=
  r ∈ Y.verts ∧ (∀ y ∈ Y.verts, Reachable Y r y) ∧ Y.inDeg r = 0 ∧
    ∀ y ∈ Y.verts, y ≠ r → Y.inDeg y = 1

/-- The edges of the underlying graph correspond to the arcs up to reversal. -/
theorem card_edgeSet_underlyingGraph (Y : Digraph T) :
    Nat.card (underlyingGraph Y).edgeSet = (Y.arcs.image (fun e => s(e.1, e.2))).card := by
  rw [← Set.ncard_coe_finset, Nat.card_coe_set_eq]
  have hinj : Function.Injective (Sym2.map (fun x : Y.verts => x.1)) :=
    Sym2.map.injective Subtype.val_injective
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext w
  simp only [Set.mem_image, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨z, hz, rfl⟩
    induction z using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet, underlyingGraph, SimpleGraph.fromRel_adj] at hz
      rcases hz.2 with h | h
      · exact ⟨(a.1, b.1), h, rfl⟩
      · exact ⟨(b.1, a.1), h, by simp [Sym2.eq_swap]⟩
  · rintro ⟨e, he, rfl⟩
    have h1 := Y.arcs_sub e he
    refine ⟨s(⟨e.1, h1.1⟩, ⟨e.2, h1.2⟩), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeSet, underlyingGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun h => Y.loopless e he (congrArg Subtype.val h), Or.inl he⟩

/-- The in-degrees sum to the number of arcs. -/
theorem sum_inDeg (Y : Digraph T) : ∑ y ∈ Y.verts, Y.inDeg y = Y.arcs.card := by
  unfold Digraph.inDeg
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e => e.2) (t := Y.verts)]
  exact fun e he => (Y.arcs_sub e he).2

/-- A vertex reachable from another one has positive in-degree. -/
theorem inDeg_pos_of_reachable {Y : Digraph T} {r y : T} (h : Reachable Y r y) (hne : y ≠ r) :
    0 < Y.inDeg y := by
  obtain ⟨Q, hQ, hs, he⟩ := h
  have hlen : 2 ≤ Q.length := by
    by_contra hl
    have : Q.length = 1 := by have := List.length_pos_iff.2 hQ.1.1; omega
    rw [eq_singleton_of_length_one he this] at hs
    simp [StartsAt] at hs
    exact hne hs
  obtain ⟨a, -, -, -, -, ha⟩ := exists_last_arc hQ.1 he hlen
  unfold Digraph.inDeg
  exact Finset.card_pos.2 ⟨(a, y), Finset.mem_filter.2 ⟨ha, rfl⟩⟩

omit [DecidableEq T] in
/-- A directed walk gives a walk of the underlying graph. -/
theorem reachable_underlying {Y : Digraph T} :
    ∀ (W : List T) (a b : T) (ha : a ∈ Y.verts) (hb : b ∈ Y.verts), IsWalk Y W → StartsAt W a →
      EndsAt W b → (underlyingGraph Y).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  intro W
  induction W with
  | nil => intro a b _ _ hW; exact absurd rfl hW.1
  | cons x W ih =>
    intro a b ha hb hW hs he
    have hxa : x = a := by simpa [StartsAt] using hs
    subst hxa
    cases W with
    | nil =>
      have : x = b := by simpa [EndsAt] using he
      subst this; rfl
    | cons c W =>
      have hxc : (x, c) ∈ Y.arcs := (isWalk_cons_cons.1 hW).1
      have hc : c ∈ Y.verts := (Y.arcs_sub _ hxc).2
      refine SimpleGraph.Reachable.trans ?_ (ih c b hc hb (isWalk_cons_cons.1 hW).2 rfl
        ((endsAt_cons_of_ne_nil (by simp)).1 he))
      apply SimpleGraph.Adj.reachable
      rw [underlyingGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => Y.loopless _ hxc (congrArg Subtype.val h), Or.inl hxc⟩

omit [DecidableEq T] in
theorem connected_of_root {Y : Digraph T} {r : T} (hr : r ∈ Y.verts)
    (hreach : ∀ y ∈ Y.verts, Reachable Y r y) : (underlyingGraph Y).Connected := by
  refine (SimpleGraph.connected_iff _).2 ⟨fun a b => ?_, ⟨⟨r, hr⟩⟩⟩
  have hra : (underlyingGraph Y).Reachable ⟨r, hr⟩ a := by
    obtain ⟨Q, hQ, hs, he⟩ := hreach a.1 a.2
    exact reachable_underlying Q r a.1 hr a.2 hQ.1 hs he
  have hrb : (underlyingGraph Y).Reachable ⟨r, hr⟩ b := by
    obtain ⟨Q, hQ, hs, he⟩ := hreach b.1 b.2
    exact reachable_underlying Q r b.1 hr b.2 hQ.1 hs he
  exact hra.symm.trans hrb

omit [DecidableEq T] in
theorem nat_card_verts (Y : Digraph T) : Nat.card Y.verts = Y.verts.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The paper's arborescences are the in-trees with a root. -/
theorem isArborescence_iff_inArb (Y : Digraph T) (r : T) : IsArborescence Y r ↔ InArb Y r := by
  constructor
  · rintro ⟨hanti, htree, hr, hreach⟩
    have hcard := (SimpleGraph.isTree_iff_connected_and_card.1 htree).2
    rw [card_edgeSet_underlyingGraph, nat_card_verts] at hcard
    have hinj : Set.InjOn (fun e : T × T => s(e.1, e.2)) Y.arcs := by
      intro e he f hf hef
      simp only [Sym2.eq_iff] at hef
      rcases hef with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        apply hanti e he
        rw [show (e.2, e.1) = f from Prod.ext h2 h1]; exact hf
    rw [Finset.card_image_of_injOn hinj] at hcard
    have hsum := sum_inDeg Y
    rw [← Finset.add_sum_erase _ _ hr] at hsum
    have hpos : ∀ y ∈ Y.verts.erase r, 1 ≤ Y.inDeg y := fun y hy =>
      inDeg_pos_of_reachable (hreach y (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy)
    have hle : ∑ y ∈ Y.verts.erase r, 1 ≤ ∑ y ∈ Y.verts.erase r, Y.inDeg y := Finset.sum_le_sum hpos
    have hcount : ∑ y ∈ Y.verts.erase r, (1 : ℕ) = Y.verts.card - 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hr]
    have h0 : Y.inDeg r = 0 := by omega
    have heq : ∑ y ∈ Y.verts.erase r, Y.inDeg y = ∑ y ∈ Y.verts.erase r, 1 := by omega
    have heq' := (Finset.sum_eq_sum_iff_of_le hpos).1 heq.symm
    exact ⟨hr, hreach, h0, fun y hy hyr => (heq' y (Finset.mem_erase.2 ⟨hyr, hy⟩)).symm⟩
  · rintro ⟨hr, hreach, h0, h1⟩
    have hsum := sum_inDeg Y
    rw [← Finset.add_sum_erase _ _ hr, h0, zero_add,
      Finset.sum_congr rfl (fun y hy => h1 y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)),
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hr] at hsum
    have hconn := connected_of_root hr hreach
    have hle := hconn.card_vert_le_card_edgeSet_add_one
    rw [card_edgeSet_underlyingGraph, nat_card_verts] at hle
    have hle' : (Y.arcs.image (fun e => s(e.1, e.2))).card ≤ Y.arcs.card := Finset.card_image_le
    have hpos : 1 ≤ Y.verts.card := Finset.card_pos.2 ⟨r, hr⟩
    have himg : (Y.arcs.image (fun e => s(e.1, e.2))).card = Y.arcs.card := by omega
    refine ⟨fun e he hrev => ?_, ?_, hr, hreach⟩
    · have hinj := Finset.card_image_iff.1 himg
      have := hinj hrev he (by simp [Sym2.eq_swap])
      exact Y.loopless e he (congrArg Prod.fst this).symm
    · rw [SimpleGraph.isTree_iff_connected_and_card, card_edgeSet_underlyingGraph, nat_card_verts]
      exact ⟨hconn, by omega⟩

/-- In an in-tree, walks from the root are unique. -/
theorem InArb.walk_unique {Y : Digraph T} {r : T} (h : InArb Y r) :
    ∀ n, ∀ W₁ W₂ : List T, ∀ y, W₁.length + W₂.length ≤ n → IsWalk Y W₁ → StartsAt W₁ r →
      EndsAt W₁ y → IsWalk Y W₂ → StartsAt W₂ r → EndsAt W₂ y → W₁ = W₂ := by
  have hnor : ∀ a, (a, r) ∉ Y.arcs := by
    intro a ha
    have hm : (a, r) ∈ Y.arcs.filter (fun e => e.2 = r) := Finset.mem_filter.2 ⟨ha, rfl⟩
    have h0 := h.2.2.1
    unfold Digraph.inDeg at h0
    rw [Finset.card_eq_zero] at h0
    rw [h0] at hm; simp at hm
  have hone : ∀ a b y, (a, y) ∈ Y.arcs → (b, y) ∈ Y.arcs → a = b := by
    intro a b y ha hb
    have hy : y ∈ Y.verts := (Y.arcs_sub _ ha).2
    have hyr : y ≠ r := fun e => hnor a (e ▸ ha)
    have h1 := h.2.2.2 y hy hyr
    unfold Digraph.inDeg at h1
    have := Finset.card_le_one.1 h1.le (a, y) (Finset.mem_filter.2 ⟨ha, rfl⟩) (b, y)
      (Finset.mem_filter.2 ⟨hb, rfl⟩)
    exact (Prod.mk.inj this).1
  intro n
  induction n with
  | zero =>
    intro W₁ W₂ y hn hW₁
    have := List.length_pos_iff.2 hW₁.1
    omega
  | succ n ih =>
    intro W₁ W₂ y hn hW₁ hs₁ he₁ hW₂ hs₂ he₂
    have hl₁ := List.length_pos_iff.2 hW₁.1
    have hl₂ := List.length_pos_iff.2 hW₂.1
    by_cases h₁ : W₁.length = 1
    · rw [eq_singleton_of_length_one he₁ h₁] at hs₁ ⊢
      have hyr : y = r := by simpa [StartsAt] using hs₁
      by_cases h₂ : W₂.length = 1
      · rw [eq_singleton_of_length_one he₂ h₂]
      · obtain ⟨a, -, -, -, -, ha⟩ := exists_last_arc hW₂ he₂ (by omega)
        exact absurd (hyr ▸ ha) (hnor a)
    · by_cases h₂ : W₂.length = 1
      · rw [eq_singleton_of_length_one he₂ h₂] at hs₂ ⊢
        have hyr : y = r := by simpa [StartsAt] using hs₂
        obtain ⟨a, -, -, -, -, ha⟩ := exists_last_arc hW₁ he₁ (by omega)
        exact absurd (hyr ▸ ha) (hnor a)
      · obtain ⟨a₁, W₁', rfl, hW₁', he₁', ha₁⟩ := exists_last_arc hW₁ he₁ (by omega)
        obtain ⟨a₂, W₂', rfl, hW₂', he₂', ha₂⟩ := exists_last_arc hW₂ he₂ (by omega)
        have := hone a₁ a₂ y ha₁ ha₂
        subst this
        have hs₁' := (startsAt_append_of_ne_nil hW₁'.1).1 hs₁
        have hs₂' := (startsAt_append_of_ne_nil hW₂'.1).1 hs₂
        simp only [List.length_append, List.length_singleton] at hn
        rw [ih W₁' W₂' a₁ (by omega) hW₁' hs₁' he₁' hW₂' hs₂' he₂']

/-- The arborescences of Johnson et al. 2001 are the in-trees with a root. -/
theorem jrst_isArborescence_iff_inArb (hC : Paper.Statements.sec_prelim_digraphs.reach_iff_walk)
    (R : Digraph ℕ) (r₀ : ℕ) :
    JRST.IsArborescence R r₀ ↔ InArb R r₀ := by
  constructor
  · rintro ⟨hr, huniq⟩
    have hwalk : ∀ y ∈ R.verts, ∃ W, IsWalk R W ∧ StartsAt W r₀ ∧ EndsAt W y := fun y hy =>
      (huniq y hy).exists
    have hreach : ∀ y ∈ R.verts, Reachable R r₀ y := by
      intro y hy
      obtain ⟨W, hW, hs, he⟩ := hwalk y hy
      exact IsWalk.reachable hC hW hs he
    have hsing : ∀ y ∈ R.verts, ∀ W, IsWalk R W → StartsAt W r₀ → EndsAt W y →
        ∀ W', IsWalk R W' → StartsAt W' r₀ → EndsAt W' y → W = W' := by
      intro y hy W hW hs he W' hW' hs' he'
      exact (huniq y hy).unique ⟨hW, hs, he⟩ ⟨hW', hs', he'⟩
    -- extending a walk by an arc
    have hext : ∀ a y, (a, y) ∈ R.arcs → ∃ W, IsWalk R W ∧ StartsAt W r₀ ∧ EndsAt W a ∧
        IsWalk R (W ++ [y]) ∧ StartsAt (W ++ [y]) r₀ ∧ EndsAt (W ++ [y]) y := by
      intro a y ha
      have h1 := R.arcs_sub _ ha
      obtain ⟨W, hW, hs, he⟩ := hwalk a h1.1
      refine ⟨W, hW, hs, he, IsWalk.append hW (isWalk_singleton h1.2) he rfl ha,
        StartsAt.append hs _, by simp [EndsAt]⟩
    refine ⟨hr, hreach, ?_, fun y hy hyr => ?_⟩
    · unfold Digraph.inDeg
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨W, hW, -, -, hW', hs', he'⟩ := hext e.1 r₀ (by rw [← he.2]; exact he.1)
      have := hsing r₀ hr _ hW' hs' he' [r₀] (isWalk_singleton hr) rfl rfl
      have hl := congrArg List.length this
      simp only [List.length_append, List.length_singleton] at hl
      exact hW.1 (List.length_eq_zero_iff.1 (by omega))
    · have hpos := inDeg_pos_of_reachable (hreach y hy) hyr
      have hle : R.inDeg y ≤ 1 := by
        unfold Digraph.inDeg
        refine Finset.card_le_one.2 fun e he f hf => ?_
        rw [Finset.mem_filter] at he hf
        obtain ⟨W, hW, hs, hea, hW', hs', he'⟩ := hext e.1 y (by rw [← he.2]; exact he.1)
        obtain ⟨V', hV, hsV, hfa, hV', hsV', hfV'⟩ := hext f.1 y (by rw [← hf.2]; exact hf.1)
        have := hsing y hy _ hW' hs' he' _ hV' hsV' hfV'
        have hWV := List.append_cancel_right this
        subst hWV
        have := EndsAt.unique hea hfa
        exact Prod.ext this (he.2.trans hf.2.symm)
      omega
  · intro h
    refine ⟨h.1, fun y hy => ?_⟩
    obtain ⟨Q, hQ, hs, he⟩ := h.2.1 y hy
    refine ⟨Q, ⟨hQ.1, hs, he⟩, fun W ⟨hW, hsW, heW⟩ => ?_⟩
    exact InArb.walk_unique h _ W Q y le_rfl hW hsW heW hQ.1 hs he

end Arborescences

section Expansions

open Paper.Defs

section Lists

variable {V : Type}

theorem mem_of_mem_concat {A B : List V} {x : V} (h : x ∈ concat A B) : x ∈ A ∨ x ∈ B := by
  unfold concat at h
  rcases List.mem_append.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_of_mem_tail h)

/-- The concatenation `Q · R · Q'` of three walks with matching ends runs from the start of `Q` to
the end of `Q'` (from the well-definedness of the concatenation of walks, `hC`). -/
theorem concat3_startsAt_endsAt (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {D : Digraph V} {Q R Q' : List V} {x s t y : V} (hQ : IsWalk D Q) (hR : IsWalk D R)
    (hQ' : IsWalk D Q') (hQs : StartsAt Q x) (hQe : EndsAt Q s) (hRs : StartsAt R s)
    (hRe : EndsAt R t) (hQ's : StartsAt Q' t) (hQ'e : EndsAt Q' y) :
    StartsAt (concat (concat Q R) Q') x ∧ EndsAt (concat (concat Q R) Q') y := by
  classical
  obtain ⟨hW1, hS1, hE1⟩ := hC V D Q R s hQ hR hQe hRs
  obtain ⟨-, hS2, hE2⟩ := hC V D (concat Q R) Q' t hW1 hQ' (hE1 t hRe) hQ's
  exact ⟨hS2 x (hS1 x hQs), hE2 y hQ'e⟩

/-- A choice of a list with a property, if there is one. -/
noncomputable def chooseOr (p : List V → Prop) (d : List V) : List V :=
  open scoped Classical in if h : ∃ Q, p Q then Classical.choose h else d

theorem chooseOr_spec {p : List V → Prop} {d : List V} (h : ∃ Q, p Q) : p (chooseOr p d) := by
  unfold chooseOr
  rw [dite_eq_left h]
  exact Classical.choose_spec h

end Lists

section Hwl

theorem mem_HwlI {w j : ℕ} {x : ℕ × Bool × ℕ} : x ∈ HwlI w j ↔ x.1 = j ∧ x.2.1 = false ∧ x.2.2 < w := by
  unfold HwlI
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨rfl, rfl, Finset.mem_range.1 hi⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨x.2.2, Finset.mem_range.2 h3, by rw [← h1, ← h2]⟩

theorem mem_HwlO {w j : ℕ} {x : ℕ × Bool × ℕ} : x ∈ HwlO w j ↔ x.1 = j ∧ x.2.1 = true ∧ x.2.2 < w := by
  unfold HwlO
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨rfl, rfl, Finset.mem_range.1 hi⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨x.2.2, Finset.mem_range.2 h3, by rw [← h1, ← h2]⟩

theorem card_HwlI (w j : ℕ) : (HwlI w j).card = w := by
  unfold HwlI
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]

theorem card_HwlO (w j : ℕ) : (HwlO w j).card = w := by
  unfold HwlO
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]

variable {w ℓ : ℕ} {σ : ℕ → Equiv.Perm (Fin w)}

theorem HwlI_sub {j : ℕ} (hj : j ≤ ℓ) : HwlI w j ⊆ (Hwl w ℓ σ).verts := by
  intro x hx
  rw [mem_HwlI] at hx
  simp only [Hwl, HwlVerts, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and]
  omega

theorem HwlO_sub {j : ℕ} (hj : j ≤ ℓ) : HwlO w j ⊆ (Hwl w ℓ σ).verts := by
  intro x hx
  rw [mem_HwlO] at hx
  simp only [Hwl, HwlVerts, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and]
  omega

theorem arc_in {j : ℕ} (hj : j ≤ ℓ) {a b : ℕ × Bool × ℕ} (ha : a ∈ HwlI w j) (hb : b ∈ HwlO w j) :
    (a, b) ∈ (Hwl w ℓ σ).arcs := by
  rw [mem_HwlI] at ha; rw [mem_HwlO] at hb
  simp only [Hwl, HwlArcs]
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, a.2.2, b.2.2), ?_, ?_⟩))
  · simp only [Finset.mem_product, Finset.mem_range]; omega
  · obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
    simp only at ha hb
    rw [ha.1, ha.2.1, hb.1, hb.2.1]

theorem arc_chi {j : ℕ} (hj : j < ℓ) (i : Fin w) :
    (((j, true, (i : ℕ)), (j + 1, false, ((σ j i : Fin w) : ℕ))) ∈ (Hwl w ℓ σ).arcs) := by
  simp only [Hwl, HwlArcs]
  refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(j, i), ?_, rfl⟩))
  simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]; exact hj

theorem arc_ret {a b : ℕ × Bool × ℕ} (ha : a ∈ HwlO w ℓ) (hb : b ∈ HwlI w 0) :
    (a, b) ∈ (Hwl w ℓ σ).arcs := by
  rw [mem_HwlO] at ha; rw [mem_HwlI] at hb
  simp only [Hwl, HwlArcs]
  refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a.2.2, b.2.2), ?_, ?_⟩)
  · simp only [Finset.mem_product, Finset.mem_range]; omega
  · obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
    simp only at ha hb
    rw [ha.1, ha.2.1, hb.1, hb.2.1]

end Hwl

section Expansion

variable {V W : Type} [DecidableEq V] [DecidableEq W] {H : Digraph W} {D : Digraph V}
  {Z : W → Digraph V} {R : W × W → List V}

theorem exp_eq_of_mem_Z (hE : IsExpansion H D Z R) {u v : W} (hu : u ∈ H.verts)
    (hv : v ∈ H.verts) {x : V} (hxu : x ∈ (Z u).verts) (hxv : x ∈ (Z v).verts) : u = v := by
  by_contra hne
  exact Finset.disjoint_left.1 (hE.2.1 u hu v hv hne) hxu hxv

theorem exp_eq_of_mem_R (hE : IsExpansion H D Z R) {e f : W × W} (he : e ∈ H.arcs)
    (hf : f ∈ H.arcs) {x : V} (hxe : x ∈ R e) (hxf : x ∈ R f) : e = f := by
  by_contra hne
  exact Finset.disjoint_left.1 (hE.2.2.2.1 e he f hf hne) (List.mem_toFinset.2 hxe)
    (List.mem_toFinset.2 hxf)

/-- A vertex of `R_e` in some `Z_v` is the start (and `v = e.1`) or the end (and `v = e.2`). -/
theorem exp_mem_R_Z (hE : IsExpansion H D Z R) {e : W × W} (he : e ∈ H.arcs) {x : V}
    (hx : x ∈ R e) {v : W} (hv : v ∈ H.verts) (hxv : x ∈ (Z v).verts) :
    (v = e.1 ∧ StartsAt (R e) x) ∨ (v = e.2 ∧ EndsAt (R e) x) := by
  obtain ⟨⟨s, hs, hst⟩, ⟨t, ht, hen⟩, hm⟩ := hE.2.2.2.2 e he
  have h1 := H.arcs_sub e he
  rcases hm x hx (Finset.mem_biUnion.2 ⟨v, hv, hxv⟩) with h | h
  · have : x = s := StartsAt.unique h hst
    subst this
    exact Or.inl ⟨exp_eq_of_mem_Z hE hv h1.1 hxv hs, h⟩
  · have : x = t := EndsAt.unique h hen
    subst this
    exact Or.inr ⟨exp_eq_of_mem_Z hE hv h1.2 hxv ht, h⟩

theorem exp_isPath_union (hE : IsExpansion H D Z R) {e : W × W} (he : e ∈ H.arcs) :
    IsPath (expansionUnion H Z R) (R e) := by
  have hp := hE.2.2.1 e he
  refine IsPath.mono ?_ ⟨IsWalk.isWalk_listGraph hp.1, hp.2⟩
  exact IsSubgraph.trans (isSubgraph_biUnion (f := fun e => listGraph (R e)) he)
    (isSubgraph_union_right _ _)

/-- The union `U` of the subgraphs and paths of an expansion is a subgraph of `D` (each path, regarded
as a subgraph, lies in `D`: `hC`). -/
theorem exp_union_sub (hC : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (hE : IsExpansion H D Z R) :
    (expansionUnion H Z R).IsSubgraph D := by
  refine union_isSubgraph (biUnion_isSubgraph fun v hv => (hE.1 v hv).1)
    (biUnion_isSubgraph fun e he => IsPath.listGraph_isSubgraph hC (hE.2.2.1 e he))

end Expansion

section HasOneIn

variable {V W : Type} [DecidableEq V] [DecidableEq W]

theorem HasOneIn.eq {X : Finset V} {Z : W → Digraph V} {T : Finset W} (h : HasOneIn X Z T)
    {v : W} (hv : v ∈ T) {x x' : V} (hx : x ∈ X) (hx' : x' ∈ X) (hxv : x ∈ (Z v).verts)
    (hx'v : x' ∈ (Z v).verts) : x = x' :=
  Finset.card_le_one.1 (h.2 v hv).le x (Finset.mem_inter.2 ⟨hx, hxv⟩) x' (Finset.mem_inter.2 ⟨hx', hx'v⟩)

theorem HasOneIn.card {X : Finset V} {Z : W → Digraph V} {T : Finset W} (h : HasOneIn X Z T)
    (hd : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → Disjoint (Z u).verts (Z v).verts) : X.card = T.card := by
  have hX : X = T.biUnion (fun v => X ∩ (Z v).verts) := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · intro hx
      obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.1 (h.1 hx)
      exact ⟨v, hv, Finset.mem_inter.2 ⟨hx, hxv⟩⟩
    · rintro ⟨v, -, hxv⟩; exact (Finset.mem_inter.1 hxv).1
  rw [hX, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun v hv => h.2 v hv), Finset.sum_const, smul_eq_mul, mul_one]
  · intro u hu v hv huv
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right (hd u hu v hv huv))

end HasOneIn

section RouteLinkage

variable {V : Type} [DecidableEq V]

/-- Pairing two sets of the same size and routing each pair gives a linkage, if the routes of
different pairs are disjoint. -/
theorem exists_linkage_of_routes {G : Digraph V} {X Y : Finset V} (hc : X.card = Y.card)
    (rt : V → V → List V)
    (hrt : ∀ x ∈ X, ∀ y ∈ Y, IsPath G (rt x y) ∧ StartsAt (rt x y) x ∧ EndsAt (rt x y) y)
    (hd : ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, x ≠ x' → y ≠ y' →
      Disjoint (rt x y).toFinset (rt x' y').toFinset) :
    ∃ L, IsXYLinkage G X Y L ∧ L.card = X.card := by
  have hcard : Fintype.card X = Fintype.card Y := by simp [hc]
  let φ : X ≃ Y := Fintype.equivOfCardEq hcard
  let L := X.attach.image (fun x => rt x.1 (φ x).1)
  have hmem : ∀ Q ∈ L, ∃ x : X, Q = rt x.1 (φ x).1 := by
    intro Q hQ
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨x, rfl⟩
  have hinj : Function.Injective (fun x : X => rt x.1 (φ x).1) := by
    intro x x' hxx'
    simp only at hxx'
    have h1 := (hrt x.1 x.2 _ (φ x).2).2.1
    have h2 := (hrt x'.1 x'.2 _ (φ x').2).2.1
    rw [hxx'] at h1
    exact Subtype.ext (StartsAt.unique h1 h2)
  refine ⟨L, ⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, fun Q hQ => ?_⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := hmem Q hQ
    exact (hrt x.1 x.2 _ (φ x).2).1
  · obtain ⟨x, rfl⟩ := hmem Q hQ
    obtain ⟨x', rfl⟩ := hmem Q' hQ'
    have hxx : x ≠ x' := fun h => hne (by rw [h])
    refine hd x.1 x.2 x'.1 x'.2 _ (φ x).2 _ (φ x').2 (fun h => hxx (Subtype.ext h)) ?_
    intro h
    exact hxx (φ.injective (Subtype.ext h))
  · obtain ⟨x, rfl⟩ := hmem Q hQ
    obtain ⟨-, hs, he⟩ := hrt x.1 x.2 _ (φ x).2
    exact ⟨⟨x.1, x.2, hs⟩, ⟨(φ x).1, (φ x).2, he⟩⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]

end RouteLinkage

section HasOneInRel

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- A set of one vertex per index, the indices corresponding bijectively to `T`, has one vertex in
each `Z_v`, `v ∈ T`. -/
theorem hasOneIn_of_rel {ι : Type} {Z : W → Digraph V} {T : Finset W} {X : Finset V}
    (E : ι → V → Prop) (g : ι → W) (hX : ∀ x, x ∈ X ↔ ∃ i, E i x) (hEx : ∀ i, ∃ x, E i x)
    (hEu : ∀ i x y, E i x → E i y → x = y) (hEZ : ∀ i x, E i x → x ∈ (Z (g i)).verts)
    (hg : ∀ i, g i ∈ T) (hsurj : ∀ v ∈ T, ∃ i, g i = v) (hginj : ∀ i i', g i = g i' → i = i')
    (hZ : ∀ u ∈ T, ∀ v ∈ T, ∀ x, x ∈ (Z u).verts → x ∈ (Z v).verts → u = v) :
    HasOneIn X Z T := by
  refine ⟨fun x hx => ?_, fun v hv => ?_⟩
  · obtain ⟨i, hi⟩ := (hX x).1 hx
    exact Finset.mem_biUnion.2 ⟨g i, hg i, hEZ i x hi⟩
  · obtain ⟨i₀, rfl⟩ := hsurj v hv
    obtain ⟨x₀, hx₀⟩ := hEx i₀
    rw [Finset.card_eq_one]
    refine ⟨x₀, ?_⟩
    ext x
    rw [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hxv⟩
      obtain ⟨i, hi⟩ := (hX x).1 hx
      have := hginj _ _ (hZ _ (hg i) _ hv x (hEZ i x hi) hxv)
      subst this
      exact hEu _ _ _ hi hx₀
    · rintro rfl
      exact ⟨(hX x).2 ⟨i₀, hx₀⟩, hEZ i₀ x hx₀⟩

end HasOneInRel

end Expansions

end Paper.Lib.PrelimGrid
