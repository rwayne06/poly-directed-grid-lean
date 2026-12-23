import Paper.Defs.Main
import Paper.Lib.Paths
import Paper.Lib.Linkages
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Helper lemmas for the proofs of Section 14 (`Paper.Proofs.Main*`)

General facts (cycles and packings of cycles, arborescences, directed treewidth, the
arcs of the cylindrical grid) used by the proofs of the claims of `Paper.Statements.Main`; none of
them states a claim of the paper. The lemmas on arborescences follow `Paper.Lib.PrelimGrid` (copied
here so that this file does not depend on it). Lemmas whose proof uses a claim of the paper take that
claim as their first argument (policy for helpers): `IsWalk.rotate_closed`
(`sec_prelim_digraphs.concat_wd`), `twoCycle_stronglyConnected` (`sec_prelim_digraphs.reach_self`).
`IsButterflyMinor.mono` (a butterfly minor of a subgraph of `D` is a butterfly minor of `D`) is the
definition of butterfly minors (`def:butterfly`) composed with the transitivity of the subgraph relation.
`IsCyclePacking.mono` (a family of pairwise disjoint cycles of a subgraph of `D` is one of `D`), and the
lemma `Paper.Lib.IsCycle.mono` of `Paper.Lib.Paths` that it uses (every cycle of a subgraph of `D` is a
cycle of `D`), hold by unfolding the definitions of cycles (Section 3.1) and of subgraphs: a walk of a
subgraph is a walk of `D`. The paper states this fact once, at line 10021 ("Since every cycle of a
subgraph of `D` is a cycle of `D`"), and there it is the claim `lem_butterfly_cycles.step_reduce`, whose
proof applies `IsCyclePacking.mono`; as facts that hold by unfolding a definition and that the paper does
not state as a claim of their own, these two lemmas take no claim as a parameter, and the other proofs
that use them (`prop_cycle_packing.step_empty`, `prop_cycle_packing.step_nu_drop`,
`sec_main_younger.akkw_c2_weaker`, and the proofs of Section 15) do not take
`lem_butterfly_cycles.step_reduce`.
-/

set_option linter.unusedSectionVars false

namespace Paper.Lib.Main


open Paper.Defs Paper.Lib

section Cycles

variable {V : Type} [DecidableEq V]

theorem isCycle_induce_iff {D : Digraph V} {X : Finset V} {C : List V} :
    IsCycle (D.induce X) C ↔ IsCycle D C ∧ ∀ v ∈ C, v ∈ X := by
  unfold IsCycle
  rw [isPath_induce_iff]
  constructor
  · rintro ⟨h2, ⟨hP, hX⟩, a, b, ha, hb, hab⟩
    exact ⟨⟨h2, hP, a, b, ha, hb, (Paper.Lib.Digraph.mem_induce_arcs.1 hab).1⟩, hX⟩
  · rintro ⟨⟨h2, hP, a, b, ha, hb, hab⟩, hX⟩
    exact ⟨h2, ⟨hP, hX⟩, a, b, ha, hb, Paper.Lib.Digraph.mem_induce_arcs.2
      ⟨hab, hX _ (List.mem_of_getLast? ha), hX _ (List.mem_of_mem_head? hb)⟩⟩

theorem isCycle_deleteVerts_iff {D : Digraph V} {X : Finset V} {C : List V} :
    IsCycle (D.deleteVerts X) C ↔ IsCycle D C ∧ ∀ v ∈ C, v ∉ X := by
  rw [Paper.Lib.Digraph.deleteVerts_eq_induce, isCycle_induce_iff]
  constructor
  · rintro ⟨h, hX⟩; exact ⟨h, fun v hv => (Finset.mem_sdiff.1 (hX v hv)).2⟩
  · rintro ⟨h, hX⟩; exact ⟨h, fun v hv => Finset.mem_sdiff.2 ⟨IsPath.mem_verts h.2.1 hv, hX v hv⟩⟩

omit [DecidableEq V] in
theorem IsCycle.ne_nil' {D : Digraph V} {C : List V} (h : IsCycle D C) : C ≠ [] := h.2.1.1.1

omit [DecidableEq V] in
theorem IsCycle.mem_verts' {D : Digraph V} {C : List V} (h : IsCycle D C) {v : V} (hv : v ∈ C) :
    v ∈ D.verts := IsPath.mem_verts h.2.1 hv

omit [DecidableEq V] in
/-- The closed walk `C ++ C` of a cycle. -/
theorem IsCycle.isWalk_append_self {D : Digraph V} {C : List V} (h : IsCycle D C) :
    IsWalk D (C ++ C) := by
  obtain ⟨-, hP, a, b, ha, hb, hab⟩ := h
  exact IsWalk.append hP.1 hP.1 ha hb hab

omit [DecidableEq V] in
/-- Rotating a cycle so that it starts at a given vertex. -/
theorem IsCycle.rotate {D : Digraph V} {C : List V} (h : IsCycle D C) {x : V} (hx : x ∈ C) :
    ∃ B : List V, IsCycle D (x :: B) ∧ (∀ v, v ∈ x :: B ↔ v ∈ C) ∧ (x :: B).length = C.length ∧
      IsWalk D (x :: B ++ [x]) := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  have hW := IsCycle.isWalk_append_self h
  have hinf : x :: (B ++ A) ++ [x] <:+: (A ++ x :: B) ++ (A ++ x :: B) :=
    ⟨A, B, by simp⟩
  have hW' : IsWalk D (x :: (B ++ A) ++ [x]) := IsWalk.infix hW hinf (by simp)
  have hW'' : IsWalk D (x :: (B ++ A)) := IsWalk.infix hW' (List.prefix_append _ _).isInfix (by simp)
  have hmem : ∀ v, v ∈ x :: (B ++ A) ↔ v ∈ A ++ x :: B := by intro v; simp; tauto
  have hnd : (x :: (B ++ A)).Nodup := by
    have := h.2.1.2
    rw [List.nodup_append] at this
    simp only [List.nodup_cons, List.mem_append, List.nodup_append] at this ⊢
    obtain ⟨hA, ⟨hxB, hB⟩, hd⟩ := this
    refine ⟨fun hx' => ?_, hB, hA, ?_⟩
    · rcases hx' with hx' | hx'
      · exact hxB hx'
      · exact hd x hx' x (by simp) rfl
    · intro a ha b hb hab
      exact hd b hb a (by simp [ha]) hab.symm
  refine ⟨B ++ A, ⟨?_, ⟨hW'', hnd⟩, ?_⟩, hmem, by simp; omega, hW'⟩
  · have := h.1; simp at this ⊢; omega
  · obtain ⟨y, hy⟩ := exists_endsAt (show x :: (B ++ A) ≠ [] by simp)
    refine ⟨y, x, hy, rfl, ?_⟩
    apply IsWalk.mem_arcs hW'
    rw [mem_listArcs_append]
    exact Or.inr (Or.inr ⟨hy, rfl⟩)

end Cycles

section Packings

variable {V : Type} [DecidableEq V]

theorem isCyclePacking_empty (D : Digraph V) : IsCyclePacking D ∅ := ⟨by simp, by simp⟩

theorem IsCyclePacking.subset {D : Digraph V} {C C' : Finset (List V)} (h : IsCyclePacking D C)
    (h' : C' ⊆ C) : IsCyclePacking D C' :=
  ⟨fun c hc => h.1 c (h' hc), h.2.mono (by exact_mod_cast h')⟩

theorem IsCyclePacking.mono {D D' : Digraph V} {C : Finset (List V)} (hD : D.IsSubgraph D')
    (h : IsCyclePacking D C) : IsCyclePacking D' C :=
  ⟨fun c hc => IsCycle.mono hD (h.1 c hc), h.2⟩

theorem isCyclePacking_singleton {D : Digraph V} {c : List V} (h : IsCycle D c) :
    IsCyclePacking D {c} := ⟨by simpa using h, by simp⟩

theorem IsCyclePacking.insert {D : Digraph V} {C : Finset (List V)} {c : List V}
    (h : IsCyclePacking D C) (hc : IsCycle D c) (hd : ∀ c' ∈ C, Disjoint c.toFinset c'.toFinset) :
    IsCyclePacking D (insert c C) := by
  refine ⟨fun c' hc' => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hc' with rfl | hc'
    · exact hc
    · exact h.1 c' hc'
  · rw [Finset.coe_insert, Set.pairwise_insert]
    exact ⟨h.2, fun c' hc' _ => ⟨hd c' hc', (hd c' hc').symm⟩⟩

/-- Two members of a packing with a common vertex are equal. -/
theorem IsCyclePacking.eq_of_mem {D : Digraph V} {C : Finset (List V)} (h : IsCyclePacking D C)
    {c c' : List V} (hc : c ∈ C) (hc' : c' ∈ C) {x : V} (hx : x ∈ c) (hx' : x ∈ c') : c = c' := by
  by_contra hne
  exact Finset.disjoint_left.1 (h.2 hc hc' hne) (List.mem_toFinset.2 hx) (List.mem_toFinset.2 hx')

/-- A packing has at most `|V(D)|` cycles. -/
theorem IsCyclePacking.card_le {D : Digraph V} {C : Finset (List V)} (h : IsCyclePacking D C) :
    C.card ≤ D.verts.card := by
  have hdisj : (C : Set (List V)).PairwiseDisjoint List.toFinset := h.2
  have h1 : (C.biUnion List.toFinset).card = ∑ c ∈ C, c.toFinset.card := Finset.card_biUnion hdisj
  have h2 : ∑ c ∈ C, (1 : ℕ) ≤ ∑ c ∈ C, c.toFinset.card := by
    apply Finset.sum_le_sum
    intro c hc
    exact Finset.card_pos.2 (List.toFinset_nonempty_iff _ |>.2 (IsCycle.ne_nil' (h.1 c hc)))
  have h3 : C.biUnion List.toFinset ⊆ D.verts := by
    intro v hv
    obtain ⟨c, hc, hv⟩ := Finset.mem_biUnion.1 hv
    exact IsCycle.mem_verts' (h.1 c hc) (List.mem_toFinset.1 hv)
  have h4 := Finset.card_le_card h3
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
  omega

end Packings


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

end Arborescences

section DTW

open Paper.Defs

variable {V : Type} [DecidableEq V]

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

/-- Every digraph with a vertex has `dtw(D) ≥ 0`: every width is at least `0`, and the infimum in `ℤ` of
a set of non-negative integers is non-negative (also when the set is empty, where it is `0`). -/
theorem dtw_nonneg {D : Digraph V} (hD : D.verts.Nonempty) : 0 ≤ dtw D := by
  unfold dtw
  simp only [Finset.nonempty_iff_ne_empty.1 hD, ite_false]
  rcases Set.eq_empty_or_nonempty
      {k : ℤ | ∃ Y Θ Ω, IsArborealDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω = k} with h | h
  · rw [h, Int.csInf_empty]
  · refine le_csInf h ?_
    rintro k ⟨Y, Θ, Ω, hd, rfl⟩
    exact decompWidth_nonneg hd

theorem dtw_of_empty {D : Digraph V} (hD : D.verts = ∅) : dtw D = -1 := by
  simp [dtw, hD]

theorem neg_one_le_dtw (D : Digraph V) : -1 ≤ dtw D := by
  by_cases hD : D.verts = ∅
  · rw [dtw_of_empty hD]
  · exact le_trans (by norm_num) (dtw_nonneg (Finset.nonempty_iff_ne_empty.2 hD))

theorem neg_one_le_decompWidth (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V) :
    -1 ≤ decompWidth Y Θ Ω := by
  unfold decompWidth; omega

end DTW

section ArborescenceFacts

variable {T : Type} [DecidableEq T]

/-- In an arborescence, the head of an arc does not reach its tail. -/
theorem IsArborescence.not_reachable_of_arc {Y : Digraph T} {r : T} (h : IsArborescence Y r)
    {y z : T} (hyz : (y, z) ∈ Y.arcs) : ¬ Reachable Y z y := by
  rintro ⟨Q, hQ, hs, he⟩
  have hI := (isArborescence_iff_inArb Y r).1 h
  obtain ⟨W, hW, hWs, hWe⟩ := h.2.2.2 y (Y.arcs_sub _ hyz).1
  have hW2 : IsWalk Y (W ++ Q) := IsWalk.append hW.1 hQ.1 hWe hs hyz
  have heq := InArb.walk_unique hI _ W (W ++ Q) y le_rfl hW.1 hWs hWe hW2 (StartsAt.append hWs _)
    (EndsAt.append he _)
  have hl := congrArg List.length heq
  simp only [List.length_append] at hl
  have := List.length_pos_iff.2 hQ.1.1
  omega

end ArborescenceFacts

section CylGrid

open Paper.Defs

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

/-- In a cylindrical grid given by its data (`IsCylGridData`, the body of `def:cyl-grid`), if the
vertices `v_{i,1}, …, v_{i,2k}` of each cycle `C_i` are distinct, then for every `m ≤ k` the cycles
`C_1, …, C_m` are `m` pairwise disjoint cycles of length `2k`.

This is the common proof of the two claims `thm_long_cycle_algorithm.step_grid_cycles` (line 10254) and
`cor_younger.step_grid_cycles` (line 10044), which are its only users. It unpacks `def:cyl-grid` (the
cycles `C_i` are pairwise disjoint and have the vertices `v_{i,j}`), and the distinctness of the vertices
`v_{i,j}`, which is the claim `sec_prelim_grid.vertices_distinct` (line 3995), enters as the argument `hv`
and is not proved here: both proofs take `sec_prelim_grid.Gk` and `sec_prelim_grid.vertices_distinct` as
hypotheses and pass them to this lemma, so no dependency is hidden. -/
theorem IsCylGridData.hasLongCyclePacking {V : Type} [DecidableEq V] {F : Digraph V} {k : ℕ}
    {C P : ℕ → Digraph V} {v : ℕ → ℕ → V} (h : IsCylGridData F k C P v)
    (hv : ∀ i ∈ Finset.Icc 1 k, Set.InjOn (v i) (Finset.Icc 1 (2 * k)))
    {m : ℕ} (hm : m ≤ k) : HasLongCyclePacking F m (2 * k) := by
  classical
  obtain ⟨-, hC, -, hCd, -, -, hCv, -⟩ := h
  choose! c hc hcC using hC
  have hverts : ∀ i ∈ Finset.Icc 1 k, (c i).toFinset = (C i).verts := by
    intro i hi
    rw [hcC i hi]
    ext x
    simp only [cycleGraph, listGraph, List.mem_toFinset, List.mem_append]
    exact ⟨fun hx => Or.inl hx, fun hx => hx.elim id (fun hx => List.mem_of_mem_take hx)⟩
  have hlen : ∀ i ∈ Finset.Icc 1 k, (c i).length = 2 * k := by
    intro i hi
    rw [← List.toFinset_card_of_nodup (hc i hi).2.1.2, hverts i hi, (hCv i hi).1,
      Finset.card_image_of_injOn (hv i hi), Nat.card_Icc]
    omega
  have hsub : ∀ i ∈ Finset.Icc 1 m, i ∈ Finset.Icc 1 k := fun i hi => by
    rw [Finset.mem_Icc] at hi ⊢; omega
  have hdisj : ∀ i ∈ Finset.Icc 1 m, ∀ i' ∈ Finset.Icc 1 m, i ≠ i' →
      Disjoint (c i).toFinset (c i').toFinset := by
    intro i hi i' hi' hne
    rw [hverts i (hsub i hi), hverts i' (hsub i' hi')]
    exact hCd i (hsub i hi) i' (hsub i' hi') hne
  have hinj : Set.InjOn c (Finset.Icc 1 m) := by
    intro i hi i' hi' heq
    by_contra hne
    have hd := hdisj i hi i' hi' hne
    rw [heq, Finset.disjoint_self_iff_empty, List.toFinset_eq_empty_iff] at hd
    exact IsCycle.ne_nil' (hc i' (hsub i' hi')) hd
  refine ⟨(Finset.Icc 1 m).image c, ⟨fun c' hc' => ?_, ?_⟩, ?_, fun c' hc' => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc'
    exact hc i (hsub i hi)
  · intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc₁)
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc₂)
    exact hdisj i hi i' hi' (fun h => hne (by rw [h]))
  · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc'
    rw [hlen i (hsub i hi)]

end CylGrid

section Minors

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- Butterfly contractions only remove vertices. -/
theorem ButterflyContracts.verts_subset {F G : Digraph V} (h : ButterflyContracts F G) :
    G.verts ⊆ F.verts := by
  induction h with
  | refl F => exact subset_rfl
  | step F G u v h hc _ ih => exact ih.trans (Finset.erase_subset _ _)

/-- A butterfly minor of a subgraph of `D'` is a butterfly minor of `D'`. -/
theorem IsButterflyMinor.mono {M : Digraph W} {F D' : Digraph V} (h : IsButterflyMinor M F)
    (hF : F.IsSubgraph D') : IsButterflyMinor M D' := by
  obtain ⟨F', G, hF', hG, hiso⟩ := h
  exact ⟨F', G, IsSubgraph.trans hF' hF, hG, hiso⟩

/-- A digraph with a vertex is not a butterfly minor of a digraph without vertices. -/
theorem IsButterflyMinor.verts_nonempty {M : Digraph W} {F : Digraph V} (h : IsButterflyMinor M F)
    (hM : M.verts.Nonempty) : F.verts.Nonempty := by
  obtain ⟨F', G, hF', hG, f, hbij, -⟩ := h
  obtain ⟨y, hy⟩ := hM
  obtain ⟨x, hx, -⟩ := hbij.surjOn hy
  exact ⟨x, hF'.1 (ButterflyContracts.verts_subset hG hx)⟩

/-- Contracting along a list is a finite sequence of butterfly contractions. -/
theorem ContractsAlong.butterflyContracts {F G : Digraph V} {es : List (V × V)}
    (h : ContractsAlong F es G) : ButterflyContracts F G := by
  induction h with
  | nil F => exact ButterflyContracts.refl F
  | cons F G u v es h hc _ ih => exact ButterflyContracts.step F G u v h hc ih

end Minors

section Contract

variable {V : Type} [DecidableEq V]

theorem mergeInto_of_ne {u v x : V} (h : x ≠ v) : mergeInto u v x = x := by
  simp [mergeInto, h]

theorem mergeInto_self {u v : V} : mergeInto u v v = u := by simp [mergeInto]

theorem contract_verts (F : Digraph V) (u v : V) (h : (u, v) ∈ F.arcs) :
    (contract F u v h).verts = F.verts.erase v := rfl

theorem mem_contract_arcs {F : Digraph V} {u v : V} {h : (u, v) ∈ F.arcs} {a b : V} :
    (a, b) ∈ (contract F u v h).arcs ↔
      ∃ e ∈ F.arcs, e ≠ (u, v) ∧ mergeInto u v e.1 = a ∧ mergeInto u v e.2 = b ∧ a ≠ b := by
  simp only [contract, Finset.mem_filter, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨e, ⟨hne, he⟩, h1, h2⟩, hab⟩; exact ⟨e, he, hne, h1, h2, hab⟩
  · rintro ⟨e, he, hne, h1, h2, hab⟩; exact ⟨⟨e, ⟨hne, he⟩, h1, h2⟩, hab⟩

/-- An arc of the contraction with no end at the new vertex (named `u`) is an arc of `F`. -/
theorem contract_arc_of_ne {F : Digraph V} {u v : V} {h : (u, v) ∈ F.arcs} {a b : V}
    (hab : (a, b) ∈ (contract F u v h).arcs) (ha : a ≠ u) (hb : b ≠ u) : (a, b) ∈ F.arcs := by
  obtain ⟨e, he, -, h1, h2, -⟩ := mem_contract_arcs.1 hab
  have h1' : e.1 ≠ v := fun h' => ha (by rw [← h1, h', mergeInto_self])
  have h2' : e.2 ≠ v := fun h' => hb (by rw [← h2, h', mergeInto_self])
  rw [mergeInto_of_ne h1'] at h1
  rw [mergeInto_of_ne h2'] at h2
  rw [← h1, ← h2]; exact he

/-- An arc of the contraction leaving the new vertex comes from an arc of `F` leaving `u` or `v`. -/
theorem contract_arc_from_u {F : Digraph V} {u v : V} {h : (u, v) ∈ F.arcs} {b : V}
    (hab : (u, b) ∈ (contract F u v h).arcs) : ((u, b) ∈ F.arcs ∧ b ≠ v) ∨ (v, b) ∈ F.arcs := by
  obtain ⟨e, he, hne, h1, h2, hub⟩ := mem_contract_arcs.1 hab
  have h2' : e.2 ≠ v := fun h' => hub (by rw [← h2, h', mergeInto_self])
  rw [mergeInto_of_ne h2'] at h2
  by_cases h1v : e.1 = v
  · right; rw [← h1v, ← h2]; exact he
  · left; rw [mergeInto_of_ne h1v] at h1
    refine ⟨by rw [← h1, ← h2]; exact he, by rw [← h2]; exact h2'⟩

/-- An arc of the contraction entering the new vertex comes from an arc of `F` entering `u` or `v`. -/
theorem contract_arc_to_u {F : Digraph V} {u v : V} {h : (u, v) ∈ F.arcs} {a : V}
    (hab : (a, u) ∈ (contract F u v h).arcs) : ((a, u) ∈ F.arcs ∧ a ≠ v) ∨ (a, v) ∈ F.arcs := by
  obtain ⟨e, he, hne, h1, h2, hau⟩ := mem_contract_arcs.1 hab
  have h1' : e.1 ≠ v := fun h' => hau (by rw [← h1, h', mergeInto_self])
  rw [mergeInto_of_ne h1'] at h1
  by_cases h2v : e.2 = v
  · right; rw [← h2v, ← h1]; exact he
  · left; rw [mergeInto_of_ne h2v] at h2
    refine ⟨by rw [← h1, ← h2]; exact he, by rw [← h1]; exact h1'⟩

end Contract

section ListArcs

variable {V W : Type}

theorem listArcs_map (g : V → W) (l : List V) :
    listArcs (l.map g) = (listArcs l).map (Prod.map g g) := by
  unfold listArcs
  rw [← List.map_tail, List.zip_map]

end ListArcs

section WalkLemmas

variable {V : Type} [DecidableEq V]

/-- A walk of `G` whose vertices are vertices of `F` and whose arcs are arcs of `F` is a walk of `F`. -/
theorem IsWalk.transfer {G F : Digraph V} {Wl : List V} (h : IsWalk G Wl)
    (hv : ∀ v ∈ Wl, v ∈ F.verts) (ha : ∀ e ∈ listArcs Wl, e ∈ G.arcs → e ∈ F.arcs) : IsWalk F Wl := by
  rw [isWalk_iff_listArcs] at h ⊢
  exact ⟨h.1, hv, fun e he => ha e he (h.2.2 e he)⟩

/-- A path `x :: B` with `B ≠ []` and an arc from the last vertex back to `x` is a cycle. -/
theorem isCycle_of_path {F : Digraph V} {x : V} {B : List V} (hP : IsPath F (x :: B)) (hB : B ≠ [])
    {y : V} (hy : EndsAt B y) (hyx : (y, x) ∈ F.arcs) : IsCycle F (x :: B) := by
  refine ⟨?_, hP, y, x, ?_, rfl, hyx⟩
  · obtain ⟨b, B', rfl⟩ := List.exists_cons_of_ne_nil hB
    simp
  · exact (endsAt_cons_of_ne_nil hB).2 hy

/-- Rotating a closed walk so that it starts and ends at a given vertex of it. -/
theorem IsWalk.rotate_closed (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {G : Digraph V}
    {Wl : List V} (h : IsWalk G Wl)
    (hc : Wl.head? = Wl.getLast?) {a : V} (ha : a ∈ Wl) :
    ∃ W', IsWalk G W' ∧ StartsAt W' a ∧ EndsAt W' a ∧ ∀ v ∈ Wl, v ∈ W' := by
  obtain ⟨P, Q, rfl⟩ := List.append_of_mem ha
  cases P with
  | nil =>
    refine ⟨a :: Q, h, rfl, ?_, fun v hv => by simpa using hv⟩
    simpa [EndsAt] using hc.symm
  | cons p P' =>
    -- the closed walk `p :: P' ++ a :: Q`, with `last = p`
    have hlast : (a :: Q).getLast? = some p := by
      have : (p :: P' ++ a :: Q).getLast? = (a :: Q).getLast? := by
        rw [List.getLast?_append_of_ne_nil _ (by simp)]
      rw [← this, ← hc]; rfl
    have hcat : IsWalk G ((p :: P' ++ a :: Q) ++ (P' ++ a :: Q)) := by
      have := IsWalk.concat hC h h (x := p) (by
        show (p :: P' ++ a :: Q).getLast? = some p
        rw [List.getLast?_append_of_ne_nil _ (by simp)]; exact hlast) rfl
      simpa [concat] using this
    have hinf : a :: Q ++ P' ++ [a] <:+: (p :: P' ++ a :: Q) ++ (P' ++ a :: Q) :=
      ⟨p :: P', Q, by simp⟩
    refine ⟨a :: Q ++ P' ++ [a], IsWalk.infix hcat hinf (by simp), rfl,
      EndsAt.append (endsAt_singleton.2 rfl) _, fun v hv => ?_⟩
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hv
    simp only [List.cons_append, List.mem_cons, List.mem_append]
    rcases hv with rfl | hv | rfl | hv
    · -- `v = p`, the last vertex of `a :: Q`
      have := List.mem_of_getLast? hlast
      rcases List.mem_cons.1 this with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl (Or.inl h'))
    · exact Or.inr (Or.inl (Or.inr hv))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inl hv))

end WalkLemmas

section Maps

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- The image of a cycle under a map that is injective on the vertices and maps arcs to arcs. -/
theorem IsCycle.map_of {G : Digraph V} {M : Digraph W} (g : W → V) {c : List W} (hc : IsCycle M c)
    (hinj : Set.InjOn g M.verts) (hv : ∀ x ∈ M.verts, g x ∈ G.verts)
    (ha : ∀ a ∈ M.verts, ∀ b ∈ M.verts, (a, b) ∈ M.arcs → (g a, g b) ∈ G.arcs) :
    IsCycle G (c.map g) := by
  obtain ⟨h2, hP, a, b, hla, hhb, hab⟩ := hc
  have hcv : ∀ x ∈ c, x ∈ M.verts := fun x hx => IsPath.mem_verts hP hx
  refine ⟨by simpa using h2, ⟨?_, ?_⟩, g a, g b, ?_, ?_, ?_⟩
  · rw [isWalk_iff_listArcs]
    refine ⟨by simpa using hP.1.1, fun x hx => ?_, fun e he => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hv y (hcv y hy)
    · rw [listArcs_map, List.mem_map] at he
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := he
      exact ha x (hcv x (fst_mem_of_mem_listArcs hxy)) y (hcv y (snd_mem_of_mem_listArcs hxy))
        (IsPath.mem_arcs hP hxy)
  · exact List.Nodup.map_on (fun x hx y hy h => hinj (hcv x hx) (hcv y hy) h) hP.2
  · rw [List.getLast?_map, hla]; rfl
  · rw [List.head?_map, hhb]; rfl
  · exact ha a (hcv a (List.mem_of_getLast? hla)) b (hcv b (List.mem_of_mem_head? hhb)) hab

/-- The copy `{b} × H` of `H` (a block of the disjoint union of copies). -/
def copyOf (b : ℕ) (H : Digraph W) : Digraph (ℕ × W) where
  verts := H.verts.image (fun x => (b, x))
  arcs := H.arcs.image (fun e => ((b, e.1), (b, e.2)))
  arcs_sub := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    exact ⟨Finset.mem_image.2 ⟨f.1, (H.arcs_sub f hf).1, rfl⟩,
      Finset.mem_image.2 ⟨f.2, (H.arcs_sub f hf).2, rfl⟩⟩
  loopless := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    intro h
    exact H.loopless f hf (Prod.ext_iff.1 h).2

theorem copyOf_isIso (b : ℕ) (H : Digraph W) : IsIso (copyOf b H) H := by
  refine ⟨Prod.snd, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hy
  · intro x hx y hy h
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 hy
    simp only at h; rw [h]
  · intro y hy
    exact ⟨(b, y), Finset.mem_image.2 ⟨y, hy, rfl⟩, rfl⟩
  · intro x hx y hy
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 hy
    constructor
    · intro h
      obtain ⟨e, he, heq⟩ := Finset.mem_image.1 h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨-, h1⟩, ⟨-, h2⟩⟩ := heq
      show (x', y') ∈ H.arcs
      rw [← h1, ← h2]; exact he
    · intro h
      exact Finset.mem_image.2 ⟨(x', y'), h, rfl⟩

/-- The restriction of `G` to the vertices of `S` and the arcs of `A` (between vertices of `S`). -/
def restrictTo (G : Digraph V) (S : Finset V) (A : Finset (V × V)) : Digraph V where
  verts := G.verts ∩ S
  arcs := G.arcs.filter (fun e => e ∈ A ∧ e.1 ∈ S ∧ e.2 ∈ S)
  arcs_sub := by
    intro e he
    rw [Finset.mem_filter] at he
    exact ⟨Finset.mem_inter.2 ⟨(G.arcs_sub e he.1).1, he.2.2.1⟩,
      Finset.mem_inter.2 ⟨(G.arcs_sub e he.1).2, he.2.2.2⟩⟩
  loopless := fun e he => G.loopless e (Finset.mem_filter.1 he).1

theorem restrictTo_isSubgraph (G : Digraph V) (S : Finset V) (A : Finset (V × V)) :
    (restrictTo G S A).IsSubgraph G :=
  ⟨Finset.inter_subset_left, Finset.filter_subset _ _⟩

/-- An isomorphism `f : G → M` restricts to an isomorphism from the preimage of a subgraph `N` of
`M` onto `N`. -/
theorem IsIso.restrict_preimage {G : Digraph V} {M N : Digraph W} {f : V → W}
    (hbij : Set.BijOn f G.verts M.verts)
    (harc : ∀ a ∈ G.verts, ∀ b ∈ G.verts, ((a, b) ∈ G.arcs ↔ (f a, f b) ∈ M.arcs))
    (hN : N.IsSubgraph M) :
    IsIso (restrictTo G (G.verts.filter (fun x => f x ∈ N.verts))
      (G.arcs.filter (fun e => (f e.1, f e.2) ∈ N.arcs))) N := by
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [restrictTo, Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe,
      Finset.mem_filter] at hx
    exact hx.2.2
  · intro x hx y hy h
    simp only [restrictTo, Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe] at hx hy
    exact hbij.injOn hx.1 hy.1 h
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn (hN.1 hy)
    refine ⟨x, ?_, rfl⟩
    simp only [restrictTo, Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter]
    exact ⟨hx, hx, hy⟩
  · intro a ha b hb
    simp only [restrictTo, Finset.mem_inter, Finset.mem_filter] at ha hb ⊢
    constructor
    · rintro ⟨-, ⟨-, h⟩, -⟩; exact h
    · intro h
      exact ⟨(harc a ha.1 b hb.1).2 (hN.2 h), ⟨(harc a ha.1 b hb.1).2 (hN.2 h), h⟩, ha.2, hb.2⟩

end Maps

section ContractCycles

variable {V : Type} [DecidableEq V]

/-- The shape of a cycle of a butterfly contraction through the new vertex (named `u`): after a
rotation it is `u, r₀, …, y`, where `r₀ … y` is a path of `F` avoiding `u` and `v`, and `u r₀`, `y u`
are arcs of the contraction. -/
theorem contract_cycle_through {F : Digraph V} {u v : V} {h : (u, v) ∈ F.arcs} {c : List V}
    (hc : IsCycle (contract F u v h) c) (huc : u ∈ c) :
    ∃ r₀ B' y, IsPath F (r₀ :: B') ∧ u ∉ r₀ :: B' ∧ v ∉ r₀ :: B' ∧ EndsAt (r₀ :: B') y ∧ y ≠ u ∧
      (u, r₀) ∈ (contract F u v h).arcs ∧ (y, u) ∈ (contract F u v h).arcs ∧
      (∀ x, x ∈ u :: r₀ :: B' ↔ x ∈ c) ∧ (u :: r₀ :: B').length = c.length := by
  obtain ⟨B, hcB, hmem, hlen, -⟩ := IsCycle.rotate hc huc
  have hB : B ≠ [] := by rintro rfl; have := hcB.1; simp at this
  obtain ⟨r₀, B', rfl⟩ := List.exists_cons_of_ne_nil hB
  obtain ⟨y, hy⟩ := exists_endsAt hB
  obtain ⟨hur, hunot, hPB⟩ := isPath_cons_cons.1 hcB.2.1
  have hyu : (y, u) ∈ (contract F u v h).arcs := by
    obtain ⟨a, b, ha, hb, hab⟩ := hcB.2.2
    have ha' : a = y := EndsAt.unique ha ((endsAt_cons_of_ne_nil hB).2 hy)
    have hb' : b = u := by simpa using hb.symm
    rw [ha', hb'] at hab; exact hab
  have hvB : v ∉ r₀ :: B' := fun hv => by
    have := IsPath.mem_verts hPB hv
    rw [contract_verts] at this
    simp at this
  have hPF : IsPath F (r₀ :: B') := by
    refine ⟨IsWalk.transfer hPB.1 (fun x hx => (Finset.mem_erase.1 (IsPath.mem_verts hPB hx)).2)
      (fun e he hec => ?_), hPB.2⟩
    have h1 : e.1 ≠ u := fun h' => hunot (h' ▸ fst_mem_of_mem_listArcs he)
    have h2 : e.2 ≠ u := fun h' => hunot (h' ▸ snd_mem_of_mem_listArcs he)
    exact contract_arc_of_ne (a := e.1) (b := e.2) hec h1 h2
  have hyne : y ≠ u := fun h' => hunot (h' ▸ EndsAt.mem hy)
  exact ⟨r₀, B', y, hPF, hunot, hvB, hy, hyne, hur, hyu, hmem, hlen⟩

end ContractCycles

section CycleGraphs

variable {V : Type} [DecidableEq V]

/-- Consecutive entries of a list without repetition are distinct. -/
theorem ne_of_mem_listArcs_of_nodup {Z : List V} (hZ : Z.Nodup) {e : V × V} (he : e ∈ listArcs Z) :
    e.1 ≠ e.2 := by
  have h := (mem_listArcs.1 he).nodup hZ
  simpa using h

theorem cycleGraph_cons (a : V) (Z : List V) : cycleGraph (a :: Z) = listGraph (a :: Z ++ [a]) := by
  simp [cycleGraph]

/-- A list without repetition, with at least two entries, is a cycle of its own cycle graph. -/
theorem isCycle_cycleGraph_self {Z : List V} (hZ : Z.Nodup) (h2 : 2 ≤ Z.length) :
    IsCycle (cycleGraph Z) Z := by
  obtain ⟨a, Z', rfl⟩ := List.exists_cons_of_ne_nil (show Z ≠ [] by rintro rfl; simp at h2)
  have hZ' : Z' ≠ [] := by rintro rfl; simp at h2
  obtain ⟨y, hy⟩ := exists_endsAt hZ'
  have hyZ : y ∈ Z' := EndsAt.mem hy
  have hay : a ≠ y := fun h => (List.nodup_cons.1 hZ).1 (h ▸ hyZ)
  rw [cycleGraph_cons]
  refine ⟨h2, ⟨?_, hZ⟩, y, a, (endsAt_cons_of_ne_nil hZ').2 hy, rfl, ?_⟩
  · rw [isWalk_iff_listArcs]
    refine ⟨by simp, fun v hv => ?_, fun e he => ?_⟩
    · rw [mem_listGraph_verts]; simp only [List.cons_append, List.mem_cons, List.mem_append] at hv ⊢
      tauto
    · rw [mem_listGraph_arcs]
      refine ⟨listArcs_subset_of_infix (List.prefix_append _ _).isInfix he,
        ne_of_mem_listArcs_of_nodup hZ he⟩
  · rw [mem_listGraph_arcs]
    refine ⟨?_, fun h => hay h.symm⟩
    rw [mem_listArcs_append]
    exact Or.inr (Or.inr ⟨(endsAt_cons_of_ne_nil hZ').2 hy, rfl⟩)

/-- Butterfly contracting the arc `ab` of the cycle `a, b, r, …` gives the cycle `a, r, …`. -/
theorem contract_cycleGraph {a b r : V} {rest : List V} (hZ : (a :: b :: r :: rest).Nodup)
    (h : (a, b) ∈ (cycleGraph (a :: b :: r :: rest)).arcs) :
    contract (cycleGraph (a :: b :: r :: rest)) a b h = cycleGraph (a :: r :: rest) := by
  have hab : a ≠ b := by simp at hZ; tauto
  have hbr : b ∉ r :: rest := by simp at hZ ⊢; tauto
  have har : a ∉ r :: rest := by simp at hZ ⊢; tauto
  have hb' : b ∉ r :: (rest ++ [a]) := by
    intro h
    rcases List.mem_cons.1 h with h | h
    · exact hbr (h ▸ List.mem_cons_self)
    · rcases List.mem_append.1 h with h | h
      · exact hbr (List.mem_cons_of_mem _ h)
      · exact hab (List.mem_singleton.1 h).symm
  apply Paper.Lib.Digraph.ext'
  · ext x
    rw [contract_verts, Finset.mem_erase, cycleGraph_cons, cycleGraph_cons, mem_listGraph_verts,
      mem_listGraph_verts]
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hxb, h⟩
      rcases h with h | h | h | h | h
      · exact Or.inl h
      · exact absurd h hxb
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl h
    · intro hx
      refine ⟨?_, ?_⟩
      · intro hxb
        rw [hxb] at hx
        rcases hx with hx | hx | hx | hx
        · exact hab hx.symm
        · exact hbr (by rw [hx]; exact List.mem_cons_self)
        · exact hbr (List.mem_cons_of_mem _ hx)
        · exact hab hx.symm
      · rcases hx with hx | hx | hx | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inr (Or.inl hx))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
        · exact Or.inl hx
  · ext ⟨x, y⟩
    simp only [mem_contract_arcs, cycleGraph_cons, mem_listGraph_arcs, List.cons_append,
      listArcs_cons_cons, List.mem_cons]
    have hL : ∀ e ∈ listArcs (r :: (rest ++ [a])), e.1 ≠ b ∧ e.2 ≠ b := fun e he =>
      ⟨fun h => hb' (h ▸ fst_mem_of_mem_listArcs he), fun h => hb' (h ▸ snd_mem_of_mem_listArcs he)⟩
    constructor
    · rintro ⟨e, ⟨he | he | he, hne1⟩, hne, h1, h2, hxy⟩
      · exact absurd he hne
      · subst he
        rw [mergeInto_self] at h1
        rw [mergeInto_of_ne (fun h => hbr (by rw [← h]; exact List.mem_cons_self))] at h2
        subst h1 h2
        exact ⟨Or.inl rfl, hxy⟩
      · rw [mergeInto_of_ne (hL e he).1] at h1
        rw [mergeInto_of_ne (hL e he).2] at h2
        subst h1 h2
        exact ⟨Or.inr he, hxy⟩
    · rintro ⟨he | he, hxy⟩
      · simp only [Prod.mk.injEq] at he
        obtain ⟨hx1, hy1⟩ := he
        rw [hx1, hy1] at hxy ⊢
        refine ⟨(b, r), ⟨Or.inr (Or.inl rfl), fun h => hbr (by simp only at h; rw [h]; exact List.mem_cons_self)⟩,
          fun h => hab (Prod.ext_iff.1 h).1.symm, mergeInto_self,
          mergeInto_of_ne (fun h => hbr (by rw [← h]; exact List.mem_cons_self)), hxy⟩
      · refine ⟨(x, y), ⟨Or.inr (Or.inr he), hxy⟩, fun h => (hL _ he).2 (Prod.ext_iff.1 h).2,
          mergeInto_of_ne (hL _ he).1, mergeInto_of_ne (hL _ he).2, hxy⟩

/-- The cycle graph of a cycle of length two is isomorphic to `twoCycle`. -/
theorem cycleGraph_pair_isIso {a b : V} (hab : a ≠ b) : IsIso (cycleGraph [a, b]) twoCycle := by
  refine ⟨fun x => if x = a then 0 else 1, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe, cycleGraph_cons, mem_listGraph_verts] at hx
    simp only [Finset.mem_coe, twoCycle]
    split_ifs <;> simp
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, cycleGraph_cons, mem_listGraph_verts] at hx hy
    simp only [List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all
  · intro z hz
    simp only [Finset.mem_coe, twoCycle, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨a, by simp [cycleGraph_cons], by simp⟩
    · exact ⟨b, by simp [cycleGraph_cons], by simp [hab.symm]⟩
  · intro x hx y hy
    simp only [cycleGraph_cons, mem_listGraph_verts, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rw [cycleGraph_cons, mem_listGraph_arcs]
    simp only [List.cons_append, List.nil_append, listArcs_cons_cons, listArcs_singleton,
      List.mem_cons, List.not_mem_nil, or_false, twoCycle, Finset.mem_insert, Finset.mem_singleton]
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all
    all_goals exact fun h => hab h.symm

end CycleGraphs

section TwoCycle

/-- The directed cycle of length two is strongly connected. -/
theorem twoCycle_stronglyConnected (hC : Paper.Statements.sec_prelim_digraphs.reach_self) :
    IsStronglyConnected twoCycle := by
  have h01 : (0, 1) ∈ twoCycle.arcs := by simp [twoCycle]
  have h10 : (1, 0) ∈ twoCycle.arcs := by simp [twoCycle]
  refine ⟨⟨0, by simp [twoCycle]⟩, fun u hu v hv => ?_⟩
  simp only [twoCycle, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact Reachable.refl hC (by simp [twoCycle])
  · exact Reachable.of_arc h01
  · exact Reachable.of_arc h10
  · exact Reachable.refl hC (by simp [twoCycle])

end TwoCycle

section Quotients

variable {V : Type} [DecidableEq V]

/-- The digraph obtained from `F₀` by renaming every vertex `x` to `ρ x` (vertices with the same new
name are identified), with the loops deleted and parallel arcs merged. -/
def quotBy (F₀ : Digraph V) (ρ : V → V) : Digraph V where
  verts := F₀.verts.image ρ
  arcs := (F₀.arcs.image (fun e => (ρ e.1, ρ e.2))).filter (fun e => e.1 ≠ e.2)
  arcs_sub := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_image] at he
    obtain ⟨⟨f, hf, rfl⟩, -⟩ := he
    exact ⟨Finset.mem_image.2 ⟨f.1, (F₀.arcs_sub f hf).1, rfl⟩,
      Finset.mem_image.2 ⟨f.2, (F₀.arcs_sub f hf).2, rfl⟩⟩
  loopless := fun e he => (Finset.mem_filter.1 he).2

theorem mem_quotBy_verts {F₀ : Digraph V} {ρ : V → V} {x : V} :
    x ∈ (quotBy F₀ ρ).verts ↔ ∃ y ∈ F₀.verts, ρ y = x := Finset.mem_image

theorem mem_quotBy_arcs {F₀ : Digraph V} {ρ : V → V} {a b : V} :
    (a, b) ∈ (quotBy F₀ ρ).arcs ↔ (∃ e ∈ F₀.arcs, ρ e.1 = a ∧ ρ e.2 = b) ∧ a ≠ b := by
  simp only [quotBy, Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]

theorem quotBy_id (F₀ : Digraph V) : quotBy F₀ id = F₀ := by
  apply Paper.Lib.Digraph.ext'
  · simp [quotBy]
  · ext ⟨a, b⟩
    rw [mem_quotBy_arcs]
    constructor
    · rintro ⟨⟨e, he, rfl, rfl⟩, -⟩; exact he
    · intro h; exact ⟨⟨(a, b), h, rfl, rfl⟩, F₀.loopless _ h⟩

theorem quotBy_congr {F₀ : Digraph V} {ρ ρ' : V → V} (h : ∀ x ∈ F₀.verts, ρ x = ρ' x) :
    quotBy F₀ ρ = quotBy F₀ ρ' := by
  apply Paper.Lib.Digraph.ext'
  · ext x
    rw [mem_quotBy_verts, mem_quotBy_verts]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, (h y hy).symm⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, h y hy⟩
  · ext ⟨a, b⟩
    rw [mem_quotBy_arcs, mem_quotBy_arcs]
    constructor
    · rintro ⟨⟨e, he, rfl, rfl⟩, hab⟩
      exact ⟨⟨e, he, (h _ (F₀.arcs_sub e he).1).symm, (h _ (F₀.arcs_sub e he).2).symm⟩, hab⟩
    · rintro ⟨⟨e, he, rfl, rfl⟩, hab⟩
      exact ⟨⟨e, he, h _ (F₀.arcs_sub e he).1, h _ (F₀.arcs_sub e he).2⟩, hab⟩

/-- Butterfly contracting an arc of a renamed digraph renames once more. -/
theorem contract_quotBy {F₀ : Digraph V} {ρ : V → V} {u v : V} (h : (u, v) ∈ (quotBy F₀ ρ).arcs) :
    contract (quotBy F₀ ρ) u v h = quotBy F₀ (fun x => mergeInto u v (ρ x)) := by
  have huv : u ≠ v := (quotBy F₀ ρ).loopless _ h
  have hu : u ∈ (quotBy F₀ ρ).verts := ((quotBy F₀ ρ).arcs_sub _ h).1
  apply Paper.Lib.Digraph.ext'
  · ext x
    rw [contract_verts, Finset.mem_erase, mem_quotBy_verts, mem_quotBy_verts]
    constructor
    · rintro ⟨hxv, y, hy, rfl⟩
      exact ⟨y, hy, mergeInto_of_ne hxv⟩
    · rintro ⟨y, hy, rfl⟩
      by_cases hyv : ρ y = v
      · rw [hyv, mergeInto_self]; exact ⟨huv, (mem_quotBy_verts).1 hu⟩
      · rw [mergeInto_of_ne hyv]; exact ⟨hyv, y, hy, rfl⟩
  · ext ⟨a, b⟩
    rw [mem_contract_arcs, mem_quotBy_arcs]
    constructor
    · rintro ⟨e, he, -, h1, h2, hab⟩
      obtain ⟨a', b'⟩ := e
      obtain ⟨⟨f, hf, rfl, rfl⟩, -⟩ := mem_quotBy_arcs.1 he
      exact ⟨⟨f, hf, h1, h2⟩, hab⟩
    · rintro ⟨⟨f, hf, h1, h2⟩, hab⟩
      have hne : ρ f.1 ≠ ρ f.2 := fun h' => hab (by rw [← h1, ← h2, h'])
      refine ⟨(ρ f.1, ρ f.2), mem_quotBy_arcs.2 ⟨⟨f, hf, rfl, rfl⟩, hne⟩, ?_, h1, h2, hab⟩
      intro h'
      simp only [Prod.mk.injEq] at h'
      apply hab
      rw [← h1, ← h2, h'.1, h'.2, mergeInto_self, mergeInto_of_ne huv]

theorem ContractsAlong.append {F G H : Digraph V} {l₁ l₂ : List (V × V)} (h₁ : ContractsAlong F l₁ G)
    (h₂ : ContractsAlong G l₂ H) : ContractsAlong F (l₁ ++ l₂) H := by
  induction h₁ with
  | nil F => exact h₂
  | cons F G u v es h hc _ ih => exact ContractsAlong.cons F H u v (es ++ l₂) h hc (ih h₂)

/-- Contracting along a list removes the heads of its arcs, one at a time. -/
theorem ContractsAlong.verts_eq {F G : Digraph V} {es : List (V × V)} (h : ContractsAlong F es G) :
    G.verts = es.foldl (fun S e => S.erase e.2) F.verts := by
  induction h with
  | nil F => rfl
  | cons F G u v es h hc _ ih => rw [ih]; rfl

end Quotients

section ContractRev

variable {V : Type} [DecidableEq V]

theorem mergeInto_swap {u v : V} (huv : u ≠ v) (x : V) :
    mergeInto v u x = Equiv.swap u v (mergeInto u v x) := by
  unfold mergeInto
  by_cases hxv : x = v
  · subst hxv; simp [huv.symm, Equiv.swap_apply_left]
  · by_cases hxu : x = u
    · subst hxu; simp [huv, Equiv.swap_apply_left]
    · simp [hxv, hxu, Equiv.swap_apply_of_ne_of_ne hxu hxv]

/-- Reversing all arcs and exchanging the names `u`, `v` turns the butterfly contraction of `uv` in `F`
(new vertex named `u`) into the butterfly contraction of `vu` in `F^rev` (new vertex named `v`). -/
theorem contract_arc_rev {F : Digraph V} {u v : V} (h : (u, v) ∈ F.arcs) (h' : (v, u) ∈ F.rev.arcs)
    {a b : V} (hab : (a, b) ∈ (contract F u v h).arcs) :
    (Equiv.swap u v b, Equiv.swap u v a) ∈ (contract F.rev v u h').arcs := by
  have huv : u ≠ v := F.loopless _ h
  obtain ⟨e, he, hne, h1, h2, hab'⟩ := mem_contract_arcs.1 hab
  refine mem_contract_arcs.2 ⟨e.swap, Paper.Lib.Digraph.mem_rev_arcs.2 (by simpa using he), ?_, ?_, ?_, ?_⟩
  · intro h''; apply hne
    rw [← Prod.swap_swap e, h'']; rfl
  · simp only [Prod.fst_swap]; rw [mergeInto_swap huv, h2]
  · simp only [Prod.snd_swap]; rw [mergeInto_swap huv, h1]
  · intro h''; exact hab' ((Equiv.swap u v).injective h'').symm

/-- The image of a cycle of the contraction of `uv` in `F` under the exchange of `u` and `v` is a cycle
of the reversal of the contraction of `vu` in `F^rev`. -/
theorem IsCycle.contract_swap {F : Digraph V} {u v : V} (h : (u, v) ∈ F.arcs) (h' : (v, u) ∈ F.rev.arcs)
    {c : List V} (hc : IsCycle (contract F u v h) c) :
    IsCycle (contract F.rev v u h').rev (c.map (Equiv.swap u v)) := by
  refine IsCycle.map_of _ hc (Equiv.swap u v).injective.injOn (fun x hx => ?_) (fun a _ b _ hab => ?_)
  · rw [contract_verts] at hx
    show _ ∈ (contract F.rev v u h').verts
    rw [contract_verts]
    obtain ⟨hxv, hxF⟩ := Finset.mem_erase.1 hx
    refine Finset.mem_erase.2 ⟨?_, ?_⟩
    · intro h''
      have := (Equiv.swap u v).injective (h''.trans (Equiv.swap_apply_right u v).symm)
      exact hxv this
    · show _ ∈ F.verts
      by_cases hxu : x = u
      · subst hxu; rw [Equiv.swap_apply_left]; exact (F.arcs_sub _ h).2
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]; exact hxF
  · rw [Paper.Lib.Digraph.mem_rev_arcs]
    exact contract_arc_rev h h' hab

end ContractRev

end Paper.Lib.Main
