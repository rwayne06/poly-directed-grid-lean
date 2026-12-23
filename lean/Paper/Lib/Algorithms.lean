import Paper.Defs.Main
import Paper.Statements.PrelimGrid
import Paper.Statements.Algorithms
import Paper.Lib.Linkages
import Paper.Lib.Paths
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Helper lemmas for the proofs of Section 15 (`Paper.Proofs.Algorithms`)

General facts used by the proofs of the claims of `Paper.Statements.Algorithms`; none of them states a
claim of the paper. A lemma whose proof uses a claim of the paper takes that claim as its first
arguments (policy for helpers): `dtw_le_width` (`def_dtw.wd`), and, through the core lemmas
`Reachable.refl` and `Reachable.trans`, the lemmas on strong components, subtrees and refinements below
(`sec_prelim_digraphs.reach_self`, `sec_prelim_digraphs.reach_iff_walk`,
`sec_prelim_digraphs.concat_wd`). Contents:

* arborescences: the in-tree characterization (root of in-degree `0`, every other vertex of in-degree
  `1`; the same argument as in `Paper.Lib.PrelimGrid`, repeated here to keep this file independent),
  uniqueness of walks from the root, disjointness of the subtrees below two arcs with the same tail;
* walks that cannot leave a set closed under out-arcs;
* directed treewidth: `dtw(D)` is at most the width of any arboreal decomposition (from `def_dtw.wd`);
* lists and cycles: closing a walk into a cycle, the inner part of a path, cycles that avoid an arc;
* lists of a given length over a finite set;
* strong components: induced subgraphs, existence of a strong component through a vertex, two strong
  components that meet are equal, the union of two strongly connected sets that meet, a strongly
  connected set closed under out-arcs is a strong component;
* the refinement of a leaf (`IsRefinement`): its data as named fields, the new vertices are leaves,
  reachability in the refined arborescence (that the new bags are pairwise disjoint and cover `Ω_y ∖ X`
  is the claim `par_jrst_correctness.step_cover`); a new bag lies in `D` and in its strong component `C`
  and avoids `X` and `T` (`refinementBags_sub`, which takes the claim
  `par_jrst_correctness.step_B_disjoint` for the last two facts);
* the small examples: the subtrees of the arborescence of `fig:jrst-example`, a decomposition of three
  isolated vertices, the digraph with one vertex.
-/

namespace Paper.Lib.Algorithms

open Paper.Defs Paper.Lib

section Arborescences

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

/-- A list with one entry that ends at `y` is `[y]`. -/
theorem eq_singleton_of_length_one {W : List T} {y : T} (hy : EndsAt W y) (hlen : W.length = 1) :
    W = [y] := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
  simp [EndsAt] at hy
  rw [hy]

/-- Vertices reachable by a walk from a set closed under out-arcs stay in it (end vertex). -/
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

/-- Every vertex of a walk that starts in a set closed under out-arcs lies in that set. -/
theorem mem_of_walk_closed' {D : Digraph T} {S : Finset T}
    (hS : ∀ e ∈ D.arcs, e.1 ∈ S → e.2 ∈ S) :
    ∀ (W : List T) (u : T), IsWalk D W → StartsAt W u → u ∈ S → ∀ v ∈ W, v ∈ S := by
  intro W
  induction W with
  | nil => intro u hW; exact absurd rfl hW.1
  | cons a W ih =>
    intro u hW hu huS v hv
    have hau : a = u := by simpa [StartsAt] using hu
    subst hau
    rcases List.mem_cons.1 hv with rfl | hv
    · exact huS
    · cases W with
      | nil => simp at hv
      | cons c W =>
        have hac : (a, c) ∈ D.arcs := (isWalk_cons_cons.1 hW).1
        exact ih c (isWalk_cons_cons.1 hW).2 rfl (hS _ hac huS) v hv

/-- Reachability from a set closed under out-arcs stays in it. -/
theorem mem_of_reachable_closed {D : Digraph T} {S : Finset T}
    (hS : ∀ e ∈ D.arcs, e.1 ∈ S → e.2 ∈ S) {u y : T} (h : Reachable D u y) (hu : u ∈ S) : y ∈ S := by
  obtain ⟨Q, hQ, hs, he⟩ := h
  exact mem_of_walk_closed hS Q u y hQ.1 hs he hu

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

/-- The arborescences of `def:dtw` are the in-trees with a root. -/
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

/-- In an in-tree, no arc enters the root. -/
theorem InArb.not_arc_root {Y : Digraph T} {r : T} (h : InArb Y r) (a : T) : (a, r) ∉ Y.arcs := by
  intro ha
  have hm : (a, r) ∈ Y.arcs.filter (fun e => e.2 = r) := Finset.mem_filter.2 ⟨ha, rfl⟩
  have h0 := h.2.2.1
  unfold Digraph.inDeg at h0
  rw [Finset.card_eq_zero] at h0
  rw [h0] at hm; simp at hm

/-- In an in-tree, every vertex has at most one in-arc. -/
theorem InArb.tail_unique {Y : Digraph T} {r : T} (h : InArb Y r) {a b y : T} (ha : (a, y) ∈ Y.arcs)
    (hb : (b, y) ∈ Y.arcs) : a = b := by
  have hy : y ∈ Y.verts := (Y.arcs_sub _ ha).2
  have hyr : y ≠ r := fun e => h.not_arc_root a (e ▸ ha)
  have h1 := h.2.2.2 y hy hyr
  unfold Digraph.inDeg at h1
  have := Finset.card_le_one.1 h1.le (a, y) (Finset.mem_filter.2 ⟨ha, rfl⟩) (b, y)
    (Finset.mem_filter.2 ⟨hb, rfl⟩)
  exact (Prod.mk.inj this).1

/-- In an in-tree, walks from the root are unique. -/
theorem InArb.walk_unique {Y : Digraph T} {r : T} (h : InArb Y r) :
    ∀ n, ∀ W₁ W₂ : List T, ∀ y, W₁.length + W₂.length ≤ n → IsWalk Y W₁ → StartsAt W₁ r →
      EndsAt W₁ y → IsWalk Y W₂ → StartsAt W₂ r → EndsAt W₂ y → W₁ = W₂ := by
  have hnor := h.not_arc_root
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
        have := h.tail_unique ha₁ ha₂
        subst this
        have hs₁' := (startsAt_append_of_ne_nil hW₁'.1).1 hs₁
        have hs₂' := (startsAt_append_of_ne_nil hW₂'.1).1 hs₂
        simp only [List.length_append, List.length_singleton] at hn
        rw [ih W₁' W₂' a₁ (by omega) hW₁' hs₁' he₁' hW₂' hs₂' he₂']

/-- In an in-tree, the vertices reachable from the heads of two distinct arcs with the same tail are
distinct. -/
theorem InArb.reach_disjoint {Y : Digraph T} {r : T} (h : InArb Y r) {y z₁ z₂ u : T}
    (h₁ : (y, z₁) ∈ Y.arcs) (h₂ : (y, z₂) ∈ Y.arcs) (hne : z₁ ≠ z₂) (hu₁ : Reachable Y z₁ u)
    (hu₂ : Reachable Y z₂ u) : False := by
  obtain ⟨W₀, hW₀, hs₀, he₀⟩ := h.2.1 y (Y.arcs_sub _ h₁).1
  obtain ⟨P₁, hP₁, hs₁, he₁⟩ := hu₁
  obtain ⟨P₂, hP₂, hs₂, he₂⟩ := hu₂
  have hw₁ := IsWalk.append hW₀.1 hP₁.1 he₀ hs₁ h₁
  have hw₂ := IsWalk.append hW₀.1 hP₂.1 he₀ hs₂ h₂
  have heq := h.walk_unique _ (W₀ ++ P₁) (W₀ ++ P₂) u le_rfl hw₁ (StartsAt.append hs₀ _)
    (EndsAt.append he₁ _) hw₂ (StartsAt.append hs₀ _) (EndsAt.append he₂ _)
  have hP : P₁ = P₂ := List.append_cancel_left heq
  subst hP
  exact hne (StartsAt.unique hs₁ hs₂)

end Arborescences

section Decompositions

variable {V : Type} [DecidableEq V]

/-- Every width is at least `-1`. -/
theorem neg_one_le_decompWidth (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V) :
    -1 ≤ decompWidth Y Θ Ω := by
  unfold decompWidth; omega

/-- `dtw(D)` is at most the width of any arboreal decomposition of `D`: the second part of `def_dtw.wd`
for a digraph with a vertex; for the digraph without vertices `dtw(D) = -1`. -/
theorem dtw_le_width (hC : Paper.Statements.def_dtw.wd) {D : Digraph V} {Y : Digraph ℕ}
    {Θ : ℕ × ℕ → Finset V} {Ω : ℕ → Finset V} (h : IsArborealDecomp D Y Θ Ω) :
    dtw D ≤ decompWidth Y Θ Ω := by
  by_cases hD : D.verts = ∅
  · have : dtw D = -1 := by simp [dtw, hD]
    rw [this]; exact neg_one_le_decompWidth Y Θ Ω
  · exact (hC V D (Finset.nonempty_iff_ne_empty.2 hD)).2 Y Θ Ω h

open scoped Classical in
/-- A choice of decomposition for the width test that reports a haven exactly when there is one: some
arboreal decomposition of `D` of width at most `3q - 2` if there is one, and the empty triple otherwise. -/
noncomputable def chosenDecomp (D : Digraph V) (q : ℕ) :
    Digraph ℕ × (ℕ × ℕ → Finset V) × (ℕ → Finset V) :=
  if h : ∃ (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V),
      IsArborealDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω ≤ 3 * (q : ℤ) - 2 then
    (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)
  else (Digraph.empty, fun _ => ∅, fun _ => ∅)

theorem chosenDecomp_spec {D : Digraph V} {q : ℕ}
    (h : ∃ (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V),
      IsArborealDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω ≤ 3 * (q : ℤ) - 2) :
    IsArborealDecomp D (chosenDecomp D q).1 (chosenDecomp D q).2.1 (chosenDecomp D q).2.2 ∧
      decompWidth (chosenDecomp D q).1 (chosenDecomp D q).2.1 (chosenDecomp D q).2.2 ≤
        3 * (q : ℤ) - 2 := by
  classical
  unfold chosenDecomp
  rw [dite_eq_left h]
  exact h.choose_spec.choose_spec.choose_spec

end Decompositions

section ListsAndCycles

variable {V : Type}

/-- A list `C` with at least two entries, without repetitions, starting at `s`, such that `C ++ [s]`
is a walk, is a cycle. -/
theorem isCycle_of_closed {D : Digraph V} {C : List V} {s : V} (hW : IsWalk D (C ++ [s]))
    (hs : StartsAt C s) (hn : C.Nodup) (hl : 2 ≤ C.length) : IsCycle D C := by
  have hne : C ≠ [] := StartsAt.ne_nil hs
  obtain ⟨a, ha⟩ := exists_endsAt hne
  refine ⟨hl, ⟨IsWalk.infix hW (List.prefix_append _ _).isInfix hne, hn⟩, a, s, ha, hs, ?_⟩
  apply IsWalk.mem_arcs hW
  rw [mem_listArcs_append]
  exact Or.inr (Or.inr ⟨ha, rfl⟩)

/-- A list from `x` to `y` with `x ≠ y` has the form `x :: (B ++ [y])` with `B` its inner part. -/
theorem eq_cons_tail_dropLast {Q : List V} {x y : V} (hx : StartsAt Q x) (hy : EndsAt Q y)
    (hxy : x ≠ y) : Q = x :: (Q.tail.dropLast ++ [y]) := by
  have hlen : 2 ≤ Q.length := by
    by_contra h
    have hne := StartsAt.ne_nil hx
    have h1 : Q.length = 1 := by have := List.length_pos_iff.2 hne; omega
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h1
    simp [StartsAt] at hx; simp [EndsAt] at hy
    exact hxy (hx.symm.trans hy)
  obtain ⟨a, B, c, h⟩ := exists_cons_append_singleton hlen
  have ha : a = x := by rw [h] at hx; simpa [StartsAt] using hx
  have hc' : EndsAt (a :: (B ++ [c])) c := EndsAt.append (W₂ := [c]) rfl (a :: B)
  have hc : c = y := EndsAt.unique hc' (h ▸ hy)
  rw [h, ha, hc]; simp

/-- In a list without repetitions, a common entry of `L.take (n+1)` and `L.drop n` is the entry
`n`. -/
theorem getElem?_of_mem_take_drop {L : List V} (hL : L.Nodup) {n : ℕ} {x : V}
    (h1 : x ∈ L.take (n + 1)) (h2 : x ∈ L.drop n) : L[n]? = some x := by
  rw [List.take_add_one, List.mem_append] at h1
  rcases h1 with h1 | h1
  · exfalso
    have hnd := hL
    rw [← List.take_append_drop n L, List.nodup_append] at hnd
    exact hnd.2.2 x h1 x h2 rfl
  · exact Option.mem_toList.1 h1

end ListsAndCycles


section CycleArcs

variable {V : Type} [DecidableEq V]

/-- A cycle none of whose arcs is `e` is a cycle of `F - e`. -/
theorem isCycle_deleteArc {F : Digraph V} {c : List V} {e : V × V} (hc : IsCycle F c)
    (he : e ∉ (cycleGraph c).arcs) : IsCycle (F.deleteArc e) c := by
  obtain ⟨hl, ⟨hw, hn⟩, a, b, ha, hb, hab⟩ := hc
  have hc' : IsCycle F c := ⟨hl, ⟨hw, hn⟩, a, b, ha, hb, hab⟩
  refine ⟨hl, ⟨?_, hn⟩, a, b, ha, hb, ?_⟩
  · rw [isWalk_iff_listArcs] at hw ⊢
    refine ⟨hw.1, hw.2.1, fun f hf => ?_⟩
    rw [Digraph.deleteArc_arcs, Finset.mem_erase]
    refine ⟨fun hfe => he ?_, hw.2.2 f hf⟩
    rw [← hfe]; exact (IsCycle.mem_cycleGraph_arcs hc').2 (Or.inl hf)
  · rw [Digraph.deleteArc_arcs, Finset.mem_erase]
    refine ⟨fun hfe => he ?_, hab⟩
    rw [← hfe]; exact (IsCycle.mem_cycleGraph_arcs hc').2 (Or.inr ⟨ha, hb⟩)

end CycleArcs

section PolynomialsAndLists

open Polynomial

variable {V : Type} [DecidableEq V]

/-- The lists of length `n` with entries in `S`. -/
def listsOfLen (S : Finset V) : ℕ → Finset (List V)
  | 0 => {[]}
  | n + 1 => (S ×ˢ listsOfLen S n).image (fun p => p.1 :: p.2)

theorem mem_listsOfLen (S : Finset V) :
    ∀ (L : List V) (n : ℕ), L.length = n → (∀ v ∈ L, v ∈ S) → L ∈ listsOfLen S n := by
  intro L
  induction L with
  | nil => intro n hn _; subst hn; simp [listsOfLen]
  | cons a L ih =>
    intro n hn hS
    subst hn
    simp only [List.length_cons, listsOfLen, Finset.mem_image, Finset.mem_product]
    exact ⟨(a, L), ⟨hS a (List.mem_cons_self), ih _ rfl (fun v hv => hS v (List.mem_cons_of_mem _ hv))⟩,
      rfl⟩

theorem card_listsOfLen_le (S : Finset V) : ∀ n, (listsOfLen S n).card ≤ S.card ^ n := by
  intro n
  induction n with
  | zero => simp [listsOfLen]
  | succ n ih =>
    simp only [listsOfLen]
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_product, pow_succ]
    calc S.card * (listsOfLen S n).card ≤ S.card * S.card ^ n := Nat.mul_le_mul_left _ ih
      _ = S.card ^ n * S.card := Nat.mul_comm _ _

end PolynomialsAndLists

section StrongComponents

variable {V : Type} [DecidableEq V]

/-- `F` is an induced subgraph of `D`: a subgraph containing every arc of `D` between its vertices. -/
def IsInducedSub (F D : Digraph V) : Prop :=
  F.IsSubgraph D ∧ ∀ e ∈ D.arcs, e.1 ∈ F.verts → e.2 ∈ F.verts → e ∈ F.arcs

omit [DecidableEq V] in
theorem isInducedSub_refl (D : Digraph V) : IsInducedSub D D := ⟨isSubgraph_refl D, fun _ he _ _ => he⟩

theorem isInducedSub_induce (D : Digraph V) (X : Finset V) : IsInducedSub (D.induce X) D := by
  refine ⟨induce_isSubgraph D X, fun e he h1 h2 => ?_⟩
  rw [Digraph.induce_verts, Finset.mem_inter] at h1 h2
  exact Digraph.mem_induce_arcs.2 ⟨he, h1.2, h2.2⟩

theorem isInducedSub_deleteVerts (D : Digraph V) (X : Finset V) : IsInducedSub (D.deleteVerts X) D :=
  isInducedSub_induce D _

omit [DecidableEq V] in
theorem IsInducedSub.trans {F G D : Digraph V} (h₁ : IsInducedSub F G) (h₂ : IsInducedSub G D) :
    IsInducedSub F D :=
  ⟨IsSubgraph.trans h₁.1 h₂.1, fun e he h1 h2 =>
    h₁.2 e (h₂.2 e he (h₁.1.1 h1) (h₁.1.1 h2)) h1 h2⟩

/-- Inducing an induced subgraph `F` of `D` on a subset of `V(F)` is inducing `D` on it. -/
theorem IsInducedSub.induce_eq {F D : Digraph V} (h : IsInducedSub F D) {B : Finset V}
    (hB : B ⊆ F.verts) : F.induce B = D.induce B := by
  refine Digraph.ext' ?_ ?_
  · rw [Digraph.induce_verts, Digraph.induce_verts, Finset.inter_eq_right.2 hB,
      Finset.inter_eq_right.2 (hB.trans h.1.1)]
  · ext e
    rw [Digraph.mem_induce_arcs, Digraph.mem_induce_arcs]
    exact ⟨fun ⟨he, h1, h2⟩ => ⟨h.1.2 he, h1, h2⟩, fun ⟨he, h1, h2⟩ => ⟨h.2 e he (hB h1) (hB h2), h1, h2⟩⟩

/-- The union of two strongly connected induced subgraphs with a common vertex is strongly
connected. -/
theorem isStronglyConnected_union (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk) (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) {D : Digraph V} {A B : Finset V}
    (hA : IsStronglyConnected (D.induce A)) (hB : IsStronglyConnected (D.induce B)) {x : V}
    (hxA : x ∈ (D.induce A).verts) (hxB : x ∈ (D.induce B).verts) :
    IsStronglyConnected (D.induce (A ∪ B)) := by
  have hsA : (D.induce A).IsSubgraph (D.induce (A ∪ B)) := induce_mono D Finset.subset_union_left
  have hsB : (D.induce B).IsSubgraph (D.induce (A ∪ B)) := induce_mono D Finset.subset_union_right
  have hto : ∀ u ∈ (D.induce (A ∪ B)).verts, Reachable (D.induce (A ∪ B)) u x := by
    intro u hu
    rw [Digraph.induce_verts, Finset.mem_inter, Finset.mem_union] at hu
    rcases hu.2 with h | h
    · exact Reachable.mono hsA (hA.2 u (by rw [Digraph.induce_verts]; exact Finset.mem_inter.2 ⟨hu.1, h⟩) x hxA)
    · exact Reachable.mono hsB (hB.2 u (by rw [Digraph.induce_verts]; exact Finset.mem_inter.2 ⟨hu.1, h⟩) x hxB)
  have hfrom : ∀ u ∈ (D.induce (A ∪ B)).verts, Reachable (D.induce (A ∪ B)) x u := by
    intro u hu
    rw [Digraph.induce_verts, Finset.mem_inter, Finset.mem_union] at hu
    rcases hu.2 with h | h
    · exact Reachable.mono hsA (hA.2 x hxA u (by rw [Digraph.induce_verts]; exact Finset.mem_inter.2 ⟨hu.1, h⟩))
    · exact Reachable.mono hsB (hB.2 x hxB u (by rw [Digraph.induce_verts]; exact Finset.mem_inter.2 ⟨hu.1, h⟩))
  exact ⟨⟨x, hsA.1 hxA⟩, fun u hu v hv => Reachable.trans hrw hcw (hto u hu) (hfrom v hv)⟩

/-- A vertex of a strongly connected induced subgraph `D[A]` lies in `A` and in `V(D)`. -/
theorem mem_induce_verts {D : Digraph V} {A : Finset V} {x : V} :
    x ∈ (D.induce A).verts ↔ x ∈ D.verts ∧ x ∈ A := by
  rw [Digraph.induce_verts, Finset.mem_inter]

/-- A strong component is non-empty. -/
theorem IsStrongComponent.nonempty {D : Digraph V} {C : Finset V} (h : IsStrongComponent D C) :
    C.Nonempty := by
  obtain ⟨x, hx⟩ := h.2.1.1
  exact ⟨x, (mem_induce_verts.1 hx).2⟩

/-- Two strong components with a common vertex are equal. -/
theorem IsStrongComponent.eq_of_mem (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk) (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) {D : Digraph V}
    {C C' : Finset V} (h : IsStrongComponent D C)
    (h' : IsStrongComponent D C') {x : V} (hx : x ∈ C) (hx' : x ∈ C') : C = C' := by
  have hxD : x ∈ D.verts := h.1 hx
  have hU := isStronglyConnected_union hrw hcw h.2.1 h'.2.1 (mem_induce_verts.2 ⟨hxD, hx⟩)
    (mem_induce_verts.2 ⟨hxD, hx'⟩)
  have hUsub : C ∪ C' ⊆ D.verts := Finset.union_subset h.1 h'.1
  have h1 : C = C ∪ C' := by
    by_contra hne
    exact h.2.2 _ (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, hne⟩) hUsub hU
  have h2 : C' = C ∪ C' := by
    by_contra hne
    rw [Finset.union_comm] at hU hUsub
    exact h'.2.2 _ (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, by
      rw [Finset.union_comm]; exact hne⟩) hUsub hU
  exact h1.trans h2.symm

/-- Every vertex lies in a strong component. -/
theorem exists_strongComponent (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) {D : Digraph V} {v : V} (hv : v ∈ D.verts) :
    ∃ C, IsStrongComponent D C ∧ v ∈ C := by
  classical
  set fam := D.verts.powerset.filter (fun S => v ∈ S ∧ IsStronglyConnected (D.induce S))
  have hsing : IsStronglyConnected (D.induce {v}) := by
    refine ⟨⟨v, mem_induce_verts.2 ⟨hv, Finset.mem_singleton_self v⟩⟩, fun a ha b hb => ?_⟩
    rw [mem_induce_verts, Finset.mem_singleton] at ha hb
    rw [ha.2, hb.2]
    exact Reachable.refl hrs (mem_induce_verts.2 ⟨hv, Finset.mem_singleton_self v⟩)
  have hne : fam.Nonempty := ⟨{v}, Finset.mem_filter.2 ⟨Finset.mem_powerset.2
    (Finset.singleton_subset_iff.2 hv), Finset.mem_singleton_self v, hsing⟩⟩
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image fam Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hC
  refine ⟨C, ⟨hC.1, hC.2.2, fun Y hY hYD hYsc => ?_⟩, hC.2.1⟩
  have := hmax Y (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hYD, hY.1 hC.2.1, hYsc⟩)
  exact absurd (Finset.card_lt_card hY) (not_lt.2 this)

/-- A strongly connected set closed under the out-arcs of `G` is a strong component of `G`. -/
theorem isStrongComponent_of_closed {G : Digraph V} {S : Finset V} (hS : S ⊆ G.verts)
    (hsc : IsStronglyConnected (G.induce S)) (hcl : ∀ a ∈ G.arcs, a.1 ∈ S → a.2 ∈ S) :
    IsStrongComponent G S := by
  refine ⟨hS, hsc, fun Y hY hYG hYsc => ?_⟩
  obtain ⟨y, hyY, hyS⟩ := Finset.exists_of_ssubset hY
  obtain ⟨x, hx⟩ := hsc.1
  have hxS := (mem_induce_verts.1 hx).2
  have hr := hYsc.2 x (mem_induce_verts.2 ⟨hS hxS, hY.1 hxS⟩) y (mem_induce_verts.2 ⟨hYG hyY, hyY⟩)
  have hcl' : ∀ a ∈ (G.induce Y).arcs, a.1 ∈ S → a.2 ∈ S := fun a ha h1 =>
    hcl a (Digraph.mem_induce_arcs.1 ha).1 h1
  exact hyS (mem_of_reachable_closed hcl' hr hxS)

end StrongComponents

section Refinements

variable {V : Type} [DecidableEq V]

/-- The subtree below an arc `e` of `Y` is a set `S` that contains the head of `e`, is reachable from
it, and is closed under the arcs of `Y`. -/
theorem subtreeBelow_eq {Y : Digraph ℕ} {e : ℕ × ℕ} {S : Finset ℕ} (h2 : e.2 ∈ S)
    (hreach : ∀ s ∈ S, Reachable Y e.2 s) (hcl : ∀ a ∈ Y.arcs, a.1 ∈ S → a.2 ∈ S) :
    subtreeBelow Y e = S := by
  classical
  ext u
  unfold subtreeBelow
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, hu⟩; exact mem_of_reachable_closed hcl hu h2
  · intro hu; exact ⟨Reachable.mem_verts_right (hreach u hu), hreach u hu⟩

/-- Below an arc entering a vertex `w` with no out-arc, the subtree is `{w}`. -/
theorem subtreeBelow_leaf (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) {Y : Digraph ℕ} {x w : ℕ} (hw : w ∈ Y.verts)
    (hleaf : ∀ a ∈ Y.arcs, a.1 ≠ w) :
    subtreeBelow Y (x, w) = {w} := by
  refine subtreeBelow_eq (Finset.mem_singleton_self w) (fun s hs => ?_) (fun a ha h1 => ?_)
  · rw [Finset.mem_singleton] at hs; subst hs; exact Reachable.refl hrs hw
  · rw [Finset.mem_singleton] at h1; exact absurd h1 (hleaf a ha)

/-- Membership in `refinementBags`. -/
theorem mem_refinementBags {D : Digraph V} {T X Ωy B : Finset V} :
    B ∈ refinementBags D T X Ωy ↔ B ⊆ D.verts ∧ ∃ C, IsStrongComponent (D.deleteVerts X) C ∧
      IsStrongComponent (((D.deleteVerts X).induce C).deleteVerts T) B ∧ B ⊆ Ωy := by
  classical
  unfold refinementBags
  rw [Finset.mem_filter, Finset.mem_powerset]

/-- A bag of a refinement is a subset of its strong component `C` and avoids `X` and `T`. The vertices of
`B` lie in `D` and in `C` by the definitions of `D - X`, of the induced subgraph and of `- T`; that `B` is
disjoint from `T ∪ X` is the claim `par_jrst_correctness.step_B_disjoint` (line 10377), taken as the
argument `hBd` (with the hypothesis that `C` is a strong component of `D - X`, as in that claim). -/
theorem refinementBags_sub (hBd : Paper.Statements.par_jrst_correctness.step_B_disjoint)
    {D : Digraph V} {X T C B : Finset V} (hC : IsStrongComponent (D.deleteVerts X) C)
    (hB : IsStrongComponent (((D.deleteVerts X).induce C).deleteVerts T) B) :
    ∀ b ∈ B, b ∈ D.verts ∧ b ∉ X ∧ b ∈ C ∧ b ∉ T := by
  intro b hb
  have := hB.1 hb
  simp only [Digraph.deleteVerts_verts, Digraph.induce_verts, Finset.mem_sdiff,
    Finset.mem_inter] at this
  have hdis := Finset.disjoint_left.1 (hBd V D X T C B hC hB) hb
  rw [Finset.mem_union, not_or] at hdis
  exact ⟨this.1.1.1, hdis.2, this.1.2, hdis.1⟩

/-- The data of a refinement, as named hypotheses. -/
structure RefData (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V) (y : ℕ)
    (T X : Finset V) (z : Finset V → ℕ) (Y' : Digraph ℕ) (Θ' : ℕ × ℕ → Finset V)
    (Ω' : ℕ → Finset V) : Prop where
  hy : y ∈ Y.verts
  leaf : ∀ e ∈ Y.arcs, e.1 ≠ y
  hT : (∃ x, (x, y) ∈ Y.arcs ∧ T = Θ (x, y)) ∨ ((∀ x, (x, y) ∉ Y.arcs) ∧ T = ∅)
  hXD : X ⊆ D.verts
  hXΩ : (X ∩ Ω y).Nonempty
  hcard : X.card < (Ω y).card
  zinj : Set.InjOn z (refinementBags D T X (Ω y))
  znew : ∀ B ∈ refinementBags D T X (Ω y), z B ∉ Y.verts
  verts : Y'.verts = Y.verts ∪ (refinementBags D T X (Ω y)).image z
  arcs : Y'.arcs = Y.arcs ∪ (refinementBags D T X (Ω y)).image (fun B => (y, z B))
  Ωold : ∀ u ∈ Y.verts, u ≠ y → Ω' u = Ω u
  Ωy : Ω' y = Ω y ∩ X
  Ωz : ∀ B ∈ refinementBags D T X (Ω y), Ω' (z B) = B
  Θold : ∀ e ∈ Y.arcs, Θ' e = Θ e
  Θnew : ∀ B ∈ refinementBags D T X (Ω y), ∃ C, IsStrongComponent (D.deleteVerts X) C ∧ B ⊆ C ∧
    Θ' (y, z B) = X ∪ (C ∩ T)

theorem IsRefinement.data {D : Digraph V} {Y : Digraph ℕ} {Θ : ℕ × ℕ → Finset V} {Ω : ℕ → Finset V}
    {y : ℕ} {T X : Finset V} {z : Finset V → ℕ} {Y' : Digraph ℕ} {Θ' : ℕ × ℕ → Finset V}
    {Ω' : ℕ → Finset V} (h : IsRefinement D Y Θ Ω y T X z Y' Θ' Ω') :
    RefData D Y Θ Ω y T X z Y' Θ' Ω' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

section RefDataFacts

variable {D : Digraph V} {Y : Digraph ℕ} {Θ : ℕ × ℕ → Finset V} {Ω : ℕ → Finset V}
    {y : ℕ} {T X : Finset V} {z : Finset V → ℕ} {Y' : Digraph ℕ} {Θ' : ℕ × ℕ → Finset V}
    {Ω' : ℕ → Finset V}

theorem RefData.mem_verts (h : RefData D Y Θ Ω y T X z Y' Θ' Ω') {u : ℕ} :
    u ∈ Y'.verts ↔ u ∈ Y.verts ∨ ∃ B ∈ refinementBags D T X (Ω y), u = z B := by
  rw [h.verts, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨B, hB, rfl⟩); exacts [Or.inl h, Or.inr ⟨B, hB, rfl⟩]
  · rintro (h | ⟨B, hB, rfl⟩); exacts [Or.inl h, Or.inr ⟨B, hB, rfl⟩]

theorem RefData.mem_arcs (h : RefData D Y Θ Ω y T X z Y' Θ' Ω') {e : ℕ × ℕ} :
    e ∈ Y'.arcs ↔ e ∈ Y.arcs ∨ ∃ B ∈ refinementBags D T X (Ω y), e = (y, z B) := by
  rw [h.arcs, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨B, hB, rfl⟩); exacts [Or.inl h, Or.inr ⟨B, hB, rfl⟩]
  · rintro (h | ⟨B, hB, rfl⟩); exacts [Or.inl h, Or.inr ⟨B, hB, rfl⟩]

theorem RefData.sub (h : RefData D Y Θ Ω y T X z Y' Θ' Ω') : Y.IsSubgraph Y' :=
  ⟨fun _ hu => h.mem_verts.2 (Or.inl hu), fun _ he => h.mem_arcs.2 (Or.inl he)⟩

/-- No arc of `Y'` leaves a new vertex `z_B`. -/
theorem RefData.no_out_new (h : RefData D Y Θ Ω y T X z Y' Θ' Ω') {B : Finset V}
    (hB : B ∈ refinementBags D T X (Ω y)) : ∀ a ∈ Y'.arcs, a.1 ≠ z B := by
  intro a ha hza
  rcases h.mem_arcs.1 ha with ha | ⟨B', _, rfl⟩
  · exact h.znew B hB (hza ▸ (Y.arcs_sub a ha).1)
  · exact h.znew B hB (hza ▸ h.hy)

/-- The subtree below a new arc `y z_B` is `{z_B}`. -/
theorem RefData.subtree_new (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) (h : RefData D Y Θ Ω y T X z Y' Θ' Ω')
    {B : Finset V} (hB : B ∈ refinementBags D T X (Ω y)) : subtreeBelow Y' (y, z B) = {z B} :=
  subtreeBelow_leaf hrs (h.mem_verts.2 (Or.inr ⟨B, hB, rfl⟩)) (h.no_out_new hB)

/-- Reachability in `Y'` from an old vertex. -/
theorem RefData.reach_walk (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk) (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd)
    (h : RefData D Y Θ Ω y T X z Y' Θ' Ω') :
    ∀ (W : List ℕ) (a b : ℕ), a ∈ Y.verts → IsWalk Y' W → StartsAt W a → EndsAt W b →
      Reachable Y a b ∨ ∃ B ∈ refinementBags D T X (Ω y), b = z B ∧ Reachable Y a y := by
  intro W
  induction W with
  | nil => intro a b _ hW; exact absurd rfl hW.1
  | cons c W ih =>
    intro a b ha hW hs he
    have hca : c = a := by simpa [StartsAt] using hs
    subst hca
    cases W with
    | nil =>
      have : c = b := by simpa [EndsAt] using he
      subst this; exact Or.inl (Reachable.refl hrs ha)
    | cons d W =>
      have hcd : (c, d) ∈ Y'.arcs := (isWalk_cons_cons.1 hW).1
      have hW' := (isWalk_cons_cons.1 hW).2
      have he' : EndsAt (d :: W) b := (endsAt_cons_of_ne_nil (by simp)).1 he
      rcases h.mem_arcs.1 hcd with hcdY | ⟨B, hB, hcdB⟩
      · rcases ih d b (Y.arcs_sub _ hcdY).2 hW' rfl he' with hr | ⟨B, hB, hb, hr⟩
        · exact Or.inl (Reachable.arc_trans hrw hcw hcdY hr)
        · exact Or.inr ⟨B, hB, hb, Reachable.arc_trans hrw hcw hcdY hr⟩
      · simp only [Prod.mk.injEq] at hcdB
        obtain ⟨rfl, rfl⟩ := hcdB
        cases W with
        | nil =>
          have : z B = b := by simpa [EndsAt] using he'
          exact Or.inr ⟨B, hB, this.symm, Reachable.refl hrs ha⟩
        | cons f W =>
          have hdf : (z B, f) ∈ Y'.arcs := (isWalk_cons_cons.1 hW').1
          exact absurd rfl (h.no_out_new hB _ hdf)

theorem RefData.reach (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk) (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd)
    (h : RefData D Y Θ Ω y T X z Y' Θ' Ω') {a b : ℕ} (ha : a ∈ Y.verts) :
    Reachable Y' a b ↔ Reachable Y a b ∨ ∃ B ∈ refinementBags D T X (Ω y), b = z B ∧ Reachable Y a y := by
  constructor
  · rintro ⟨Q, hQ, hs, he⟩; exact h.reach_walk hrs hrw hcw Q a b ha hQ.1 hs he
  · rintro (hr | ⟨B, hB, rfl, hr⟩)
    · exact Reachable.mono h.sub hr
    · exact Reachable.trans_arc hrw hcw (Reachable.mono h.sub hr) (h.mem_arcs.2 (Or.inr ⟨B, hB, rfl⟩))

/-- In the case without an arc entering `y`, `y` is the only vertex of `Y`. -/
theorem RefData.root_case (h : RefData D Y Θ Ω y T X z Y' Θ' Ω') (hdec : IsArborealDecomp D Y Θ Ω)
    (hno : ∀ x, (x, y) ∉ Y.arcs) : Y.verts = {y} := by
  obtain ⟨r, hr⟩ := hdec.1
  have hinarb := (isArborescence_iff_inArb Y r).1 hr
  have hyr : y = r := by
    by_contra hne
    have hpos := inDeg_pos_of_reachable (hinarb.2.1 y h.hy) hne
    unfold Digraph.inDeg at hpos
    obtain ⟨e, he⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter] at he
    exact hno e.1 (by rw [← he.2]; exact he.1)
  subst hyr
  ext u
  rw [Finset.mem_singleton]
  constructor
  · intro hu
    have hcl : ∀ a ∈ Y.arcs, a.1 ∈ ({y} : Finset ℕ) → a.2 ∈ ({y} : Finset ℕ) := by
      intro a ha h1; rw [Finset.mem_singleton] at h1; exact absurd h1 (h.leaf a ha)
    simpa using mem_of_reachable_closed hcl (hinarb.2.1 u hu) (Finset.mem_singleton_self y)
  · rintro rfl; exact h.hy

/-- The bag `Ω_y` of the refined leaf is `T`-normal (in the case of an arc `xy` with `T = Θ_{xy}`), and
in the other case `Ω_y = V(D)` and `T = ∅`. -/
theorem RefData.bag_cases (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) (h : RefData D Y Θ Ω y T X z Y' Θ' Ω')
    (hdec : IsArborealDecomp D Y Θ Ω) :
    IsNormal D T (Ω y) ∨ (Ω y = D.verts ∧ T = ∅) := by
  rcases h.hT with ⟨x, hxy, rfl⟩ | ⟨hno, rfl⟩
  · left
    have := hdec.2.2.2.2.2 _ hxy
    rwa [subtreeBelow_leaf hrs h.hy h.leaf, Finset.singleton_biUnion] at this
  · right
    refine ⟨Finset.Subset.antisymm (hdec.2.2.1 y h.hy).2 (fun v hv => ?_), rfl⟩
    obtain ⟨u, hu, hvu⟩ := hdec.2.2.2.2.1 v hv
    rw [h.root_case hdec hno, Finset.mem_singleton] at hu
    rwa [← hu]

end RefDataFacts

end Refinements

section Refinements2

variable {V : Type} [DecidableEq V]

section RefDataFacts2

variable {D : Digraph V} {Y : Digraph ℕ} {Θ : ℕ × ℕ → Finset V} {Ω : ℕ → Finset V}
    {y : ℕ} {T X : Finset V} {z : Finset V → ℕ} {Y' : Digraph ℕ} {Θ' : ℕ × ℕ → Finset V}
    {Ω' : ℕ → Finset V}

/-- In-degrees of the old vertices do not change. -/
theorem RefData.inDeg_old (h : RefData D Y Θ Ω y T X z Y' Θ' Ω') {u : ℕ} (hu : u ∈ Y.verts) :
    Y'.inDeg u = Y.inDeg u := by
  unfold Digraph.inDeg
  congr 1
  ext e
  rw [Finset.mem_filter, Finset.mem_filter, h.mem_arcs]
  constructor
  · rintro ⟨heY | ⟨B, hB, rfl⟩, he2⟩
    · exact ⟨heY, he2⟩
    · exact absurd (show z B ∈ Y.verts by simp only at he2; rw [he2]; exact hu) (h.znew B hB)
  · rintro ⟨heY, he2⟩; exact ⟨Or.inl heY, he2⟩

/-- A new vertex has exactly one in-arc. -/
theorem RefData.inDeg_new (h : RefData D Y Θ Ω y T X z Y' Θ' Ω') {B : Finset V}
    (hB : B ∈ refinementBags D T X (Ω y)) : Y'.inDeg (z B) = 1 := by
  unfold Digraph.inDeg
  rw [Finset.card_eq_one]
  refine ⟨(y, z B), ?_⟩
  ext e
  rw [Finset.mem_filter, Finset.mem_singleton, h.mem_arcs]
  constructor
  · rintro ⟨heY | ⟨B', hB', rfl⟩, he2⟩
    · exact absurd (show z B ∈ Y.verts by rw [← he2]; exact (Y.arcs_sub e heY).2) (h.znew B hB)
    · simp only at he2
      rw [h.zinj hB' hB he2]
  · rintro rfl; exact ⟨Or.inr ⟨B, hB, rfl⟩, rfl⟩

/-- The vertices of `Y'` and their bags. -/
theorem RefData.bag_cases' (h : RefData D Y Θ Ω y T X z Y' Θ' Ω') {u : ℕ} (hu : u ∈ Y'.verts) :
    (u ∈ Y.verts ∧ u ≠ y ∧ Ω' u = Ω u) ∨ (u = y ∧ Ω' u = Ω y ∩ X) ∨
      (∃ B ∈ refinementBags D T X (Ω y), u = z B ∧ Ω' u = B) := by
  rcases h.mem_verts.1 hu with hu | ⟨B, hB, rfl⟩
  · by_cases huy : u = y
    · subst huy; exact Or.inr (Or.inl ⟨rfl, h.Ωy⟩)
    · exact Or.inl ⟨hu, huy, h.Ωold u hu huy⟩
  · exact Or.inr (Or.inr ⟨B, hB, rfl, h.Ωz B hB⟩)

end RefDataFacts2

end Refinements2

section Examples

variable {V : Type} [DecidableEq V]

/-- A set `S` disjoint from `Θ` and closed under the out-arcs of `D - Θ` is `Θ`-normal. -/
theorem isNormal_of_closed {D : Digraph V} {Θ S : Finset V} (hd : Disjoint S Θ)
    (hcl : ∀ a ∈ (D.deleteVerts Θ).arcs, a.1 ∈ S → a.2 ∈ S) : IsNormal D Θ S := by
  refine ⟨hd, fun W hW ⟨x, hx, hs⟩ _ v hv => Finset.mem_union_right _ ?_⟩
  exact mem_of_walk_closed' hcl W x hW hs hx v hv

omit [DecidableEq V] in
/-- A digraph with one vertex is strongly connected. -/
theorem isStronglyConnected_of_verts_singleton (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) {G : Digraph V} {a : V}
    (h : G.verts = {a}) :
    IsStronglyConnected G := by
  have ha : a ∈ G.verts := by rw [h]; exact Finset.mem_singleton_self a
  refine ⟨⟨a, ha⟩, fun u hu v hv => ?_⟩
  rw [h, Finset.mem_singleton] at hu hv
  rw [hu, hv]; exact Reachable.refl hrs ha

/-- A digraph with two vertices `a`, `b` and the arcs `ab`, `ba` is strongly connected. -/
theorem isStronglyConnected_of_verts_pair (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) {G : Digraph V} {a b : V}
    (h : G.verts = {a, b})
    (hab : (a, b) ∈ G.arcs) (hba : (b, a) ∈ G.arcs) : IsStronglyConnected G := by
  have ha : a ∈ G.verts := by rw [h]; simp
  have hb : b ∈ G.verts := by rw [h]; simp
  refine ⟨⟨a, ha⟩, fun u hu v hv => ?_⟩
  rw [h, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact Reachable.refl hrs ha
  · exact Reachable.of_arc hab
  · exact Reachable.of_arc hba
  · exact Reachable.refl hrs hb

/-! The subtrees of the arborescence of `fig:jrst-example`. -/

theorem jrstEx_subtree_01 (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) : subtreeBelow jrstExY (0, 1) = {1, 2} := by
  refine subtreeBelow_eq (by decide) (fun s hs => ?_) (by decide)
  rw [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact Reachable.refl hrs (by decide)
  · exact Reachable.of_arc (by decide)

theorem jrstEx_subtree_12 (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) : subtreeBelow jrstExY (1, 2) = {2} :=
  subtreeBelow_leaf hrs (by decide) (by decide)

theorem jrstEx_subtree_03 (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) : subtreeBelow jrstExY (0, 3) = {3, 4} := by
  refine subtreeBelow_eq (by decide) (fun s hs => ?_) (by decide)
  rw [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact Reachable.refl hrs (by decide)
  · exact Reachable.of_arc (by decide)

theorem jrstEx_subtree_34 (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) : subtreeBelow jrstExY (3, 4) = {4} :=
  subtreeBelow_leaf hrs (by decide) (by decide)

theorem jrstExY_arcs_cases {e : ℕ × ℕ} (he : e ∈ jrstExY.arcs) :
    e = (0, 1) ∨ e = (1, 2) ∨ e = (0, 3) ∨ e = (3, 4) := by
  simpa [jrstExY] using he

/-! A second small example (three isolated vertices `0, 1, 2`; arborescence `0 → 1`, bags `{0}` and
`{1, 2}`), used for `par_jrst_correctness.general_fail`. -/

/-- Three isolated vertices. -/
def exD3 : Digraph ℕ := ⟨{0, 1, 2}, ∅, by simp, by simp⟩

/-- The arborescence with the vertices `0`, `1` and the arc `01`. -/
def exY2 : Digraph ℕ := ⟨{0, 1}, {(0, 1)}, by decide, by decide⟩

/-- The bags `{0}` at `0` and `{1, 2}` at `1`. -/
def exΩ2 : ℕ → Finset ℕ
  | 0 => {0}
  | _ => {1, 2}

theorem exY2_subtree (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) : subtreeBelow exY2 (0, 1) = {1} :=
  subtreeBelow_leaf hrs (by decide) (by decide)

/-- The digraph with the single vertex `0`. -/
def pt0 : Digraph ℕ := ⟨{0}, ∅, by simp, by simp⟩

theorem isArborealDecomp_pt0 (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) :
    IsArborealDecomp pt0 pt0 (fun _ => ∅) (fun _ => {0}) := by
  have harb : IsArborescence pt0 0 := by
    rw [isArborescence_iff_inArb]
    refine ⟨by decide, fun y hy => ?_, by decide, by decide⟩
    have : y = 0 := by simpa [pt0] using hy
    subst this; exact Reachable.refl hrs (by decide)
  refine ⟨⟨0, harb⟩, by decide, by decide, by decide, by decide, fun e he => ?_⟩
  simp [pt0] at he

end Examples

end Paper.Lib.Algorithms
