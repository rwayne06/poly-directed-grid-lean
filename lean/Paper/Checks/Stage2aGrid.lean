import Paper.Defs.Stage2
import Paper.Lib.Paths
import Paper.Lib.Linkages
import Paper.Checks.LibCopy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.IntervalCases

/-!
# A parametric grid of well-linked sets (instances for the checks of Section 12, first half)

Nothing here is a claim of the paper. The file builds the explicit instances used by
`Paper.Checks.Stage2a` to show that the hypotheses of the statements of `Paper.Statements.Stage2a`
can be satisfied.

* `gp W`: a path of well-linked sets of width `W` on the vertex type `ℕ × Bool × ℕ`. The vertex
  `(i, false, j)` is the `j`-th vertex of `A(S_i)`, the vertex `(i, true, j)` the `j`-th vertex of
  `B(S_i)`; the cluster `S_i` has all arcs from `A(S_i)` to `B(S_i)`, and the joining linkage `𝓟_i`
  consists of the single arcs `(i, true, j) → (i+1, false, j)`. For every `n`, the clusters `S₀, …, S_n`
  form a path of well-linked sets of width `W` in normal form in its union (`isWLPath_gp`,
  `isNormalForm_gp`), and the index of `(i, s, j)` is `i` (`nfIndex_gp`).
* `pos j p`: the `p`-th vertex of lane `j` (`(p/2, p odd, j)`), and `seg j p₀ k`: the `k` consecutive
  vertices of lane `j` from position `p₀`; these are paths of the parts (`isPath_seg`).
* The parameters of `def:closing-params` at `w = 1`, `ℓ = 2`: `r₂ = 2^139·3^28`, `w₂' = 2^211·3^41` and
  the value of `ℓ₂'` (`closingR2_one_two`, `closingW2_one_two`, `closingEll2_one_two`).
-/

namespace Paper.Checks.S2a

open Paper.Defs Paper.Lib

/-- The vertex type of the grid: `(cluster, side, lane)`. -/
abbrev GV := ℕ × Bool × ℕ

/-! ### Complete bipartite well-linkedness -/

section general

variable {V : Type} [DecidableEq V]

/-- If all arcs from `X` to a disjoint set `Y` are present, then `X` is well-linked to `Y`. -/
theorem wellLinkedTo_of_complete (G : Digraph V) (X Y : Finset V) (hXY : Disjoint X Y)
    (harc : ∀ x ∈ X, ∀ y ∈ Y, (x, y) ∈ G.arcs) : WellLinkedTo G X Y := by
  intro X' hX' Y' hY' hc
  classical
  have hcard : Fintype.card X' = Fintype.card Y' := by simpa using hc
  let e : X' ≃ Y' := Fintype.equivOfCardEq hcard
  let f : X' → List V := fun x => [x.1, (e x).1]
  have hfinj : Function.Injective f := by
    intro a b hab
    simp only [f, List.cons.injEq, and_true] at hab
    exact Subtype.ext hab.1
  refine ⟨X'.attach.image f, ⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, fun Q hQ => ?_⟩, ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hQ
    exact isPath_pair.2 (harc _ (hX' x.2) _ (hY' (e x).2))
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    have hxx : x ≠ x' := fun h => hne (by rw [h])
    have hx1 : x.1 ≠ x'.1 := fun h => hxx (Subtype.ext h)
    have hy1 : (e x).1 ≠ (e x').1 := fun h => hxx (e.injective (Subtype.ext h))
    have hxy : ∀ a b : X', a.1 ≠ (e b).1 := fun a b h =>
      Finset.disjoint_left.1 hXY (hX' a.2) (h ▸ hY' (e b).2)
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [f, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with h | h
    · exact hx1 h
    · exact hxy x x' h
    · exact hxy x' x h.symm
    · exact hy1 h
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨⟨x.1, x.2, rfl⟩, (e x).1, (e x).2, rfl⟩
  · rw [Finset.card_image_of_injective _ hfinj, Finset.card_attach]

end general

/-! ### The grid -/

/-- `A(S_i)`: the vertices `(i, false, j)`, `j < W`. -/
def gA (W i : ℕ) : Finset GV := (Finset.range W).image (fun j => (i, false, j))

/-- `B(S_i)`: the vertices `(i, true, j)`, `j < W`. -/
def gB (W i : ℕ) : Finset GV := (Finset.range W).image (fun j => (i, true, j))

@[simp] theorem mem_gA {W i a j : ℕ} {s : Bool} : (a, s, j) ∈ gA W i ↔ a = i ∧ s = false ∧ j < W := by
  simp only [gA, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, hk⟩
  · rintro ⟨rfl, rfl, hj⟩; exact ⟨j, hj, rfl, rfl, rfl⟩

@[simp] theorem mem_gB {W i a j : ℕ} {s : Bool} : (a, s, j) ∈ gB W i ↔ a = i ∧ s = true ∧ j < W := by
  simp only [gB, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, hk⟩
  · rintro ⟨rfl, rfl, hj⟩; exact ⟨j, hj, rfl, rfl, rfl⟩

theorem card_gA (W i : ℕ) : (gA W i).card = W := by
  rw [gA, Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]

theorem card_gB (W i : ℕ) : (gB W i).card = W := by
  rw [gB, Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]

theorem disjoint_gA_gB (W i i' : ℕ) : Disjoint (gA W i) (gB W i') := by
  rw [Finset.disjoint_left]
  rintro ⟨a, s, j⟩ h1 h2
  rw [mem_gA] at h1; rw [mem_gB] at h2
  rw [h1.2.1] at h2; exact absurd h2.2.1 (by simp)

/-- The cluster `S_i`: the vertices of `A(S_i) ∪ B(S_i)` and all arcs from `A(S_i)` to `B(S_i)`. -/
def gS (W i : ℕ) : Digraph GV where
  verts := gA W i ∪ gB W i
  arcs := gA W i ×ˢ gB W i
  arcs_sub := fun e he => by
    rw [Finset.mem_product] at he
    exact ⟨Finset.mem_union_left _ he.1, Finset.mem_union_right _ he.2⟩
  loopless := fun e he h => by
    rw [Finset.mem_product] at he
    exact Finset.disjoint_left.1 (disjoint_gA_gB W i i) he.1 (h ▸ he.2)

@[simp] theorem mem_gS_verts {W i a j : ℕ} {s : Bool} :
    (a, s, j) ∈ (gS W i).verts ↔ a = i ∧ j < W := by
  simp only [gS, Finset.mem_union, mem_gA, mem_gB]
  cases s <;> simp

theorem mem_gS_arcs {W i : ℕ} {u v : GV} :
    (u, v) ∈ (gS W i).arcs ↔ u ∈ gA W i ∧ v ∈ gB W i := by
  simp [gS]

/-- The joining linkage `𝓟_i`: the single arcs `(i, true, j) → (i+1, false, j)`, `j < W`. -/
def gP (W i : ℕ) : Finset (List GV) :=
  (Finset.range W).image (fun j => [(i, true, j), (i + 1, false, j)])

theorem mem_gP {W i : ℕ} {Q : List GV} :
    Q ∈ gP W i ↔ ∃ j < W, Q = [(i, true, j), (i + 1, false, j)] := by
  simp only [gP, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem card_gP (W i : ℕ) : (gP W i).card = W := by
  rw [gP, Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]

/-- The grid path of well-linked sets of width `W` (clusters `gS W i`, linkages `gP W i`). -/
def gp (W : ℕ) : WLData GV := ⟨gS W, gA W, gB W, gP W⟩

@[simp] theorem gp_S (W i : ℕ) : (gp W).S i = gS W i := rfl
@[simp] theorem gp_A (W i : ℕ) : (gp W).A i = gA W i := rfl
@[simp] theorem gp_B (W i : ℕ) : (gp W).B i = gB W i := rfl
@[simp] theorem gp_P (W i : ℕ) : (gp W).P i = gP W i := rfl
theorem gp_S' (W : ℕ) : (gp W).S = gS W := rfl
theorem gp_P' (W : ℕ) : (gp W).P = gP W := rfl

theorem mem_linkVerts_gP {W i : ℕ} {a j : ℕ} {s : Bool} :
    (a, s, j) ∈ linkVerts (gP W i) ↔ j < W ∧ ((a = i ∧ s = true) ∨ (a = i + 1 ∧ s = false)) := by
  rw [mem_linkVerts]
  constructor
  · rintro ⟨Q, hQ, hx⟩
    obtain ⟨k, hk, rfl⟩ := mem_gP.1 hQ
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [hk]
  · rintro ⟨hj, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨_, mem_gP.2 ⟨j, hj, rfl⟩, by simp⟩
    · exact ⟨_, mem_gP.2 ⟨j, hj, rfl⟩, by simp⟩

theorem mem_linkGraph_gP_arcs {W i : ℕ} {u v : GV} :
    (u, v) ∈ (linkGraph (gP W i)).arcs ↔ ∃ j < W, u = (i, true, j) ∧ v = (i + 1, false, j) := by
  rw [mem_linkGraph_arcs]
  constructor
  · rintro ⟨Q, hQ, he⟩
    obtain ⟨k, hk, rfl⟩ := mem_gP.1 hQ
    rw [mem_listGraph_arcs] at he
    simp only [listArcs_cons_cons, listArcs_singleton, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at he
    exact ⟨k, hk, he.1.1, he.1.2⟩
  · rintro ⟨j, hj, rfl, rfl⟩
    refine ⟨_, mem_gP.2 ⟨j, hj, rfl⟩, ?_⟩
    rw [mem_listGraph_arcs]
    simp

theorem mem_linkGraph_parts_verts {W i k : ℕ} {v : GV} :
    v ∈ (linkGraph ((Finset.Ico i k).biUnion (gP W))).verts ↔
      ∃ c ∈ Finset.Ico i k, v ∈ linkVerts (gP W c) := by
  rw [show (linkGraph ((Finset.Ico i k).biUnion (gP W))).verts =
      linkVerts ((Finset.Ico i k).biUnion (gP W)) from rfl, mem_linkVerts]
  constructor
  · rintro ⟨Q, hQ, hv⟩
    obtain ⟨c, hc, hQc⟩ := Finset.mem_biUnion.1 hQ
    exact ⟨c, hc, mem_linkVerts.2 ⟨Q, hQc, hv⟩⟩
  · rintro ⟨c, hc, hv⟩
    obtain ⟨Q, hQc, hv⟩ := mem_linkVerts.1 hv
    exact ⟨Q, Finset.mem_biUnion.2 ⟨c, hc, hQc⟩, hv⟩

theorem mem_linkGraph_parts_arcs {W i k : ℕ} {e : GV × GV} :
    e ∈ (linkGraph ((Finset.Ico i k).biUnion (gP W))).arcs ↔
      ∃ c ∈ Finset.Ico i k, e ∈ (linkGraph (gP W c)).arcs := by
  rw [mem_linkGraph_arcs]
  constructor
  · rintro ⟨Q, hQ, he⟩
    obtain ⟨c, hc, hQc⟩ := Finset.mem_biUnion.1 hQ
    exact ⟨c, hc, mem_linkGraph_arcs.2 ⟨Q, hQc, he⟩⟩
  · rintro ⟨c, hc, he⟩
    obtain ⟨Q, hQc, he⟩ := mem_linkGraph_arcs.1 he
    exact ⟨Q, Finset.mem_biUnion.2 ⟨c, hc, hQc⟩, he⟩

/-- Vertices of the parts of the grid. -/
theorem mem_part_verts {W i k a j : ℕ} {s : Bool} :
    (a, s, j) ∈ ((gp W).part i k).verts ↔ i ≤ a ∧ a ≤ k ∧ j < W := by
  rw [WLData.part, gp_P', Digraph.union_verts, Finset.mem_union, mem_linkGraph_parts_verts,
    Digraph.biUnion_verts, Finset.mem_biUnion]
  simp only [Finset.mem_Icc, gp_S, mem_gS_verts, Finset.mem_Ico, mem_linkVerts_gP]
  constructor
  · rintro (⟨c, ⟨h1, h2⟩, rfl, hj⟩ | ⟨c, hc, hj, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩)
    · exact ⟨h1, h2, hj⟩
    · omega
    · omega
  · rintro ⟨h1, h2, hj⟩
    exact Or.inl ⟨a, ⟨h1, h2⟩, rfl, hj⟩

/-- Arcs of the parts of the grid: cluster arcs and joining arcs. -/
theorem mem_part_arcs {W i k : ℕ} {u v : GV} :
    (u, v) ∈ ((gp W).part i k).arcs ↔
      (i ≤ u.1 ∧ u.1 ≤ k ∧ u ∈ gA W u.1 ∧ v ∈ gB W u.1) ∨
      (i ≤ u.1 ∧ u.1 < k ∧ ∃ j < W, u = (u.1, true, j) ∧ v = (u.1 + 1, false, j)) := by
  obtain ⟨a, s, j⟩ := u
  rw [WLData.part, gp_P', Digraph.union_arcs, Finset.mem_union, mem_linkGraph_parts_arcs,
    Digraph.biUnion_arcs, Finset.mem_biUnion]
  simp only [Finset.mem_Icc, gp_S, mem_gS_arcs, Finset.mem_Ico, mem_linkGraph_gP_arcs]
  constructor
  · rintro (⟨c, ⟨h1, h2⟩, hu, hv⟩ | ⟨c, hc, l, hl, hu, hv⟩)
    · rw [mem_gA] at hu
      obtain ⟨rfl, rfl, hj⟩ := hu
      exact Or.inl ⟨h1, h2, mem_gA.2 ⟨rfl, rfl, hj⟩, hv⟩
    · simp only [Prod.mk.injEq] at hu
      obtain ⟨hac, hs, hjl⟩ := hu
      subst hac hs hjl hv
      exact Or.inr ⟨hc.1, hc.2, j, hl, rfl, rfl⟩
  · rintro (⟨h1, h2, hu, hv⟩ | ⟨h1, h2, l, hl, hu, hv⟩)
    · exact Or.inl ⟨a, ⟨h1, h2⟩, hu, hv⟩
    · simp only [Prod.mk.injEq] at hu
      obtain ⟨-, hs, hjl⟩ := hu
      subst hs hjl hv
      exact Or.inr ⟨a, ⟨h1, h2⟩, j, hl, rfl, rfl⟩

/-- Explicit form of the arcs of a part. -/
theorem mem_part_arcs' {W i k a j a' j' : ℕ} {s s' : Bool} :
    ((a, s, j), (a', s', j')) ∈ ((gp W).part i k).arcs ↔
      (i ≤ a ∧ a ≤ k ∧ s = false ∧ a' = a ∧ s' = true ∧ j < W ∧ j' < W) ∨
      (i ≤ a ∧ a < k ∧ s = true ∧ a' = a + 1 ∧ s' = false ∧ j' = j ∧ j < W) := by
  rw [mem_part_arcs]
  simp only [mem_gA, mem_gB, Prod.mk.injEq]
  constructor
  · rintro (⟨h1, h2, ⟨-, hs, hj⟩, ha, hs', hj'⟩ | ⟨h1, h2, l, hl, ⟨-, hs, hl'⟩, ha, hs', hj'⟩)
    · exact Or.inl ⟨h1, h2, hs, ha, hs', hj, hj'⟩
    · subst hl'; exact Or.inr ⟨h1, h2, hs, ha, hs', hj', hl⟩
  · rintro (⟨h1, h2, hs, ha, hs', hj, hj'⟩ | ⟨h1, h2, hs, ha, hs', hj', hj⟩)
    · exact Or.inl ⟨h1, h2, ⟨trivial, hs, hj⟩, ha, hs', hj'⟩
    · exact Or.inr ⟨h1, h2, j, hj, ⟨trivial, hs, rfl⟩, ha, hs', hj'⟩

/-- The tail of an arc of a part is not a vertex `(k, true, _)` of the last interface. -/
theorem not_mem_part_arcs_from_last {W i k j : ℕ} {v : GV} :
    ((k, true, j), v) ∉ ((gp W).part i k).arcs := by
  obtain ⟨a', s', j'⟩ := v
  rw [mem_part_arcs']
  rintro (⟨-, -, h, -⟩ | ⟨-, h, -⟩)
  · exact absurd h (by simp)
  · omega

/-- The head of an arc of a part is not a vertex `(i, false, _)` of the first interface. -/
theorem not_mem_part_arcs_to_first {W i k j : ℕ} {u : GV} :
    (u, (i, false, j)) ∉ ((gp W).part i k).arcs := by
  obtain ⟨a, s, j'⟩ := u
  rw [mem_part_arcs']
  rintro (⟨-, -, -, -, h, -⟩ | ⟨h1, -, -, h, -⟩)
  · exact absurd h (by simp)
  · omega

/-- Every arc of a part goes to a cluster of equal or larger index. -/
theorem part_arc_index_le {W i k : ℕ} {u v : GV} (h : (u, v) ∈ ((gp W).part i k).arcs) :
    u.1 ≤ v.1 := by
  obtain ⟨a, s, j⟩ := u
  obtain ⟨a', s', j'⟩ := v
  rw [mem_part_arcs'] at h
  rcases h with ⟨-, -, -, rfl, -⟩ | ⟨-, -, -, rfl, -⟩ <;> simp

theorem part_isSubgraph {W i k i' k' : ℕ} (h1 : i' ≤ i) (h2 : k ≤ k') :
    ((gp W).part i k).IsSubgraph ((gp W).part i' k') := by
  refine ⟨fun v hv => ?_, fun e he => ?_⟩
  · obtain ⟨a, s, j⟩ := v
    rw [mem_part_verts] at hv ⊢; omega
  · obtain ⟨⟨a, s, j⟩, ⟨a', s', j'⟩⟩ := e
    rw [mem_part_arcs'] at he ⊢
    rcases he with ⟨e1, e2, e3, e4, e5, e6, e7⟩ | ⟨e1, e2, e3, e4, e5, e6, e7⟩
    · exact Or.inl ⟨by omega, by omega, e3, e4, e5, e6, e7⟩
    · exact Or.inr ⟨by omega, by omega, e3, e4, e5, e6, e7⟩

theorem gS_isSubgraph_part {W i k c : ℕ} (h1 : i ≤ c) (h2 : c ≤ k) :
    (gS W c).IsSubgraph ((gp W).part i k) := by
  refine ⟨fun v hv => ?_, fun e he => ?_⟩
  · obtain ⟨a, s, j⟩ := v
    rw [mem_gS_verts] at hv; rw [mem_part_verts]; omega
  · obtain ⟨⟨a, s, j⟩, ⟨a', s', j'⟩⟩ := e
    rw [mem_gS_arcs, mem_gA, mem_gB] at he
    obtain ⟨⟨rfl, rfl, hj⟩, ⟨rfl, rfl, hj'⟩⟩ := he
    rw [mem_part_arcs']; exact Or.inl ⟨h1, h2, rfl, rfl, rfl, hj, hj'⟩

/-! ### The grid is a path of well-linked sets in normal form -/

theorem wellLinkedTo_gS (W i : ℕ) : WellLinkedTo (gS W i) (gA W i) (gB W i) :=
  wellLinkedTo_of_complete _ _ _ (disjoint_gA_gB W i i) fun _ hx _ hy => mem_gS_arcs.2 ⟨hx, hy⟩

theorem isWLPath_gp {W : ℕ} (hW : 1 ≤ W) {a b : ℕ} (hab : a ≤ b) :
    IsWLPath ((gp W).part a b) (gp W) W a b := by
  refine ⟨hW, hab, fun i h1 h2 => gS_isSubgraph_part h1 h2, ?_, ?_, ?_, ?_⟩
  · intro i j _ _ _ _ hij
    rw [VDisjoint, Finset.disjoint_left]
    rintro ⟨c, s, l⟩ h1 h2
    simp only [gp_S, mem_gS_verts] at h1 h2
    exact hij (h1.1.symm.trans h2.1)
  · intro i _ _
    refine ⟨fun v hv => Finset.mem_union_left _ hv, fun v hv => Finset.mem_union_right _ hv,
      disjoint_gA_gB W i i, card_gA W i, card_gB W i, wellLinkedTo_gS W i⟩
  · intro i j _ _ _ _ hij
    rw [Finset.disjoint_left]
    rintro ⟨c, s, l⟩ h1 h2
    simp only [gp_P, mem_linkVerts_gP] at h1 h2
    rcases h1 with ⟨-, (⟨h1, h1'⟩ | ⟨h1, h1'⟩)⟩ <;>
      rcases h2 with ⟨-, (⟨h2, h2'⟩ | ⟨h2, h2'⟩)⟩
    · exact hij (h1.symm.trans h2)
    · rw [h1'] at h2'; exact absurd h2' (by simp)
    · rw [h1'] at h2'; exact absurd h2' (by simp)
    · omega
  · intro i h1 h2
    refine ⟨⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, fun Q hQ => ?_⟩, card_gP W i,
      fun Q hQ => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := mem_gP.1 hQ
      rw [isPath_pair, mem_part_arcs']
      right; exact ⟨h1, h2, rfl, rfl, rfl, rfl, hj⟩
    · obtain ⟨j, hj, rfl⟩ := mem_gP.1 (Finset.mem_coe.1 hQ)
      obtain ⟨j', hj', rfl⟩ := mem_gP.1 (Finset.mem_coe.1 hQ')
      have : j ≠ j' := fun h => hne (by rw [h])
      simp [Finset.disjoint_left, this]
    · obtain ⟨j, hj, rfl⟩ := mem_gP.1 hQ
      exact ⟨⟨_, by simp [hj], rfl⟩, _, by simp [hj], rfl⟩
    · obtain ⟨j, hj, rfl⟩ := mem_gP.1 hQ
      have hin : innerVerts [((i, true, j) : GV), (i + 1, false, j)] = ∅ := by
        simp [innerVerts]
      refine ⟨by simp [InternallyDisjoint, hin], by simp [InternallyDisjoint, hin], ?_⟩
      intro h _ _ hhi hhi1
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp only [gp_S, mem_gS_verts] at hv' <;> omega

theorem isNormalForm_gp (W a b : ℕ) : IsNormalForm (gp W) a b := by
  refine ⟨fun i _ _ v hv => ?_, fun i _ _ Q hQ => ?_⟩
  · obtain ⟨c, s, j⟩ := v
    simp only [gp_S, mem_gS_verts] at hv
    obtain ⟨rfl, hj⟩ := hv
    refine ⟨[(c, false, j), (c, true, j)], ?_, ?_, ?_⟩
    · rw [isPath_pair, gp_S, mem_gS_arcs]; exact ⟨by simp [hj], by simp [hj]⟩
    · exact ⟨⟨_, by simp [hj], rfl⟩, _, by simp [hj], rfl⟩
    · cases s <;> simp
  · obtain ⟨j, -, rfl⟩ := mem_gP.1 hQ
    rfl

/-- The index of a vertex of the grid is its cluster coordinate. -/
theorem nfIndex_gp {W n a j : ℕ} {s : Bool} (ha : a ≤ n) (hj : j < W) :
    nfIndex (gp W) n (a, s, j) = a := by
  have hex : ∃ i, i ≤ n ∧ (a, s, j) ∈ ((gp W).S i).verts := ⟨a, ha, by simp [hj]⟩
  unfold nfIndex
  split_ifs with h
  · rw [Nat.find_eq_iff]
    refine ⟨⟨ha, by simp [hj]⟩, fun m hm ⟨_, h⟩ => ?_⟩
    simp only [gp_S, mem_gS_verts] at h
    omega
  · exact absurd hex h

/-! ### Lanes -/

/-- The `p`-th vertex of lane `j`: `(p/2, false, j)` for even `p`, `(p/2, true, j)` for odd `p`. -/
def pos (j p : ℕ) : GV := (p / 2, decide (p % 2 = 1), j)

theorem pos_inj {j j' p p' : ℕ} : pos j p = pos j' p' ↔ p = p' ∧ j = j' := by
  constructor
  · intro h
    simp only [pos, Prod.mk.injEq, decide_eq_decide] at h
    exact ⟨by omega, h.2.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem pos_fst (j p : ℕ) : (pos j p).1 = p / 2 := rfl

theorem pos_lane (j p : ℕ) : (pos j p).2.2 = j := rfl

theorem pos_even {j p : ℕ} (h : p % 2 = 0) : pos j p = (p / 2, false, j) := by
  simp [pos, h]

theorem pos_odd {j p : ℕ} (h : p % 2 = 1) : pos j p = (p / 2, true, j) := by
  simp [pos, h]

theorem pos_mem_part_verts {W i k j p : ℕ} :
    pos j p ∈ ((gp W).part i k).verts ↔ i ≤ p / 2 ∧ p / 2 ≤ k ∧ j < W := mem_part_verts

/-- Consecutive positions of a lane form an arc of a part. -/
theorem pos_arc {W i k j p : ℕ} (hj : j < W) (h1 : 2 * i ≤ p) (h2 : p + 1 ≤ 2 * k + 1) :
    (pos j p, pos j (p + 1)) ∈ ((gp W).part i k).arcs := by
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · rw [pos_even h, pos_odd (by omega), mem_part_arcs']
    left; refine ⟨by omega, by omega, rfl, by omega, rfl, hj, hj⟩
  · rw [pos_odd h, pos_even (by omega), mem_part_arcs']
    right; refine ⟨by omega, by omega, rfl, by omega, rfl, rfl, hj⟩

/-- The `len` consecutive vertices of lane `j` from position `p₀`. -/
def seg (j p₀ len : ℕ) : List GV := (List.range' p₀ len).map (pos j)

theorem mem_seg {j p₀ len : ℕ} {v : GV} :
    v ∈ seg j p₀ len ↔ ∃ p, p₀ ≤ p ∧ p < p₀ + len ∧ v = pos j p := by
  simp only [seg, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩; exact ⟨p, h1, h2, rfl⟩
  · rintro ⟨p, h1, h2, rfl⟩; exact ⟨p, ⟨h1, h2⟩, rfl⟩

theorem seg_nodup (j p₀ len : ℕ) : (seg j p₀ len).Nodup :=
  (List.nodup_range').map (fun _ _ h => (pos_inj.1 h).1)

theorem startsAt_seg {j p₀ len : ℕ} (h : 0 < len) : StartsAt (seg j p₀ len) (pos j p₀) := by
  obtain ⟨l, rfl⟩ : ∃ l, len = l + 1 := ⟨len - 1, by omega⟩
  simp [seg, StartsAt, List.range'_succ]

theorem endsAt_seg {j p₀ len : ℕ} (h : 0 < len) :
    EndsAt (seg j p₀ len) (pos j (p₀ + len - 1)) := by
  obtain ⟨l, rfl⟩ : ∃ l, len = l + 1 := ⟨len - 1, by omega⟩
  rw [seg, ← List.range'_append_1 (m := l) (n := 1)]
  simp [EndsAt, List.range']

theorem isPath_seg {W i k j p₀ len : ℕ} (hj : j < W) (hlen : 0 < len) (h1 : 2 * i ≤ p₀)
    (h2 : p₀ + len ≤ 2 * k + 2) : IsPath ((gp W).part i k) (seg j p₀ len) := by
  refine ⟨⟨by simp [seg]; omega, fun v hv => ?_, ?_⟩, seg_nodup j p₀ len⟩
  · obtain ⟨p, hp1, hp2, rfl⟩ := mem_seg.1 hv
    rw [pos_mem_part_verts]; omega
  · rw [seg, List.isChain_map]
    have := List.isChain_range' p₀ len 1
    rw [List.isChain_iff_getElem] at this ⊢
    intro m hm
    have hm' := this m hm
    simp only [List.getElem_range', Nat.one_mul] at hm' ⊢
    simp only [List.length_range'] at hm
    rw [show p₀ + (m + 1) = p₀ + m + 1 by omega]
    exact pos_arc hj (by omega) (by omega)

/-- Consecutive positions inside a segment form an arc traversed by the segment. -/
theorem pos_mem_listArcs_seg {j p₀ len p : ℕ} (h1 : p₀ ≤ p) (h2 : p + 2 ≤ p₀ + len) :
    (pos j p, pos j (p + 1)) ∈ listArcs (seg j p₀ len) := by
  rw [mem_listArcs_iff_infix]
  have : List.range' p₀ len = List.range' p₀ (p - p₀) ++ (List.range' p 2 ++
      List.range' (p + 2) (p₀ + len - (p + 2))) := by
    rw [List.range'_append_1]
    rw [show List.range' p (2 + (p₀ + len - (p + 2))) =
      List.range' (p₀ + (p - p₀)) (2 + (p₀ + len - (p + 2))) by rw [show p₀ + (p - p₀) = p by omega],
      List.range'_append_1]
    congr 1; omega
  rw [seg, this, List.map_append, List.map_append,
    show List.map (pos j) (List.range' p 2) = [pos j p, pos j (p + 1)] by simp [List.range']]
  exact ⟨List.map (pos j) (List.range' p₀ (p - p₀)),
    List.map (pos j) (List.range' (p + 2) (p₀ + len - (p + 2))), by simp⟩

/-! ### The closing parameters at `w = 1`, `ℓ = 2` -/

theorem closingA_one_two : closingA 1 2 = 1769472 := by
  unfold closingA closingW0 closingL closingDelta closingN1 densA
  rw [max_eq_left] <;> norm_num [closingL]

theorem closingNStar_one_two : closingNStar 1 2 = 2 ^ 138 * 3 ^ 28 := by
  unfold closingNStar densNStar densH1 densNu densEps densK
  rw [show densA (closingW0 1) (closingL 2) (closingDelta 1 2) = 1769472 from closingA_one_two]
  norm_num [closingW0, closingL]

theorem closingGamma_one_two : closingGamma 1 2 = 2 ^ 71 * 3 ^ 13 := by
  unfold closingGamma densGamma densNu densEps densK
  rw [show densA (closingW0 1) (closingL 2) (closingDelta 1 2) = 1769472 from closingA_one_two]
  norm_num [closingW0, closingL]

theorem closingR2_one_two : closingR2 1 2 = 2 ^ 139 * 3 ^ 28 := by
  unfold closingR2; rw [closingNStar_one_two]; norm_num

theorem closingW2_one_two : closingW2 1 2 = 2 ^ 211 * 3 ^ 41 := by
  unfold closingW2; rw [closingGamma_one_two, closingR2_one_two]; norm_num

/-- `r = r₂(1,2)`, the number of rows of the explicit setting. -/
def r0 : ℕ := 2 ^ 139 * 3 ^ 28

/-- `w' = w₂'(1,2)`, the width of the explicit setting. -/
def W0 : ℕ := 2 ^ 211 * 3 ^ 41

/-- `ℓ' = ℓ₂'(1,2) = (P+2)(bg+s)` with `P = 768`, `b = 4r₂ + 4·9437184`, `g = 27648`,
`s = (2r₂+1)·2 + 4`: the length of the explicit setting. -/
def n0 : ℕ := 770 * ((4 * r0 + 4 * 9437184) * 27648 + ((2 * r0 + 1) * 2 + 4))

theorem r0_eq : (r0 : ℝ) = closingR2 1 2 := by
  rw [closingR2_one_two, r0]; push_cast; ring

theorem W0_eq : (W0 : ℝ) = closingW2 1 2 := by
  rw [closingW2_one_two, W0]; push_cast; ring

theorem n0_def : n0 = 770 * ((4 * r0 + 4 * 9437184) * 27648 + ((2 * r0 + 1) * 2 + 4)) := by
  delta n0; rfl

theorem n0_eq : (n0 : ℝ) = closingEll2 1 2 := by
  unfold closingEll2 closingB closingS
  rw [closingR2_one_two, n0_def]
  have : (r0 : ℝ) = 2 ^ 139 * 3 ^ 28 := by rw [r0]; push_cast; ring
  push_cast
  rw [this]
  simp only [closingP, closingK2, closingL, closingM1, closingG, closingH0]
  push_cast
  ring

theorem three_le_r0 : 3 ≤ r0 := by unfold r0; norm_num
theorem six_le_r0 : 6 ≤ r0 := by unfold r0; norm_num
theorem r0_le_W0 : r0 ≤ W0 := by unfold r0 W0; norm_num
theorem two_r0_lt_W0 : 2 * r0 < W0 := by unfold r0 W0; norm_num
/-- `ℓ'` leaves room for the intervals used in the checks (`6r+7 ≤ q + s ≤ ℓ'` and more). -/
theorem r0_room : 10 * r0 + 20 ≤ n0 := by rw [n0_def]; omega

/- The three constants are huge; they are only used through the facts above, and are made
irreducible so that no elaboration step tries to evaluate them. -/
attribute [irreducible] r0 W0 n0

/-! ### General facts about paths and cycles of well-linked sets -/

section general2

variable {V : Type} [DecidableEq V]

/-- A path of well-linked sets in `D` is one in every digraph containing `D`. -/
theorem isWLPath_mono {D D' : Digraph V} {p : WLData V} {w a b : ℕ} (h : IsWLPath D p w a b)
    (hD : D.IsSubgraph D') : IsWLPath D' p w a b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, fun i hi hi' => IsSubgraph.trans (h3 i hi hi') hD, h4, h5, h6, fun i hi hi' => ?_⟩
  obtain ⟨hl, hc, hQ⟩ := h7 i hi hi'
  exact ⟨IsXYLinkage.mono hD hl, hc, hQ⟩

/-- A path of well-linked sets restricts to every sub-range of its clusters. -/
theorem isWLPath_restrict {D : Digraph V} {p : WLData V} {w a b a' b' : ℕ}
    (h : IsWLPath D p w a b) (ha : a ≤ a') (hab : a' ≤ b') (hb : b' ≤ b) :
    IsWLPath D p w a' b' := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, hab, fun i hi hi' => h3 i (by omega) (by omega),
    fun i j hi hi' hj hj' => h4 i j (by omega) (by omega) (by omega) (by omega),
    fun i hi hi' => h5 i (by omega) (by omega),
    fun i j hi hi' hj hj' => h6 i j (by omega) (by omega) (by omega) (by omega),
    fun i hi hi' => ?_⟩
  obtain ⟨hl, hc, hQ⟩ := h7 i (by omega) (by omega)
  exact ⟨hl, hc, fun Q hQ' => ⟨(hQ Q hQ').1, (hQ Q hQ').2.1,
    fun h' hh hh' => (hQ Q hQ').2.2 h' (by omega) (by omega)⟩⟩

/-- A list without repetition is a path of the digraph that it forms. -/
theorem isPath_listGraph_self {Q : List V} (hQ : Q.Nodup) (hne : Q ≠ []) :
    IsPath (listGraph Q) Q := by
  refine ⟨⟨hne, fun v hv => mem_listGraph_verts.2 hv, ?_⟩, hQ⟩
  rw [isChain_iff_listArcs]
  intro e he
  rw [mem_listGraph_arcs]
  refine ⟨he, fun h => ?_⟩
  have hinf := mem_listArcs_iff_infix.1 (show (e.1, e.2) ∈ listArcs Q from he)
  have := hinf.nodup hQ
  rw [h] at this
  simp at this

/-- The two-cluster data used for cycles of well-linked sets of width `1` and length `2`: clusters
`a₀ → b₀` and `a₁ → b₁`, joining arc `b₀ → a₁`, return path `Q`. -/
def cyc12 (a0 b0 a1 b1 : V) (Q : List V) : WLData V where
  S := fun i => if i = 0 then listGraph [a0, b0] else listGraph [a1, b1]
  A := fun i => if i = 0 then {a0} else {a1}
  B := fun i => if i = 0 then {b0} else {b1}
  P := fun i => if i = 0 then {[b0, a1]} else {Q}

theorem cyc12_part_verts (a0 b0 a1 b1 : V) (Q : List V) :
    ((cyc12 a0 b0 a1 b1 Q).part 0 1).verts ⊆ {a0, b0, a1, b1} := by
  intro v hv
  simp only [WLData.part, Digraph.union_verts, Finset.mem_union, Digraph.biUnion_verts,
    Finset.mem_biUnion, Finset.mem_Icc] at hv
  rcases hv with ⟨i, ⟨-, hi⟩, hv⟩ | hv
  · interval_cases i <;> simp [cyc12] at hv <;> rcases hv with rfl | rfl <;> simp
  · have hv' : v ∈ linkVerts ((Finset.Ico 0 1).biUnion (cyc12 a0 b0 a1 b1 Q).P) := hv
    rw [mem_linkVerts] at hv'
    obtain ⟨R, hR, hvR⟩ := hv'
    simp [cyc12] at hR
    subst hR
    simp at hvR
    rcases hvR with rfl | rfl <;> simp

/-- A cycle of well-linked sets of width `1` and length `2` from two disjoint arcs `a₀ → b₀`,
`a₁ → b₁`, the arc `b₀ → a₁`, and a path `Q` from `b₁` to `a₀` that meets `{a₀, b₀, a₁, b₁}` only in
its ends. -/
theorem isWLCycle_cyc12 (G : Digraph V) {a0 b0 a1 b1 : V} {Q : List V}
    (h01 : (a0, b0) ∈ G.arcs) (h12 : (b0, a1) ∈ G.arcs) (h23 : (a1, b1) ∈ G.arcs)
    (hd : [a0, b0, a1, b1].Nodup) (hQ : IsPath G Q) (hQs : StartsAt Q b1) (hQe : EndsAt Q a0)
    (hQin : ∀ v ∈ Q, v ∈ ({a0, b0, a1, b1} : Finset V) → v = b1 ∨ v = a0) :
    IsWLCycle G (cyc12 a0 b0 a1 b1 Q) 1 2 := by
  simp at hd
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := hd
  have hS0 : (listGraph [a0, b0]).IsSubgraph G :=
    Paper.Checks.LibCopy.IsPath.listGraph_isSubgraph (isPath_pair.2 h01)
  have hS1 : (listGraph [a1, b1]).IsSubgraph G :=
    Paper.Checks.LibCopy.IsPath.listGraph_isSubgraph (isPath_pair.2 h23)
  have hwl : ∀ x y : V, x ≠ y → WellLinkedTo (listGraph [x, y]) {x} {y} := fun x y hxy =>
    wellLinkedTo_of_complete _ _ _ (by simpa using hxy) fun x' hx' y' hy' => by
      rw [Finset.mem_singleton] at hx' hy'; subst hx' hy'
      rw [mem_listGraph_arcs]; simpa using hxy
  refine ⟨by norm_num, ⟨le_rfl, by norm_num, fun i _ hi => ?_, fun i j _ hi _ hj hij => ?_,
    fun i _ hi => ?_, fun i j _ hi _ hj hij => ?_, fun i _ hi => ?_⟩, ?_, ?_, ?_⟩
  · interval_cases i
    · exact hS0
    · exact hS1
  · interval_cases i <;> interval_cases j <;> simp at hij <;>
      simp [VDisjoint, cyc12, Finset.disjoint_left, *, Ne.symm h2, Ne.symm h3,
        Ne.symm h4, Ne.symm h5]
  · interval_cases i
    · simp [cyc12, h1]; exact hwl a0 b0 h1
    · simp [cyc12, h6]; exact hwl a1 b1 h6
  · omega
  · have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨⟨isLinkage_singleton (isPath_pair.2 h12), fun R hR => ?_⟩, by simp [cyc12], ?_⟩
    · simp [cyc12] at hR; subst hR; exact ⟨⟨b0, by simp [cyc12], rfl⟩, a1, by simp [cyc12], rfl⟩
    · intro R hR
      simp [cyc12] at hR; subst hR
      refine ⟨by simp [InternallyDisjoint, innerVerts], by simp [InternallyDisjoint, innerVerts],
        fun h hh hh' hh0 hh1 => by omega⟩
  · show IsXYLinkage G {b1} {a0} {Q}
    exact ⟨isLinkage_singleton hQ, fun R hR => by
      rw [Finset.mem_singleton] at hR; subst hR; exact ⟨⟨b1, by simp, hQs⟩, a0, by simp, hQe⟩⟩
  · rfl
  · intro R hR v hv hvp
    change R ∈ ({Q} : Finset (List V)) at hR
    rw [Finset.mem_singleton] at hR; subst hR
    rcases hQin v hv (cyc12_part_verts a0 b0 a1 b1 R hvp) with rfl | rfl
    · exact Or.inl hQs
    · exact Or.inr hQe

end general2

end Paper.Checks.S2a
