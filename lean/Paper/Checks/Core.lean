import Paper.Checks.Instances
import Paper.Defs.Butterfly
import Paper.Checks.LibCopy

/-!
# Sanity checks of the core definitions (Section 3 and `def:nu-tau`)

Nothing here is a claim of the paper; these are checks that the core definitions mean what they
should.

1. **Well-definedness of the extrema.** `dtw`, `tw` and `τ` are infima and `ν` is a supremum. Each is
   attained (`dtw_isLeast`, `tw_isLeast`, `tau_isLeast`, `nu_isGreatest`), so no junk value of `sInf` or
   `sSup` is involved; `dtw D = -1` exactly for the digraph without vertices, and `0 ≤ dtw D ≤ |V(D)| - 1`
   otherwise.
2. **Large directed treewidth.** `dtw` is unbounded: the bidirected complete digraph on `n` vertices has
   directed treewidth `n - 1` (`Paper.Checks.dtw_completeD`, `dtw_unbounded`).
3. **Evaluations on small inputs** (by `decide` or explicit proofs):
   * the cylindrical grid `G_2` has `8` vertices and `12` arcs (its arc set is listed), `G_3` has `18`
     vertices and `30` arcs, and `G_2` is a cylindrical grid of order `2` (`isCylGrid_two`);
   * `H(1,1)` has `2(ℓ+1)w = 4` vertices and `(ℓ+2)w² + ℓw = 4` arcs, so `k_H = 8`; also `H(2,1)`, `H(2,2)`,
     `H(1,2)` and `H(2,1)` with a non-identity bijection;
   * the butterfly contraction of `fig:butterfly` (main.tex lines 3922-3973);
   * a `2`-cycle is a cycle; the directed triangle has the linked set `{0,1,2}`, which is not well-linked to
     itself;
   * `Θ`-normal sets, arborescences, and `dtw` of the digraphs with at most two vertices;
   * `ν` and `τ` of the single arc (`0`), the `2`-cycle and the directed triangle (`1`);
   * paths and cycles of well-linked sets with `w = 1` and `ℓ ∈ {1, 2}`, and the part `D_{0,1}`.
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib

/-! ### 1. The extrema in the definitions are attained -/

section WellDefined

variable {V : Type} [DecidableEq V]

/-- `def:dtw`: for a digraph `D` with a vertex, the set of widths of arboreal decompositions is
non-empty and bounded below by `0`. -/
theorem dtw_set_nonempty_bddBelow {D : Digraph V} (hD : D.verts.Nonempty) :
    (∃ Y Θ Ω, IsArborealDecomp D Y Θ Ω) ∧
      ∀ Y Θ Ω, IsArborealDecomp D Y Θ Ω → 0 ≤ decompWidth Y Θ Ω :=
  ⟨⟨pointD, fun _ => ∅, fun _ => D.verts, isArborealDecomp_point D hD⟩,
    fun _ _ _ h => IsArborealDecomp.decompWidth_nonneg h⟩

/-- `def:dtw`: for a digraph with a vertex, `dtw D` is the least width of an arboreal decomposition. -/
theorem dtw_isLeast {D : Digraph V} (hD : D.verts.Nonempty) :
    IsLeast {k : ℤ | ∃ Y Θ Ω, IsArborealDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω = k} (dtw D) :=
  ⟨exists_decomp_width_eq_dtw hD, by rintro k ⟨Y, Θ, Ω, h, rfl⟩; exact dtw_le_decompWidth h⟩

/-- `def:dtw`: `dtw D = -1` iff `D` has no vertex; otherwise `0 ≤ dtw D ≤ |V(D)| - 1`. -/
theorem dtw_range (D : Digraph V) :
    (dtw D = -1 ↔ D.verts = ∅) ∧ (D.verts.Nonempty → 0 ≤ dtw D ∧ dtw D ≤ (D.verts.card : ℤ) - 1) :=
  ⟨dtw_eq_neg_one_iff D, fun hD => ⟨dtw_nonneg hD, dtw_le_card_sub_one D⟩⟩

/-- `def:nu-tau`: `ν(D)` is the largest size of a family of pairwise disjoint cycles. -/
theorem nu_isGreatest (D : Digraph V) :
    IsGreatest {n | ∃ C, IsCyclePacking D C ∧ C.card = n} (nu D) :=
  ⟨exists_packing_card_eq_nu D, by rintro n ⟨C, hC, rfl⟩; exact card_le_nu hC⟩

/-- `def:nu-tau`: `τ(D)` is the least size of a feedback vertex set. -/
theorem tau_isLeast (D : Digraph V) :
    IsLeast {n | ∃ X, IsFeedbackVertexSet D X ∧ X.card = n} (tau D) :=
  ⟨exists_fvs_card_eq_tau D, by rintro n ⟨X, hX, rfl⟩; exact tau_le_card hX⟩

/-- `tw` ([Diestel17, Section 12.4]): `tw G` is the least `k` such that `G` has a tree-decomposition
with all bags of size at most `k + 1`, and some optimal decomposition has a bag of size `tw G + 1`;
`-1 ≤ tw G ≤ |V(G)| - 1`. -/
theorem tw_isLeast {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) :
    IsLeast {k : ℤ | ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Finset W),
      IsTreeDecomp G T bag ∧ ∀ t, ((bag t).card : ℤ) - 1 ≤ k} (tw G) ∧
    -1 ≤ tw G ∧ tw G ≤ (Fintype.card W : ℤ) - 1 := by
  obtain ⟨n, T, bag, h, hk, -⟩ := exists_treeDecomp_width_eq_tw G
  exact ⟨⟨⟨n, T, bag, h, hk⟩, by rintro k ⟨n', T', bag', h', hk'⟩; exact tw_le_of_isTreeDecomp h' hk'⟩,
    neg_one_le_tw G, tw_le_card_sub_one G⟩

end WellDefined

/-! ### 2. Directed treewidth is unbounded -/

/-- For every integer `t` there is a digraph of directed treewidth at least `t` (a bidirected complete
digraph, `dtw_completeD`). -/
theorem dtw_unbounded (t : ℤ) : ∃ (V : Type) (_ : DecidableEq V) (D : Digraph V), t ≤ dtw D :=
  let ⟨n, hn⟩ := exists_dtw_ge t; ⟨Fin n, inferInstance, completeD n, hn⟩

/-! ### 3. Evaluations on small inputs -/

/-! #### The cylindrical grid -/

theorem cylGrid_two_card : (cylGrid 2).verts.card = 8 ∧ (cylGrid 2).arcs.card = 12 := by decide

theorem cylGrid_three_card : (cylGrid 3).verts.card = 18 ∧ (cylGrid 3).arcs.card = 30 := by decide

/-- The arcs of `G_2`, by hand from `def:cyl-grid`: the cycles `(i,1) → (i,2) → (i,3) → (i,4) → (i,1)`
for `i = 1, 2`, and the paths `(1,1) → (2,1)`, `(2,2) → (1,2)`, `(1,3) → (2,3)`, `(2,4) → (1,4)` (odd
columns downwards, even columns upwards). -/
theorem cylGrid_two_arcs : (cylGrid 2).arcs =
    {((1,1),(1,2)), ((1,2),(1,3)), ((1,3),(1,4)), ((1,4),(1,1)),
     ((2,1),(2,2)), ((2,2),(2,3)), ((2,3),(2,4)), ((2,4),(2,1)),
     ((1,1),(2,1)), ((2,2),(1,2)), ((1,3),(2,3)), ((2,4),(1,4))} := by decide

/-- Spot checks of `G_3`: the paths `P_1` (downwards) and `P_2`, `P_6` (upwards), and the closing arc
`(1,6) → (1,1)` of `C_1`. -/
theorem cylGrid_three_arcs_spot :
    ((1,1),(2,1)) ∈ (cylGrid 3).arcs ∧ ((2,1),(3,1)) ∈ (cylGrid 3).arcs ∧
    ((3,2),(2,2)) ∈ (cylGrid 3).arcs ∧ ((2,2),(1,2)) ∈ (cylGrid 3).arcs ∧
    ((1,6),(2,6)) ∉ (cylGrid 3).arcs ∧ ((2,6),(1,6)) ∈ (cylGrid 3).arcs ∧
    ((1,6),(1,1)) ∈ (cylGrid 3).arcs ∧ ((1,1),(1,6)) ∉ (cylGrid 3).arcs := by decide

/-- The cycles of `G_2`. -/
def cylC2 (i : ℕ) : Digraph (ℕ × ℕ) := cycleGraph [(i,1),(i,2),(i,3),(i,4)]

/-- The paths of `G_2` (downwards in odd columns, upwards in even columns). -/
def cylP2 (j : ℕ) : Digraph (ℕ × ℕ) := listGraph (if j % 2 = 1 then [(1,j),(2,j)] else [(2,j),(1,j)])

theorem cylGrid_two_eq_union : cylGrid 2 = Digraph.union (Digraph.biUnion (Finset.Icc 1 2) cylC2)
    (Digraph.biUnion (Finset.Icc 1 (2 * 2)) cylP2) :=
  Digraph.ext' (by decide) (by decide)

/-- `G_2` is a cylindrical grid of order `2` in the sense of `def:cyl-grid`. -/
theorem isCylGrid_two : IsCylGrid (cylGrid 2) 2 := by
  refine ⟨le_refl _, cylC2, cylP2, fun i j => (i, j), cylGrid_two_eq_union, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨[(i,1),(i,2),(i,3),(i,4)], ?_, rfl⟩
    have : i = 1 ∨ i = 2 := by simp at hi; omega
    rcases this with rfl | rfl
    · exact ⟨by decide, ⟨⟨by simp, by decide, by decide⟩, by decide⟩, (1,4), (1,1), rfl, rfl, by decide⟩
    · exact ⟨by decide, ⟨⟨by simp, by decide, by decide⟩, by decide⟩, (2,4), (2,1), rfl, rfl, by decide⟩
  · intro j hj
    refine ⟨if j % 2 = 1 then [(1,j),(2,j)] else [(2,j),(1,j)], ?_, rfl⟩
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by simp at hj; omega
    rcases this with rfl | rfl | rfl | rfl <;> exact ⟨⟨by simp, by decide, by decide⟩, by decide⟩
  · unfold VDisjoint; decide
  · unfold VDisjoint; decide
  · decide
  · decide
  · decide

/-- `def:cyl-grid` requires `k ≥ 2`. -/
theorem not_isCylGrid_one {V : Type} [DecidableEq V] (F : Digraph V) : ¬ IsCylGrid F 1 :=
  fun h => absurd h.1 (by decide)

/-! #### The digraph `H(w, ℓ)` and `k_H` -/

/-- `H(1,1)`: `2(ℓ+1)w = 4` vertices and `(ℓ+2)w² + ℓw = 4` arcs, so `k_H = 8`. -/
theorem Hwl_one_one : (Hwl 1 1 (fun _ => 1)).verts.card = 4 ∧ (Hwl 1 1 (fun _ => 1)).arcs.card = 4 ∧
    kH (Hwl 1 1 (fun _ => 1)) = 8 := by decide

/-- `H(1,1)` is the directed `4`-cycle `I_0 → O_0 → I_1 → O_1 → I_0`. -/
theorem Hwl_one_one_arcs : (Hwl 1 1 (fun _ => 1)).arcs =
    {((0,false,0),(0,true,0)), ((0,true,0),(1,false,0)), ((1,false,0),(1,true,0)),
     ((1,true,0),(0,false,0))} := by decide

/-- `H(2,1)`: `8` vertices and `(ℓ+2)w² + ℓw = 14` arcs (`k_H = 22`). -/
theorem Hwl_two_one : (Hwl 2 1 (fun _ => 1)).verts.card = 8 ∧ (Hwl 2 1 (fun _ => 1)).arcs.card = 14 ∧
    kH (Hwl 2 1 (fun _ => 1)) = 22 := by decide

/-- `H(1,2)`: `6` vertices and `(ℓ+2)w² + ℓw = 6` arcs (the directed `6`-cycle). -/
theorem Hwl_one_two : (Hwl 1 2 (fun _ => 1)).verts.card = 6 ∧ (Hwl 1 2 (fun _ => 1)).arcs.card = 6 ∧
    kH (Hwl 1 2 (fun _ => 1)) = 12 := by decide

/-- `H(2,2)`: `12` vertices and `(ℓ+2)w² + ℓw = 20` arcs (`k_H = 32`). -/
theorem Hwl_two_two : (Hwl 2 2 (fun _ => 1)).verts.card = 12 ∧ (Hwl 2 2 (fun _ => 1)).arcs.card = 20 ∧
    kH (Hwl 2 2 (fun _ => 1)) = 32 := by decide

/-- `H(2,1)` with the bijection `χ_0` swapping the two vertices: still `14` arcs, and the arcs of the
second kind follow the swap. -/
theorem Hwl_two_one_swap : (Hwl 2 1 (fun _ => Equiv.swap 0 1)).arcs.card = 14 ∧
    ((0,true,0),(1,false,1)) ∈ (Hwl 2 1 (fun _ => Equiv.swap 0 1)).arcs ∧
    ((0,true,0),(1,false,0)) ∉ (Hwl 2 1 (fun _ => Equiv.swap 0 1)).arcs := by decide

/-! #### The butterfly contraction of `fig:butterfly` (main.tex lines 3922-3973)

The digraph `F` of the figure, with `u = 0`, `v = 1`, `a = 2`, `b = 3`, `c = 4`, `d = 5`, `e = 6`: the
arcs `au`, `bu`, `cu`, `cv`, `vd`, `ev` and `uv`. -/

/-- The digraph `F` of `fig:butterfly` (left). -/
def figButterflyF : Digraph ℕ :=
  ⟨{0, 1, 2, 3, 4, 5, 6}, {(2, 0), (3, 0), (4, 0), (4, 1), (1, 5), (6, 1), (0, 1)}, by decide, by decide⟩

/-- The digraph of `fig:butterfly` (right), with the new vertex `x = 7`: the arcs `ax`, `bx`, `cx`,
`xd`, `ex`. -/
def figButterflyR : Digraph ℕ :=
  ⟨{7, 2, 3, 4, 5, 6}, {(2, 7), (3, 7), (4, 7), (7, 5), (6, 7)}, by decide, by decide⟩

theorem figButterfly_uv_mem : (0, 1) ∈ figButterflyF.arcs := by decide

/-- `uv` is the only arc leaving `u`, but not the only arc entering `v` (as the caption says). -/
theorem figButterfly_degrees : (∀ e ∈ figButterflyF.arcs, e.1 = 0 → e = (0, 1)) ∧
    ¬ (∀ e ∈ figButterflyF.arcs, e.2 = 1 → e = (0, 1)) := by decide

theorem figButterfly_contractible : IsContractibleArc figButterflyF 0 1 :=
  ⟨figButterfly_uv_mem, Or.inl figButterfly_degrees.1⟩

/-- Contracting `uv` in `F` gives the digraph of the figure (right), with the new vertex represented by
`u = 0`: the two arcs `cu`, `cv` became the single arc `c → x`. -/
theorem figButterfly_contract :
    (contract figButterflyF 0 1 figButterfly_uv_mem).verts = {0, 2, 3, 4, 5, 6} ∧
    (contract figButterflyF 0 1 figButterfly_uv_mem).arcs = {(2, 0), (3, 0), (4, 0), (0, 5), (6, 0)} := by
  decide

/-- The digraph of the figure (right) is a butterfly minor of `F`. -/
theorem figButterfly_isButterflyMinor : IsButterflyMinor figButterflyR figButterflyF := by
  have hv := figButterfly_contract.1
  have ha := figButterfly_contract.2
  refine ⟨figButterflyF, contract figButterflyF 0 1 figButterfly_uv_mem, isSubgraph_refl _,
    ButterflyContracts.step _ _ 0 1 figButterfly_uv_mem figButterfly_contractible (.refl _), ?_⟩
  refine ⟨fun y => if y = 0 then 7 else y, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    rw [Finset.mem_coe, hv] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro x hx y hy hxy
    rw [Finset.mem_coe, hv] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · intro y hy
    rw [Finset.mem_coe] at hy
    simp only [figButterflyR, Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Set.mem_image]
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by rw [Finset.mem_coe, hv]; decide, rfl⟩
    · exact ⟨2, by rw [Finset.mem_coe, hv]; decide, rfl⟩
    · exact ⟨3, by rw [Finset.mem_coe, hv]; decide, rfl⟩
    · exact ⟨4, by rw [Finset.mem_coe, hv]; decide, rfl⟩
    · exact ⟨5, by rw [Finset.mem_coe, hv]; decide, rfl⟩
    · exact ⟨6, by rw [Finset.mem_coe, hv]; decide, rfl⟩
  · intro a ha' b hb'
    rw [hv] at ha' hb'
    rw [ha]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A non-contractible arc: in the digraph with the arcs `0 → 1`, `0 → 2`, `3 → 1`, the arc `0 → 1` is
neither the only arc leaving `0` nor the only arc entering `1`. -/
theorem not_contractible_example :
    ¬ IsContractibleArc (⟨{0, 1, 2, 3}, {(0, 1), (0, 2), (3, 1)}, by decide, by decide⟩ : Digraph ℕ) 0 1 := by
  rintro ⟨_, h | h⟩
  · exact absurd (h (0, 2) (by decide) rfl) (by decide)
  · exact absurd (h (3, 1) (by decide) rfl) (by decide)

/-- Contracting `0 → 1` in the directed triangle gives the `2`-cycle on `{0, 2}`; so the `2`-cycle is a
butterfly minor of the triangle. -/
theorem contract_triangle :
    (contract (cycleD 3) 0 1 (by decide)).verts = {0, 2} ∧
    (contract (cycleD 3) 0 1 (by decide)).arcs = {(0, 2), (2, 0)} := by decide

/-! #### Cycles, linked sets and well-linked sets -/

/-- A `2`-cycle is a cycle (`IsCycle`, with the arcs `01` and `10`). -/
theorem two_cycle_isCycle : IsCycle (completeD 2) [0, 1] ∧ IsCycle (cycleD 2) [0, 1] ∧
    (cycleGraph [(0 : ℕ), 1]).arcs = {(0, 1), (1, 0)} :=
  ⟨isCycle_completeD_two, isCycle_cycleD (le_refl 2), by decide⟩

/-- A single vertex and a repeated vertex are not cycles. -/
theorem not_isCycle_small : ¬ IsCycle (cycleD 2) [0] ∧ ¬ IsCycle (cycleD 2) [0, 0] :=
  ⟨fun h => absurd h.1 (by decide), fun h => absurd h.2.1.2 (by decide)⟩

/-- In a strongly connected digraph, every set of at most three vertices is a linked set (two disjoint
subsets of the same size have at most one vertex each, and a single path joins them). -/
theorem isLinkedSet_of_card_le_three {V : Type} [DecidableEq V] {D : Digraph V}
    (hD : IsStronglyConnected D) {X : Finset V} (hX : X ⊆ D.verts) (h3 : X.card ≤ 3) :
    IsLinkedSet D X := by
  intro X₁ h₁ X₂ h₂ hd hc
  have hle : X₁.card + X₂.card ≤ X.card := by
    rw [← Finset.card_union_of_disjoint hd]; exact Finset.card_le_card (Finset.union_subset h₁ h₂)
  have hc1 : X₁.card = 0 ∨ X₁.card = 1 := by omega
  rcases hc1 with hc1 | hc1
  · rw [Finset.card_eq_zero] at hc1; subst hc1
    exact ⟨∅, isXYLinkage_empty, rfl⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc1
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 (hc ▸ hc1 : X₂.card = 1)
    obtain ⟨Q, hQ, hs, he⟩ := hD.2 a (hX (h₁ (Finset.mem_singleton_self a)))
      b (hX (h₂ (Finset.mem_singleton_self b)))
    exact ⟨{Q}, ⟨isLinkage_singleton hQ, fun Q' hQ' => by
      rw [Finset.mem_singleton] at hQ'; subst hQ'
      exact ⟨⟨a, Finset.mem_singleton_self a, hs⟩, ⟨b, Finset.mem_singleton_self b, he⟩⟩⟩, rfl⟩

/-- In the directed triangle, `{0,1,2}` is a linked set. -/
theorem triangle_isLinkedSet : IsLinkedSet (cycleD 3) {0, 1, 2} :=
  isLinkedSet_of_card_le_three (isStronglyConnected_cycleD (by decide)) (by decide) (by decide)

/-- In the directed triangle, every walk from `0` to a vertex other than `0` passes through `1`. -/
theorem triangle_mem_one {Q : List ℕ} (hQ : IsWalk (cycleD 3) Q) (hs : StartsAt Q 0) {y : ℕ}
    (he : EndsAt Q y) (hy : y ≠ 0) : 1 ∈ Q := by
  rw [StartsAt.eq_cons hs] at hQ he ⊢
  cases ht : Q.tail with
  | nil => rw [ht] at he; exact absurd (endsAt_singleton.1 he).symm hy
  | cons q rest =>
    rw [ht] at hQ
    have h01 := (isWalk_cons_cons.1 hQ).1
    rw [mem_cycleD_arcs] at h01
    obtain ⟨-, rfl, -⟩ := h01
    simp

/-- In the directed triangle, `{0,1,2}` is not well-linked to itself: there is no
`{0,1}`-`{1,2}`-linkage of order `2` (the path from `0` must pass through `1`, where the other path
starts). -/
theorem triangle_not_wellLinkedTo_self : ¬ WellLinkedTo (cycleD 3) {0, 1, 2} {0, 1, 2} := by
  intro h
  obtain ⟨R, hR, hc⟩ := h {0, 1} (by decide) {1, 2} (by decide) (by decide)
  have hst := LibCopy.IsXYLinkage.starts_eq hR hc
  have h0 : (0 : ℕ) ∈ starts R := by rw [hst]; decide
  have h1 : (1 : ℕ) ∈ starts R := by rw [hst]; decide
  obtain ⟨Q, hQ, hQs⟩ := mem_starts.1 h0
  obtain ⟨Q', hQ', hQ's⟩ := mem_starts.1 h1
  obtain ⟨-, y, hy, hQe⟩ := IsXYLinkage.isXYPath hR hQ
  have hy0 : y ≠ 0 := by
    intro h; subst h; revert hy; decide
  have h1Q := triangle_mem_one (IsXYLinkage.isPath hR hQ).1 hQs hQe hy0
  have hne : Q ≠ Q' := by
    rintro rfl; exact absurd (StartsAt.unique hQs hQ's) (by decide)
  exact Finset.disjoint_left.1 (IsLinkage.disjoint (IsXYLinkage.isLinkage hR) hQ hQ' hne)
    (List.mem_toFinset.2 h1Q) (List.mem_toFinset.2 (StartsAt.mem hQ's))

/-- A linked set need not be well-linked to itself (`def:linked`): the directed triangle. -/
theorem linked_not_wellLinked :
    IsLinkedSet (cycleD 3) {0, 1, 2} ∧ ¬ WellLinkedTo (cycleD 3) {0, 1, 2} {0, 1, 2} :=
  ⟨triangle_isLinkedSet, triangle_not_wellLinkedTo_self⟩

/-! #### Normal sets -/

/-- `{1}` is not `∅`-normal in the `2`-cycle: the walk `1, 0, 1` leaves `{1}`. -/
theorem not_isNormal_two_cycle : ¬ IsNormal (completeD 2) ∅ {1} := by
  rintro ⟨_, h⟩
  have hw : IsWalk ((completeD 2).deleteVerts ∅) [1, 0, 1] := by
    rw [Digraph.deleteVerts_empty, isWalk_cons_cons, isWalk_pair]; decide
  have := h [1, 0, 1] hw ⟨1, by simp, rfl⟩ ⟨1, by simp, rfl⟩ 0 (by simp)
  revert this; decide

/-- If `Θ ∪ Ω` contains every vertex and `Ω ∩ Θ = ∅`, then `Ω` is `Θ`-normal. -/
theorem isNormal_of_verts_subset {V : Type} [DecidableEq V] {D : Digraph V} {Θ Ω : Finset V}
    (hd : Disjoint Ω Θ) (h : D.verts ⊆ Θ ∪ Ω) : IsNormal D Θ Ω :=
  ⟨hd, fun _ hW _ _ _ hv => h ((Paper.Lib.deleteVerts_isSubgraph D Θ).1 (IsWalk.mem_verts hW hv))⟩

/-- `{1}` is `{0}`-normal in the `2`-cycle. -/
theorem isNormal_two_cycle : IsNormal (completeD 2) {0} {1} :=
  isNormal_of_verts_subset (by decide) (by decide)

/-- A set that meets `Θ` is not `Θ`-normal. -/
theorem not_isNormal_of_inter : ¬ IsNormal (completeD 2) {0} {0} := fun h => absurd h.1 (by decide)

/-- Every walk of `arcD` that starts at `1` is the trivial walk `[1]`. -/
theorem arcD_walk_from_one {W : List ℕ} (hW : IsWalk arcD W) (hs : StartsAt W 1) : W = [1] := by
  rw [StartsAt.eq_cons hs] at hW ⊢
  cases ht : W.tail with
  | nil => rfl
  | cons q rest =>
    rw [ht] at hW
    have := (isWalk_cons_cons.1 hW).1
    simp at this

/-- `{1}` is `∅`-normal in `arcD` (no arc leaves `1`). -/
theorem isNormal_arcD : IsNormal arcD ∅ {1} := by
  refine ⟨by simp, fun W hW hs _ v hv => ?_⟩
  obtain ⟨x, hx, hxs⟩ := hs
  rw [Finset.mem_singleton] at hx; subst hx
  rw [Digraph.deleteVerts_empty] at hW
  rw [arcD_walk_from_one hW hxs, List.mem_singleton] at hv
  simp [hv]

/-! #### Arborescences and the directed treewidth of small digraphs -/

/-- The bijection between the vertex set `{0, 1}` of `arcD` and `Fin 2`. -/
def arcDEquiv : arcD.verts ≃ Fin 2 where
  toFun x := if x.1 = 0 then 0 else 1
  invFun i := if i = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  left_inv := by
    rintro ⟨x, hx⟩
    simp only [arcD_verts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rfl
  right_inv := by decide

theorem arcDEquiv_apply (x : arcD.verts) : arcDEquiv x = if x.1 = 0 then 0 else 1 := rfl

/-- The underlying graph of `arcD` is the path on two vertices. -/
def arcDIso : underlyingGraph arcD ≃g SimpleGraph.pathGraph 2 where
  toEquiv := arcDEquiv
  map_rel_iff' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    simp only [arcD_verts, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [underlyingGraph, SimpleGraph.pathGraph_adj, arcD]
    all_goals (erw [arcDEquiv_apply, arcDEquiv_apply]; simp [Subtype.ext_iff])

/-- `arcD` (the arc `0 → 1`) is an arborescence with root `0`. -/
theorem isArborescence_arcD : IsArborescence arcD 0 := by
  refine ⟨by decide, (SimpleGraph.Iso.isTree_iff arcDIso).2 (SimpleGraph.isTree_pathGraph_add_one 1),
    by decide, ?_⟩
  intro y hy
  simp only [arcD_verts, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact LibCopy.Reachable.refl (by decide)
  · exact Reachable.of_arc (by decide)

/-- `1` is not a root of `arcD` (`0` is not reachable from `1`). -/
theorem not_isArborescence_arcD_one : ¬ IsArborescence arcD 1 := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨Q, hQ, hs, he⟩ := h 0 (by decide)
  rw [arcD_walk_from_one hQ.1 hs] at he
  exact absurd (endsAt_singleton.1 he) (by decide)

/-- The `2`-cycle is not an arborescence (its two arcs would be parallel edges). -/
theorem not_isArborescence_two_cycle (r : Fin 2) : ¬ IsArborescence (completeD 2) r :=
  fun h => h.1 (0, 1) (by decide) (by decide)

/-- The subtree below the arc `0 → 1` of `arcD` is `{1}`. -/
theorem subtreeBelow_arcD : subtreeBelow arcD (0, 1) = {1} := by
  ext y
  simp only [subtreeBelow, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨_, Q, hQ, hs, he⟩
    rw [arcD_walk_from_one hQ.1 hs] at he
    exact (endsAt_singleton.1 he).symm
  · rintro rfl
    exact ⟨by decide, LibCopy.Reachable.refl (by decide)⟩

/-- `arcD` has an arboreal decomposition of width `0`, on the arborescence `arcD` itself, with
`Ω_y = {y}` and `Θ = ∅`. -/
theorem isArborealDecomp_arcD :
    IsArborealDecomp arcD arcD (fun _ => ∅) (fun y => {y}) ∧
      decompWidth arcD (fun _ => (∅ : Finset ℕ)) (fun y => {y}) = 0 := by
  refine ⟨⟨⟨0, isArborescence_arcD⟩, fun _ _ => by simp, fun y hy => ⟨by simp, by simpa using hy⟩,
    fun y _ y' _ hne => by simpa using hne, fun v hv => ⟨v, hv, by simp⟩, ?_⟩, by decide⟩
  intro e he
  rw [arcD_arcs, Finset.mem_singleton] at he
  subst he
  rw [subtreeBelow_arcD, Finset.singleton_biUnion]
  exact isNormal_arcD

/-- Directed treewidth of the digraphs with at most two vertices: `-1` (no vertex), `0` (one vertex,
or the single arc), `1` (the `2`-cycle). -/
theorem dtw_small : dtw emptyD = -1 ∧ dtw pointD = 0 ∧ dtw arcD = 0 ∧ dtw (completeD 2) = 1 := by
  refine ⟨dtw_emptyD, dtw_pointD, ?_, dtw_completeD_two⟩
  have h1 := dtw_le_decompWidth isArborealDecomp_arcD.1
  rw [isArborealDecomp_arcD.2] at h1
  have h2 := dtw_nonneg (D := arcD) ⟨0, by decide⟩
  omega

/-! #### `ν` and `τ` of small digraphs (`def:nu-tau`) -/

/-- The single arc is acyclic: `ν = τ = 0`. -/
theorem nu_tau_arcD : nu arcD = 0 ∧ tau arcD = 0 :=
  ⟨(nu_eq_zero_iff arcD).2 isAcyclic_arcD, (tau_eq_zero_iff arcD).2 isAcyclic_arcD⟩

/-- The `2`-cycle: `ν = τ = 1`. -/
theorem nu_tau_two_cycle : nu (completeD 2) = 1 ∧ tau (completeD 2) = 1 := by
  have hcyc : ¬ IsAcyclic (completeD 2) := fun h => h _ isCycle_completeD_two
  refine ⟨?_, ?_⟩
  · have h1 := card_le_nu (D := completeD 2) (C := {[0, 1]})
      ⟨by simpa using isCycle_completeD_two, by simp⟩
    have h2 := two_mul_nu_le (completeD 2)
    simp only [Finset.card_singleton, completeD_card_verts] at h1 h2
    omega
  · have h1 : tau (completeD 2) ≤ 1 := by
      have := tau_le_card (D := completeD 2) (X := {0})
        ⟨by simp, isAcyclic_of_no_two_arcs (by decide)⟩
      simpa using this
    have h2 : tau (completeD 2) ≠ 0 := fun h => hcyc ((tau_eq_zero_iff _).1 h)
    omega

/-- The directed triangle: `ν = τ = 1`. -/
theorem nu_tau_triangle : nu (cycleD 3) = 1 ∧ tau (cycleD 3) = 1 := by
  have hc : IsCycle (cycleD 3) [0, 1, 2] := isCycle_cycleD (n := 3) (by decide)
  have hcyc : ¬ IsAcyclic (cycleD 3) := fun h => h _ hc
  refine ⟨?_, ?_⟩
  · have h1 := card_le_nu (D := cycleD 3) (C := {[0, 1, 2]}) ⟨by simpa using hc, by simp⟩
    have h2 := two_mul_nu_le (cycleD 3)
    simp only [Finset.card_singleton, cycleD_verts, Finset.card_range] at h1 h2
    omega
  · have h1 : tau (cycleD 3) ≤ 1 := by
      have := tau_le_card (D := cycleD 3) (X := {0})
        ⟨by decide, isAcyclic_of_no_two_arcs (by decide)⟩
      simpa using this
    have h2 : tau (cycleD 3) ≠ 0 := fun h => hcyc ((tau_eq_zero_iff _).1 h)
    omega

/-! #### Paths and cycles of well-linked sets: the edge cases `w = 1`, `ℓ ∈ {1, 2}` -/

/-- `H(1,1)` contains a good path of well-linked sets of width `1` and length `1`, and a cycle of
well-linked sets of width `1` and length `2`; `H(1,2)` contains a good path of length `2`. -/
theorem wl_small : HasGoodWLPath (Hwl 1 1 (fun _ => 1)) 1 1 ∧ HasWLCycle (Hwl 1 1 (fun _ => 1)) 1 2 ∧
    HasGoodWLPath (Hwl 1 2 (fun _ => 1)) 1 2 ∧ HasWLCycle (wlCycleD 1 1) 1 1 ∧
    HasWLCycle (wlCycleD 2 1) 2 1 :=
  ⟨hasGoodWLPath_Hwl le_rfl 1, hasWLCycle_Hwl le_rfl 1, hasGoodWLPath_Hwl le_rfl 2,
    hasWLCycle_wlCycleD le_rfl le_rfl, hasWLCycle_wlCycleD (by decide) le_rfl⟩

/-- The cycle instance of width `1` and length `1` is the `2`-cycle `a_{0,0} ⇄ b_{0,0}`. -/
theorem wlCycleD_one_one : (wlCycleD 1 1).verts = {(0, false, 0), (0, true, 0)} ∧
    (wlCycleD 1 1).arcs = {((0, false, 0), (0, true, 0)), ((0, true, 0), (0, false, 0))} := by decide

/-- The part `D_{0,1}` of the path instance of width `2` (`def:part`): both clusters (`4` arcs each)
and the joining linkage (`2` arcs), on `8` vertices; it is the whole digraph `wlPathD 2 1`. -/
theorem part_wlData_two : ((wlData 2).part 0 1).verts.card = 8 ∧ ((wlData 2).part 0 1).arcs.card = 10 ∧
    ((wlData 2).part 0 1).verts = (wlPathD 2 1).verts ∧ ((wlData 2).part 0 1).arcs = (wlPathD 2 1).arcs := by
  decide

end Paper.Checks
