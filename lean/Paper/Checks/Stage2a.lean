import Paper.Statements.Stage2a
import Paper.Checks.Stage2aSetting

/-!
# Non-vacuity of the statements of Section 12, first half (`sec:stage2` to `sec:stage2-cuts`)

For every statement `Paper.Statements.X` of `Paper.Statements.Stage2a` of the form
`∀ args, H₁ → ⋯ → Hₙ → C`, the theorem `Paper.Checks.X_hyps` (dots replaced by `_`) proves
`∃ args, H₁ ∧ ⋯ ∧ Hₙ` with an explicit instance, so that the statement does not hold vacuously. For
statements quantified over a type `V`, the instance lives on `ℕ × Bool × ℕ` (`S2a.GV`) or on `ℕ`.

* Parameter facts: the range `w ≥ 1`, `ℓ ≥ 2` is non-empty; the thresholds at `w = 1`, `ℓ = 2` are
  `r₂ = 2^139·3^28`, `w₂' = 2^211·3^41` (`S2a.closing_thresholds_one_two`).
* Statements about an arbitrary path of well-linked sets (in normal form): the grid `S2a.gp W` of
  `Paper.Checks.Stage2aGrid`, of width `1`, `2` or `3`; for the top panel of `fig:stage2-spaced`, a
  cluster `0 → 1 → 2`, `0 → 2` on `ℕ`.
* `lem:close-congestion`: the grid of width `3` with clusters `S₁, S₂` and three return arcs.
* Statements in the standing setting (quantified over `Stage2Setting`, `Stage2Normal`,
  `Stage2Forward`, `Stage2Rows`, `Stage2Cuts`): the explicit setting `S2a.cuts0` of
  `Paper.Checks.Stage2aSetting` (`w = 1`, `ℓ = 2`, `w' = w₂'(1,2)`, `ℓ' = ℓ₂'(1,2)`, `r = r₂(1,2)`).
  In particular every one of these structures is inhabited (`S2a.stage2Cuts_nonempty`).

Statements without hypotheses (only type and instance binders, or only an integer `q`):
`thm_closing.sizes`, `sec_stage2_params.thresholds_poly`, `fig_stage2_splice.caption_sample`.

Two statements are steps of the proof by contradiction of `lem:locate-cut`; their hypotheses cannot
hold together if the lemma holds (`lem_locate_cut.step_contradiction` concludes `False`):
`lem_locate_cut.step_choose` and `lem_locate_cut.step_contradiction`. For them, the theorems
`..._hyps_S1`, `..._hyps_S2`, `..._hyps_partial` meet every hypothesis but one together with the cut
hypothesis, and `..._hyps_noCut` meet all hypotheses except `τ.Cut Ω` together.

The last section evaluates the definitions on small inputs and on the figures `fig:stage2-normal`,
`fig:stage2-spaced`, `fig:stage2-close-rows` and `fig:stage2-splice`.

It also proves three claims of the paper: the possibility remarks of lines 7109, 7110 and 7119 (second
half). They assert that a situation can occur, and each is proved by an explicit instance in the
explicit setting: a return walk that repeats a vertex (`fig_stage2_close_rows_repeat`, line 7109), a row
that meets the auxiliary path of another row outside `D₀[I]`, so that a vertex lies on two return walks
(`fig_stage2_close_rows_other`, line 7110; the examples after it apply `lem_close_rows.step_walks`,
`.step_visits` and `.step_congestion` to this instance), and a cut at which every row is simple but
which splits a cluster, so that it separates the clusters at no index
(`sec_stage2_cuts_not_separating`, line 7119). These claims are proved here, outside
`Paper.Statements`, because their instances are built in the explicit Stage 2 setting of
`Paper.Checks.Stage2aSetting`, which the proofs cannot import (the proof rule lets a proof in
`Paper.Proofs` use only Mathlib, `Paper.Defs`, `Paper.Lib` and its hypotheses). So they are not among
the claims composed in `Paper.Main`; the module docstring of `Paper.Statements.Stage2a` lists them.
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib Paper.Checks.S2a

/- A proof step that made the kernel unfold the explicit (huge) parameters would run out of time
rather than memory. -/
set_option maxHeartbeats 100000

/-! ### Parameter facts: the range `w ≥ 1`, `ℓ ≥ 2` is non-empty -/

namespace S2a
/-- The common hypotheses `w ≥ 1`, `ℓ ≥ 2` of the parameter facts. -/
theorem params_range_nonempty : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := ⟨1, 2, le_rfl, le_rfl⟩
end S2a

/-- Hypotheses of `sec_stage2_params.roles_window` (for every `a`). -/
theorem sec_stage2_params_roles_window_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := params_range_nonempty

/-- Hypotheses of `def_closing_params.h0_eq`. -/
theorem def_closing_params_h0_eq_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := params_range_nonempty
/-- Hypotheses of `def_closing_params.dense_applicable`. -/
theorem def_closing_params_dense_applicable_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := params_range_nonempty
/-- Hypotheses of `sec_stage2_params.thresholds_pos_int`. -/
theorem sec_stage2_params_thresholds_pos_int_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ :=
  params_range_nonempty
/-- Hypotheses of `sec_stage2_params.r2_le_w2`. -/
theorem sec_stage2_params_r2_le_w2_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := params_range_nonempty
/-- Hypotheses of `eq_stage2_reserves.r_ge_3w`. -/
theorem eq_stage2_reserves_r_ge_3w_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := params_range_nonempty
/-- Hypotheses of `eq_stage2_reserves.r_lt_h`. -/
theorem eq_stage2_reserves_r_lt_h_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := params_range_nonempty
/-- Hypotheses of `eq_stage2_reserves.nstar_ge`. -/
theorem eq_stage2_reserves_nstar_ge_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := params_range_nonempty
/-- Hypotheses of `eq_stage2_reserves.gamma_ge`. -/
theorem eq_stage2_reserves_gamma_ge_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := params_range_nonempty
/-- Hypotheses of `eq_stage2_more.h_sub`. -/
theorem eq_stage2_more_h_sub_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := params_range_nonempty
/-- Hypotheses of `eq_stage2_more.P_pos`. -/
theorem eq_stage2_more_P_pos_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := params_range_nonempty
/-- Hypotheses of `eq_stage2_more.h0_ge`. -/
theorem eq_stage2_more_h0_ge_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := params_range_nonempty
/-- Hypotheses of `eq_stage2_more.bg_ge`. -/
theorem eq_stage2_more_bg_ge_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := params_range_nonempty
/-- Hypotheses of `eq_stage2_more.ell2_gt`. -/
theorem eq_stage2_more_ell2_gt_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := params_range_nonempty
/-- Hypotheses of `eq_stage2_hole_reserves.n1_eq`. -/
theorem eq_stage2_hole_reserves_n1_eq_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := params_range_nonempty
/-- Hypotheses of `eq_stage2_hole_reserves.m1_gt`. -/
theorem eq_stage2_hole_reserves_m1_gt_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := params_range_nonempty
/-- Hypotheses of `eq_stage2_hole_reserves.K2_gt`. -/
theorem eq_stage2_hole_reserves_K2_gt_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := params_range_nonempty
/-- Hypotheses of `eq_stage2_hole_reserves.h0_gt`. -/
theorem eq_stage2_hole_reserves_h0_gt_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := params_range_nonempty

/-! ### Evaluations of the parameters at `w = 1`, `ℓ = 2` -/

namespace S2a
/-- `def:closing-params` at `w = 1`, `ℓ = 2`: `L = 3`, `w₀ = 3`, `n₁ = 110592`, `h₀ = 9216`, `K₂ = 192`,
`m₁ = 9437184`, `P = 768`, `g = 27648`. -/
theorem closing_params_one_two :
    closingL 2 = 3 ∧ closingW0 1 = 3 ∧ closingN1 1 2 = 110592 ∧ closingH0 1 2 = 9216 ∧
      closingK2 1 2 = 192 ∧ closingM1 1 2 = 9437184 ∧ closingP 1 2 = 768 ∧ closingG 1 2 = 27648 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [closingN1, closingH0, closingK2,
    closingM1, closingP, closingG, closingL]

/-- The closing thresholds at `w = 1`, `ℓ = 2`: `r₂ = 2^139·3^28`, `w₂' = 2^211·3^41` (the closed forms
of `eq:stage2-closed`, `n_* = 2^138 3^8 w^20 L^20` and `γ = 2^71 3^3 w^9 L^10`, at `w = 1`, `L = 3`). -/
theorem closing_thresholds_one_two :
    closingR2 1 2 = 2 ^ 139 * 3 ^ 28 ∧ closingW2 1 2 = 2 ^ 211 * 3 ^ 41 ∧
      closingNStar 1 2 = 2 ^ 138 * 3 ^ 28 ∧ closingGamma 1 2 = 2 ^ 71 * 3 ^ 13 :=
  ⟨closingR2_one_two, closingW2_one_two, closingNStar_one_two, closingGamma_one_two⟩
end S2a

/-! ### Small paths of well-linked sets in normal form -/

namespace S2a
/-- The grid with clusters `S₀, …, S_n` of width `W` is a path of well-linked sets in normal form in
its union. -/
theorem grid_hyps {W : ℕ} (hW : 1 ≤ W) (n : ℕ) :
    IsWLPath ((gp W).part 0 n) (gp W) W 0 n ∧ IsNormalForm (gp W) 0 n :=
  ⟨isWLPath_gp hW (Nat.zero_le n), isNormalForm_gp W 0 n⟩
end S2a

/-- Hypotheses of `sec_stage2_base.f_well_defined`. -/
theorem sec_stage2_base_f_well_defined_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len : ℕ), IsWLPath D p ŵ 0 len ∧ IsNormalForm p 0 len :=
  ⟨_, gp 2, 2, 3, grid_hyps (by norm_num) 3⟩

/-- Hypotheses of `sec_stage2_base.joining_arcs`. -/
theorem sec_stage2_base_joining_arcs_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len i : ℕ), IsWLPath D p ŵ 0 len ∧
      IsNormalForm p 0 len ∧ i < len :=
  ⟨_, gp 2, 2, 3, 0, (grid_hyps (by norm_num) 3).1, (grid_hyps (by norm_num) 3).2, by norm_num⟩

/-- Hypotheses of `sec_stage2_base.arc_index`. -/
theorem sec_stage2_base_arc_index_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len : ℕ) (u v : GV), IsWLPath D p ŵ 0 len ∧
      IsNormalForm p 0 len ∧ (u, v) ∈ (p.part 0 len).arcs :=
  ⟨_, gp 2, 2, 3, (0, true, 0), (1, false, 0), (grid_hyps (by norm_num) 3).1,
    (grid_hyps (by norm_num) 3).2, by rw [mem_part_arcs']; norm_num⟩

/-- Hypotheses of `eq_stage2_monotone`: the whole lane `0` is a path of `D₀`. -/
theorem eq_stage2_monotone_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len : ℕ) (Q : List GV), IsWLPath D p ŵ 0 len ∧
      IsNormalForm p 0 len ∧ IsPath (p.part 0 len) Q :=
  ⟨_, gp 2, 2, 3, seg 0 0 8, (grid_hyps (by norm_num) 3).1, (grid_hyps (by norm_num) 3).2,
    isPath_seg (by norm_num) (by norm_num) le_rfl le_rfl⟩

/-- Hypotheses of `sec_stage2_base.image_interval`. -/
theorem sec_stage2_base_image_interval_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len : ℕ) (Q : List GV), IsWLPath D p ŵ 0 len ∧
      IsNormalForm p 0 len ∧ IsPath (p.part 0 len) Q :=
  eq_stage2_monotone_hyps

/-- Hypotheses of `sec_stage2_base.part_vertices`. -/
theorem sec_stage2_base_part_vertices_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len i j : ℕ), IsWLPath D p ŵ 0 len ∧
      IsNormalForm p 0 len ∧ i ≤ j ∧ j ≤ len :=
  ⟨_, gp 2, 2, 3, 1, 2, (grid_hyps (by norm_num) 3).1, (grid_hyps (by norm_num) 3).2, by norm_num,
    by norm_num⟩

/-- Hypotheses of `sec_stage2_base.part_disjoint`. -/
theorem sec_stage2_base_part_disjoint_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len i j i' j' : ℕ), IsWLPath D p ŵ 0 len ∧
      IsNormalForm p 0 len ∧ i ≤ j ∧ j ≤ len ∧ i' ≤ j' ∧ j' ≤ len ∧
      Disjoint (Finset.Icc i j) (Finset.Icc i' j') :=
  ⟨_, gp 2, 2, 3, 0, 1, 2, 3, (grid_hyps (by norm_num) 3).1, (grid_hyps (by norm_num) 3).2,
    by norm_num, by norm_num, by norm_num, le_rfl, by
      rw [Finset.disjoint_left]; intro a ha hb; simp only [Finset.mem_Icc] at ha hb; omega⟩

/-- Hypotheses of `sec_stage2_base.part_normal_form`. -/
theorem sec_stage2_base_part_normal_form_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len i j : ℕ), IsWLPath D p ŵ 0 len ∧
      IsNormalForm p 0 len ∧ i ≤ j ∧ j ≤ len :=
  sec_stage2_base_part_vertices_hyps

/-- Hypotheses of `fig_stage2_normal.caption` (a path in normal form with clusters `S₀, …, S₄`), and
of the two inner implications of its conclusion: a joining arc `(0,+,0) → (1,-,0)` changes the index,
and vertices of `S₀`, `S₂`, `S₄`. -/
theorem fig_stage2_normal_caption_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ : ℕ) (u v x y z : GV), IsWLPath D p ŵ 0 4 ∧
      IsNormalForm p 0 4 ∧ (u, v) ∈ (p.part 0 4).arcs ∧ nfIndex p 4 u ≠ nfIndex p 4 v ∧
      x ∈ (p.S 0).verts ∧ y ∈ (p.S 2).verts ∧ z ∈ (p.S 4).verts := by
  refine ⟨_, gp 1, 1, (0, true, 0), (1, false, 0), (0, false, 0), (2, false, 0), (4, false, 0),
    (grid_hyps le_rfl 4).1, (grid_hyps le_rfl 4).2, by rw [mem_part_arcs']; norm_num, ?_,
    by simp, by simp, by simp⟩
  rw [nfIndex_gp (by norm_num) (by norm_num), nfIndex_gp (by norm_num) (by norm_num)]
  norm_num

/-! ### `lem:normalize` and its steps (arbitrary paths of well-linked sets) -/

/-- Hypotheses of `lem_normalize` (and of `lem_normalize.strict`, `lem_normalize.arcs_ok`). -/
theorem lem_normalize_hyps : ∃ (D : Digraph GV) (p : WLData GV) (ŵ len : ℕ), IsWLPath D p ŵ 0 len :=
  ⟨_, gp 2, 2, 3, (grid_hyps (by norm_num) 3).1⟩

/-- Hypotheses of `lem_normalize.strict`. -/
theorem lem_normalize_strict_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len : ℕ), IsWLPath D p ŵ 0 len := lem_normalize_hyps

/-- Hypotheses of `lem_normalize.arcs_ok`. -/
theorem lem_normalize_arcs_ok_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len : ℕ), IsWLPath D p ŵ 0 len := lem_normalize_hyps

/-- Hypotheses of `lem_normalize.alpha_exists`. -/
theorem lem_normalize_alpha_exists_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len i : ℕ) (Q : List GV), IsWLPath D p ŵ 0 len ∧
      i < len ∧ Q ∈ p.P i :=
  ⟨_, gp 2, 2, 3, 0, [(0, true, 0), (1, false, 0)], (grid_hyps (by norm_num) 3).1, by norm_num,
    mem_gP.2 ⟨0, by norm_num, rfl⟩⟩

/-- Hypotheses of `lem_normalize.G_disjoint`. -/
theorem lem_normalize_G_disjoint_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len i j : ℕ), IsWLPath D p ŵ 0 len ∧
      i ≤ len ∧ j ≤ len ∧ i ≠ j :=
  ⟨_, gp 2, 2, 3, 0, 1, (grid_hyps (by norm_num) 3).1, by norm_num, by norm_num, by norm_num⟩

namespace S2a
/-- The hypotheses `IsWLPath D p ŵ 0 len`, `i ≤ len` of the steps of `lem:normalize` about one
index. -/
theorem lem_normalize_index_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len i : ℕ), IsWLPath D p ŵ 0 len ∧ i ≤ len :=
  ⟨_, gp 2, 2, 3, 1, (grid_hyps (by norm_num) 3).1, by norm_num⟩
end S2a

/-- Hypotheses of `lem_normalize.A_card`. -/
theorem lem_normalize_A_card_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len i : ℕ), IsWLPath D p ŵ 0 len ∧ i ≤ len :=
  lem_normalize_index_hyps
/-- Hypotheses of `lem_normalize.A_disj_B`. -/
theorem lem_normalize_A_disj_B_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len i : ℕ), IsWLPath D p ŵ 0 len ∧ i ≤ len :=
  lem_normalize_index_hyps
/-- Hypotheses of `lem_normalize.A_wl_G`. -/
theorem lem_normalize_A_wl_G_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len i : ℕ), IsWLPath D p ŵ 0 len ∧ i ≤ len :=
  lem_normalize_index_hyps
/-- Hypotheses of `lem_normalize.S_contains_interfaces`. -/
theorem lem_normalize_S_contains_interfaces_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len i : ℕ), IsWLPath D p ŵ 0 len ∧ i ≤ len :=
  lem_normalize_index_hyps
/-- Hypotheses of `lem_normalize.S_wl`. -/
theorem lem_normalize_S_wl_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len i : ℕ), IsWLPath D p ŵ 0 len ∧ i ≤ len :=
  lem_normalize_index_hyps

/-! ### Facts (a) and (b) of the proof of `lem:spaced-routing` -/

/-- Hypotheses of `lem_spaced_routing.fact_a`. -/
theorem lem_spaced_routing_fact_a_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len e : ℕ) (v : GV) (t : ℕ), IsWLPath D p ŵ 0 len ∧
      IsNormalForm p 0 len ∧ e ≤ len ∧ v ∈ (p.S e).verts ∧ t < ŵ :=
  ⟨_, gp 2, 2, 3, 1, (1, true, 1), 1, (grid_hyps (by norm_num) 3).1, (grid_hyps (by norm_num) 3).2,
    by norm_num, by simp, by norm_num⟩

/-- Hypotheses of `lem_spaced_routing.fact_a.step_path`. -/
theorem lem_spaced_routing_fact_a_step_path_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len e : ℕ) (v : GV), IsWLPath D p ŵ 0 len ∧
      IsNormalForm p 0 len ∧ e ≤ len ∧ v ∈ (p.S e).verts :=
  ⟨_, gp 2, 2, 3, 1, (1, true, 1), (grid_hyps (by norm_num) 3).1, (grid_hyps (by norm_num) 3).2,
    by norm_num, by simp⟩

/-- Hypotheses of `lem_spaced_routing.fact_a.step_full`. -/
theorem lem_spaced_routing_fact_a_step_full_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len e : ℕ), IsWLPath D p ŵ 0 len ∧
      IsNormalForm p 0 len ∧ e ≤ len :=
  ⟨_, gp 2, 2, 3, 1, (grid_hyps (by norm_num) 3).1, (grid_hyps (by norm_num) 3).2, by norm_num⟩

namespace S2a
/-- The arc `(e,-,0) → (e,+,0)` of a grid cluster of width `1` as a linkage. -/
theorem isXYLinkage_cluster_arc {W e : ℕ} (hW : 1 ≤ W) :
    IsXYLinkage (gS W e) {(e, false, 0)} {(e, true, 0)} {[(e, false, 0), (e, true, 0)]} :=
  ⟨isLinkage_singleton (isPath_pair.2 (mem_gS_arcs.2 ⟨by simp; omega, by simp; omega⟩)),
    fun Q hQ => by
      rw [Finset.mem_singleton] at hQ; subst hQ
      exact ⟨⟨_, Finset.mem_singleton_self _, rfl⟩, _, Finset.mem_singleton_self _, rfl⟩⟩
end S2a

/-- Hypotheses of `lem_spaced_routing.fact_a.step_pym` (width `1`: `𝓛₁ = 𝓛₂` is the arc of `S₀`). -/
theorem lem_spaced_routing_fact_a_step_pym_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len e : ℕ) (v y : GV) (L₁ L₂ : Finset (List GV)),
      IsWLPath D p ŵ 0 len ∧ IsNormalForm p 0 len ∧ e ≤ len ∧ v ∈ (p.S e).verts ∧ y ∈ p.B e ∧
      IsXYLinkage (p.S e) {v} {y} L₁ ∧ L₁.card = 1 ∧ IsXYLinkage (p.S e) (p.A e) (p.B e) L₂ ∧
      L₂.card = ŵ := by
  have hA : gA 1 0 = {(0, false, 0)} := by ext ⟨a, s, j⟩; simp
  have hB : gB 1 0 = {(0, true, 0)} := by ext ⟨a, s, j⟩; simp
  refine ⟨_, gp 1, 1, 1, 0, (0, false, 0), (0, true, 0), {[(0, false, 0), (0, true, 0)]},
    {[(0, false, 0), (0, true, 0)]}, (grid_hyps le_rfl 1).1, (grid_hyps le_rfl 1).2, by norm_num,
    by simp, by simp, isXYLinkage_cluster_arc le_rfl, rfl, ?_, rfl⟩
  simp only [gp_S, gp_A, gp_B, hA, hB]
  exact isXYLinkage_cluster_arc le_rfl

/-- Hypotheses of `lem_spaced_routing.fact_a.step_select` (width `1`, `t = 0`). -/
theorem lem_spaced_routing_fact_a_step_select_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len e : ℕ) (v : GV) (t : ℕ) (A' : Finset GV)
      (L : Finset (List GV)), IsWLPath D p ŵ 0 len ∧ IsNormalForm p 0 len ∧ e ≤ len ∧
      v ∈ (p.S e).verts ∧ t < ŵ ∧ v ∈ A' ∧ A' ⊆ insert v (p.A e) ∧
      IsXYLinkage (p.S e) A' (p.B e) L ∧ L.card = A'.card ∧ A'.card = ŵ := by
  have hB : gB 1 0 = {(0, true, 0)} := by ext ⟨a, s, j⟩; simp
  refine ⟨_, gp 1, 1, 1, 0, (0, false, 0), 0, {(0, false, 0)}, {[(0, false, 0), (0, true, 0)]},
    (grid_hyps le_rfl 1).1, (grid_hyps le_rfl 1).2, by norm_num, by simp, by norm_num, by simp,
    by simp, ?_, rfl, rfl⟩
  simp only [gp_S, gp_B, hB]
  exact isXYLinkage_cluster_arc le_rfl

namespace S2a
/-- The trivial linkage `{[x]}` in a part that contains `x`. -/
theorem isLinkage_point {W i k : ℕ} {a j : ℕ} {s : Bool} (h1 : i ≤ a) (h2 : a ≤ k) (hj : j < W) :
    IsLinkage ((gp W).part i k) {[(a, s, j)]} :=
  isLinkage_singleton (Paper.Checks.LibCopy.isPath_singleton (mem_part_verts.2 ⟨h1, h2, hj⟩))
end S2a

/-- Hypotheses of `lem_spaced_routing.fact_b` (`i₀ = i = 0`, `j = j₀ = 2`, `t = 1`, trivial
linkages `{(0,+,0)}` and `{(2,-,0)}`). -/
theorem lem_spaced_routing_fact_b_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len i₀ i j j₀ t : ℕ) (L₁ L₂ : Finset (List GV)),
      IsWLPath D p ŵ 0 len ∧ IsNormalForm p 0 len ∧ i₀ ≤ i ∧ i + 2 ≤ j ∧ j ≤ j₀ ∧ j₀ ≤ len ∧
      1 ≤ t ∧ IsLinkage (p.part i₀ i) L₁ ∧ L₁.card = t ∧ ends L₁ ⊆ p.B i ∧
      IsLinkage (p.part j j₀) L₂ ∧ L₂.card = t ∧ starts L₂ ⊆ p.A j := by
  refine ⟨_, gp 1, 1, 2, 0, 0, 2, 2, 1, {[(0, true, 0)]}, {[(2, false, 0)]},
    (grid_hyps le_rfl 2).1, (grid_hyps le_rfl 2).2, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
    isLinkage_point le_rfl le_rfl (by norm_num), rfl, ?_,
    isLinkage_point le_rfl le_rfl (by norm_num), rfl, ?_⟩
  · rw [ends_singleton (show EndsAt [((0, true, 0) : GV)] (0, true, 0) from rfl)]; simp
  · rw [starts_singleton (show StartsAt [((2, false, 0) : GV)] (2, false, 0) from rfl)]; simp

/-- Hypotheses of `lem_spaced_routing.fact_b.step_M` (the same as for fact (b)). -/
theorem lem_spaced_routing_fact_b_step_M_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len i₀ i j j₀ t : ℕ) (L₁ L₂ : Finset (List GV)),
      IsWLPath D p ŵ 0 len ∧ IsNormalForm p 0 len ∧ i₀ ≤ i ∧ i + 2 ≤ j ∧ j ≤ j₀ ∧ j₀ ≤ len ∧
      1 ≤ t ∧ IsLinkage (p.part i₀ i) L₁ ∧ L₁.card = t ∧ ends L₁ ⊆ p.B i ∧
      IsLinkage (p.part j j₀) L₂ ∧ L₂.card = t ∧ starts L₂ ⊆ p.A j :=
  lem_spaced_routing_fact_b_hyps

/-- Hypotheses of `lem_spaced_routing.fact_b.step_N` (`X = {(1,-,0)}`, `Y = {(1,+,0)}`). -/
theorem lem_spaced_routing_fact_b_step_N_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len i j t : ℕ) (X Y : Finset GV),
      IsWLPath D p ŵ 0 len ∧ IsNormalForm p 0 len ∧ i + 2 ≤ j ∧ j ≤ len ∧ X ⊆ p.A (i + 1) ∧
      Y ⊆ p.B (j - 1) ∧ X.card = t ∧ Y.card = t :=
  ⟨_, gp 1, 1, 2, 0, 2, 1, {(1, false, 0)}, {(1, true, 0)}, (grid_hyps le_rfl 2).1,
    (grid_hyps le_rfl 2).2, le_rfl, le_rfl, by simp, by simp, rfl, rfl⟩

/-- Hypotheses of `lem_spaced_routing.fact_b.step_concat` (`t = 1`: the lane `0` cut into the pieces
`[(0,+,0)]`, `[(0,+,0),(1,-,0)]`, `[(1,-,0),(1,+,0)]`, `[(1,+,0),(2,-,0)]`, `[(2,-,0)]`). -/
theorem lem_spaced_routing_fact_b_step_concat_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len i₀ i j j₀ t : ℕ)
      (L₁ M₁ N M₂ L₂ : Finset (List GV)),
      IsWLPath D p ŵ 0 len ∧ IsNormalForm p 0 len ∧ i₀ ≤ i ∧ i + 2 ≤ j ∧ j ≤ j₀ ∧ j₀ ≤ len ∧
      1 ≤ t ∧ IsLinkage (p.part i₀ i) L₁ ∧ L₁.card = t ∧
      M₁ ⊆ p.P i ∧ starts M₁ = ends L₁ ∧
      IsLinkage (p.part (i + 1) (j - 1)) N ∧ N.card = t ∧ ends M₁ = starts N ∧
      M₂ ⊆ p.P (j - 1) ∧ ends N = starts M₂ ∧
      IsLinkage (p.part j j₀) L₂ ∧ L₂.card = t ∧ ends M₂ = starts L₂ := by
  refine ⟨_, gp 1, 1, 2, 0, 0, 2, 2, 1, {[(0, true, 0)]}, {[(0, true, 0), (1, false, 0)]},
    {[(1, false, 0), (1, true, 0)]}, {[(1, true, 0), (2, false, 0)]}, {[(2, false, 0)]},
    (grid_hyps le_rfl 2).1, (grid_hyps le_rfl 2).2, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
    isLinkage_point le_rfl le_rfl (by norm_num), rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_,
    isLinkage_point le_rfl le_rfl (by norm_num), rfl, ?_⟩
  · intro Q hQ; rw [Finset.mem_singleton] at hQ; subst hQ; exact mem_gP.2 ⟨0, by norm_num, rfl⟩
  · rw [starts_singleton (show StartsAt [((0, true, 0) : GV), (1, false, 0)] (0, true, 0) from rfl),
      ends_singleton (show EndsAt [((0, true, 0) : GV)] (0, true, 0) from rfl)]
  · exact isLinkage_singleton (isPath_pair.2 (by rw [mem_part_arcs']; norm_num))
  · rw [ends_singleton (show EndsAt [((0, true, 0) : GV), (1, false, 0)] (1, false, 0) from rfl),
      starts_singleton (show StartsAt [((1, false, 0) : GV), (1, true, 0)] (1, false, 0) from rfl)]
  · intro Q hQ; rw [Finset.mem_singleton] at hQ; subst hQ; exact mem_gP.2 ⟨0, by norm_num, rfl⟩
  · rw [ends_singleton (show EndsAt [((1, false, 0) : GV), (1, true, 0)] (1, true, 0) from rfl),
      starts_singleton (show StartsAt [((1, true, 0) : GV), (2, false, 0)] (1, true, 0) from rfl)]
  · rw [ends_singleton (show EndsAt [((1, true, 0) : GV), (2, false, 0)] (2, false, 0) from rfl),
      starts_singleton (show StartsAt [((2, false, 0) : GV)] (2, false, 0) from rfl)]

namespace S2a
/-- A singleton subset of the clusters of the grid is spaced. -/
theorem isSpaced_singleton {W n a j : ℕ} {s : Bool} (ha : a ≤ n) (hj : j < W) :
    IsSpaced (gp W) n {(a, s, j)} :=
  ⟨by simp [mem_part_verts, ha, hj], fun x hx x' hx' hne => by
    rw [Finset.mem_singleton] at hx hx'; exact absurd (hx.trans hx'.symm) hne⟩
end S2a

/-- Hypotheses of `lem_spaced_routing.step_X_induction`. -/
theorem lem_spaced_routing_step_X_induction_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len : ℕ) (X : Finset GV), IsWLPath D p ŵ 0 len ∧
      IsNormalForm p 0 len ∧ IsSpaced p len X ∧ 1 ≤ X.card ∧ X.card ≤ ŵ :=
  ⟨_, gp 2, 2, 3, {(1, false, 1)}, (grid_hyps (by norm_num) 3).1, (grid_hyps (by norm_num) 3).2,
    isSpaced_singleton (by norm_num) (by norm_num), by simp, by simp⟩

namespace S2a
/-- The least and the largest index of a singleton of the grid. -/
theorem nfIdx_singleton_gp {W n a j : ℕ} {s : Bool} (ha : a ≤ n) (hj : j < W) :
    nfMinIdx (gp W) n {(a, s, j)} = a ∧ nfMaxIdx (gp W) n {(a, s, j)} = a := by
  have h := nfIndex_gp (W := W) (n := n) (s := s) ha hj
  constructor
  · simp [nfMinIdx, h]
  · simp [nfMaxIdx, h]
end S2a

/-- Hypotheses of `lem_spaced_routing.step_X_succ` (width `2`, `X' = {(0,-,0)}` of index `0`,
`x = (2,-,1)` of index `2`, `𝓧₁ = {[(0,-,0), (0,+,0)]}`, the arc of `S₀` in lane `0`). -/
theorem lem_spaced_routing_step_X_succ_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len : ℕ) (X' : Finset GV) (x : GV)
      (Xk : Finset (List GV)),
      IsWLPath D p ŵ 0 len ∧ IsNormalForm p 0 len ∧ 1 ≤ X'.card ∧ X'.card < ŵ ∧
      x ∈ (p.part 0 len).verts ∧ nfMaxIdx p len X' + 2 ≤ nfIndex p len x ∧
      IsLinkage (p.part (nfMinIdx p len X') (nfMaxIdx p len X')) Xk ∧ Xk.card = X'.card ∧
      starts Xk = X' ∧ ends Xk ⊆ p.B (nfMaxIdx p len X') := by
  obtain ⟨hmin, hmax⟩ := nfIdx_singleton_gp (W := 2) (n := 3) (s := false) (a := 0) (j := 0)
    (by norm_num) (by norm_num)
  have h2 : nfIndex (gp 2) 3 ((2, false, 1) : GV) = 2 := nfIndex_gp (by norm_num) (by norm_num)
  refine ⟨_, gp 2, 2, 3, {(0, false, 0)}, (2, false, 1), {[(0, false, 0), (0, true, 0)]},
    (grid_hyps (by norm_num) 3).1, (grid_hyps (by norm_num) 3).2, by simp, by simp,
    mem_part_verts.2 ⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_, rfl, ?_, ?_⟩
  · rw [hmax, h2]
  · rw [hmin, hmax]
    exact isLinkage_singleton (isPath_pair.2 (by rw [mem_part_arcs']; norm_num))
  · exact starts_singleton
      (show StartsAt [((0, false, 0) : GV), (0, true, 0)] (0, false, 0) from rfl)
  · rw [hmax,
      ends_singleton (show EndsAt [((0, false, 0) : GV), (0, true, 0)] (0, true, 0) from rfl)]
    simp [gB]

/-- Hypotheses of `lem_spaced_routing.step_reverse`. -/
theorem lem_spaced_routing_step_reverse_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len : ℕ) (Y : Finset GV), IsWLPath D p ŵ 0 len ∧
      IsNormalForm p 0 len ∧ IsSpaced p len Y ∧ 1 ≤ Y.card ∧ Y.card ≤ ŵ :=
  lem_spaced_routing_step_X_induction_hyps

/-- Hypotheses of `lem_spaced_routing.step_reverse.reverse_path` (and of `.reverse_part`). -/
theorem lem_spaced_routing_step_reverse_reverse_path_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len : ℕ), IsWLPath D p ŵ 0 len ∧ IsNormalForm p 0 len :=
  sec_stage2_base_f_well_defined_hyps

/-- Hypotheses of `lem_spaced_routing.step_reverse.reverse_part`. -/
theorem lem_spaced_routing_step_reverse_reverse_part_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len : ℕ), IsWLPath D p ŵ 0 len ∧ IsNormalForm p 0 len :=
  sec_stage2_base_f_well_defined_hyps

/-- Hypotheses of `lem_spaced_routing.step_reverse.reverse_index` (with a vertex of `D₀`). -/
theorem lem_spaced_routing_step_reverse_reverse_index_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len : ℕ) (v : GV), IsWLPath D p ŵ 0 len ∧
      IsNormalForm p 0 len ∧ v ∈ (p.part 0 len).verts :=
  ⟨_, gp 2, 2, 3, (2, true, 1), (grid_hyps (by norm_num) 3).1, (grid_hyps (by norm_num) 3).2,
    by rw [mem_part_verts]; norm_num⟩

/-- Hypotheses of `fig_stage2_spaced.caption_indices`: `X = {(0,-,0), (2,-,0), (4,-,0)}` and
`Y = {(6,-,0), (8,-,0), (10,-,0)}` in the grid of width `1` with clusters `S₀, …, S₁₀`; the six
indices `0, 2, …, 10` are those of the figure (`e₁ = 0`). -/
theorem fig_stage2_spaced_caption_indices_hyps :
    ∃ (D : Digraph GV) (p : WLData GV) (ŵ len : ℕ) (X Y : Finset GV), IsWLPath D p ŵ 0 len ∧
      IsNormalForm p 0 len ∧ IsSpaced p len X ∧ IsSpaced p len Y ∧ X.card = 3 ∧ Y.card = 3 ∧
      (∀ x ∈ X, ∀ y ∈ Y, nfIndex p len x + 2 ≤ nfIndex p len y) := by
  have hf : ∀ a, a ≤ 10 → nfIndex (gp 1) 10 (a, false, 0) = a := fun a ha =>
    nfIndex_gp ha (by norm_num)
  have hsp : ∀ a b c : ℕ, a + 2 ≤ b → b + 2 ≤ c → c ≤ 10 →
      IsSpaced (gp 1) 10 {(a, false, 0), (b, false, 0), (c, false, 0)} := by
    intro a b c hab hbc hc
    refine ⟨fun v hv => ?_, fun x hx x' hx' hne => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> rw [mem_part_verts] <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
      rcases hx with rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl <;>
        simp only [ne_eq, not_true_eq_false] at hne <;>
        rw [hf _ (by omega), hf _ (by omega), le_abs] <;> omega
  refine ⟨_, gp 1, 1, 10, {(0, false, 0), (2, false, 0), (4, false, 0)},
    {(6, false, 0), (8, false, 0), (10, false, 0)}, (grid_hyps le_rfl 10).1,
    (grid_hyps le_rfl 10).2, hsp 0 2 4 (by norm_num) (by norm_num) (by norm_num),
    hsp 6 8 10 (by norm_num) (by norm_num) (by norm_num), rfl, rfl, ?_⟩
  intro x hx y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rw [hf _ (by omega), hf _ (by omega)] <;> omega

/-! ### `fig:stage2-spaced`, top panel: a cluster with a vertex off a full linkage -/

namespace S2a
/-- The cluster `0 → 1 → 2`, `0 → 2` on `ℕ`, with interfaces `{0}` and `{2}`. -/
def triS : Digraph ℕ := ⟨{0, 1, 2}, {(0, 1), (1, 2), (0, 2)}, by decide, by decide⟩

/-- The path of well-linked sets of width `1` and length `0` whose cluster is `triS`. -/
def triP : WLData ℕ := ⟨fun _ => triS, fun _ => {0}, fun _ => {2}, fun _ => ∅⟩
end S2a

/-- Hypotheses of `fig_stage2_spaced.caption_top`: the cluster `0 → 1 → 2`, `0 → 2` (width `1`) and the
linkage `{[0, 2]}`, which misses the vertex `v = 1` (it lies on the path `[0, 1, 2]`). -/
theorem fig_stage2_spaced_caption_top_hyps :
    ∃ (D : Digraph ℕ) (p : WLData ℕ) (ŵ len e : ℕ) (v : ℕ) (L : Finset (List ℕ)),
      IsWLPath D p ŵ 0 len ∧ IsNormalForm p 0 len ∧ e ≤ len ∧ v ∈ (p.S e).verts ∧
      IsXYLinkage (p.S e) (p.A e) (p.B e) L ∧ L.card = ŵ ∧ v ∉ linkVerts L := by
  have h02 : IsPath triS [0, 2] := isPath_pair.2 (by decide)
  have hm0 : (0 : ℕ) ∈ ({0} : Finset ℕ) := Finset.mem_singleton_self _
  have hm2 : (2 : ℕ) ∈ ({2} : Finset ℕ) := Finset.mem_singleton_self _
  have hL : IsXYLinkage triS {0} {2} {[0, 2]} :=
    ⟨isLinkage_singleton h02, fun Q hQ => by
      rw [Finset.mem_singleton] at hQ; subst hQ; exact ⟨⟨0, hm0, rfl⟩, 2, hm2, rfl⟩⟩
  have hwl : WellLinkedTo triS {0} {2} :=
    wellLinkedTo_of_complete _ _ _ (by decide) fun x hx y hy => by
      rw [Finset.mem_singleton] at hx hy; subst hx hy; decide
  have hpath : IsWLPath triS triP 1 0 0 := by
    refine ⟨le_rfl, le_rfl, fun i _ _ => isSubgraph_refl _, fun i j _ hi _ hj hij => by omega,
      fun i _ _ => ?_, fun i j _ hi => by omega, fun i _ hi => by omega⟩
    exact ⟨show ({0} : Finset ℕ) ⊆ triS.verts by decide,
      show ({2} : Finset ℕ) ⊆ triS.verts by decide, show Disjoint ({0} : Finset ℕ) {2} by decide,
      rfl, rfl, hwl⟩
  have hnf : IsNormalForm triP 0 0 := by
    refine ⟨fun i _ _ v hv => ?_, fun i _ hi => by omega⟩
    change v ∈ ({0, 1, 2} : Finset ℕ) at hv
    show ∃ Q, IsPath triS Q ∧ IsXYPath {0} {2} Q ∧ v ∈ Q
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨[0, 2], h02, ⟨⟨0, hm0, rfl⟩, 2, hm2, rfl⟩, by simp⟩
    · refine ⟨[0, 1, 2], ⟨⟨by simp, by decide, ?_⟩, by decide⟩, ⟨⟨0, hm0, rfl⟩, 2, hm2, rfl⟩,
        by simp⟩
      simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
      decide
    · exact ⟨[0, 2], h02, ⟨⟨0, hm0, rfl⟩, 2, hm2, rfl⟩, by simp⟩
  exact ⟨triS, triP, 1, 0, 0, 1, {[0, 2]}, hpath, hnf, le_rfl, by decide, hL, rfl, by decide⟩

/-! ### `thm_closing.step_apply` on a small instance -/

namespace S2a
/-- The return arc `(1,+,0) → (0,-,0)` closing the grid of width `1` with clusters `S₀, S₁`. -/
def smallK : Finset (List GV) := {[(1, true, 0), (0, false, 0)]}
end S2a

/-- Hypotheses of `thm_closing.step_apply` (the conclusion of `thm:closing` at the level of the
union, without the thresholds): the grid of width `1` with clusters `S₀, S₁`, the return arc
`(1,+,0) → (0,-,0)`, and a cycle of well-linked sets of width `1` and length `2` in the union. -/
theorem thm_closing_step_apply_hyps :
    ∃ (D : Digraph GV) (w ℓ : ℕ) (p : WLData GV) (w' ℓ' : ℕ) (K : Finset (List GV)),
      IsWLPath D p w' 0 ℓ' ∧ IsXYLinkage D (p.B ℓ') (p.A 0) K ∧
      HasWLCycle (linkUnion K (p.part 0 ℓ')) w ℓ := by
  set G := linkUnion smallK ((gp 1).part 0 1)
  have hpart : ((gp 1).part 0 1).IsSubgraph G := isSubgraph_union_right _ _
  have hK : ((linkGraph smallK).arcs) ⊆ G.arcs := Finset.subset_union_left
  have harcK : ((1, true, 0), (0, false, 0)) ∈ G.arcs := hK (by
    rw [mem_linkGraph_arcs]; exact ⟨_, Finset.mem_singleton_self _, by rw [mem_listGraph_arcs]; simp⟩)
  have hQ : IsPath G [(1, true, 0), (0, false, 0)] := isPath_pair.2 harcK
  refine ⟨G, 1, 2, gp 1, 1, 1, smallK, isWLPath_mono (grid_hyps le_rfl 1).1 hpart,
    ⟨isLinkage_singleton hQ, fun Q hQ' => ?_⟩, ⟨_, isWLCycle_cyc12 G (a0 := (0, false, 0))
      (b0 := (0, true, 0)) (a1 := (1, false, 0)) (b1 := (1, true, 0)) ?_ ?_ ?_ (by decide) hQ rfl rfl
      (by simp)⟩⟩
  · rw [smallK, Finset.mem_singleton] at hQ'; subst hQ'
    exact ⟨⟨_, by simp, rfl⟩, _, by simp, rfl⟩
  all_goals exact hpart.2 (by rw [mem_part_arcs']; norm_num)

/-! ### `lem:close-congestion` on a small instance -/

namespace S2a
/-- The return arcs `(2,+,j) → (1,-,j)`, `j < 3`. -/
def ccW : Finset (List GV) := (Finset.range 3).image (fun j => [(2, true, j), (1, false, j)])

theorem mem_ccW {Q : List GV} : Q ∈ ccW ↔ ∃ j < 3, Q = [(2, true, j), (1, false, j)] := by
  simp only [ccW, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

/-- The digraph of the instance: the grid of width `3` with clusters `S₀, S₁, S₂`, and the return
arcs `ccW`. -/
def ccD : Digraph GV := linkUnion ccW ((gp 3).part 0 2)

theorem ccW_walk {Q : List GV} (hQ : Q ∈ ccW) : IsWalk ccD Q := by
  have hQ' := hQ
  obtain ⟨j, hj, rfl⟩ := mem_ccW.1 hQ
  refine isWalk_pair.2 (Finset.mem_union_left _ ?_)
  rw [mem_linkGraph_arcs]; exact ⟨_, hQ', by rw [mem_listGraph_arcs]; simp⟩

/-- The hypotheses of `lem:close-congestion` hold for `w = 1`, `ℓ = 2`, the grid of width `w₀ = 3` with
clusters `S₁, S₂`, and the three return arcs `(2,+,j) → (1,-,j)`. -/
theorem close_congestion_instance :
    IsWLPath ccD (gp 3) 3 1 2 ∧ ccW.card = closingW0 1 ∧ (∀ Q ∈ ccW, IsWalk ccD Q) ∧
      (∀ Q ∈ ccW, ∃ b ∈ (gp 3).B 2, StartsAt Q b) ∧ Set.InjOn List.head? (ccW : Set (List GV)) ∧
      (∀ Q ∈ ccW, ∃ a ∈ (gp 3).A 1, EndsAt Q a) ∧ Set.InjOn List.getLast? (ccW : Set (List GV)) ∧
      CongestionAtMost ccW 3 ∧ (∀ Q ∈ ccW, VisitsOnlyAtEnds Q ((gp 3).part 1 2).verts) := by
  refine ⟨isWLPath_restrict (isWLPath_mono (grid_hyps (by norm_num) 2).1
      (isSubgraph_union_right _ _)) (by norm_num) (by norm_num) le_rfl, ?_, fun Q hQ => ccW_walk hQ,
    fun Q hQ => ?_, fun Q hQ Q' hQ' h => ?_, fun Q hQ => ?_, fun Q hQ Q' hQ' h => ?_,
    fun v => ?_, fun Q hQ => ?_⟩
  · rw [ccW, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; rfl
  · obtain ⟨j, hj, rfl⟩ := mem_ccW.1 hQ; exact ⟨_, by simp; omega, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := mem_ccW.1 hQ
    obtain ⟨j', hj', rfl⟩ := mem_ccW.1 hQ'
    simp at h; rw [h]
  · obtain ⟨j, hj, rfl⟩ := mem_ccW.1 hQ; exact ⟨_, by simp; omega, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := mem_ccW.1 hQ
    obtain ⟨j', hj', rfl⟩ := mem_ccW.1 hQ'
    simp at h; rw [h]
  · calc (ccW.filter (fun Q => v ∈ Q)).card ≤ ccW.card := Finset.card_filter_le _ _
      _ = 3 := by rw [ccW, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; rfl
  · obtain ⟨j, hj, rfl⟩ := mem_ccW.1 hQ
    intro k v hk _
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hk
    simp only [List.length_cons, List.length_nil] at hlt ⊢
    omega
end S2a

/-- Hypotheses of `lem_close_congestion`. -/
theorem lem_close_congestion_hyps :
    ∃ (D : Digraph GV) (w ℓ : ℕ) (p : WLData GV) (ŵ : ℕ) (W : Finset (List GV)), 1 ≤ w ∧ 2 ≤ ℓ ∧
      closingW0 w ≤ ŵ ∧ IsWLPath D p ŵ 1 ℓ ∧ W.card = closingW0 w ∧ (∀ Q ∈ W, IsWalk D Q) ∧
      (∀ Q ∈ W, ∃ b ∈ p.B ℓ, StartsAt Q b) ∧ Set.InjOn List.head? (W : Set (List GV)) ∧
      (∀ Q ∈ W, ∃ a ∈ p.A 1, EndsAt Q a) ∧ Set.InjOn List.getLast? (W : Set (List GV)) ∧
      CongestionAtMost W 3 ∧ (∀ Q ∈ W, VisitsOnlyAtEnds Q (p.part 1 ℓ).verts) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := close_congestion_instance
  exact ⟨ccD, 1, 2, gp 3, 3, ccW, le_rfl, le_rfl, le_rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Hypotheses of `lem_close_congestion.step_paths` (the walks of the instance above). -/
theorem lem_close_congestion_step_paths_hyps :
    ∃ (D : Digraph GV) (W : Finset (List GV)), ∀ Q ∈ W, IsWalk D Q :=
  ⟨ccD, ccW, fun _ hQ => ccW_walk hQ⟩

namespace S2a
/-- Every path of `ccW` is a path of its own digraph. -/
theorem ccW_paths : ∀ Q ∈ ccW,
    IsPath (listGraph Q) (id Q) ∧ (id Q).head? = Q.head? ∧ (id Q).getLast? = Q.getLast? := by
  intro Q hQ
  obtain ⟨j, hj, rfl⟩ := mem_ccW.1 hQ
  exact ⟨isPath_listGraph_self (by simp) (by simp), rfl, rfl⟩

/-- `V(D_𝓦)` separates `st(𝓦)` from `en(𝓦)` in `D_𝓦`. -/
theorem isSeparator_all {V : Type} [DecidableEq V] (G : Digraph V) (X Y : Finset V) :
    IsSeparator G X Y G.verts := by
  intro Q hQ _
  obtain ⟨x, hx⟩ := exists_startsAt (IsPath.ne_nil hQ)
  have := IsPath.mem_verts hQ (StartsAt.mem hx)
  simp at this
end S2a

/-- Hypotheses of `lem_close_congestion.step_separator` (`φ = id`, `Z = V(D_𝓦)`). -/
theorem lem_close_congestion_step_separator_hyps :
    ∃ (D : Digraph GV) (w ℓ : ℕ) (p : WLData GV) (ŵ : ℕ) (W : Finset (List GV))
      (φ : List GV → List GV) (Z : Finset GV), 1 ≤ w ∧ 2 ≤ ℓ ∧
      closingW0 w ≤ ŵ ∧ IsWLPath D p ŵ 1 ℓ ∧ W.card = closingW0 w ∧ (∀ Q ∈ W, IsWalk D Q) ∧
      (∀ Q ∈ W, ∃ b ∈ p.B ℓ, StartsAt Q b) ∧ Set.InjOn List.head? (W : Set (List GV)) ∧
      (∀ Q ∈ W, ∃ a ∈ p.A 1, EndsAt Q a) ∧ Set.InjOn List.getLast? (W : Set (List GV)) ∧
      CongestionAtMost W 3 ∧ (∀ Q ∈ W, VisitsOnlyAtEnds Q (p.part 1 ℓ).verts) ∧
      (∀ Q ∈ W, IsPath (listGraph Q) (φ Q) ∧ (φ Q).head? = Q.head? ∧
        (φ Q).getLast? = Q.getLast?) ∧
      IsSeparator (linkGraph W) (starts W) (ends W) Z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := close_congestion_instance
  exact ⟨ccD, 1, 2, gp 3, 3, ccW, id, _, le_rfl, le_rfl, le_rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    ccW_paths, isSeparator_all _ _ _⟩

/-- Hypotheses of `lem_close_congestion.step_linkage` (`w = 0`: no separator condition to meet; for
`w = 1` the separator bound is the conclusion of `step_separator`). -/
theorem lem_close_congestion_step_linkage_hyps :
    ∃ (W : Finset (List GV)) (w : ℕ),
      ∀ Z : Finset GV, IsSeparator (linkGraph W) (starts W) (ends W) Z → w ≤ Z.card :=
  ⟨ccW, 0, fun _ _ => Nat.zero_le _⟩

/-- Hypotheses of `lem_close_congestion.step_degrees` (the vertex `(2,+,0)`). -/
theorem lem_close_congestion_step_degrees_hyps :
    ∃ (D : Digraph GV) (w ℓ : ℕ) (p : WLData GV) (ŵ : ℕ) (W : Finset (List GV)) (v : GV), 1 ≤ w ∧
      2 ≤ ℓ ∧ closingW0 w ≤ ŵ ∧ IsWLPath D p ŵ 1 ℓ ∧ W.card = closingW0 w ∧
      (∀ Q ∈ W, IsWalk D Q) ∧
      (∀ Q ∈ W, ∃ b ∈ p.B ℓ, StartsAt Q b) ∧ Set.InjOn List.head? (W : Set (List GV)) ∧
      (∀ Q ∈ W, ∃ a ∈ p.A 1, EndsAt Q a) ∧ Set.InjOn List.getLast? (W : Set (List GV)) ∧
      CongestionAtMost W 3 ∧ (∀ Q ∈ W, VisitsOnlyAtEnds Q (p.part 1 ℓ).verts) ∧
      v ∈ (p.part 1 ℓ).verts ∧ v ∈ (linkGraph W).verts := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := close_congestion_instance
  refine ⟨ccD, 1, 2, gp 3, 3, ccW, (2, true, 0), le_rfl, le_rfl, le_rfl, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, by rw [mem_part_verts]; norm_num, ?_⟩
  show (2, true, 0) ∈ linkVerts ccW
  exact mem_linkVerts.2 ⟨_, mem_ccW.2 ⟨0, by norm_num, rfl⟩, by simp⟩

/-- Hypotheses of `lem_close_congestion.step_meet_ends` (`U = V(D_𝓦)`, `𝓡^* = ∅`; the degree
condition holds there by `step_degrees`; we take the instance where it is vacuous on `U = ∅`). -/
theorem lem_close_congestion_step_meet_ends_hyps :
    ∃ (W : Finset (List GV)) (U : Finset GV) (Rs : Finset (List GV)),
      (∀ v ∈ U, v ∈ (linkGraph W).verts →
        (v ∈ starts W ∧ (linkGraph W).inDeg v = 0) ∨ (v ∈ ends W ∧ (linkGraph W).outDeg v = 0)) ∧
      IsXYLinkage (linkGraph W) (starts W) (ends W) Rs :=
  ⟨ccW, ∅, ∅, by simp, isXYLinkage_empty⟩

/-- Hypotheses of `lem_close_congestion.step_cycle` (`𝓡^* = {[(2,+,0), (1,-,0)]}`). -/
theorem lem_close_congestion_step_cycle_hyps :
    ∃ (D : Digraph GV) (w ℓ : ℕ) (p : WLData GV) (ŵ : ℕ) (W Rs : Finset (List GV)), 1 ≤ w ∧
      2 ≤ ℓ ∧ closingW0 w ≤ ŵ ∧ IsWLPath D p ŵ 1 ℓ ∧ W.card = closingW0 w ∧
      (∀ Q ∈ W, IsWalk D Q) ∧
      (∀ Q ∈ W, ∃ b ∈ p.B ℓ, StartsAt Q b) ∧ Set.InjOn List.head? (W : Set (List GV)) ∧
      (∀ Q ∈ W, ∃ a ∈ p.A 1, EndsAt Q a) ∧ Set.InjOn List.getLast? (W : Set (List GV)) ∧
      IsXYLinkage (linkGraph W) (starts W) (ends W) Rs ∧ Rs.card = w ∧
      (∀ Q ∈ Rs, ∀ v ∈ Q, v ∈ (p.part 1 ℓ).verts → StartsAt Q v ∨ EndsAt Q v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -⟩ := close_congestion_instance
  have hmem : [((2, true, 0) : GV), (1, false, 0)] ∈ ccW := mem_ccW.2 ⟨0, by norm_num, rfl⟩
  have hP : IsPath ccD [((2, true, 0) : GV), (1, false, 0)] :=
    isPath_pair.2 (Finset.mem_union_left _ (by
      rw [mem_linkGraph_arcs]; exact ⟨_, hmem, by rw [mem_listGraph_arcs]; simp⟩))
  refine ⟨ccD, 1, 2, gp 3, 3, ccW, {[(2, true, 0), (1, false, 0)]}, le_rfl, le_rfl, le_rfl, h1, h2,
    h3, h4, h5, h6, h7, ⟨isLinkage_singleton (isPath_linkGraph hmem hP),
      fun Q hQ => ?_⟩, rfl, fun Q hQ v hv _ => ?_⟩
  · rw [Finset.mem_singleton] at hQ; subst hQ
    exact ⟨⟨_, mem_starts_of_startsAt hmem rfl, rfl⟩, _, mem_ends_of_endsAt hmem rfl, rfl⟩
  · rw [Finset.mem_singleton] at hQ; subst hQ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-! ### The standing setting (`sec:stage2-params` to `sec:stage2-cuts`)

The explicit setting `S2a.cuts0` (file `Paper.Checks.Stage2aSetting`) has `w = 1`, `ℓ = 2`,
`w' = w₂'(1,2) = 2^211·3^41`, `ℓ' = ℓ₂'(1,2)`, `r = r₂(1,2) = 2^139·3^28`. -/

namespace S2a
/-- The setting structures are inhabited. Hypotheses of the statements quantified over a setting
only: `sec_stage2_params.setting_values`, `eq_stage2_reserves.h_le_wp`, `eq_stage2_more.ell_ge`,
`eq_stage2_more.ell_gt_2r`, `sec_stage2_base.normalize_base`, `lem_slice_or_cycle.step_q`. -/
theorem stage2Setting_nonempty : Nonempty (Stage2Setting GV) := ⟨sigma0⟩

/-- Hypotheses of the statements quantified over a setting with a normalized base path only:
`sec_stage2_base.normalized_base_path`, `sec_stage2_linkages.forward_wl`,
`sec_stage2_linkages.forward_exists`. -/
theorem stage2Normal_nonempty : Nonempty (Stage2Normal GV) := ⟨normal0⟩

/-- Hypotheses of the statements quantified over a setting with forward paths only:
`sec_stage2_linkages.forward_index`, `eq_stage2_forward`, `sec_stage2_linkages.rows`. -/
theorem stage2Forward_nonempty : Nonempty (Stage2Forward GV) := ⟨forward0⟩

/-- Hypotheses of the statements quantified over a setting with rows only:
`sec_stage2_linkages.rows_order`, `eq_stage2_rows`, `sec_stage2_cuts.chain_exists`,
`sec_stage2_cuts.gamma_sub`, `def_slice.monotone`, `lem_slice_or_cycle.step_splice_closed.H_closed`. -/
theorem stage2Rows_nonempty : Nonempty (Stage2Rows GV) := ⟨rows0⟩

/-- Hypotheses of `sec_stage2_cuts.bef_ends` (a setting with a chain of cuts). -/
theorem stage2Cuts_nonempty : Nonempty (Stage2Cuts GV) := ⟨cuts0⟩
end S2a

/-- Hypotheses of `sec_stage2_params.setting_values`. -/
theorem sec_stage2_params_setting_values_hyps : Nonempty (Stage2Setting GV) := stage2Setting_nonempty
/-- Hypotheses of `eq_stage2_reserves.h_le_wp`. -/
theorem eq_stage2_reserves_h_le_wp_hyps : Nonempty (Stage2Setting GV) := stage2Setting_nonempty
/-- Hypotheses of `eq_stage2_more.ell_ge`. -/
theorem eq_stage2_more_ell_ge_hyps : Nonempty (Stage2Setting GV) := stage2Setting_nonempty
/-- Hypotheses of `eq_stage2_more.ell_gt_2r`. -/
theorem eq_stage2_more_ell_gt_2r_hyps : Nonempty (Stage2Setting GV) := stage2Setting_nonempty
/-- Hypotheses of `sec_stage2_base.normalize_base`. -/
theorem sec_stage2_base_normalize_base_hyps : Nonempty (Stage2Setting GV) := stage2Setting_nonempty
/-- Hypotheses of `lem_slice_or_cycle.step_q` (any `q`). -/
theorem lem_slice_or_cycle_step_q_hyps : Nonempty (Stage2Setting GV) := stage2Setting_nonempty
/-- Hypotheses of `sec_stage2_base.normalized_base_path`. -/
theorem sec_stage2_base_normalized_base_path_hyps : Nonempty (Stage2Normal GV) :=
  stage2Normal_nonempty
/-- Hypotheses of `sec_stage2_linkages.forward_wl`. -/
theorem sec_stage2_linkages_forward_wl_hyps : Nonempty (Stage2Normal GV) := stage2Normal_nonempty
/-- Hypotheses of `sec_stage2_linkages.forward_exists`. -/
theorem sec_stage2_linkages_forward_exists_hyps : Nonempty (Stage2Normal GV) :=
  stage2Normal_nonempty
/-- Hypotheses of `sec_stage2_linkages.forward_index`. -/
theorem sec_stage2_linkages_forward_index_hyps : Nonempty (Stage2Forward GV) :=
  stage2Forward_nonempty
/-- Hypotheses of `eq_stage2_forward`. -/
theorem eq_stage2_forward_hyps : Nonempty (Stage2Forward GV) := stage2Forward_nonempty
/-- Hypotheses of `sec_stage2_linkages.rows`. -/
theorem sec_stage2_linkages_rows_hyps : Nonempty (Stage2Forward GV) := stage2Forward_nonempty
/-- Hypotheses of `sec_stage2_linkages.rows_order`. -/
theorem sec_stage2_linkages_rows_order_hyps : Nonempty (Stage2Rows GV) := stage2Rows_nonempty
/-- Hypotheses of `eq_stage2_rows`. -/
theorem eq_stage2_rows_hyps : Nonempty (Stage2Rows GV) := stage2Rows_nonempty
/-- Hypotheses of `sec_stage2_cuts.chain_exists`. -/
theorem sec_stage2_cuts_chain_exists_hyps : Nonempty (Stage2Rows GV) := stage2Rows_nonempty
/-- Hypotheses of `sec_stage2_cuts.gamma_sub`. -/
theorem sec_stage2_cuts_gamma_sub_hyps : Nonempty (Stage2Rows GV) := stage2Rows_nonempty
/-- Hypotheses of `def_slice.monotone`. -/
theorem def_slice_monotone_hyps : Nonempty (Stage2Rows GV) := stage2Rows_nonempty
/-- Hypotheses of `lem_slice_or_cycle.step_splice_closed.H_closed`. -/
theorem lem_slice_or_cycle_step_splice_closed_H_closed_hyps : Nonempty (Stage2Rows GV) :=
  stage2Rows_nonempty
/-- Hypotheses of `sec_stage2_cuts.bef_ends`. -/
theorem sec_stage2_cuts_bef_ends_hyps : Nonempty (Stage2Cuts GV) := stage2Cuts_nonempty

/-! ### `thm:closing` -/

/-- Hypotheses of `thm_closing`: the explicit setting provides them with `w = 1`, `ℓ = 2`,
`w' = w₂'(1,2)`, `ℓ' = ℓ₂'(1,2)` and `|𝓚| = r₂(1,2)`. -/
theorem thm_closing_hyps :
    ∃ (D : Digraph GV) (w ℓ : ℕ) (p : WLData GV) (w' ℓ' : ℕ) (K : Finset (List GV)),
      1 ≤ w ∧ 2 ≤ ℓ ∧ IsWLPath D p w' 0 ℓ' ∧ closingW2 w ℓ ≤ (w' : ℝ) ∧
      closingEll2 w ℓ ≤ (ℓ' : ℝ) ∧ IsXYLinkage D (p.B ℓ') (p.A 0) K ∧
      closingR2 w ℓ ≤ (K.card : ℝ) :=
  ⟨sigma0.D, sigma0.w, sigma0.ℓ, sigma0.base, sigma0.w', sigma0.ℓ', sigma0.K, sigma0.hw,
    sigma0.hℓ, sigma0.hbase, sigma0.hw', sigma0.hℓ', sigma0.hK, sigma0.hKcard⟩

/-- Hypotheses of `sec_stage2_params.setting_exists` (those of `thm_closing`). -/
theorem sec_stage2_params_setting_exists_hyps :
    ∃ (D : Digraph GV) (w ℓ : ℕ) (p : WLData GV) (w' ℓ' : ℕ) (K : Finset (List GV)),
      1 ≤ w ∧ 2 ≤ ℓ ∧ IsWLPath D p w' 0 ℓ' ∧ closingW2 w ℓ ≤ (w' : ℝ) ∧
      closingEll2 w ℓ ≤ (ℓ' : ℝ) ∧ IsXYLinkage D (p.B ℓ') (p.A 0) K ∧
      closingR2 w ℓ ≤ (K.card : ℝ) :=
  thm_closing_hyps

/-- Hypotheses of `thm_closing.good`: the grid of width `w₂'(1,2)` with clusters `S₀, …, S_{ℓ₂'(1,2)}`
and all arcs from `B(S_ℓ')` to `A(S₀)` is a good path of well-linked sets. -/
theorem thm_closing_good_hyps :
    ∃ (D : Digraph GV) (w ℓ : ℕ) (p : WLData GV) (w' ℓ' : ℕ), 1 ≤ w ∧ 2 ≤ ℓ ∧
      IsGoodWLPath D p w' 0 ℓ' ∧ closingW2 w ℓ ≤ (w' : ℝ) ∧ closingEll2 w ℓ ≤ (ℓ' : ℝ) :=
  ⟨Dgood W0 n0, 1, 2, gp W0, W0, n0, le_rfl, le_rfl, isGoodWLPath_Dgood one_le_W0 n0,
    le_of_eq W0_eq.symm, le_of_eq n0_eq.symm⟩

/-- Hypotheses of `thm_closing.step_good_linkage` (those of `thm_closing.good`). -/
theorem thm_closing_step_good_linkage_hyps :
    ∃ (D : Digraph GV) (w ℓ : ℕ) (p : WLData GV) (w' ℓ' : ℕ), 1 ≤ w ∧ 2 ≤ ℓ ∧
      IsGoodWLPath D p w' 0 ℓ' ∧ closingW2 w ℓ ≤ (w' : ℝ) ∧ closingEll2 w ℓ ≤ (ℓ' : ℝ) :=
  thm_closing_good_hyps

/-- Hypotheses of `sec_stage2_params.reduction`: `D̄` of the explicit setting has a cycle of
well-linked sets of width `1` and length `2` (through the clusters `S₂`, `S₃` and the row `0`). -/
theorem sec_stage2_params_reduction_hyps : ∃ σ : Stage2Setting GV, σ.HasCycle :=
  ⟨sigma0, hasWLCycle_Dset⟩

/-! ### `lem:spaced-routing`, `lem:spaced-path` in the setting -/

/-- Hypotheses of `lem_spaced_routing` (`q = 1`, `X = {(0,-,0)}`, `Y = {(2,-,0)}`). -/
theorem lem_spaced_routing_hyps :
    ∃ (τ : Stage2Normal GV) (q : ℕ) (X Y : Finset GV), 1 ≤ q ∧ q ≤ τ.w' ∧ τ.Spaced X ∧
      τ.Spaced Y ∧ X.card = q ∧ Y.card = q ∧ ∀ x ∈ X, ∀ y ∈ Y, τ.f x + 2 ≤ τ.f y := by
  have hn := four_le_n0
  have h2 : 2 ≤ normal0.ℓ' := by rw [normal0_ℓ']; omega
  refine ⟨normal0, 1, {(0, false, 0)}, {(2, false, 0)}, le_rfl, one_le_W0,
    isSpaced_singleton (Nat.zero_le _) W0_pos, isSpaced_singleton h2 W0_pos, rfl, rfl, ?_⟩
  intro x hx y hy
  rw [Finset.mem_singleton] at hx hy; subst hx hy
  rw [normal0_f (by omega) W0_pos, normal0_f (by omega) W0_pos]

/-- Hypotheses of `lem_spaced_routing.step_final` (as for `lem_spaced_routing`, with
`𝓧_q = {[(0,-,0), (0,+,0)]}` and `𝓨 = {[(2,-,0)]}`). -/
theorem lem_spaced_routing_step_final_hyps :
    ∃ (τ : Stage2Normal GV) (q : ℕ) (X Y : Finset GV) (Xq Yq : Finset (List GV)), 1 ≤ q ∧
      q ≤ τ.w' ∧ τ.Spaced X ∧ τ.Spaced Y ∧ X.card = q ∧ Y.card = q ∧
      (∀ x ∈ X, ∀ y ∈ Y, τ.f x + 2 ≤ τ.f y) ∧
      IsLinkage (τ.nf.part (τ.minIdx X) (τ.maxIdx X)) Xq ∧ Xq.card = q ∧ starts Xq = X ∧
      ends Xq ⊆ τ.nf.B (τ.maxIdx X) ∧
      IsLinkage (τ.nf.part (τ.minIdx Y) (τ.maxIdx Y)) Yq ∧ Yq.card = q ∧ ends Yq = Y ∧
      starts Yq ⊆ τ.nf.A (τ.minIdx Y) := by
  have hn := four_le_n0
  have h2 : 2 ≤ normal0.ℓ' := by rw [normal0_ℓ']; omega
  have hx0 : normal0.minIdx {((0, false, 0) : GV)} = 0 := by
    show nfMinIdx (gp W0) n0 _ = 0
    rw [nfMinIdx_singleton, nfIndex_gp (by omega) W0_pos]
  have hx0' : normal0.maxIdx {((0, false, 0) : GV)} = 0 := by
    show nfMaxIdx (gp W0) n0 _ = 0
    rw [nfMaxIdx_singleton, nfIndex_gp (by omega) W0_pos]
  have hy2 : normal0.minIdx {((2, false, 0) : GV)} = 2 := by
    show nfMinIdx (gp W0) n0 _ = 2
    rw [nfMinIdx_singleton, nfIndex_gp (by omega) W0_pos]
  have hy2' : normal0.maxIdx {((2, false, 0) : GV)} = 2 := by
    show nfMaxIdx (gp W0) n0 _ = 2
    rw [nfMaxIdx_singleton, nfIndex_gp (by omega) W0_pos]
  refine ⟨normal0, 1, {(0, false, 0)}, {(2, false, 0)}, {[(0, false, 0), (0, true, 0)]},
    {[(2, false, 0)]}, le_rfl, one_le_W0,
    isSpaced_singleton (Nat.zero_le _) W0_pos, isSpaced_singleton h2 W0_pos, rfl, rfl, ?_,
    ?_, rfl, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro x hx y hy
    rw [Finset.mem_singleton] at hx hy; subst hx hy
    rw [normal0_f (by omega) W0_pos, normal0_f (by omega) W0_pos]
  · rw [hx0, hx0']
    refine isLinkage_singleton (isPath_pair.2 ?_)
    change _ ∈ ((gp W0).part 0 0).arcs
    rw [mem_part_arcs']; simp [W0_pos]
  · exact starts_singleton (show StartsAt [((0, false, 0) : GV), (0, true, 0)] (0, false, 0) from rfl)
  · rw [ends_singleton (show EndsAt [((0, false, 0) : GV), (0, true, 0)] (0, true, 0) from rfl),
      hx0']
    simp [show normal0.nf = gp W0 from rfl, W0_pos]
  · rw [hy2, hy2']; exact isLinkage_point le_rfl le_rfl W0_pos
  · exact ends_singleton (show EndsAt [((2, false, 0) : GV)] (2, false, 0) from rfl)
  · rw [starts_singleton (show StartsAt [((2, false, 0) : GV)] (2, false, 0) from rfl), hy2]
    simp [show normal0.nf = gp W0 from rfl, W0_pos]

namespace S2a
/-- The vertices `u₁ = (0,-,0)`, `u₂ = (2,-,0)`. -/
def uSp (i : ℕ) : GV := (2 * (i - 1), false, 0)
end S2a

/-- Hypotheses of `lem_spaced_path` (`t = 2`, `u₁ = (0,-,0)`, `u₂ = (2,-,0)`). -/
theorem lem_spaced_path_hyps :
    ∃ (τ : Stage2Normal GV) (t : ℕ) (u : ℕ → GV), 1 ≤ t ∧
      (∀ i, 1 ≤ i → i ≤ t → u i ∈ τ.D0.verts) ∧
      ∀ i, 1 ≤ i → i < t → τ.f (u i) + 2 ≤ τ.f (u (i + 1)) := by
  have hn := four_le_n0
  refine ⟨normal0, 2, uSp, by norm_num, fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · change uSp i ∈ ((gp W0).part 0 n0).verts
    rw [uSp, mem_part_verts]; exact ⟨Nat.zero_le _, by omega, W0_pos⟩
  · have : i = 1 := by omega
    subst this
    rw [show uSp 1 = (0, false, 0) from rfl, show uSp (1 + 1) = (2, false, 0) from rfl,
      normal0_f (by omega) W0_pos, normal0_f (by omega) W0_pos]

/-- Hypotheses of `lem_spaced_path.step_Q`. -/
theorem lem_spaced_path_step_Q_hyps : ∃ (τ : Stage2Normal GV) (v : GV), v ∈ τ.D0.verts :=
  ⟨normal0, (0, false, 0), by
    change ((0, false, 0) : GV) ∈ ((gp W0).part 0 n0).verts
    rw [mem_part_verts]; exact ⟨le_rfl, Nat.zero_le _, W0_pos⟩⟩

/-- Hypotheses of `lem_spaced_path.step_arcs`. -/
theorem lem_spaced_path_step_arcs_hyps : ∃ (τ : Stage2Normal GV) (j : ℕ), j < τ.ℓ' :=
  ⟨normal0, 0, lt_of_lt_of_le (by norm_num) four_le_n0⟩

/-- Hypotheses of `lem_spaced_path.step_connect` (`j = 0`, `j' = 2`, `a = (1,-,0)`, `b = (1,+,0)`). -/
theorem lem_spaced_path_step_connect_hyps :
    ∃ (τ : Stage2Normal GV) (j j' : ℕ) (a b : GV), j + 2 ≤ j' ∧ j' ≤ τ.ℓ' ∧
      a ∈ τ.nf.A (j + 1) ∧ b ∈ τ.nf.B (j' - 1) :=
  ⟨normal0, 0, 2, (1, false, 0), (1, true, 0), le_rfl, le_trans (by norm_num) four_le_n0,
    by simp [show normal0.nf = gp W0 from rfl, W0_pos],
    by simp [show normal0.nf = gp W0 from rfl, W0_pos]⟩

namespace S2a
/-- The paths `Q₁ = (0,-,0) → (0,+,0)` and `Q₂ = (2,-,0) → (2,+,0)`. -/
def qSp (i : ℕ) : List GV := [(2 * (i - 1), false, 0), (2 * (i - 1), true, 0)]
end S2a

/-- Hypotheses of `lem_spaced_path.step_concat` (`t = 2`; the connecting path `(1,-,0) → (1,+,0)` and
the joining arcs `(0,+,0) → (1,-,0)`, `(1,+,0) → (2,-,0)`). -/
theorem lem_spaced_path_step_concat_hyps :
    ∃ (τ : Stage2Normal GV) (t : ℕ) (u : ℕ → GV) (Qs Cs : ℕ → List GV), 1 ≤ t ∧
      (∀ i, 1 ≤ i → i ≤ t → u i ∈ τ.D0.verts) ∧
      (∀ i, 1 ≤ i → i < t → τ.f (u i) + 2 ≤ τ.f (u (i + 1))) ∧
      (∀ i, 1 ≤ i → i ≤ t → IsPath (τ.nf.S (τ.f (u i))) (Qs i) ∧
        IsXYPath (τ.nf.A (τ.f (u i))) (τ.nf.B (τ.f (u i))) (Qs i) ∧ u i ∈ Qs i) ∧
      (∀ i, 1 ≤ i → i < t → IsPath (τ.nf.part (τ.f (u i) + 1) (τ.f (u (i + 1)) - 1)) (Cs i) ∧
        ∃ x a b y : GV, EndsAt (Qs i) x ∧ StartsAt (Cs i) a ∧ EndsAt (Cs i) b ∧
          StartsAt (Qs (i + 1)) y ∧ [x, a] ∈ τ.nf.P (τ.f (u i)) ∧
          [b, y] ∈ τ.nf.P (τ.f (u (i + 1)) - 1)) := by
  have hn := four_le_n0
  have hf : ∀ i, 1 ≤ i → i ≤ 2 → normal0.f (uSp i) = 2 * (i - 1) := fun i h1 h2 => by
    rw [uSp, normal0_f (by omega) W0_pos]
  have hnf : normal0.nf = gp W0 := rfl
  refine ⟨normal0, 2, uSp, qSp, fun _ => [(1, false, 0), (1, true, 0)], by norm_num,
    fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · change uSp i ∈ ((gp W0).part 0 n0).verts
    rw [uSp, mem_part_verts]; exact ⟨Nat.zero_le _, by omega, W0_pos⟩
  · have : i = 1 := by omega
    subst this
    have e1 : normal0.f (uSp 1) = 0 := hf 1 le_rfl (by norm_num)
    have e2 : normal0.f (uSp (1 + 1)) = 2 := hf 2 (by norm_num) le_rfl
    rw [e1, e2]
  · rw [hf i h1 h2, hnf]
    refine ⟨isPath_pair.2 ?_, ⟨⟨_, ?_, rfl⟩, _, ?_, rfl⟩, List.mem_cons_self⟩
    · rw [gp_S, mem_gS_arcs, mem_gA, mem_gB]; exact ⟨⟨rfl, rfl, W0_pos⟩, rfl, rfl, W0_pos⟩
    · rw [gp_A, mem_gA]; exact ⟨rfl, rfl, W0_pos⟩
    · rw [gp_B, mem_gB]; exact ⟨rfl, rfl, W0_pos⟩
  · have : i = 1 := by omega
    subst this
    have e1 : normal0.f (uSp 1) = 0 := hf 1 le_rfl (by norm_num)
    have e2 : normal0.f (uSp (1 + 1)) = 2 := hf 2 (by norm_num) le_rfl
    rw [e1, e2, hnf]
    refine ⟨isPath_pair.2 ?_, (0, true, 0), (1, false, 0), (1, true, 0), (2, false, 0), rfl, rfl, rfl,
      rfl, mem_gP.2 ⟨0, W0_pos, rfl⟩, mem_gP.2 ⟨0, W0_pos, rfl⟩⟩
    rw [mem_part_arcs']; simp [W0_pos]

/-! ### `lem:close-rows` -/

namespace S2a
theorem seven_le_ℓ' : 6 + 1 ≤ rows0.ℓ' := by rw [rows0_ℓ']; have := twenty_le_n0; omega
end S2a

/-- Hypotheses of `lem_close_rows`: `I = [5, 6]`, `𝓡'` = the rows `0, 1, 2`, which avoid `D₀[I]`
(case (a)). -/
theorem lem_close_rows_hyps :
    ∃ (τ : Stage2Rows GV) (y₁ y₂ : ℕ) (R' : Finset (List GV)), 1 ≤ y₁ ∧ y₂ + 1 ≤ τ.ℓ' ∧
      y₁ + τ.ℓ = y₂ + 1 ∧ R' ⊆ τ.R ∧ R'.card = τ.w0 ∧
      ((∀ Q ∈ R', ∀ v ∈ Q, v ∉ (τ.nf.part y₁ y₂).verts) ∨
        (∀ Q ∈ R', ∃ z ∈ τ.nf.B y₂, z ∈ Q ∧
          ∀ x ∈ densSuffixFrom Q z, x ∈ (τ.nf.part y₁ y₂).verts → x = z)) :=
  ⟨rows0, 5, 6, rows n0 3, by norm_num, seven_le_ℓ', rfl, rows_mono three_le_r0, card_rows n0 3,
    Or.inl rows0_caseA⟩

/-- Hypotheses of `lem_close_rows.step_X1`. -/
theorem lem_close_rows_step_X1_hyps :
    ∃ (τ : Stage2Rows GV) (y₁ y₂ : ℕ) (R' : Finset (List GV)), 1 ≤ y₁ ∧ y₂ + 1 ≤ τ.ℓ' ∧
      y₁ + τ.ℓ = y₂ + 1 ∧ R' ⊆ τ.R ∧ R'.card = τ.w0 :=
  ⟨rows0, 5, 6, rows n0 3, by norm_num, seven_le_ℓ', rfl, rows_mono three_le_r0, card_rows n0 3⟩

/-- Hypotheses of `lem_close_rows.step_X2` (case (a)). -/
theorem lem_close_rows_step_X2_hyps :
    ∃ (τ : Stage2Rows GV) (y₁ y₂ : ℕ) (R' : Finset (List GV)), 1 ≤ y₁ ∧ y₂ + 1 ≤ τ.ℓ' ∧
      y₁ + τ.ℓ = y₂ + 1 ∧ R' ⊆ τ.R ∧ R'.card = τ.w0 ∧ τ.CloseRowsCaseA y₁ y₂ R' :=
  ⟨rows0, 5, 6, rows n0 3, by norm_num, seven_le_ℓ', rfl, rows_mono three_le_r0, card_rows n0 3,
    rows0_caseA⟩

/-- Hypotheses of `lem_close_rows.step_params`. -/
theorem lem_close_rows_step_params_hyps :
    ∃ (τ : Stage2Rows GV) (y₁ y₂ : ℕ), 1 ≤ y₁ ∧ y₂ + 1 ≤ τ.ℓ' ∧ y₁ + τ.ℓ = y₂ + 1 :=
  ⟨rows0, 5, 6, by norm_num, seven_le_ℓ', rfl⟩

namespace S2a
/-- The hypotheses of `lem_close_rows.step_walks`, `.step_visits`, `.step_congestion`: the auxiliary
linkages `𝓧₁` (lanes `j < 3` from `(0,-,j)` to `(5,-,j)`) and `𝓧₂` (lanes `j < 3` from `(6,+,j)` to
`(n₀,+,j)`), and the family of return walks `X₂(R)·R·X₁(R)` (case (a)). -/
theorem close_rows_walks_hyps :
    ∃ (τ : Stage2Rows GV) (y₁ y₂ : ℕ) (R' X₁ W : Finset (List GV)), 1 ≤ y₁ ∧ y₂ + 1 ≤ τ.ℓ' ∧
      y₁ + τ.ℓ = y₂ + 1 ∧ R' ⊆ τ.R ∧ R'.card = τ.w0 ∧ τ.IsAuxX1 y₁ y₂ R' X₁ ∧
      τ.IsReturnWalkFamily y₁ y₂ R' X₁ W :=
  ⟨rows0, 5, 6, rows n0 3, X1, (rows n0 3).image (closeRowsWalkA X1 X2), by norm_num, seven_le_ℓ',
    rfl, rows_mono three_le_r0, card_rows n0 3, rows0_isAuxX1,
    Or.inl ⟨X2, rows0_caseA, rows0_isAuxX2, rfl⟩⟩
end S2a

/-- Hypotheses of `lem_close_rows.step_walks`. -/
theorem lem_close_rows_step_walks_hyps :
    ∃ (τ : Stage2Rows GV) (y₁ y₂ : ℕ) (R' X₁ W : Finset (List GV)), 1 ≤ y₁ ∧ y₂ + 1 ≤ τ.ℓ' ∧
      y₁ + τ.ℓ = y₂ + 1 ∧ R' ⊆ τ.R ∧ R'.card = τ.w0 ∧ τ.IsAuxX1 y₁ y₂ R' X₁ ∧
      τ.IsReturnWalkFamily y₁ y₂ R' X₁ W := close_rows_walks_hyps
/-- Hypotheses of `lem_close_rows.step_visits`. -/
theorem lem_close_rows_step_visits_hyps :
    ∃ (τ : Stage2Rows GV) (y₁ y₂ : ℕ) (R' X₁ W : Finset (List GV)), 1 ≤ y₁ ∧ y₂ + 1 ≤ τ.ℓ' ∧
      y₁ + τ.ℓ = y₂ + 1 ∧ R' ⊆ τ.R ∧ R'.card = τ.w0 ∧ τ.IsAuxX1 y₁ y₂ R' X₁ ∧
      τ.IsReturnWalkFamily y₁ y₂ R' X₁ W := close_rows_walks_hyps
/-- Hypotheses of `lem_close_rows.step_congestion`. -/
theorem lem_close_rows_step_congestion_hyps :
    ∃ (τ : Stage2Rows GV) (y₁ y₂ : ℕ) (R' X₁ W : Finset (List GV)), 1 ≤ y₁ ∧ y₂ + 1 ≤ τ.ℓ' ∧
      y₁ + τ.ℓ = y₂ + 1 ∧ R' ⊆ τ.R ∧ R'.card = τ.w0 ∧ τ.IsAuxX1 y₁ y₂ R' X₁ ∧
      τ.IsReturnWalkFamily y₁ y₂ R' X₁ W := close_rows_walks_hyps

/-- Hypotheses of `lem_close_rows.step_apply`: three walks of `Γ` from `(6,+,j)` along lane `j` to
`(n₀,+,j)`, along the row `j` to `(0,-,j)`, by the cluster arc to `(0,+,j+3)`, and along lane `j+3`
to `(5,-,j+3)` (`j < 3`); they have congestion at most `1` and visit `D₀[5,6]` only at their ends. -/
theorem lem_close_rows_step_apply_hyps :
    ∃ (τ : Stage2Rows GV) (y₁ y₂ : ℕ) (W : Finset (List GV)), 1 ≤ y₁ ∧ y₂ + 1 ≤ τ.ℓ' ∧
      y₁ + τ.ℓ = y₂ + 1 ∧ W.card = τ.w0 ∧ (∀ Q ∈ W, IsWalk τ.Gamma Q) ∧
      (∀ Q ∈ W, ∃ b ∈ τ.nf.B y₂, StartsAt Q b) ∧ Set.InjOn List.head? (W : Set (List GV)) ∧
      (∀ Q ∈ W, ∃ a ∈ τ.nf.A y₁, EndsAt Q a) ∧ Set.InjOn List.getLast? (W : Set (List GV)) ∧
      CongestionAtMost W 2 ∧ (∀ Q ∈ W, VisitsOnlyAtEnds Q (τ.nf.part y₁ y₂).verts) := by
  have hW : 6 ≤ W0 := le_trans six_le_r0 r0_le_W0
  refine ⟨rows0, 5, 6, retWalks, by norm_num, seven_le_ℓ', rfl, card_retWalks,
    fun Q hQ => ?_, fun Q hQ => ?_, fun Q hQ Q' hQ' h => ?_, fun Q hQ => ?_,
    fun Q hQ Q' hQ' h => ?_, retWalks_congestion, fun Q hQ => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_retWalks.1 hQ; exact retWalk_isWalk hj
  · obtain ⟨j, hj, rfl⟩ := mem_retWalks.1 hQ
    exact ⟨_, by simp [show rows0.nf = gp W0 from rfl]; omega, retWalk_startsAt j⟩
  · obtain ⟨j, hj, rfl⟩ := mem_retWalks.1 hQ
    obtain ⟨j', hj', rfl⟩ := mem_retWalks.1 hQ'
    have h' := (retWalk_startsAt j).symm.trans (h.trans (retWalk_startsAt j'))
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    rw [h'.2.2]
  · obtain ⟨j, hj, rfl⟩ := mem_retWalks.1 hQ
    exact ⟨_, by simp [show rows0.nf = gp W0 from rfl]; omega, retWalk_endsAt j⟩
  · obtain ⟨j, hj, rfl⟩ := mem_retWalks.1 hQ
    obtain ⟨j', hj', rfl⟩ := mem_retWalks.1 hQ'
    have h' := (retWalk_endsAt j).symm.trans (h.trans (retWalk_endsAt j'))
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    rw [show j = j' by omega]
  · obtain ⟨j, hj, rfl⟩ := mem_retWalks.1 hQ; exact retWalk_visits j

/-! ### Slices and cuts -/

/-- Hypotheses of `def_slice.no_condition`: `Bef(T₄)` and `Bef(T₃)` differ only on the cluster
`S₃ = S_{m+1}` for `m = 2`. -/
theorem def_slice_no_condition_hyps :
    ∃ (τ : Stage2Rows GV) (m : ℤ) (Ω Ω' : Finset (GV × Bool)),
      ∀ i, i ≤ τ.ℓ' → (i : ℤ) ≠ m + 1 → (i : ℤ) ≠ m + 2 →
        ∀ v ∈ (τ.nf.S i).verts, (v ∈ τ.Bef Ω ↔ v ∈ τ.Bef Ω') := by
  refine ⟨rows0, 2, T W0 n0 4, T W0 n0 3, fun i hi h1 _ v hv => ?_⟩
  obtain ⟨a, s, j⟩ := v
  have hv' := hv
  simp only [show rows0.nf = gp W0 from rfl, gp_S, mem_gS_verts] at hv'
  obtain ⟨rfl, hj⟩ := hv'
  rw [rows0_mem_bef_T, rows0_mem_bef_T]
  simp only
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩
  · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩

/-- Hypotheses of `fig_stage2_slice.caption`: the closed set `V(S₀) × {-,+} ∪ A(S₁) × {-}`, whose
`Bef` is `V(S₀)`, with `j = 0`. -/
theorem fig_stage2_slice_caption_hyps :
    ∃ (τ : Stage2Rows GV) (Ω : Finset (GV × Bool)) (j : ℕ), τ.Closed Ω ∧ j < τ.ℓ' ∧
      (τ.nf.S j).verts ⊆ τ.Bef Ω ∧ Disjoint (τ.nf.S (j + 1)).verts (τ.Bef Ω) := by
  refine ⟨rows0, slOmega, 0, slOmega_closed, lt_of_lt_of_le (by norm_num) four_le_n0,
    fun v hv => rows0_bef_slOmega.2 hv, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv hv'
  rw [rows0_bef_slOmega] at hv'
  obtain ⟨a, s, j⟩ := v
  simp only [show rows0.nf = gp W0 from rfl, gp_S, mem_gS_verts] at hv hv'
  omega

/-- Hypotheses of `lem_locate_cut`: the cut `T₁` fails (S1) at `2r+1` (it meets the `2r+1` clusters
`S₁, …, S_{2r+1}`). -/
theorem lem_locate_cut_hyps :
    ∃ (τ : Stage2Rows GV) (m : ℤ) (Ω : Finset (GV × Bool)), τ.Cut Ω ∧ ¬ τ.S1 Ω (m + 1) := by
  have hroom := r0_room
  refine ⟨rows0, ((2 * r0 : ℕ) : ℤ), T W0 n0 1, rows0_cut_T (by norm_num) (by omega), ?_⟩
  rw [show ((2 * r0 : ℕ) : ℤ) + 1 = ((2 * r0 + 1 : ℕ) : ℤ) by push_cast; ring,
    rows0_S1_T (M := 2 * r0 + 1) (by omega)]
  omega

/-- `lem_locate_cut.step_choose` assumes a cut that has neither (S1) at `m+1` nor (S2) at `m`; this
step of a proof by contradiction cannot have its hypotheses met jointly if `lem:locate-cut` holds.
Its first two hypotheses (those of `lem_locate_cut`) can be met: -/
theorem lem_locate_cut_step_choose_hyps_S1 :
    ∃ (τ : Stage2Rows GV) (m : ℤ) (Ω : Finset (GV × Bool)), τ.Cut Ω ∧ ¬ τ.S1 Ω (m + 1) :=
  lem_locate_cut_hyps

/-- ... and so can its first and third hypotheses: the empty cut fails (S2) at `0` (the clusters
`S₃, …, S_ℓ'` are counted). -/
theorem lem_locate_cut_step_choose_hyps_S2 :
    ∃ (τ : Stage2Rows GV) (m : ℤ) (Ω : Finset (GV × Bool)), τ.Cut Ω ∧ ¬ τ.S2 Ω m :=
  ⟨rows0, 0, ∅, isCut_empty _ _, rows0_not_S2_empty⟩

/-- Hypotheses of `lem_locate_cut.step_route`: `U = {(2i,-,0) | i ≤ r}` and
`U' = {(2r+2+2i,-,0) | i ≤ r}`, `m = 2r - 1`. -/
theorem lem_locate_cut_step_route_hyps :
    ∃ (τ : Stage2Rows GV) (m : ℤ) (U U' : Finset GV), τ.Spaced U ∧ U.card = τ.r + 1 ∧
      (∀ x ∈ U, (τ.f x : ℤ) ≤ m + 1) ∧ τ.Spaced U' ∧ U'.card = τ.r + 1 ∧
      ∀ x ∈ U', m + 3 ≤ (τ.f x : ℤ) := by
  have hroom := r0_room
  refine ⟨rows0, 2 * (r0 : ℤ) - 1, spacedU 0, spacedU (2 * r0 + 2), spaced_spacedU (by omega), ?_,
    fun x hx => ?_, spaced_spacedU (by omega), ?_, fun x hx => ?_⟩
  · rw [card_spacedU, rows0_r]
  · have := (f_spacedU (by omega) hx).2; omega
  · rw [card_spacedU, rows0_r]
  · have := (f_spacedU (by omega) hx).1; omega

/-- `lem_locate_cut.step_contradiction` concludes `False`: it is the contradiction step of the proof of
`lem:locate-cut`, so its hypotheses cannot be met if `lem:order-at-cut` and the setting are consistent
(it says that they cannot be met). All of them except `|𝓛| = r+1` can be met (with `𝓛 = ∅`, the cut
`T₁`, `U = {(1,-,0)} ⊆ Bef(T₁)` and `U' = {(0,-,0)}` outside it), and `lem_locate_cut_step_route_hyps`
meets the hypotheses of the step that produces `𝓛`. -/
theorem lem_locate_cut_step_contradiction_hyps_partial :
    ∃ (τ : Stage2Rows GV) (Ω : Finset (GV × Bool)) (U U' : Finset GV) (L : Finset (List GV)),
      τ.Cut Ω ∧ U ⊆ τ.Bef Ω ∧ Disjoint U' (τ.Bef Ω) ∧ IsXYLinkage τ.D0 U U' L := by
  have hn := four_le_n0
  refine ⟨rows0, T W0 n0 1, {(1, false, 0)}, {(0, false, 0)}, ∅, rows0_cut_T (by norm_num) (by omega),
    ?_, ?_, isXYLinkage_empty⟩
  · intro v hv
    rw [Finset.mem_singleton] at hv; subst hv
    rw [rows0_mem_bef_T, mem_part_verts]; exact ⟨⟨le_refl _ |>.trans (Nat.zero_le _), by omega,
      W0_pos⟩, le_rfl⟩
  · rw [Finset.disjoint_singleton_left, rows0_mem_bef_T]
    simp

/-- `lem_locate_cut.step_choose` without its hypothesis `τ.Cut Ω`: the remaining two hypotheses hold
together for the prefix set `Pre (2r+2)` (both copies of the vertices of `S₀, …, S_{2r+1}`) at
`m = 2r`, which is not a cut. So the only source of joint unsatisfiability is the cut hypothesis,
as intended by the proof by contradiction of `lem:locate-cut`. -/
theorem lem_locate_cut_step_choose_hyps_noCut :
    ∃ (τ : Stage2Rows GV) (m : ℤ) (Ω : Finset (GV × Bool)), ¬ τ.S1 Ω (m + 1) ∧ ¬ τ.S2 Ω m :=
  ⟨rows0, ((2 * r0 : ℕ) : ℤ), Pre (2 * r0 + 2), rows0_not_S1_Pre, rows0_not_S2_Pre⟩

/-- `lem_locate_cut.step_contradiction` without its hypothesis `τ.Cut Ω`: the remaining hypotheses
hold together for `Ω = Pre 1` (both copies of `V(S₀)`), the `r+1` lanes `j ≤ r` from `(0,-,j)` to
`(1,-,j)`, `U` their starts and `U'` their ends. -/
theorem lem_locate_cut_step_contradiction_hyps_noCut :
    ∃ (τ : Stage2Rows GV) (Ω : Finset (GV × Bool)) (U U' : Finset GV) (L : Finset (List GV)),
      U ⊆ τ.Bef Ω ∧ Disjoint U' (τ.Bef Ω) ∧ IsXYLinkage τ.D0 U U' L ∧ L.card = τ.r + 1 := by
  have hroom := r0_room
  have hW : r0 + 1 ≤ W0 := by have := two_r0_lt_W0; omega
  have hL : IsLinkage (D0 W0 n0) (segFam (r0 + 1) 0 3) :=
    isLinkage_segFam (kk := n0) hW (by norm_num) le_rfl (by omega)
  refine ⟨rows0, Pre 1, starts (segFam (r0 + 1) 0 3), ends (segFam (r0 + 1) 0 3), segFam (r0 + 1) 0 3,
    fun v hv => ?_, ?_, IsLinkage.isXYLinkage_starts_ends hL, by rw [card_segFam (by norm_num), rows0_r]⟩
  · obtain ⟨j, hj, rfl⟩ := (starts_segFam (by norm_num)).1 hv
    rw [rows0_mem_bef_Pre, pos_mem_part_verts]
    exact ⟨⟨Nat.zero_le _, by omega, by omega⟩, by simp [pos]⟩
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨j, hj, rfl⟩ := (ends_segFam (by norm_num)).1 hv
    rw [rows0_mem_bef_Pre] at hv'
    simp [pos] at hv'

/-! ### `lem:slice-or-cycle` -/

/-- Hypotheses of `lem_slice_or_cycle` (`d = 1`, `J₀ = [2r, 2r+s-1]`, `J₁ = [2r+s, 2r+2s-1]`). -/
theorem lem_slice_or_cycle_hyps :
    ∃ (τ : Stage2Cuts GV) (d : ℕ) (q : ℕ → ℕ),
      (∀ t, t ≤ d → 2 * τ.r ≤ q t ∧ q t + τ.s ≤ τ.ℓ') ∧ (∀ t, t < d → q t + τ.s ≤ q (t + 1)) := by
  have hroom := r0_room
  refine ⟨cuts0, 1, fun t => 2 * r0 + t * (4 * r0 + 6), fun t ht => ?_, fun t ht => ?_⟩
  · rw [cuts0_r, cuts0_s, cuts0_ℓ']
    interval_cases t <;> dsimp only <;> omega
  · rw [cuts0_s]
    have : t = 0 := by omega
    subst this; dsimp only; omega

/-- Hypotheses of `lem_slice_or_cycle.step_single` (`q = 2r`). -/
theorem lem_slice_or_cycle_step_single_hyps :
    ∃ (τ : Stage2Cuts GV) (q : ℕ), 2 * τ.r ≤ q ∧ q + τ.s ≤ τ.ℓ' := by
  have hroom := r0_room
  exact ⟨cuts0, 2 * r0, by rw [cuts0_r], by rw [cuts0_s, cuts0_ℓ']; omega⟩

/-- Hypotheses of `lem_slice_or_cycle.step_ends` (`q' = 2r`). -/
theorem lem_slice_or_cycle_step_ends_hyps : ∃ (τ : Stage2Cuts GV) (q' : ℤ), 2 * (τ.r : ℤ) ≤ q' :=
  ⟨cuts0, 2 * (r0 : ℤ), by rw [cuts0_r]⟩

namespace S2a
/-- `Ω₁ = T₄` fails (S1) at every `q' ∈ [2r+4, ℓ']`, so the first cut of the chain failing (S1) there
is `Ω₁`. -/
theorem cuts0_firstFailS1_of {M : ℕ} (h1 : 2 * r0 + 4 ≤ M) (h2 : M ≤ n0) :
    cuts0.firstFailS1 (M : ℤ) = 1 := by
  refine cuts0_firstFailS1 ?_
  change ¬ rows0.S1 (T W0 n0 4) (M : ℤ)
  rw [rows0_S1_T h2]; omega
end S2a

/-- Hypotheses of `lem_slice_or_cycle.step_case1`: for `q = 2r`, the first cut failing (S1) at
`q' = q+s-3 = 6r+3` is `Ω₁ = T₄`, and `T₄` has (S1) at `q = 2r`. -/
theorem lem_slice_or_cycle_step_case1_hyps :
    ∃ (τ : Stage2Cuts GV) (q : ℕ), 2 * τ.r ≤ q ∧ q + τ.s ≤ τ.ℓ' ∧
      τ.S1 (τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3))) q := by
  have hroom := r0_room
  have hr3 := three_le_r0
  refine ⟨cuts0, 2 * r0, by rw [cuts0_r], by rw [cuts0_s, cuts0_ℓ']; omega, ?_⟩
  rw [cuts0_s, show ((2 * r0 : ℕ) : ℤ) + ((4 * r0 + 6 : ℕ) : ℤ) - 3 = ((6 * r0 + 3 : ℕ) : ℤ) by
    push_cast; ring, cuts0_firstFailS1_of (M := 6 * r0 + 3) (by omega) (by omega)]
  change rows0.S1 (T W0 n0 4) ((2 * r0 : ℕ) : ℤ)
  rw [rows0_S1_T (M := 2 * r0) (by omega)]; omega

/-- Hypotheses of `lem_slice_or_cycle.step_case2_Y`: for `q = 2r+4`, the first cut failing (S1) at
`q' = 6r+7` is `T₄`, which fails (S1) at `q` too. -/
theorem lem_slice_or_cycle_step_case2_Y_hyps :
    ∃ (τ : Stage2Cuts GV) (q : ℕ), 2 * τ.r ≤ q ∧ q + τ.s ≤ τ.ℓ' ∧
      ¬ τ.S1 (τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3))) q := by
  have hroom := r0_room
  have hr3 := three_le_r0
  refine ⟨cuts0, 2 * r0 + 4, by rw [cuts0_r]; omega, by rw [cuts0_s, cuts0_ℓ']; omega, ?_⟩
  rw [cuts0_s, show ((2 * r0 + 4 : ℕ) : ℤ) + ((4 * r0 + 6 : ℕ) : ℤ) - 3 = ((6 * r0 + 7 : ℕ) : ℤ) by
    push_cast; ring, cuts0_firstFailS1_of (M := 6 * r0 + 7) (by omega) (by omega)]
  change ¬ rows0.S1 (T W0 n0 4) ((2 * r0 + 4 : ℕ) : ℤ)
  rw [rows0_S1_T (M := 2 * r0 + 4) (by omega)]; omega

/-- Hypotheses of `lem_slice_or_cycle.step_splice_def` (`Ω = T₄ ⊆ Ω' = T₁`, `m = 2`). -/
theorem lem_slice_or_cycle_step_splice_def_hyps :
    ∃ (_τ : Stage2Rows GV) (Ω Ω' : Finset (GV × Bool)) (_m : ℕ), Ω ⊆ Ω' :=
  ⟨rows0, T W0 n0 4, T W0 n0 1, 2, T_anti (by norm_num)⟩

/-- Hypotheses of `lem_slice_or_cycle.step_splice_closed.union_inter` (the closed sets `T₄`, `T₁`). -/
theorem lem_slice_or_cycle_step_splice_closed_union_inter_hyps :
    ∃ (R : Finset (List GV)) (G : Digraph GV) (Ω Ω' : Finset (GV × Bool)),
      IsClosedSet R G Ω ∧ IsClosedSet R G Ω' :=
  ⟨rows n0 r0, D0 W0 n0, T W0 n0 4, T W0 n0 1, rows0_closed_T' 4, rows0_closed_T' 1⟩

/-- Hypotheses of `lem_slice_or_cycle.step_splice_closed`. -/
theorem lem_slice_or_cycle_step_splice_closed_hyps :
    ∃ (τ : Stage2Rows GV) (Ω Ω' : Finset (GV × Bool)) (_m : ℕ), τ.Closed Ω ∧ τ.Closed Ω' :=
  ⟨rows0, T W0 n0 4, T W0 n0 1, 2, rows0_closed_T' 4, rows0_closed_T' 1⟩

/-- Hypotheses of `lem_slice_or_cycle.step_splice_X` (the cuts `T₄ ⊆ T₁`). -/
theorem lem_slice_or_cycle_step_splice_X_hyps :
    ∃ (τ : Stage2Rows GV) (Ω Ω' : Finset (GV × Bool)) (_m : ℕ), τ.Cut Ω ∧ τ.Cut Ω' ∧ Ω ⊆ Ω' := by
  have hn := four_le_n0
  exact ⟨rows0, T W0 n0 4, T W0 n0 1, 2, rows0_cut_T (by norm_num) hn,
    rows0_cut_T (by norm_num) (by omega), T_anti (by norm_num)⟩

/-- Hypotheses of `lem_slice_or_cycle.step_splice_slice.agree`. -/
theorem lem_slice_or_cycle_step_splice_slice_agree_hyps :
    ∃ (_τ : Stage2Rows GV) (Ω Ω' : Finset (GV × Bool)) (_m : ℕ), Ω ⊆ Ω' :=
  lem_slice_or_cycle_step_splice_def_hyps

/-- Hypotheses of `lem_slice_or_cycle.step_splice_slice`: `Ω = T₄`, `Ω' = T₁`, `m = 2` (the splice is
`T₃`), `q' = 2r`, `q = 2`. -/
theorem lem_slice_or_cycle_step_splice_slice_hyps :
    ∃ (τ : Stage2Rows GV) (Ω Ω' : Finset (GV × Bool)) (m : ℕ) (q q' : ℤ),
      Ω ⊆ Ω' ∧ τ.Closed (τ.splice Ω Ω' m) ∧ (τ.Xs (τ.splice Ω Ω' m)).card ≤ 2 * τ.r ∧
      τ.S1 Ω q' ∧ (m : ℤ) ≤ q' ∧ τ.S2 Ω' (q - 1) ∧ q - 1 ≤ (m : ℤ) := by
  have hroom := r0_room
  have hr3 := three_le_r0
  refine ⟨rows0, T W0 n0 4, T W0 n0 1, 2, 2, ((2 * r0 : ℕ) : ℤ), T_anti (by norm_num), ?_, ?_, ?_,
    by push_cast; omega, rows0_S2_T (by norm_num), by norm_num⟩
  · rw [rows0_splice_T]; exact rows0_closed_T' 3
  · rw [rows0_splice_T, rows0_xs_T]; simp
  · rw [rows0_S1_T (M := 2 * r0) (by omega)]; omega

/-- Hypotheses of `lem_slice_or_cycle.step_segment` (the cuts `T₄ ⊆ T₁` and the row `0`). -/
theorem lem_slice_or_cycle_step_segment_hyps :
    ∃ (τ : Stage2Rows GV) (Ω Ω' : Finset (GV × Bool)) (Q : List GV), τ.Cut Ω ∧ τ.Cut Ω' ∧
      Ω ⊆ Ω' ∧ Q ∈ τ.R := by
  have hn := four_le_n0
  exact ⟨rows0, T W0 n0 4, T W0 n0 1, row n0 0, rows0_cut_T (by norm_num) hn,
    rows0_cut_T (by norm_num) (by omega), T_anti (by norm_num),
    mem_rows.2 ⟨0, lt_of_lt_of_le (by norm_num) three_le_r0, rfl⟩⟩

namespace S2a
theorem row0_mem_R : row n0 0 ∈ cuts0.R := mem_rows.2 ⟨0, lt_of_lt_of_le (by norm_num) three_le_r0, rfl⟩

theorem cuts0_Ω1 : cuts0.Ω 1 = T W0 n0 4 := rfl

theorem cuts0_Ω2 : cuts0.Ω 2 = T W0 n0 1 := rfl

/-- The transition `(2,+,0)^+`, `(3,-,0)^-` of the row `0` (positions `5`, `6` of `seq(R)`) lies in
`Δ = Ω₂ ∖ Ω₁ = T₁ ∖ T₄`. -/
theorem transition_mem :
    (auxSeq (row n0 0))[5]? = some (auxPos (2, true, 0)) ∧
      (auxSeq (row n0 0))[5 + 1]? = some (auxNeg (3, false, 0)) ∧
      auxPos ((2, true, 0) : GV) ∈ cuts0.Ω 2 \ cuts0.Ω (2 - 1) ∧
      auxNeg ((3, false, 0) : GV) ∈ cuts0.Ω 2 \ cuts0.Ω (2 - 1) := by
  have hn := four_le_n0
  have hW := W0_pos
  refine ⟨by rw [auxSeq_row]; rfl, by rw [auxSeq_row]; rfl, ?_, ?_⟩ <;>
    rw [show (2 - 1 : ℕ) = 1 from rfl, cuts0_Ω1, cuts0_Ω2, Finset.mem_sdiff, mem_T', mem_T'] <;>
    omega
end S2a

/-- Hypotheses of `lem_slice_or_cycle.step_arc_in_D0` (`i = 2`, the row `0`, `k = 5`). -/
theorem lem_slice_or_cycle_step_arc_in_D0_hyps :
    ∃ (τ : Stage2Cuts GV) (i : ℕ) (Q : List GV) (k : ℕ) (u v : GV), 1 ≤ i ∧ i ≤ τ.M ∧ Q ∈ τ.R ∧
      (auxSeq Q)[k]? = some (auxPos u) ∧ (auxSeq Q)[k + 1]? = some (auxNeg v) ∧
      auxPos u ∈ τ.Ω i \ τ.Ω (i - 1) ∧ auxNeg v ∈ τ.Ω i \ τ.Ω (i - 1) :=
  ⟨cuts0, 2, row n0 0, 5, (2, true, 0), (3, false, 0), by norm_num, by decide, row0_mem_R,
    transition_mem⟩

/-- Hypotheses of `lem_slice_or_cycle.step_high_suffix`: the entries of `seq(R)` of the row `0` in
`Δ = T₁ ∖ T₄` are those at the positions `[2, 10)`; the entry `(3,+,0)^+` at position `9` is high for
`m = 2`. -/
theorem lem_slice_or_cycle_step_high_suffix_hyps :
    ∃ (τ : Stage2Cuts GV) (i m : ℕ) (Q : List GV) (a b k k' : ℕ) (x x' : GV × Bool),
      1 ≤ i ∧ i ≤ τ.M ∧ Q ∈ τ.R ∧
      (∀ (k : ℕ) (x : GV × Bool), (auxSeq Q)[k]? = some x →
        (x ∈ τ.Ω i \ τ.Ω (i - 1) ↔ a ≤ k ∧ k < b)) ∧
      (auxSeq Q)[k]? = some x ∧ (auxSeq Q)[k']? = some x' ∧ a ≤ k ∧ k ≤ k' ∧ k' < b ∧
      x ∈ τ.highCopies m := by
  have hn := four_le_n0
  have hW := W0_pos
  refine ⟨cuts0, 2, 2, row n0 0, 2, 10, 9, 9, ((3, true, 0), true), ((3, true, 0), true),
    by norm_num, by decide, row0_mem_R, fun k x hk => ?_, by rw [auxSeq_row]; rfl,
    by rw [auxSeq_row]; rfl, by norm_num, le_rfl, by norm_num, ?_⟩
  · rw [show (2 - 1 : ℕ) = 1 from rfl, cuts0_Ω1, cuts0_Ω2]
    have hlt := (List.getElem?_eq_some_iff.1 hk).1
    rw [auxSeq_row] at hk hlt
    simp only [List.length_cons, List.length_nil] at hlt
    interval_cases k <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hk <;> subst hk <;> simp [mem_T'] <;> omega
  · change ((3, true, 0), true) ∈ rows0.highCopies 2
    rw [rows0_highCopies, mem_T']; omega

/-- Hypotheses of `lem_slice_or_cycle.step_nonsimple`: the splice of `Ω₁ = T₄` and `Ω₂ = T₁` at
`m = 2` is `T₃`, at which no row is simple. -/
theorem lem_slice_or_cycle_step_nonsimple_hyps :
    ∃ (τ : Stage2Cuts GV) (i m : ℕ) (Q : List GV), 1 ≤ i ∧ i ≤ τ.M ∧ Q ∈ τ.R ∧
      ¬ IsSimpleAt Q (τ.splice (τ.Ω (i - 1)) (τ.Ω i) m) := by
  refine ⟨cuts0, 2, 2, row n0 0, by norm_num, by decide, row0_mem_R, ?_⟩
  change ¬ IsSimpleAt (row n0 0) (rows0.splice (T W0 n0 4) (T W0 n0 1) 2)
  rw [rows0_splice_T]
  exact row_not_simple_T3 W0_pos

namespace S2a
theorem part_one_two_sub_bef : (cuts0.nf.part 1 2).verts ⊆ cuts0.Bef (cuts0.Ω 2) := by
  have hn := four_le_n0
  intro v hv
  change v ∈ ((gp W0).part 1 2).verts at hv
  change v ∈ rows0.Bef (T W0 n0 1)
  obtain ⟨a, s, j⟩ := v
  rw [mem_part_verts] at hv
  rw [rows0_mem_bef_T, mem_part_verts]
  exact ⟨⟨Nat.zero_le _, by omega, hv.2.2⟩, hv.1⟩
end S2a

/-- Hypotheses of `lem_slice_or_cycle.step_close.meet` (`i = 2`, `m = 2`, `Y = [1, 2]`, the row `0`
and its transition at positions `5`, `6`). -/
theorem lem_slice_or_cycle_step_close_meet_hyps :
    ∃ (τ : Stage2Cuts GV) (i m y₁ : ℕ) (Q : List GV) (k : ℕ) (u v : GV), 1 ≤ i ∧ i ≤ τ.M ∧
      y₁ + τ.ℓ = m + 1 ∧ (τ.nf.part y₁ m).verts ⊆ τ.Bef (τ.Ω i) ∧ Q ∈ τ.R ∧
      (auxSeq Q)[k]? = some (auxPos u) ∧ (auxSeq Q)[k + 1]? = some (auxNeg v) ∧
      auxPos u ∈ τ.Ω i \ τ.Ω (i - 1) ∧ auxNeg v ∈ τ.Ω i \ τ.Ω (i - 1) ∧
      auxPos u ∉ τ.highCopies m ∧ auxNeg v ∈ τ.highCopies m := by
  have hn := four_le_n0
  obtain ⟨h1, h2, h3, h4⟩ := transition_mem
  refine ⟨cuts0, 2, 2, 1, row n0 0, 5, (2, true, 0), (3, false, 0), by norm_num, by decide, rfl,
    part_one_two_sub_bef, row0_mem_R, h1, h2, h3, h4, ?_, ?_⟩
  · change ((2, true, 0), true) ∉ rows0.highCopies 2
    rw [rows0_highCopies, mem_T']; omega
  · change ((3, false, 0), false) ∈ rows0.highCopies 2
    rw [rows0_highCopies, mem_T']; exact ⟨by omega, W0_pos, le_rfl⟩

/-- Hypotheses of `fig_stage2_splice.caption_arc` (`i = 2`, `m = 2`, the row `0` and its transition
`(2,+,0)^+`, `(3,-,0)^-` at positions `5`, `6`, as for `lem_slice_or_cycle.step_close.meet`). -/
theorem fig_stage2_splice_caption_arc_hyps :
    ∃ (τ : Stage2Cuts GV) (i m : ℕ) (Q : List GV) (k : ℕ) (u v : GV), 1 ≤ i ∧ i ≤ τ.M ∧ Q ∈ τ.R ∧
      (auxSeq Q)[k]? = some (auxPos u) ∧ (auxSeq Q)[k + 1]? = some (auxNeg v) ∧
      auxPos u ∈ τ.Ω i \ τ.Ω (i - 1) ∧ auxNeg v ∈ τ.Ω i \ τ.Ω (i - 1) ∧
      auxPos u ∉ τ.highCopies m ∧ auxNeg v ∈ τ.highCopies m := by
  obtain ⟨τ, i, m, -, Q, k, u, v, h1, h2, -, -, h5, h6, h7, h8, h9, h10, h11⟩ :=
    lem_slice_or_cycle_step_close_meet_hyps
  exact ⟨τ, i, m, Q, k, u, v, h1, h2, h5, h6, h7, h8, h9, h10, h11⟩

/-- Hypotheses of `lem_slice_or_cycle.step_close`: all `r ≥ 3 = w₀` rows are not simple at the splice
`T₃` of `T₄` and `T₁` at `m = 2`, and `D₀[1,2] ⊆ Bef(T₁)`. -/
theorem lem_slice_or_cycle_step_close_hyps :
    ∃ (τ : Stage2Cuts GV) (i m y₁ : ℕ), 1 ≤ i ∧ i ≤ τ.M ∧ y₁ + τ.ℓ = m + 1 ∧ 1 ≤ y₁ ∧
      m + 1 ≤ τ.ℓ' ∧ (τ.nf.part y₁ m).verts ⊆ τ.Bef (τ.Ω i) ∧
      τ.w0 ≤ (τ.nonSimple (τ.splice (τ.Ω (i - 1)) (τ.Ω i) m)).card := by
  have hn := four_le_n0
  refine ⟨cuts0, 2, 2, 1, by norm_num, by decide, rfl, le_rfl, by rw [cuts0_ℓ']; omega,
    part_one_two_sub_bef, ?_⟩
  change rows0.w0 ≤ (rows0.nonSimple (rows0.splice (T W0 n0 4) (T W0 n0 1) 2)).card
  rw [rows0_splice_T, rows0_nonSimple_T3, card_rows]
  exact three_le_r0

namespace S2a
/-- The slice of the first case of the construction for `J = [2r, 2r+s-1]`: `Ω₁ = T₄`, at `m = 2r`. -/
theorem cuts0_singleSlice : cuts0.SingleSlice (2 * r0) (2 * r0) (T W0 n0 4) := by
  have hroom := r0_room
  have hr3 := three_le_r0
  have hff : cuts0.firstFailS1 (((2 * r0 : ℕ) : ℤ) + cuts0.s - 3) = 1 := by
    rw [cuts0_s, show ((2 * r0 : ℕ) : ℤ) + ((4 * r0 + 6 : ℕ) : ℤ) - 3 = ((6 * r0 + 3 : ℕ) : ℤ) by
      push_cast; ring]
    exact cuts0_firstFailS1_of (M := 6 * r0 + 3) (by omega) (by omega)
  have hS1 : rows0.S1 (T W0 n0 4) ((2 * r0 : ℕ) : ℤ) := by
    rw [rows0_S1_T (M := 2 * r0) (by omega)]; omega
  refine ⟨le_rfl, by rw [cuts0_s]; omega, ⟨rows0_closed_T' 4, ?_, hS1, rows0_S2_T ?_⟩, ?_, ?_⟩
  · change (rows0.Xs (T W0 n0 4)).card ≤ 2 * cuts0.r
    rw [rows0_xs_T]; simp
  · push_cast; omega
  · change (rows0.nonSimple (T W0 n0 4)).card < rows0.w0
    rw [rows0_nonSimple_T4, Finset.card_empty]; exact (show (0 : ℕ) < 3 by norm_num)
  · left
    rw [hff]
    exact ⟨hS1, rfl⟩
end S2a

/-- Hypotheses of `lem_slice_or_cycle.step_nesting` (`d = 0`, `q₀ = 2r`, the slice `T₄` at `2r`). -/
theorem lem_slice_or_cycle_step_nesting_hyps :
    ∃ (τ : Stage2Cuts GV) (d : ℕ) (q : ℕ → ℕ),
      (∀ t, t ≤ d → 2 * τ.r ≤ q t ∧ q t + τ.s ≤ τ.ℓ') ∧ (∀ t, t < d → q t + τ.s ≤ q (t + 1)) ∧
      (∀ t, t ≤ d → ∃ (m : ℕ) (Ω : Finset (GV × Bool)), τ.SingleSlice (q t) m Ω) := by
  have hroom := r0_room
  refine ⟨cuts0, 0, fun _ => 2 * r0, fun t _ => ⟨by rw [cuts0_r], by
    rw [cuts0_s, cuts0_ℓ']; dsimp only; omega⟩,
    fun t ht => absurd ht (Nat.not_lt_zero t), fun t _ => ⟨2 * r0, T W0 n0 4, cuts0_singleSlice⟩⟩

/-! ### Evaluations of the definitions and of the figures -/

/-- `fig:stage2-normal` on the grid of width `1` with clusters `S₀, …, S₄`: the index of a vertex is
the index of its cluster, a cluster arc keeps it, a joining arc raises it by one, and vertices of
`S₀`, `S₂`, `S₄` form a spaced set. -/
theorem fig_stage2_normal_eval :
    (∀ a ≤ 4, ∀ s : Bool, nfIndex (gp 1) 4 (a, s, 0) = a) ∧
      ((1, false, 0), (1, true, 0)) ∈ ((gp 1).part 0 4).arcs ∧
      ((1, true, 0), (2, false, 0)) ∈ ((gp 1).part 0 4).arcs ∧
      IsSpaced (gp 1) 4 {(0, false, 0), (2, true, 0), (4, false, 0)} := by
  have hf : ∀ a ≤ 4, ∀ s : Bool, nfIndex (gp 1) 4 (a, s, 0) = a := fun a ha s =>
    nfIndex_gp ha (by norm_num)
  refine ⟨hf, by rw [mem_part_arcs']; norm_num, by rw [mem_part_arcs']; norm_num,
    fun v hv => ?_, fun x hx x' hx' hne => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> rw [mem_part_verts] <;> norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl <;>
      simp only [ne_eq, not_true_eq_false] at hne <;>
      rw [hf _ (by norm_num), hf _ (by norm_num)] <;> norm_num

namespace S2a
/-- The index is a junk `0` off `V(D₀)`. -/
theorem nfIndex_junk : nfIndex (gp 1) 2 (5, false, 0) = 0 := by
  unfold nfIndex
  split_ifs with h
  · obtain ⟨i, hi, hv⟩ := h
    simp only [gp_S, mem_gS_verts] at hv
    omega
  · rfl
end S2a

/-- `fig:stage2-spaced`, top panel, on the cluster `0 → 1 → 2`, `0 → 2` of width `1`: the linkage
`{[0, 2]}` misses `v = 1`; the dashed path `Q = [0, 1, 2]` meets it after `v` at `z = 2`, and the
replacement `Q[v,z]·T[z,en(T)] = [1, 2]` gives a linkage of order `1` to `B = {2}` whose start is `v`. -/
theorem fig_stage2_spaced_top_eval :
    1 ∉ linkVerts ({[0, 2]} : Finset (List ℕ)) ∧ IsXYLinkage triS {1} {2} {[1, 2]} ∧
      starts ({[1, 2]} : Finset (List ℕ)) = {1} :=
  ⟨by decide, ⟨isLinkage_singleton (isPath_pair.2 (by decide)), fun Q hQ => by
    rw [Finset.mem_singleton] at hQ; subst hQ
    exact ⟨⟨1, Finset.mem_singleton_self _, rfl⟩, 2, Finset.mem_singleton_self _, rfl⟩⟩,
    starts_singleton rfl⟩

/-- `fig:stage2-splice`, sample values `r = 1`, `ℓ = 2` (outside the setting, where `r ≥ 3w`): the
formula `s = (2r+1)ℓ+4` of the setting (`stage2SOf`, of which `Stage2Setting.s` is the value) gives
`s = 10`, so `J = [q, q+9]` and `q' = max J - 2 = q+7`, and `[q+2, q']` has `(2r+1)ℓ = 6` indices,
partitioned into `2r+1 = 3` intervals of `ℓ = 2` indices. -/
theorem fig_stage2_splice_sample (q : ℤ) :
    stage2SOf 1 2 = 10 ∧ (q + (stage2SOf 1 2 : ℤ) - 1) - 2 = q + 7 ∧
      (q + 7) - (q + 2) + 1 = (2 * 1 + 1) * 2 := by
  have h10 : stage2SOf 1 2 = 10 := by decide
  refine ⟨h10, ?_, by ring⟩
  rw [h10]; ring

namespace S2a
/-- `linkPathFrom` picks the lane of `𝓧₁` that starts at `(0,-,0)`. -/
theorem linkPathFrom_X1 : linkPathFrom X1 (some ((0, false, 0) : GV)) = seg 0 0 11 := by
  unfold linkPathFrom
  split_ifs with h
  · obtain ⟨hQ, hh⟩ := Classical.choose_spec h
    obtain ⟨j, hj, hQj⟩ := mem_segFam.1 hQ
    rw [hQj] at hh ⊢
    have := StartsAt.unique (startsAt_seg (j := j) (p₀ := 0) (by norm_num)) hh
    simp only [pos, Prod.mk.injEq] at this
    rw [this.2.2]
  · exact absurd ⟨seg 0 0 11, mem_segFam.2 ⟨0, by norm_num, rfl⟩, startsAt_seg (by norm_num)⟩ h
end S2a

/-- `fig:stage2-close-rows`, line 7109 ("`W_R` can repeat a vertex"), in the explicit setting: the return
walk `X₂(R)·R·X₁(R)` of the row `R = 0` (case (a), `I = [5,6]`) visits `(2,-,0)` twice, once on `R` and
once on `X₁(R)`, so it is a walk and not a path.

This possibility remark is a claim of the paper, proved here by an explicit instance, outside
`Paper.Statements`: the instance is built in the explicit Stage 2 setting of
`Paper.Checks.Stage2aSetting`, which the proofs cannot import (a proof in `Paper.Proofs` may use only
Mathlib, `Paper.Defs`, `Paper.Lib` and its hypotheses), so the claim is not among those composed in
`Paper.Main`. -/
theorem fig_stage2_close_rows_repeat : ¬ (closeRowsWalkA X1 X2 (row n0 0)).Nodup := by
  intro h
  rw [closeRowsWalkA, show (row n0 0).getLast? = some (0, false, 0) from rfl, linkPathFrom_X1,
    concat, List.nodup_append] at h
  refine h.2.2 (2, false, 0) ?_ (2, false, 0) ?_ rfl
  · rw [concat]; exact List.mem_append_right _ (by simp [row])
  · rw [seg, List.range'_succ, List.map_cons, List.tail_cons, List.mem_map]
    exact ⟨4, List.mem_range'_1.2 ⟨by norm_num, by norm_num⟩, rfl⟩

namespace S2a

/-- The lane exchanged with lane `j` in the cluster `S₀` by `X1sw`: `0 ↔ 1`, the other lanes fixed. -/
def swLane (j : ℕ) : ℕ := if j = 0 then 1 else if j = 1 then 0 else j

theorem swLane_lt {j : ℕ} (hj : j < 3) : swLane j < 3 := by
  unfold swLane; split_ifs <;> omega

theorem swLane_inj {j k : ℕ} (h : swLane j = swLane k) : j = k := by
  unfold swLane at h; split_ifs at h <;> omega

/-- The path `(0,-,j) → (0,+,j') → (1,-,j') → ⋯ → (5,-,j')`: from `(0,-,j)` by an arc of the cluster
`S₀` into lane `j'`, and along lane `j'` to `A(S₅)`. -/
def swapSeg (j j' : ℕ) : List GV := [pos j 0] ++ seg j' 1 10

/-- The auxiliary linkage `𝓧₁'` for the rows `0, 1, 2` and `I = [5, 6]`: the path from the end
`(0,-,j)` of the row `j` changes to the lane `swLane j` in `S₀` (lanes `0` and `1` are exchanged). -/
def X1sw : Finset (List GV) := (Finset.range 3).image (fun j => swapSeg j (swLane j))

theorem mem_X1sw {Q : List GV} : Q ∈ X1sw ↔ ∃ j < 3, Q = swapSeg j (swLane j) := by
  simp only [X1sw, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem mem_swapSeg {j j' : ℕ} {v : GV} :
    v ∈ swapSeg j j' ↔ v = pos j 0 ∨ ∃ p, 1 ≤ p ∧ p < 11 ∧ v = pos j' p := by
  simp only [swapSeg, List.mem_append, List.mem_singleton, mem_seg]

theorem startsAt_swapSeg (j j' : ℕ) : StartsAt (swapSeg j j') (pos j 0) := rfl

theorem endsAt_swapSeg (j j' : ℕ) : EndsAt (swapSeg j j') (pos j' 10) :=
  EndsAt.append (endsAt_seg (by norm_num)) _

theorem isPath_swapSeg {j j' : ℕ} (hj : j < W0) (hj' : j' < W0) :
    IsPath ((gp W0).part 0 5) (swapSeg j j') := by
  refine ⟨IsWalk.append (x := pos j 0) (isWalk_singleton ?_)
    (isPath_seg hj' (by norm_num) (by norm_num) (by norm_num)).1 rfl (startsAt_seg (by norm_num)) ?_, ?_⟩
  · rw [pos_mem_part_verts]; omega
  · rw [show pos j' 1 = ((0, true, j') : GV) from rfl, show pos j 0 = ((0, false, j) : GV) from rfl,
      mem_part_arcs']
    left; exact ⟨le_rfl, by omega, rfl, rfl, rfl, hj, hj'⟩
  · rw [swapSeg, List.singleton_append, List.nodup_cons]
    refine ⟨fun h => ?_, seg_nodup _ _ _⟩
    obtain ⟨p, hp, -, hpv⟩ := mem_seg.1 h
    have := (pos_inj.1 hpv).1; omega

theorem rows0_isAuxX1_sw : rows0.IsAuxX1 5 6 (rows n0 3) X1sw := by
  have hW : 3 ≤ W0 := le_trans three_le_r0 r0_le_W0
  have hst : starts X1sw = ends (rows n0 3) := by
    ext v; rw [ends_rows, mem_starts]
    constructor
    · rintro ⟨Q, hQ, hv⟩
      obtain ⟨j, hj, rfl⟩ := mem_X1sw.1 hQ
      exact ⟨j, hj, StartsAt.unique hv (startsAt_swapSeg j _)⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, mem_X1sw.2 ⟨j, hj, rfl⟩, startsAt_swapSeg j _⟩
  refine ⟨⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, fun Q hQ => ?_⟩, ?_, hst, fun Q hQ v hv hv' => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_X1sw.1 hQ
    exact isPath_swapSeg (by omega) (by have := swLane_lt hj; omega)
  · obtain ⟨j, hj, rfl⟩ := mem_X1sw.1 (Finset.mem_coe.1 hQ)
    obtain ⟨k, hk, rfl⟩ := mem_X1sw.1 (Finset.mem_coe.1 hQ')
    have hjk : j ≠ k := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [List.mem_toFinset, mem_swapSeg] at hv hv'
    rcases hv with rfl | ⟨p, hp1, -, rfl⟩ <;> rcases hv' with h | ⟨q, hq1, -, h⟩
    · exact hjk (pos_inj.1 h).2
    · have := (pos_inj.1 h).1; omega
    · have := (pos_inj.1 h).1; omega
    · exact hjk (swLane_inj (pos_inj.1 h).2)
  · obtain ⟨j, hj, rfl⟩ := mem_X1sw.1 hQ
    refine ⟨⟨_, mem_ends.2 ⟨_, mem_rows.2 ⟨j, hj, rfl⟩, endsAt_row n0 j⟩, startsAt_swapSeg j _⟩,
      _, ?_, endsAt_swapSeg j _⟩
    show pos (swLane j) 10 ∈ gA W0 5
    rw [pos_even (by norm_num)]; simp; have := swLane_lt hj; omega
  · show X1sw.card = 3
    rw [X1sw, Finset.card_image_of_injOn, Finset.card_range]
    intro j _ k _ h
    have h' : swapSeg j (swLane j) = swapSeg k (swLane k) := h
    have := StartsAt.unique (startsAt_swapSeg j (swLane j)) (h' ▸ startsAt_swapSeg k (swLane k))
    exact (pos_inj.1 this).2
  · obtain ⟨j, hj, rfl⟩ := mem_X1sw.1 hQ
    change v ∈ ((gp W0).part 5 6).verts at hv'
    rw [mem_swapSeg] at hv
    rcases hv with rfl | ⟨p, hp1, hp2, rfl⟩ <;> rw [pos_mem_part_verts] at hv'
    · omega
    · have : p = 10 := by omega
      subst this
      exact endsAt_swapSeg j _

/-- `linkPathFrom` picks the path of `𝓧₁'` that starts at `(0,-,j)`. -/
theorem linkPathFrom_X1sw {j : ℕ} (hj : j < 3) :
    linkPathFrom X1sw (some ((0, false, j) : GV)) = swapSeg j (swLane j) := by
  unfold linkPathFrom
  split_ifs with h
  · obtain ⟨hQ, hh⟩ := Classical.choose_spec h
    obtain ⟨k, hk, hQk⟩ := mem_X1sw.1 hQ
    rw [hQk] at hh ⊢
    have := StartsAt.unique (startsAt_swapSeg k (swLane k)) hh
    rw [show ((0, false, j) : GV) = pos j 0 from rfl] at this
    rw [(pos_inj.1 this).2]
  · exact absurd ⟨swapSeg j (swLane j), mem_X1sw.2 ⟨j, hj, rfl⟩, startsAt_swapSeg j _⟩ h

/-- The last vertex of the return walk `X₂(R)·R·X₁'(R)` of the row `j < 3` is the last vertex
`(5,-,swLane j)` of `X₁'(R)`. -/
theorem closeRowsWalkA_X1sw_endsAt {j : ℕ} (hj : j < 3) :
    EndsAt (closeRowsWalkA X1sw X2 (row n0 j)) (pos (swLane j) 10) := by
  rw [closeRowsWalkA, show (row n0 j).getLast? = some (0, false, j) from rfl, linkPathFrom_X1sw hj,
    concat]
  apply EndsAt.append
  rw [swapSeg, List.singleton_append, List.tail_cons]
  exact endsAt_seg (by norm_num)

end S2a

/-- `fig:stage2-close-rows`, line 7110 ("Outside `D₀[I]`, a row can also meet the auxiliary paths of
other rows"), in the explicit setting: for `I = [5, 6]`, the rows `0, 1, 2` (case (a)) and the auxiliary
linkage `𝓧₁'`, which leaves the end `(0,-,0)` of the row `0` into lane `1` and the end `(0,-,1)` of the
row `1` into lane `0` (by arcs of the cluster `S₀`), the hypotheses of `lem_close_rows.step_walks`,
`.step_visits` and `.step_congestion` hold, and the row `1` meets the auxiliary path `X₁'(R)` of the row
`R = 0` at the vertex `(2,-,1)`, which lies outside `D₀[I]`. This vertex lies on at least two of the
return walks `W_R`. The examples after this theorem apply `lem_close_rows.step_walks`, `.step_visits`
and `.step_congestion` to this instance (so Lean checks that the conjunction holds for exactly their
hypotheses), and, with the conclusion of `.step_congestion`, show that the vertex lies on exactly two
walks: the bound `2` of `lem_close_rows.step_congestion` is attained.

This possibility remark is a claim of the paper, proved here by an explicit instance, outside
`Paper.Statements`: the instance is built in the explicit Stage 2 setting of
`Paper.Checks.Stage2aSetting`, which the proofs cannot import (a proof in `Paper.Proofs` may use only
Mathlib, `Paper.Defs`, `Paper.Lib` and its hypotheses), so the claim is not among those composed in
`Paper.Main`. -/
theorem fig_stage2_close_rows_other :
    ∃ (τ : Stage2Rows GV) (y₁ y₂ : ℕ) (R' X₁ W : Finset (List GV)), 1 ≤ y₁ ∧ y₂ + 1 ≤ τ.ℓ' ∧
      y₁ + τ.ℓ = y₂ + 1 ∧ R' ⊆ τ.R ∧ R'.card = τ.w0 ∧ τ.IsAuxX1 y₁ y₂ R' X₁ ∧
      τ.IsReturnWalkFamily y₁ y₂ R' X₁ W ∧
      ∃ R ∈ R', ∃ R₂ ∈ R', R ≠ R₂ ∧ ∃ v ∈ R, v ∈ linkPathFrom X₁ R₂.getLast? ∧
        v ∉ (τ.nf.part y₁ y₂).verts ∧ 2 ≤ (W.filter (fun Q => v ∈ Q)).card := by
  refine ⟨rows0, 5, 6, rows n0 3, X1sw, (rows n0 3).image (closeRowsWalkA X1sw X2), by norm_num,
    seven_le_ℓ', rfl, rows_mono three_le_r0, card_rows n0 3, rows0_isAuxX1_sw,
    Or.inl ⟨X2, rows0_caseA, rows0_isAuxX2, rfl⟩, row n0 1, mem_rows.2 ⟨1, by norm_num, rfl⟩,
    row n0 0, mem_rows.2 ⟨0, by norm_num, rfl⟩, fun h => by simpa using row_injective n0 h,
    (2, false, 1), by simp [row], ?_, ?_, ?_⟩
  · rw [show (row n0 0).getLast? = some (0, false, 0) from rfl, linkPathFrom_X1sw (by norm_num),
      mem_swapSeg]
    exact Or.inr ⟨4, by norm_num, by norm_num, rfl⟩
  · change ((2, false, 1) : GV) ∉ ((gp W0).part 5 6).verts
    rw [mem_part_verts]; omega
  · have h0 : closeRowsWalkA X1sw X2 (row n0 0) ∈
        ((rows n0 3).image (closeRowsWalkA X1sw X2)).filter (fun Q => ((2, false, 1) : GV) ∈ Q) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, mem_rows.2 ⟨0, by norm_num, rfl⟩, rfl⟩, ?_⟩
      rw [closeRowsWalkA, show (row n0 0).getLast? = some (0, false, 0) from rfl,
        linkPathFrom_X1sw (by norm_num), concat]
      refine List.mem_append_right _ ?_
      rw [swapSeg, List.singleton_append, List.tail_cons, mem_seg]
      exact ⟨4, by norm_num, by norm_num, rfl⟩
    have h1 : closeRowsWalkA X1sw X2 (row n0 1) ∈
        ((rows n0 3).image (closeRowsWalkA X1sw X2)).filter (fun Q => ((2, false, 1) : GV) ∈ Q) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, mem_rows.2 ⟨1, by norm_num, rfl⟩, rfl⟩, ?_⟩
      rw [closeRowsWalkA, concat, concat]
      exact List.mem_append_left _ (List.mem_append_right _ (by simp [row]))
    have hne : closeRowsWalkA X1sw X2 (row n0 0) ≠ closeRowsWalkA X1sw X2 (row n0 1) := by
      intro h
      have e0 := closeRowsWalkA_X1sw_endsAt (j := 0) (by norm_num)
      have e1 := closeRowsWalkA_X1sw_endsAt (j := 1) (by norm_num)
      rw [h] at e0
      have := (pos_inj.1 (EndsAt.unique e0 e1)).2
      simp [swLane] at this
    exact Finset.one_lt_card.2 ⟨_, h0, _, h1, hne⟩

/- The instance of `fig_stage2_close_rows_other` meets exactly the hypotheses of
`lem_close_rows.step_walks`, `.step_visits` and `.step_congestion`: the three statements apply to it. -/

example (h : Paper.Statements.lem_close_rows.step_walks) :
    ∀ Q ∈ (rows n0 3).image (closeRowsWalkA X1sw X2), IsWalk rows0.Gamma Q :=
  (h GV rows0 5 6 (by norm_num) seven_le_ℓ' rfl (rows n0 3) (rows_mono three_le_r0) (card_rows n0 3)
    X1sw rows0_isAuxX1_sw _ (Or.inl ⟨X2, rows0_caseA, rows0_isAuxX2, rfl⟩)).2.1

example (h : Paper.Statements.lem_close_rows.step_visits) :
    ∀ Q ∈ (rows n0 3).image (closeRowsWalkA X1sw X2), VisitsOnlyAtEnds Q (rows0.nf.part 5 6).verts :=
  h GV rows0 5 6 (by norm_num) seven_le_ℓ' rfl (rows n0 3) (rows_mono three_le_r0) (card_rows n0 3)
    X1sw rows0_isAuxX1_sw _ (Or.inl ⟨X2, rows0_caseA, rows0_isAuxX2, rfl⟩)

example (h : Paper.Statements.lem_close_rows.step_congestion) :
    CongestionAtMost ((rows n0 3).image (closeRowsWalkA X1sw X2)) 2 :=
  h GV rows0 5 6 (by norm_num) seven_le_ℓ' rfl (rows n0 3) (rows_mono three_le_r0) (card_rows n0 3)
    X1sw rows0_isAuxX1_sw _ (Or.inl ⟨X2, rows0_caseA, rows0_isAuxX2, rfl⟩)

/- With the conclusion of `lem_close_rows.step_congestion`, the vertex of `fig_stage2_close_rows_other`
lies on exactly two of the walks `W_R`: the bound `2` is attained, and the congestion is not at most
`1`. -/
example (h : Paper.Statements.lem_close_rows.step_congestion) :
    ∃ (τ : Stage2Rows GV) (y₁ y₂ : ℕ) (R' X₁ W : Finset (List GV)), 1 ≤ y₁ ∧ y₂ + 1 ≤ τ.ℓ' ∧
      y₁ + τ.ℓ = y₂ + 1 ∧ R' ⊆ τ.R ∧ R'.card = τ.w0 ∧ τ.IsAuxX1 y₁ y₂ R' X₁ ∧
      τ.IsReturnWalkFamily y₁ y₂ R' X₁ W ∧
      (∃ v, (W.filter (fun Q => v ∈ Q)).card = 2) ∧ ¬ CongestionAtMost W 1 := by
  obtain ⟨τ, y₁, y₂, R', X₁, W, h1, h2, h3, h4, h5, h6, h7, -, -, -, -, -, v, -, -, -, hv⟩ :=
    fig_stage2_close_rows_other
  have hc := h GV τ y₁ y₂ h1 h2 h3 R' h4 h5 X₁ h6 W h7 v
  exact ⟨τ, y₁, y₂, R', X₁, W, h1, h2, h3, h4, h5, h6, h7, ⟨v, le_antisymm hc hv⟩,
    fun h1' => absurd (h1' v) (by omega)⟩

namespace S2a

/-- The set `Ω_split`: both copies of the vertices of `D₀` of index at least `6` (the set `T₆`), and both
copies of the vertices of `B(S₅)`. -/
def cutSplit : Finset (GV × Bool) := T W0 n0 6 ∪ (gB W0 5 ×ˢ Finset.univ)

theorem mem_cutSplit {a j : ℕ} {s b : Bool} :
    ((a, s, j), b) ∈ cutSplit ↔ (a ≤ n0 ∧ j < W0 ∧ 6 ≤ a) ∨ (a = 5 ∧ s = true ∧ j < W0) := by
  simp only [cutSplit, Finset.mem_union, mem_T', Finset.mem_product, mem_gB, Finset.mem_univ, and_true]

/-- `Ω_split` is a cut of the residual digraph of the rows and `D₀`. -/
theorem rows0_cut_cutSplit : rows0.Cut cutSplit := by
  have hn := twenty_le_n0
  refine ⟨?_, fun a ha hl => ?_⟩
  · show cutSplit ⊆ (residual (rows n0 r0) (D0 W0 n0)).verts
    rw [residual_verts_eq four_le_n0 r0_le_W0]
    rintro ⟨⟨c, s, j⟩, b⟩ h
    rw [mem_cutSplit] at h
    rw [mem_T']; omega
  · obtain ⟨h1, h2⟩ := hl
    simp only [Paper.Defs.residual, Finset.mem_union, resN1, resN2, resN3, resN4,
      Finset.mem_image] at ha
    rcases ha with ((⟨⟨c, s, j⟩, -, rfl⟩ | ⟨e, he, rfl⟩) | ⟨⟨c, s, j⟩, -, rfl⟩) | ⟨e, he, rfl⟩
    · exact h2 (mem_cutSplit.2 (mem_cutSplit.1 h1))
    · obtain ⟨j, hj, he'⟩ := mem_rows_arcs.1 he
      have h1' := h1
      rcases row_arc_cases he' with rfl | rfl | rfl | rfl | rfl <;>
        simp only [auxNeg, mem_cutSplit] at h1' <;> omega
    · exact h2 (mem_cutSplit.2 (mem_cutSplit.1 h1))
    · obtain ⟨⟨a, s, j⟩, ⟨a', s', j'⟩⟩ := e
      have he' := he
      change _ ∈ ((gp W0).part 0 n0).arcs at he'
      rw [mem_part_arcs'] at he'
      simp only [auxPos, auxNeg, mem_cutSplit] at h1 h2
      rcases he' with ⟨-, ha, rfl, rfl, rfl, hj, hj'⟩ | ⟨-, ha, rfl, rfl, rfl, rfl, hj⟩ <;>
        simp only [Bool.false_eq_true, and_false, false_and, or_false, true_and] at h1 h2 <;> omega

/-- Every row is simple at `Ω_split`: its entries in `Ω_split` are the two copies of its start. -/
theorem row_simple_cutSplit {j : ℕ} (hj : j < W0) : IsSimpleAt (row n0 j) cutSplit := by
  have hn := twenty_le_n0
  refine ⟨2, by simp [auxSeq_row], fun i hi => ?_⟩
  simp only [auxSeq_row, List.length_cons, List.length_nil] at hi
  interval_cases i <;> simp [auxSeq_row, mem_cutSplit, hj] <;> omega

theorem rows0_mem_bef_cutSplit {a j : ℕ} {s : Bool} :
    ((a, s, j) : GV) ∈ rows0.Bef cutSplit ↔ a ≤ n0 ∧ j < W0 ∧ (6 ≤ a ∨ (a = 5 ∧ s = true)) := by
  rw [rows0_mem_bef, mem_cutSplit, mem_part_verts]
  cases s <;> simp only [Bool.false_eq_true, and_false, false_and, or_false, and_true, true_and,
    Nat.zero_le] <;> constructor <;> intro h <;> omega

end S2a

/-- Line 7119 ("Every row is simple at a cut, but a cut need not separate the clusters on the two
sides of an index"), in the explicit setting: `Ω_split` (both copies of the vertices of index at least
`6` and of the vertices of `B(S₅)`) is a cut of `𝓝` at which every row is simple, and the cluster `S₅`
has a vertex in `Bef(Ω_split)` (in `B(S₅)`) and a vertex outside it (in `A(S₅)`). So for no integer `m`
does the cut separate the clusters `S_i`, `i ≤ m`, which would avoid `Bef(Ω)`, from the clusters `S_i`,
`i > m`, which would lie in `Bef(Ω)` (the sides of (S1) and (S2) in `def:slice`); nor in the other
orientation.

The second half of the sentence ("a cut need not separate ...") is a possibility remark, a claim of the
paper, proved here by an explicit instance, outside `Paper.Statements`: the instance is built in the
explicit Stage 2 setting of `Paper.Checks.Stage2aSetting`, which the proofs cannot import (a proof in
`Paper.Proofs` may use only Mathlib, `Paper.Defs`, `Paper.Lib` and its hypotheses), so the claim is not
among those composed in `Paper.Main`. The first half ("Every row is simple at a cut") is universal: it
restates `Paper.Statements.lem_order_at_cut.iii` with `G = D₀`; the conjunct `∀ Q ∈ τ.R, IsSimpleAt Q Ω`
of this theorem is only an instance of it. -/
theorem sec_stage2_cuts_not_separating :
    ∃ (τ : Stage2Rows GV) (Ω : Finset (GV × Bool)), τ.Cut Ω ∧ (∀ Q ∈ τ.R, IsSimpleAt Q Ω) ∧
      ∃ i ≤ τ.ℓ', (∃ v ∈ (τ.nf.S i).verts, v ∈ τ.Bef Ω) ∧ (∃ v ∈ (τ.nf.S i).verts, v ∉ τ.Bef Ω) ∧
      ∀ m : ℤ,
        ¬ ((∀ i ≤ τ.ℓ', (i : ℤ) ≤ m → ∀ v ∈ (τ.nf.S i).verts, v ∉ τ.Bef Ω) ∧
            (∀ i ≤ τ.ℓ', m < (i : ℤ) → ∀ v ∈ (τ.nf.S i).verts, v ∈ τ.Bef Ω)) ∧
        ¬ ((∀ i ≤ τ.ℓ', (i : ℤ) ≤ m → ∀ v ∈ (τ.nf.S i).verts, v ∈ τ.Bef Ω) ∧
            (∀ i ≤ τ.ℓ', m < (i : ℤ) → ∀ v ∈ (τ.nf.S i).verts, v ∉ τ.Bef Ω)) := by
  have hn := twenty_le_n0
  have hW := W0_pos
  have h5 : (5 : ℕ) ≤ rows0.ℓ' := by rw [rows0_ℓ']; omega
  have hin : ((5, true, 0) : GV) ∈ (rows0.nf.S 5).verts := by
    simp [show rows0.nf = gp W0 from rfl, hW]
  have hout : ((5, false, 0) : GV) ∈ (rows0.nf.S 5).verts := by
    simp [show rows0.nf = gp W0 from rfl, hW]
  have hb1 : ((5, true, 0) : GV) ∈ rows0.Bef cutSplit :=
    rows0_mem_bef_cutSplit.2 ⟨by omega, hW, Or.inr ⟨rfl, rfl⟩⟩
  have hb2 : ((5, false, 0) : GV) ∉ rows0.Bef cutSplit := by
    rw [rows0_mem_bef_cutSplit]; simp
  refine ⟨rows0, cutSplit, rows0_cut_cutSplit, fun Q hQ => ?_, 5, h5, ⟨_, hin, hb1⟩, ⟨_, hout, hb2⟩,
    fun m => ⟨fun ⟨hl, hr⟩ => ?_, fun ⟨hl, hr⟩ => ?_⟩⟩
  · obtain ⟨j, hj, rfl⟩ := mem_rows.1 hQ
    exact row_simple_cutSplit (lt_of_lt_of_le hj r0_le_W0)
  · by_cases hm : (5 : ℤ) ≤ m
    · exact hl 5 h5 (by exact_mod_cast hm) _ hin hb1
    · exact hb2 (hr 5 h5 (by push_cast; omega) _ hout)
  · by_cases hm : (5 : ℤ) ≤ m
    · exact hb2 (hl 5 h5 (by exact_mod_cast hm) _ hout)
    · exact hr 5 h5 (by push_cast; omega) _ hin hb1

namespace S2a
/-- `CongestionAtMost` and `VisitsOnlyAtEnds` on small inputs: the three arcs of a directed triangle
have congestion `2` (each vertex lies on two of them) and not `1`; the walk `[0, 1, 2]` visits `{1}`
at an inner position, the walk `[1, 2, 1]` visits `{1}` only at its ends. -/
theorem congestion_visits_eval :
    CongestionAtMost ({[0, 1], [1, 2], [2, 0]} : Finset (List ℕ)) 2 ∧
      ¬ CongestionAtMost ({[0, 1], [1, 2], [2, 0]} : Finset (List ℕ)) 1 ∧
      ¬ VisitsOnlyAtEnds [0, 1, 2] {1} ∧ VisitsOnlyAtEnds [1, 2, 1] {1} := by
  refine ⟨fun v => ?_, fun h => ?_, fun h => ?_, fun k v hk hv => ?_⟩
  · by_cases h0 : v = 0 <;> by_cases h1 : v = 1 <;> by_cases h2 : v = 2 <;>
      simp_all [Finset.filter_insert, Finset.filter_singleton]
  · have := h 1; simp [Finset.filter_insert, Finset.filter_singleton] at this
  · have := h 1 1 rfl (Finset.mem_singleton_self _); simp at this
  · rw [Finset.mem_singleton] at hv; subst hv
    have hlt := (List.getElem?_eq_some_iff.1 hk).1
    simp only [List.length_cons, List.length_nil] at hlt ⊢
    interval_cases k <;> simp_all
end S2a

end Paper.Checks
