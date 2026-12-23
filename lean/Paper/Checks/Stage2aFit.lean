import Paper.Checks.Stage2a

/-!
# The witnesses of `Paper.Checks.Stage2a` fit the statements

For each statement `Paper.Statements.X` of `Paper.Statements.Stage2a` with hypotheses, the example
below applies `X` to the instance provided by `Paper.Checks.X_hyps` (for the two contradiction steps of
the proof of `lem:locate-cut`, to the instance of `..._hyps_S1` and `..._hyps_partial`, which meet a
prefix of their hypotheses). Lean accepts the application only if the instance meets exactly the
hypotheses of the statement, in the order of the statement: this checks mechanically that each
`_hyps` theorem states the hypotheses of its statement. (The statements quantified over a setting
only are applied to the explicit setting directly.) Nothing is assumed: each example only shows that
the application type-checks.
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib Paper.Checks.S2a

set_option maxHeartbeats 100000

-- The statements quantified over a setting only.
example (h : Paper.Statements.sec_stage2_params.setting_values) : True := (fun _ => trivial) (h GV sigma0)
example (h : Paper.Statements.eq_stage2_reserves.h_le_wp) : True := (fun _ => trivial) (h GV sigma0)
example (h : Paper.Statements.eq_stage2_more.ell_ge) : True := (fun _ => trivial) (h GV sigma0)
example (h : Paper.Statements.eq_stage2_more.ell_gt_2r) : True := (fun _ => trivial) (h GV sigma0)
example (h : Paper.Statements.sec_stage2_base.normalize_base) : True := (fun _ => trivial) (h GV sigma0)
example (h : Paper.Statements.lem_slice_or_cycle.step_q) : True := (fun _ => trivial) (h GV sigma0 0)
example (h : Paper.Statements.sec_stage2_base.normalized_base_path) : True :=
  (fun _ => trivial) (h GV normal0)
example (h : Paper.Statements.sec_stage2_linkages.forward_wl) : True := (fun _ => trivial) (h GV normal0)
example (h : Paper.Statements.sec_stage2_linkages.forward_exists) : True :=
  (fun _ => trivial) (h GV normal0)
example (h : Paper.Statements.sec_stage2_linkages.forward_index) : True :=
  (fun _ => trivial) (h GV forward0)
example (h : Paper.Statements.eq_stage2_forward) : True := (fun _ => trivial) (h GV forward0)
example (h : Paper.Statements.sec_stage2_linkages.rows) : True := (fun _ => trivial) (h GV forward0)
example (h : Paper.Statements.sec_stage2_linkages.rows_order) : True := (fun _ => trivial) (h GV rows0)
example (h : Paper.Statements.eq_stage2_rows) : True := (fun _ => trivial) (h GV rows0)
example (h : Paper.Statements.sec_stage2_cuts.chain_exists) : True := (fun _ => trivial) (h GV rows0)
example (h : Paper.Statements.sec_stage2_cuts.gamma_sub) : True := (fun _ => trivial) (h GV rows0)
example (h : Paper.Statements.def_slice.monotone) : True := (fun _ => trivial) (h GV rows0)
example (h : Paper.Statements.lem_slice_or_cycle.step_splice_closed.H_closed) : True :=
  (fun _ => trivial) (h GV rows0)
example (h : Paper.Statements.sec_stage2_cuts.bef_ends) : True := (fun _ => trivial) (h GV cuts0)
example (h : Paper.Statements.sec_stage2_params.reduction) : True := by
  obtain ⟨σ, h1⟩ := sec_stage2_params_reduction_hyps
  exact (fun _ => trivial) (h GV σ h1)

example (h : Paper.Statements.thm_closing) : True := by
  obtain ⟨D, w, ℓ, p, w', ℓ', K, h1, h2, h3, h4, h5, h6, h7⟩ := thm_closing_hyps
  exact (fun _ => trivial) (h GV D w ℓ h1 h2 p w' ℓ' h3 h4 h5 K h6 h7)

example (h : Paper.Statements.thm_closing.good) : True := by
  obtain ⟨b0, b1, b2, b3, b4, b5, hh⟩ := Paper.Checks.thm_closing_good_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 (hh.1) (hh.2.1) b3 b4 b5 (hh.2.2.1) (hh.2.2.2.1) (hh.2.2.2.2))

example (h : Paper.Statements.thm_closing.step_good_linkage) : True := by
  obtain ⟨b0, b1, b2, b3, b4, b5, hh⟩ := Paper.Checks.thm_closing_step_good_linkage_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 (hh.1) (hh.2.1) b3 b4 b5 (hh.2.2.1) (hh.2.2.2.1) (hh.2.2.2.2))

example (h : Paper.Statements.thm_closing.step_apply) : True := by
  obtain ⟨D, w, ℓ, p, w', ℓ', K, h1, h2, h3⟩ := thm_closing_step_apply_hyps
  exact (fun _ => trivial) (h GV D w ℓ p w' ℓ' K h1 h2 h3)

example (h : Paper.Statements.sec_stage2_params.roles_window) : True := by
  obtain ⟨w, ℓ, h1, h2⟩ := sec_stage2_params_roles_window_hyps
  exact (fun _ => trivial) (h w ℓ 0 h1 h2)

example (h : Paper.Statements.def_closing_params.h0_eq) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.def_closing_params_h0_eq_hyps
  exact (fun _ => trivial) (h b0 b1 (hh.1) (hh.2))

example (h : Paper.Statements.def_closing_params.dense_applicable) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.def_closing_params_dense_applicable_hyps
  exact (fun _ => trivial) (h b0 b1 (hh.1) (hh.2))

example (h : Paper.Statements.sec_stage2_params.thresholds_pos_int) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.sec_stage2_params_thresholds_pos_int_hyps
  exact (fun _ => trivial) (h b0 b1 (hh.1) (hh.2))

example (h : Paper.Statements.sec_stage2_params.r2_le_w2) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.sec_stage2_params_r2_le_w2_hyps
  exact (fun _ => trivial) (h b0 b1 (hh.1) (hh.2))

example (h : Paper.Statements.sec_stage2_params.setting_exists) : True := by
  obtain ⟨D, w, ℓ, p, w', ℓ', K, h1, h2, h3, h4, h5, h6, h7⟩ := sec_stage2_params_setting_exists_hyps
  exact (fun _ => trivial) (h GV D w ℓ h1 h2 p w' ℓ' h3 h4 h5 K h6 h7)

example (h : Paper.Statements.sec_stage2_params.reduction) : True := by
  obtain ⟨b0, hh⟩ := Paper.Checks.sec_stage2_params_reduction_hyps
  exact (fun _ => trivial) (h GV b0 (hh))

example (h : Paper.Statements.eq_stage2_reserves.r_ge_3w) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.eq_stage2_reserves_r_ge_3w_hyps
  exact (fun _ => trivial) (h b0 b1 (hh.1) (hh.2))

example (h : Paper.Statements.eq_stage2_reserves.r_lt_h) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.eq_stage2_reserves_r_lt_h_hyps
  exact (fun _ => trivial) (h b0 b1 (hh.1) (hh.2))

example (h : Paper.Statements.eq_stage2_reserves.nstar_ge) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.eq_stage2_reserves_nstar_ge_hyps
  exact (fun _ => trivial) (h b0 b1 (hh.1) (hh.2))

example (h : Paper.Statements.eq_stage2_reserves.gamma_ge) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.eq_stage2_reserves_gamma_ge_hyps
  exact (fun _ => trivial) (h b0 b1 (hh.1) (hh.2))

example (h : Paper.Statements.eq_stage2_more.h_sub) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.eq_stage2_more_h_sub_hyps
  exact (fun _ => trivial) (h b0 b1 (hh.1) (hh.2))

example (h : Paper.Statements.eq_stage2_more.P_pos) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.eq_stage2_more_P_pos_hyps
  exact (fun _ => trivial) (h b0 b1 (hh.1) (hh.2))

example (h : Paper.Statements.eq_stage2_more.h0_ge) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.eq_stage2_more_h0_ge_hyps
  exact (fun _ => trivial) (h b0 b1 (hh.1) (hh.2))

example (h : Paper.Statements.eq_stage2_more.bg_ge) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.eq_stage2_more_bg_ge_hyps
  exact (fun _ => trivial) (h b0 b1 (hh.1) (hh.2))

example (h : Paper.Statements.eq_stage2_more.ell2_gt) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.eq_stage2_more_ell2_gt_hyps
  exact (fun _ => trivial) (h b0 b1 (hh.1) (hh.2))

example (h : Paper.Statements.eq_stage2_hole_reserves.n1_eq) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.eq_stage2_hole_reserves_n1_eq_hyps
  exact (fun _ => trivial) (h b0 b1 (hh.1) (hh.2))

example (h : Paper.Statements.eq_stage2_hole_reserves.m1_gt) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.eq_stage2_hole_reserves_m1_gt_hyps
  exact (fun _ => trivial) (h b0 b1 (hh.1) (hh.2))

example (h : Paper.Statements.eq_stage2_hole_reserves.K2_gt) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.eq_stage2_hole_reserves_K2_gt_hyps
  exact (fun _ => trivial) (h b0 b1 (hh.1) (hh.2))

example (h : Paper.Statements.eq_stage2_hole_reserves.h0_gt) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.eq_stage2_hole_reserves_h0_gt_hyps
  exact (fun _ => trivial) (h b0 b1 (hh.1) (hh.2))

example (h : Paper.Statements.sec_stage2_base.f_well_defined) : True := by
  obtain ⟨b0, b1, b2, b3, hh⟩ := Paper.Checks.sec_stage2_base_f_well_defined_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2))

example (h : Paper.Statements.sec_stage2_base.joining_arcs) : True := by
  obtain ⟨b0, b1, b2, b3, b4, hh⟩ := Paper.Checks.sec_stage2_base_joining_arcs_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) b4 (hh.2.2))

example (h : Paper.Statements.sec_stage2_base.arc_index) : True := by
  obtain ⟨b0, b1, b2, b3, b4, b5, hh⟩ := Paper.Checks.sec_stage2_base_arc_index_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) b4 b5 (hh.2.2))

example (h : Paper.Statements.eq_stage2_monotone) : True := by
  obtain ⟨b0, b1, b2, b3, b4, hh⟩ := Paper.Checks.eq_stage2_monotone_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) b4 (hh.2.2))

example (h : Paper.Statements.sec_stage2_base.image_interval) : True := by
  obtain ⟨b0, b1, b2, b3, b4, hh⟩ := Paper.Checks.sec_stage2_base_image_interval_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) b4 (hh.2.2))

example (h : Paper.Statements.sec_stage2_base.part_vertices) : True := by
  obtain ⟨b0, b1, b2, b3, b4, b5, hh⟩ := Paper.Checks.sec_stage2_base_part_vertices_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) b4 b5 (hh.2.2.1) (hh.2.2.2))

example (h : Paper.Statements.sec_stage2_base.part_disjoint) : True := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hh⟩ := Paper.Checks.sec_stage2_base_part_disjoint_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) b4 b5 b6 b7 (hh.2.2.1) (hh.2.2.2.1) (hh.2.2.2.2.1) (hh.2.2.2.2.2.1) (hh.2.2.2.2.2.2))

example (h : Paper.Statements.sec_stage2_base.part_normal_form) : True := by
  obtain ⟨b0, b1, b2, b3, b4, b5, hh⟩ := Paper.Checks.sec_stage2_base_part_normal_form_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) b4 b5 (hh.2.2.1) (hh.2.2.2))

example (h : Paper.Statements.fig_stage2_normal.caption) : True := by
  obtain ⟨D, p, ŵ, u, v, x, y, z, h1, h2, h3, h4, h5, h6, h7⟩ := fig_stage2_normal_caption_hyps
  exact (fun _ => trivial) (And.intro ((h GV D p ŵ h1 h2).1 u v h3 h4) ((h GV D p ŵ h1 h2).2 x y z h5 h6 h7))

example (h : Paper.Statements.lem_normalize) : True := by
  obtain ⟨b0, b1, b2, b3, hh⟩ := Paper.Checks.lem_normalize_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh))

example (h : Paper.Statements.lem_normalize.alpha_exists) : True := by
  obtain ⟨b0, b1, b2, b3, b4, b5, hh⟩ := Paper.Checks.lem_normalize_alpha_exists_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) b4 (hh.2.1) b5 (hh.2.2))

example (h : Paper.Statements.lem_normalize.G_disjoint) : True := by
  obtain ⟨b0, b1, b2, b3, b4, b5, hh⟩ := Paper.Checks.lem_normalize_G_disjoint_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) b4 b5 (hh.2.1) (hh.2.2.1) (hh.2.2.2))

example (h : Paper.Statements.lem_normalize.A_card) : True := by
  obtain ⟨b0, b1, b2, b3, b4, hh⟩ := Paper.Checks.lem_normalize_A_card_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) b4 (hh.2))

example (h : Paper.Statements.lem_normalize.A_disj_B) : True := by
  obtain ⟨b0, b1, b2, b3, b4, hh⟩ := Paper.Checks.lem_normalize_A_disj_B_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) b4 (hh.2))

example (h : Paper.Statements.lem_normalize.A_wl_G) : True := by
  obtain ⟨b0, b1, b2, b3, b4, hh⟩ := Paper.Checks.lem_normalize_A_wl_G_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) b4 (hh.2))

example (h : Paper.Statements.lem_normalize.S_contains_interfaces) : True := by
  obtain ⟨b0, b1, b2, b3, b4, hh⟩ := Paper.Checks.lem_normalize_S_contains_interfaces_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) b4 (hh.2))

example (h : Paper.Statements.lem_normalize.S_wl) : True := by
  obtain ⟨b0, b1, b2, b3, b4, hh⟩ := Paper.Checks.lem_normalize_S_wl_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) b4 (hh.2))

example (h : Paper.Statements.lem_normalize.strict) : True := by
  obtain ⟨b0, b1, b2, b3, hh⟩ := Paper.Checks.lem_normalize_strict_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh))

example (h : Paper.Statements.lem_normalize.arcs_ok) : True := by
  obtain ⟨b0, b1, b2, b3, hh⟩ := Paper.Checks.lem_normalize_arcs_ok_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh))

example (h : Paper.Statements.lem_spaced_routing) : True := by
  obtain ⟨b0, b1, b2, b3, hh⟩ := Paper.Checks.lem_spaced_routing_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) (hh.2.2.1) (hh.2.2.2.1) (hh.2.2.2.2.1) (hh.2.2.2.2.2.1) (hh.2.2.2.2.2.2))

example (h : Paper.Statements.lem_spaced_routing.fact_a) : True := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, hh⟩ := Paper.Checks.lem_spaced_routing_fact_a_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) b4 b5 b6 (hh.2.2.1) (hh.2.2.2.1) (hh.2.2.2.2))

example (h : Paper.Statements.lem_spaced_routing.fact_a.step_path) : True := by
  obtain ⟨b0, b1, b2, b3, b4, b5, hh⟩ := Paper.Checks.lem_spaced_routing_fact_a_step_path_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) b4 b5 (hh.2.2.1) (hh.2.2.2))

example (h : Paper.Statements.lem_spaced_routing.fact_a.step_full) : True := by
  obtain ⟨b0, b1, b2, b3, b4, hh⟩ := Paper.Checks.lem_spaced_routing_fact_a_step_full_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) b4 (hh.2.2))

example (h : Paper.Statements.lem_spaced_routing.fact_a.step_pym) : True := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, hh⟩ := Paper.Checks.lem_spaced_routing_fact_a_step_pym_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) b4 b5 b6 (hh.2.2.1) (hh.2.2.2.1) (hh.2.2.2.2.1) b7 (hh.2.2.2.2.2.1) (hh.2.2.2.2.2.2.1) b8 (hh.2.2.2.2.2.2.2.1) (hh.2.2.2.2.2.2.2.2))

example (h : Paper.Statements.lem_spaced_routing.fact_a.step_select) : True := by
  obtain ⟨D, p, ŵ, len, e, v, t, A', L, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    lem_spaced_routing_fact_a_step_select_hyps
  exact (fun _ => trivial) (h GV D p ŵ len h1 h2 e v t h3 h4 h5 A' L h6 h7 h8 h9 h10)

example (h : Paper.Statements.lem_spaced_routing.fact_b) : True := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hh⟩ := Paper.Checks.lem_spaced_routing_fact_b_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) b4 b5 b6 b7 b8 (hh.2.2.1) (hh.2.2.2.1) (hh.2.2.2.2.1) (hh.2.2.2.2.2.1) (hh.2.2.2.2.2.2.1) b9 b10 (hh.2.2.2.2.2.2.2.1) (hh.2.2.2.2.2.2.2.2.1) (hh.2.2.2.2.2.2.2.2.2.1) (hh.2.2.2.2.2.2.2.2.2.2.1) (hh.2.2.2.2.2.2.2.2.2.2.2.1) (hh.2.2.2.2.2.2.2.2.2.2.2.2))

example (h : Paper.Statements.lem_spaced_routing.fact_b.step_M) : True := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hh⟩ := Paper.Checks.lem_spaced_routing_fact_b_step_M_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) b4 b5 b6 b7 b8 (hh.2.2.1) (hh.2.2.2.1) (hh.2.2.2.2.1) (hh.2.2.2.2.2.1) (hh.2.2.2.2.2.2.1) b9 b10 (hh.2.2.2.2.2.2.2.1) (hh.2.2.2.2.2.2.2.2.1) (hh.2.2.2.2.2.2.2.2.2.1) (hh.2.2.2.2.2.2.2.2.2.2.1) (hh.2.2.2.2.2.2.2.2.2.2.2.1) (hh.2.2.2.2.2.2.2.2.2.2.2.2))

example (h : Paper.Statements.lem_spaced_routing.fact_b.step_N) : True := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, hh⟩ := Paper.Checks.lem_spaced_routing_fact_b_step_N_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) b4 b5 b6 (hh.2.2.1) (hh.2.2.2.1) b7 b8 (hh.2.2.2.2.1) (hh.2.2.2.2.2.1) (hh.2.2.2.2.2.2.1) (hh.2.2.2.2.2.2.2))

example (h : Paper.Statements.lem_spaced_routing.fact_b.step_concat) : True := by
  obtain ⟨D, p, ŵ, len, i₀, i, j, j₀, t, L₁, M₁, N, M₂, L₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := lem_spaced_routing_fact_b_step_concat_hyps
  exact (fun _ => trivial) (h GV D p ŵ len h1 h2 i₀ i j j₀ t h3 h4 h5 h6 h7 L₁ M₁ N M₂ L₂ h8 h9 h10 h11
    h12 h13 h14 h15 h16 h17 h18 h19)

example (h : Paper.Statements.lem_spaced_routing.step_X_induction) : True := by
  obtain ⟨b0, b1, b2, b3, b4, hh⟩ := Paper.Checks.lem_spaced_routing_step_X_induction_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) b4 (hh.2.2.1) (hh.2.2.2.1) (hh.2.2.2.2))

example (h : Paper.Statements.lem_spaced_routing.step_X_succ) : True := by
  obtain ⟨D, p, ŵ, len, X', x, Xk, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    lem_spaced_routing_step_X_succ_hyps
  exact (fun _ => trivial) (h GV D p ŵ len h1 h2 X' x h3 h4 h5 h6 Xk h7 h8 h9 h10)

example (h : Paper.Statements.lem_spaced_routing.step_reverse.reverse_path) : True := by
  obtain ⟨b0, b1, b2, b3, hh⟩ := Paper.Checks.lem_spaced_routing_step_reverse_reverse_path_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2))

example (h : Paper.Statements.lem_spaced_routing.step_reverse.reverse_index) : True := by
  obtain ⟨b0, b1, b2, b3, b4, hh⟩ := Paper.Checks.lem_spaced_routing_step_reverse_reverse_index_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) b4 (hh.2.2))

example (h : Paper.Statements.lem_spaced_routing.step_reverse.reverse_part) : True := by
  obtain ⟨b0, b1, b2, b3, hh⟩ := Paper.Checks.lem_spaced_routing_step_reverse_reverse_part_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2))

example (h : Paper.Statements.lem_spaced_routing.step_reverse) : True := by
  obtain ⟨b0, b1, b2, b3, b4, hh⟩ := Paper.Checks.lem_spaced_routing_step_reverse_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) b4 (hh.2.2.1) (hh.2.2.2.1) (hh.2.2.2.2))

example (h : Paper.Statements.lem_spaced_routing.step_final) : True := by
  obtain ⟨τ, q, X, Y, Xq, Yq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    lem_spaced_routing_step_final_hyps
  exact (fun _ => trivial) (h GV τ q X Y h1 h2 h3 h4 h5 h6 h7 Xq Yq h8 h9 h10 h11 h12 h13 h14 h15)

example (h : Paper.Statements.fig_stage2_spaced.caption_top) : True := by
  obtain ⟨D, p, ŵ, len, e, v, L, h1, h2, h3, h4, h5, h6, h7⟩ := fig_stage2_spaced_caption_top_hyps
  exact (fun _ => trivial) (h ℕ D p ŵ len h1 h2 e v h3 h4 L h5 h6 h7)

example (h : Paper.Statements.fig_stage2_spaced.caption_indices) : True := by
  obtain ⟨b0, b1, b2, b3, b4, b5, hh⟩ := Paper.Checks.fig_stage2_spaced_caption_indices_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 b3 (hh.1) (hh.2.1) b4 b5 (hh.2.2.1) (hh.2.2.2.1) (hh.2.2.2.2.1) (hh.2.2.2.2.2.1) (hh.2.2.2.2.2.2))

example (h : Paper.Statements.lem_spaced_path) : True := by
  obtain ⟨b0, b1, b2, hh⟩ := Paper.Checks.lem_spaced_path_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 (hh.1) (hh.2.1) (hh.2.2))

example (h : Paper.Statements.lem_spaced_path.step_Q) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.lem_spaced_path_step_Q_hyps
  exact (fun _ => trivial) (h GV b0 b1 (hh))

example (h : Paper.Statements.lem_spaced_path.step_arcs) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.lem_spaced_path_step_arcs_hyps
  exact (fun _ => trivial) (h GV b0 b1 (hh))

example (h : Paper.Statements.lem_spaced_path.step_connect) : True := by
  obtain ⟨b0, b1, b2, b3, b4, hh⟩ := Paper.Checks.lem_spaced_path_step_connect_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 (hh.1) (hh.2.1) b3 (hh.2.2.1) b4 (hh.2.2.2))

example (h : Paper.Statements.lem_spaced_path.step_concat) : True := by
  obtain ⟨τ, t, u, Qs, Cs, h1, h2, h3, h4, h5⟩ := lem_spaced_path_step_concat_hyps
  exact (fun _ => trivial) (h GV τ t u h1 h2 h3 Qs Cs h4 h5)

example (h : Paper.Statements.lem_close_congestion) : True := by
  obtain ⟨D, w, ℓ, p, ŵ, W, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := lem_close_congestion_hyps
  exact (fun _ => trivial) (h GV D w ℓ h1 h2 p ŵ h3 h4 W h5 h6 h7 h8 h9 h10 h11 h12)

example (h : Paper.Statements.lem_close_congestion.step_paths) : True := by
  obtain ⟨D, W, h1⟩ := lem_close_congestion_step_paths_hyps
  exact (fun _ => trivial) (h GV D W h1)

example (h : Paper.Statements.lem_close_congestion.step_separator) : True := by
  obtain ⟨D, w, ℓ, p, ŵ, W, φ, Z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    lem_close_congestion_step_separator_hyps
  exact (fun _ => trivial) (h GV D w ℓ h1 h2 p ŵ h3 h4 W h5 h6 h7 h8 h9 h10 h11 h12 φ h13 Z h14)

example (h : Paper.Statements.lem_close_congestion.step_linkage) : True := by
  obtain ⟨W, w, h1⟩ := lem_close_congestion_step_linkage_hyps
  exact (fun _ => trivial) (h GV W w h1)

example (h : Paper.Statements.lem_close_congestion.step_degrees) : True := by
  obtain ⟨D, w, ℓ, p, ŵ, W, v, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    lem_close_congestion_step_degrees_hyps
  exact (fun _ => trivial) (h GV D w ℓ h1 h2 p ŵ h3 h4 W h5 h6 h7 h8 h9 h10 h11 h12 v h13 h14)

example (h : Paper.Statements.lem_close_congestion.step_meet_ends) : True := by
  obtain ⟨W, U, Rs, h1, h2⟩ := lem_close_congestion_step_meet_ends_hyps
  exact (fun _ => trivial) (h GV W U h1 Rs h2)

example (h : Paper.Statements.lem_close_congestion.step_cycle) : True := by
  obtain ⟨D, w, ℓ, p, ŵ, W, Rs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    lem_close_congestion_step_cycle_hyps
  exact (fun _ => trivial) (h GV D w ℓ h1 h2 p ŵ h3 h4 W h5 h6 h7 h8 h9 h10 Rs h11 h12 h13)

example (h : Paper.Statements.lem_close_rows) : True := by
  obtain ⟨τ, y₁, y₂, R', h1, h2, h3, h4, h5, h6⟩ := lem_close_rows_hyps
  exact (fun _ => trivial) (h GV τ y₁ y₂ h1 h2 h3 R' h4 h5 h6)

example (h : Paper.Statements.lem_close_rows.step_X1) : True := by
  obtain ⟨τ, y₁, y₂, R', h1, h2, h3, h4, h5⟩ := lem_close_rows_step_X1_hyps
  exact (fun _ => trivial) (h GV τ y₁ y₂ h1 h2 h3 R' h4 h5)

example (h : Paper.Statements.lem_close_rows.step_X2) : True := by
  obtain ⟨τ, y₁, y₂, R', h1, h2, h3, h4, h5, h6⟩ := lem_close_rows_step_X2_hyps
  exact (fun _ => trivial) (h GV τ y₁ y₂ h1 h2 h3 R' h4 h5 h6)

example (h : Paper.Statements.lem_close_rows.step_params) : True := by
  obtain ⟨b0, b1, b2, hh⟩ := Paper.Checks.lem_close_rows_step_params_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 (hh.1) (hh.2.1) (hh.2.2))

example (h : Paper.Statements.lem_close_rows.step_walks) : True := by
  obtain ⟨τ, y₁, y₂, R', X₁, W, h1, h2, h3, h4, h5, h6, h7⟩ := lem_close_rows_step_walks_hyps
  exact (fun _ => trivial) (h GV τ y₁ y₂ h1 h2 h3 R' h4 h5 X₁ h6 W h7)

example (h : Paper.Statements.lem_close_rows.step_visits) : True := by
  obtain ⟨τ, y₁, y₂, R', X₁, W, h1, h2, h3, h4, h5, h6, h7⟩ := lem_close_rows_step_visits_hyps
  exact (fun _ => trivial) (h GV τ y₁ y₂ h1 h2 h3 R' h4 h5 X₁ h6 W h7)

example (h : Paper.Statements.lem_close_rows.step_congestion) : True := by
  obtain ⟨τ, y₁, y₂, R', X₁, W, h1, h2, h3, h4, h5, h6, h7⟩ := lem_close_rows_step_congestion_hyps
  exact (fun _ => trivial) (h GV τ y₁ y₂ h1 h2 h3 R' h4 h5 X₁ h6 W h7)

example (h : Paper.Statements.lem_close_rows.step_apply) : True := by
  obtain ⟨τ, y₁, y₂, W, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := lem_close_rows_step_apply_hyps
  exact (fun _ => trivial) (h GV τ y₁ y₂ h1 h2 h3 W h4 h5 h6 h7 h8 h9 h10 h11)

example (h : Paper.Statements.def_slice.no_condition) : True := by
  obtain ⟨τ, m, Ω, Ω', h1⟩ := def_slice_no_condition_hyps
  exact (fun _ => trivial) (h GV τ m Ω Ω' h1)

example (h : Paper.Statements.fig_stage2_slice.caption) : True := by
  obtain ⟨τ, Ω, j, h1, h2, h3, h4⟩ := fig_stage2_slice_caption_hyps
  exact (fun _ => trivial) (h GV τ Ω j h1 h2 h3 h4)

example (h : Paper.Statements.lem_locate_cut) : True := by
  obtain ⟨τ, m, Ω, h1, h2⟩ := lem_locate_cut_hyps
  exact (fun _ => trivial) (h GV τ m Ω h1 h2)

example (h : Paper.Statements.lem_locate_cut.step_choose) : True := by
  obtain ⟨τ, m, Ω, h1, h2⟩ := lem_locate_cut_step_choose_hyps_S1
  exact (fun _ => trivial) (h GV τ m Ω h1 h2)

example (h : Paper.Statements.lem_locate_cut.step_route) : True := by
  obtain ⟨τ, m, U, U', h1, h2, h3, h4, h5, h6⟩ := lem_locate_cut_step_route_hyps
  exact (fun _ => trivial) (h GV τ m U U' h1 h2 h3 h4 h5 h6)

example (h : Paper.Statements.lem_locate_cut.step_contradiction) : True := by
  obtain ⟨τ, Ω, U, U', L, h1, h2, h3, h4⟩ := lem_locate_cut_step_contradiction_hyps_partial
  exact (fun _ => trivial) (h GV τ Ω U U' L h1 h2 h3 h4)

example (h : Paper.Statements.lem_slice_or_cycle) : True := by
  obtain ⟨b0, b1, b2, hh⟩ := Paper.Checks.lem_slice_or_cycle_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 (hh.1) (hh.2))

example (h : Paper.Statements.lem_slice_or_cycle.step_ends) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.lem_slice_or_cycle_step_ends_hyps
  exact (fun _ => trivial) (h GV b0 b1 (hh))

example (h : Paper.Statements.lem_slice_or_cycle.step_case1) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.lem_slice_or_cycle_step_case1_hyps
  exact (fun _ => trivial) (h GV b0 b1 (hh.1) (hh.2.1) (hh.2.2))

example (h : Paper.Statements.lem_slice_or_cycle.step_case2_Y) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.lem_slice_or_cycle_step_case2_Y_hyps
  exact (fun _ => trivial) (h GV b0 b1 (hh.1) (hh.2.1) (hh.2.2))

example (h : Paper.Statements.lem_slice_or_cycle.step_splice_def) : True := by
  obtain ⟨τ, Ω, Ω', m, h1⟩ := lem_slice_or_cycle_step_splice_def_hyps
  exact (fun _ => trivial) (h GV τ Ω Ω' m h1)

example (h : Paper.Statements.lem_slice_or_cycle.step_splice_closed.union_inter) : True := by
  obtain ⟨R, G, Ω, Ω', h1, h2⟩ := lem_slice_or_cycle_step_splice_closed_union_inter_hyps
  exact (fun _ => trivial) (h GV R G Ω Ω' h1 h2)

example (h : Paper.Statements.lem_slice_or_cycle.step_splice_closed) : True := by
  obtain ⟨τ, Ω, Ω', m, h1, h2⟩ := lem_slice_or_cycle_step_splice_closed_hyps
  exact (fun _ => trivial) (h GV τ Ω Ω' m h1 h2)

example (h : Paper.Statements.lem_slice_or_cycle.step_splice_X) : True := by
  obtain ⟨τ, Ω, Ω', m, h1, h2, h3⟩ := lem_slice_or_cycle_step_splice_X_hyps
  exact (fun _ => trivial) (h GV τ Ω Ω' m h1 h2 h3)

example (h : Paper.Statements.lem_slice_or_cycle.step_splice_slice.agree) : True := by
  obtain ⟨τ, Ω, Ω', m, h1⟩ := lem_slice_or_cycle_step_splice_slice_agree_hyps
  exact (fun _ => trivial) (h GV τ Ω Ω' m h1)

example (h : Paper.Statements.lem_slice_or_cycle.step_splice_slice) : True := by
  obtain ⟨τ, Ω, Ω', m, q, q', h1, h2, h3, h4, h5, h6, h7⟩ := lem_slice_or_cycle_step_splice_slice_hyps
  exact (fun _ => trivial) (h GV τ Ω Ω' m q q' h1 h2 h3 h4 h5 h6 h7)

example (h : Paper.Statements.lem_slice_or_cycle.step_segment) : True := by
  obtain ⟨τ, Ω, Ω', Q, h1, h2, h3, h4⟩ := lem_slice_or_cycle_step_segment_hyps
  exact (fun _ => trivial) (h GV τ Ω Ω' h1 h2 h3 Q h4)

example (h : Paper.Statements.lem_slice_or_cycle.step_arc_in_D0) : True := by
  obtain ⟨τ, i, Q, k, u, v, h1, h2, h3, h4, h5, h6, h7⟩ := lem_slice_or_cycle_step_arc_in_D0_hyps
  exact (fun _ => trivial) (h GV τ i h1 h2 Q h3 k u v h4 h5 h6 h7)

example (h : Paper.Statements.lem_slice_or_cycle.step_high_suffix) : True := by
  obtain ⟨τ, i, m, Q, a, b, k, k', x, x', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    lem_slice_or_cycle_step_high_suffix_hyps
  exact (fun _ => trivial) (h GV τ i m h1 h2 Q h3 a b h4 k k' x x' h5 h6 h7 h8 h9 h10)

example (h : Paper.Statements.lem_slice_or_cycle.step_nonsimple) : True := by
  obtain ⟨b0, b1, b2, b3, hh⟩ := Paper.Checks.lem_slice_or_cycle_step_nonsimple_hyps
  exact (fun _ => trivial) (h GV b0 b1 b2 (hh.1) (hh.2.1) b3 (hh.2.2.1) (hh.2.2.2))

example (h : Paper.Statements.lem_slice_or_cycle.step_close.meet) : True := by
  obtain ⟨τ, i, m, y₁, Q, k, u, v, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    lem_slice_or_cycle_step_close_meet_hyps
  exact (fun _ => trivial) (h GV τ i m y₁ h1 h2 h3 h4 Q h5 k u v h6 h7 h8 h9 h10 h11)

example (h : Paper.Statements.fig_stage2_splice.caption_arc) : True := by
  obtain ⟨τ, i, m, Q, k, u, v, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    fig_stage2_splice_caption_arc_hyps
  exact (fun _ => trivial) (h GV τ i m h1 h2 Q h3 k u v h4 h5 h6 h7 h8 h9)

example (h : Paper.Statements.fig_stage2_splice.caption_sample) : True := (fun _ => trivial) (h.2 0)

example (h : Paper.Statements.lem_slice_or_cycle.step_close) : True := by
  obtain ⟨τ, i, m, y₁, h1, h2, h3, h4, h5, h6, h7⟩ := lem_slice_or_cycle_step_close_hyps
  exact (fun _ => trivial) (h GV τ i m y₁ h1 h2 h3 h4 h5 h6 h7)

example (h : Paper.Statements.lem_slice_or_cycle.step_single) : True := by
  obtain ⟨b0, b1, hh⟩ := Paper.Checks.lem_slice_or_cycle_step_single_hyps
  exact (fun _ => trivial) (h GV b0 b1 (hh.1) (hh.2))

example (h : Paper.Statements.lem_slice_or_cycle.step_nesting) : True := by
  obtain ⟨τ, d, q, h1, h2, h3⟩ := lem_slice_or_cycle_step_nesting_hyps
  exact (fun _ => trivial) (h GV τ d q h1 h2 h3)

end Paper.Checks
