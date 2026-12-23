import Paper.Proofs.Algorithms
import Paper.Proofs.AnchorPrep1
import Paper.Proofs.AnchorPrep1_2
import Paper.Proofs.AnchorPrep1_3
import Paper.Proofs.AnchorPrep1_4
import Paper.Proofs.Chains
import Paper.Proofs.Chains_2
import Paper.Proofs.Chains_3
import Paper.Proofs.CloseGridContract
import Paper.Proofs.CloseGridStair
import Paper.Proofs.Density1
import Paper.Proofs.Density1_2
import Paper.Proofs.Density1_3
import Paper.Proofs.Density2
import Paper.Proofs.Density2_2
import Paper.Proofs.Density2_3
import Paper.Proofs.Density2_4
import Paper.Proofs.EmbedStage1Intro
import Paper.Proofs.EmbedStage1Intro_2
import Paper.Proofs.EmbedStage1Intro_3
import Paper.Proofs.Geo
import Paper.Proofs.Geo_2
import Paper.Proofs.IntroGrid
import Paper.Proofs.IntroObs26
import Paper.Proofs.IntroQ64
import Paper.Proofs.Main
import Paper.Proofs.Main_2
import Paper.Proofs.Main_3
import Paper.Proofs.Main_4
import Paper.Proofs.PrelimDigraphs
import Paper.Proofs.PrelimDigraphs_2
import Paper.Proofs.PrelimGrid
import Paper.Proofs.PrelimGrid_2
import Paper.Proofs.PrelimGrid_3
import Paper.Proofs.PrelimTextbookWL
import Paper.Proofs.PrelimTextbookWL_2
import Paper.Proofs.Prep2
import Paper.Proofs.Stage2a1
import Paper.Proofs.Stage2a1_2
import Paper.Proofs.Stage2a1_3
import Paper.Proofs.Stage2a1_4
import Paper.Proofs.Stage2a2
import Paper.Proofs.Stage2b1
import Paper.Proofs.Stage2b2
import Paper.Proofs.Stage2b2_2
import Paper.Proofs.Stage2b2_3
import Paper.Proofs.Stage2b2_4
import Paper.Proofs.Stage3a1
import Paper.Proofs.Stage3a2
import Paper.Proofs.Stage3a2_2
import Paper.Proofs.Stage3a2_3
import Paper.Proofs.Stage3aUnion
import Paper.Proofs.Stage3b1
import Paper.Proofs.Stage3b1_2
import Paper.Proofs.Stage3b1_3
import Paper.Proofs.Stage3b1_4
import Paper.Proofs.Stage3b2
import Paper.Proofs.Stage3b2_2
import Paper.Proofs.Stage3b2_3
import Paper.Proofs.Stage3b2_4
import Paper.Proofs.Time
import Paper.Proofs.Time_2

/-!
# Composition of the proofs

For every claim `X`, `Paper.Main.X` derives `Paper.Statements.X` from the cited results alone, by
composing the proofs `Paper.Proofs.*` along the dependency graph. Generated from the hypotheses of the
proofs.
-/

theorem Paper.Main.eq_dense_params.closed_forms  :
    Paper.Statements.eq_dense_params.closed_forms :=
  Paper.Proofs.eq_dense_params.closed_forms

theorem Paper.Main.sec_stage2_check.dense_params_valid  :
    Paper.Statements.sec_stage2_check.dense_params_valid :=
  Paper.Proofs.sec_stage2_check.dense_params_valid

theorem Paper.Main.sec_stage2_check.a_value  :
    Paper.Statements.sec_stage2_check.a_value :=
  Paper.Proofs.sec_stage2_check.a_value (Paper.Main.sec_stage2_check.dense_params_valid)

theorem Paper.Main.sec_stage2_check.nstar_gamma_closed  :
    Paper.Statements.sec_stage2_check.nstar_gamma_closed :=
  Paper.Proofs.sec_stage2_check.nstar_gamma_closed (Paper.Main.eq_dense_params.closed_forms) (Paper.Main.sec_stage2_check.dense_params_valid) (Paper.Main.sec_stage2_check.a_value)

theorem Paper.Main.sec_stage2_check.P_g_closed  :
    Paper.Statements.sec_stage2_check.P_g_closed :=
  Paper.Proofs.sec_stage2_check.P_g_closed

theorem Paper.Main.sec_stage2_check.nstar_reserve  :
    Paper.Statements.sec_stage2_check.nstar_reserve :=
  Paper.Proofs.sec_stage2_check.nstar_reserve (Paper.Main.sec_stage2_check.nstar_gamma_closed) (Paper.Main.sec_stage2_check.P_g_closed)

theorem Paper.Main.eq_stage2_reserves.nstar_ge  :
    Paper.Statements.eq_stage2_reserves.nstar_ge :=
  Paper.Proofs.eq_stage2_reserves.nstar_ge (Paper.Main.sec_stage2_check.nstar_reserve)

theorem Paper.Main.eq_stage2_closed  :
    Paper.Statements.eq_stage2_closed :=
  Paper.Proofs.eq_stage2_closed (Paper.Main.sec_stage2_check.nstar_gamma_closed)

theorem Paper.Main.sec_stage2_check.gamma_reserve  :
    Paper.Statements.sec_stage2_check.gamma_reserve :=
  Paper.Proofs.sec_stage2_check.gamma_reserve (Paper.Main.sec_stage2_check.nstar_gamma_closed) (Paper.Main.eq_stage2_closed)

theorem Paper.Main.eq_stage2_reserves.gamma_ge  :
    Paper.Statements.eq_stage2_reserves.gamma_ge :=
  Paper.Proofs.eq_stage2_reserves.gamma_ge (Paper.Main.sec_stage2_check.gamma_reserve)

theorem Paper.Main.sec_stage2_params.setting_values  :
    Paper.Statements.sec_stage2_params.setting_values :=
  Paper.Proofs.sec_stage2_params.setting_values

theorem Paper.Main.sec_stage2_base.normalized_base_path  :
    Paper.Statements.sec_stage2_base.normalized_base_path :=
  Paper.Proofs.sec_stage2_base.normalized_base_path

theorem Paper.Main.sec_prelim_digraphs.linkage_distinct_ends  :
    Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends :=
  Paper.Proofs.sec_prelim_digraphs.linkage_distinct_ends

theorem Paper.Main.sec_prelim_digraphs.linkage_card  :
    Paper.Statements.sec_prelim_digraphs.linkage_card :=
  Paper.Proofs.sec_prelim_digraphs.linkage_card (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends)

theorem Paper.Main.sec_stage2_linkages.rows_order  :
    Paper.Statements.sec_stage2_linkages.rows_order :=
  Paper.Proofs.sec_stage2_linkages.rows_order (Paper.Main.sec_stage2_base.normalized_base_path) (Paper.Main.sec_prelim_digraphs.linkage_card)

theorem Paper.Main.lem_order_at_cut.step_ii_segment  :
    Paper.Statements.lem_order_at_cut.step_ii_segment :=
  Paper.Proofs.lem_order_at_cut.step_ii_segment

theorem Paper.Main.lem_order_at_cut.step_ii_prefix  :
    Paper.Statements.lem_order_at_cut.step_ii_prefix :=
  Paper.Proofs.lem_order_at_cut.step_ii_prefix (Paper.Main.lem_order_at_cut.step_ii_segment)

theorem Paper.Main.lem_order_at_cut.step_ii_X  :
    Paper.Statements.lem_order_at_cut.step_ii_X :=
  Paper.Proofs.lem_order_at_cut.step_ii_X (Paper.Main.lem_order_at_cut.step_ii_segment)

theorem Paper.Main.lem_order_at_cut.ii  :
    Paper.Statements.lem_order_at_cut.ii :=
  Paper.Proofs.lem_order_at_cut.ii (Paper.Main.lem_order_at_cut.step_ii_segment) (Paper.Main.lem_order_at_cut.step_ii_prefix) (Paper.Main.lem_order_at_cut.step_ii_X)

theorem Paper.Main.lem_order_at_cut.step_i_arc  :
    Paper.Statements.lem_order_at_cut.step_i_arc :=
  Paper.Proofs.lem_order_at_cut.step_i_arc

theorem Paper.Main.lem_order_at_cut.step_i_suffix  :
    Paper.Statements.lem_order_at_cut.step_i_suffix :=
  Paper.Proofs.lem_order_at_cut.step_i_suffix (Paper.Main.lem_order_at_cut.step_i_arc)

theorem Paper.Main.obs_prefix.i  :
    Paper.Statements.obs_prefix.i :=
  Paper.Proofs.obs_prefix.i

theorem Paper.Main.lem_order_at_cut.i  :
    Paper.Statements.lem_order_at_cut.i :=
  Paper.Proofs.lem_order_at_cut.i (Paper.Main.lem_order_at_cut.step_i_suffix) (Paper.Main.obs_prefix.i)

theorem Paper.Main.sec_stage2_slab.bef_nested  :
    Paper.Statements.sec_stage2_slab.bef_nested :=
  Paper.Proofs.sec_stage2_slab.bef_nested

theorem Paper.Main.sec_stage2_slab.slab_nested  :
    Paper.Statements.sec_stage2_slab.slab_nested :=
  Paper.Proofs.sec_stage2_slab.slab_nested (Paper.Main.sec_stage2_slab.bef_nested)

theorem Paper.Main.lem_ordered_middle.om_row_forward.step_prefixes  :
    Paper.Statements.lem_ordered_middle.om_row_forward.step_prefixes :=
  Paper.Proofs.lem_ordered_middle.om_row_forward.step_prefixes (Paper.Main.lem_order_at_cut.ii) (Paper.Main.lem_order_at_cut.i) (Paper.Main.sec_stage2_slab.slab_nested)

theorem Paper.Main.sec_stage2_base.f_well_defined  :
    Paper.Statements.sec_stage2_base.f_well_defined :=
  Paper.Proofs.sec_stage2_base.f_well_defined

theorem Paper.Main.sec_stage2_base.arc_index  :
    Paper.Statements.sec_stage2_base.arc_index :=
  Paper.Proofs.sec_stage2_base.arc_index (Paper.Main.sec_stage2_base.f_well_defined)

theorem Paper.Main.sec_prelim_digraphs.monotone_on_arcs  :
    Paper.Statements.sec_prelim_digraphs.monotone_on_arcs :=
  Paper.Proofs.sec_prelim_digraphs.monotone_on_arcs

theorem Paper.Main.eq_stage2_monotone  :
    Paper.Statements.eq_stage2_monotone :=
  Paper.Proofs.eq_stage2_monotone (Paper.Main.sec_stage2_base.arc_index) (Paper.Main.sec_prelim_digraphs.monotone_on_arcs)

theorem Paper.Main.sec_stage2_base.image_interval  :
    Paper.Statements.sec_stage2_base.image_interval :=
  Paper.Proofs.sec_stage2_base.image_interval (Paper.Main.eq_stage2_monotone)

theorem Paper.Main.sec_stage2_linkages.forward_index  :
    Paper.Statements.sec_stage2_linkages.forward_index :=
  Paper.Proofs.sec_stage2_linkages.forward_index (Paper.Main.sec_stage2_base.f_well_defined) (Paper.Main.sec_stage2_base.image_interval)

theorem Paper.Main.eq_stage2_forward  :
    Paper.Statements.eq_stage2_forward :=
  Paper.Proofs.eq_stage2_forward (Paper.Main.sec_stage2_linkages.forward_index)

theorem Paper.Main.sec_stage2_slab.window_vs_spacer  :
    Paper.Statements.sec_stage2_slab.window_vs_spacer :=
  Paper.Proofs.sec_stage2_slab.window_vs_spacer

theorem Paper.Main.sec_stage2_slab.good_window_sides  :
    Paper.Statements.sec_stage2_slab.good_window_sides :=
  Paper.Proofs.sec_stage2_slab.good_window_sides (Paper.Main.sec_stage2_slab.bef_nested) (Paper.Main.sec_stage2_slab.window_vs_spacer)

theorem Paper.Main.lem_ordered_middle.om_slab  :
    Paper.Statements.lem_ordered_middle.om_slab :=
  Paper.Proofs.lem_ordered_middle.om_slab (Paper.Main.sec_stage2_slab.good_window_sides) (Paper.Main.sec_stage2_slab.window_vs_spacer)

theorem Paper.Main.lem_good_windows.step_sides  :
    Paper.Statements.lem_good_windows.step_sides :=
  Paper.Proofs.lem_good_windows.step_sides (Paper.Main.sec_stage2_slab.window_vs_spacer)

theorem Paper.Main.sec_stage2_slab.windows_disjoint  :
    Paper.Statements.sec_stage2_slab.windows_disjoint :=
  Paper.Proofs.sec_stage2_slab.windows_disjoint

theorem Paper.Main.sec_stage2_base.part_vertices  :
    Paper.Statements.sec_stage2_base.part_vertices :=
  Paper.Proofs.sec_stage2_base.part_vertices

theorem Paper.Main.sec_stage2_slab.layout_cover  :
    Paper.Statements.sec_stage2_slab.layout_cover :=
  Paper.Proofs.sec_stage2_slab.layout_cover

theorem Paper.Main.sec_stage2_check.ell2_strict  :
    Paper.Statements.sec_stage2_check.ell2_strict :=
  Paper.Proofs.sec_stage2_check.ell2_strict (Paper.Main.eq_stage2_closed)

theorem Paper.Main.eq_stage2_more.ell2_gt  :
    Paper.Statements.eq_stage2_more.ell2_gt :=
  Paper.Proofs.eq_stage2_more.ell2_gt (Paper.Main.sec_stage2_check.ell2_strict)

theorem Paper.Main.eq_stage2_more.ell_ge  :
    Paper.Statements.eq_stage2_more.ell_ge :=
  Paper.Proofs.eq_stage2_more.ell_ge

theorem Paper.Main.rem_closing_size.step_b  :
    Paper.Statements.rem_closing_size.step_b :=
  Paper.Proofs.rem_closing_size.step_b (Paper.Main.eq_stage2_closed)

theorem Paper.Main.sec_stage2_check.more_small  :
    Paper.Statements.sec_stage2_check.more_small :=
  Paper.Proofs.sec_stage2_check.more_small (Paper.Main.sec_stage2_check.P_g_closed) (Paper.Main.rem_closing_size.step_b)

theorem Paper.Main.eq_stage2_more.bg_ge  :
    Paper.Statements.eq_stage2_more.bg_ge :=
  Paper.Proofs.eq_stage2_more.bg_ge (Paper.Main.sec_stage2_check.more_small)

theorem Paper.Main.sec_stage2_slab.layout_bounds  :
    Paper.Statements.sec_stage2_slab.layout_bounds :=
  Paper.Proofs.sec_stage2_slab.layout_bounds (Paper.Main.eq_stage2_more.ell2_gt) (Paper.Main.eq_stage2_more.ell_ge) (Paper.Main.eq_stage2_more.bg_ge) (Paper.Main.sec_stage2_params.setting_values)

theorem Paper.Main.eq_stage2_layout  :
    Paper.Statements.eq_stage2_layout :=
  Paper.Proofs.eq_stage2_layout (Paper.Main.sec_stage2_slab.layout_cover) (Paper.Main.sec_stage2_slab.layout_bounds)

theorem Paper.Main.lem_good_windows.step_excluded  :
    Paper.Statements.lem_good_windows.step_excluded :=
  Paper.Proofs.lem_good_windows.step_excluded (Paper.Main.lem_good_windows.step_sides) (Paper.Main.sec_stage2_slab.windows_disjoint) (Paper.Main.sec_stage2_base.part_vertices) (Paper.Main.eq_stage2_layout) (Paper.Main.sec_stage2_slab.window_vs_spacer)

theorem Paper.Main.lem_good_windows.step_count  :
    Paper.Statements.lem_good_windows.step_count :=
  Paper.Proofs.lem_good_windows.step_count

theorem Paper.Main.lem_good_windows  :
    Paper.Statements.lem_good_windows :=
  Paper.Proofs.lem_good_windows (Paper.Main.lem_good_windows.step_excluded) (Paper.Main.lem_good_windows.step_count)

theorem Paper.Main.eq_stage2_more.P_pos  :
    Paper.Statements.eq_stage2_more.P_pos :=
  Paper.Proofs.eq_stage2_more.P_pos (Paper.Main.sec_stage2_check.more_small)

theorem Paper.Main.lem_ordered_middle.om_row_forward.step_meets_slab  :
    Paper.Statements.lem_ordered_middle.om_row_forward.step_meets_slab :=
  Paper.Proofs.lem_ordered_middle.om_row_forward.step_meets_slab (Paper.Main.eq_stage2_forward) (Paper.Main.lem_ordered_middle.om_slab) (Paper.Main.lem_good_windows) (Paper.Main.eq_stage2_more.P_pos) (Paper.Main.eq_stage2_layout)

theorem Paper.Main.obs_prefix.ii  :
    Paper.Statements.obs_prefix.ii :=
  Paper.Proofs.obs_prefix.ii

theorem Paper.Main.obs_subpath.i  :
    Paper.Statements.obs_subpath.i :=
  Paper.Proofs.obs_subpath.i

theorem Paper.Main.obs_subpath.i_arcs  :
    Paper.Statements.obs_subpath.i_arcs :=
  Paper.Proofs.obs_subpath.i_arcs (Paper.Main.obs_subpath.i)

theorem Paper.Main.sec_prelim_digraphs.subpath_wd  :
    Paper.Statements.sec_prelim_digraphs.subpath_wd :=
  Paper.Proofs.sec_prelim_digraphs.subpath_wd

theorem Paper.Main.lem_ordered_middle.om_row_forward.step_interval  :
    Paper.Statements.lem_ordered_middle.om_row_forward.step_interval :=
  Paper.Proofs.lem_ordered_middle.om_row_forward.step_interval (Paper.Main.lem_ordered_middle.om_row_forward.step_prefixes) (Paper.Main.lem_ordered_middle.om_row_forward.step_meets_slab) (Paper.Main.obs_prefix.ii) (Paper.Main.obs_subpath.i_arcs) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.sec_stage2_slab.lies_in_iff  :
    Paper.Statements.sec_stage2_slab.lies_in_iff :=
  Paper.Proofs.sec_stage2_slab.lies_in_iff (Paper.Main.sec_stage2_base.part_vertices) (Paper.Main.sec_stage2_base.f_well_defined)

theorem Paper.Main.lem_ordered_middle.om_row_forward.step_order  :
    Paper.Statements.lem_ordered_middle.om_row_forward.step_order :=
  Paper.Proofs.lem_ordered_middle.om_row_forward.step_order (Paper.Main.lem_ordered_middle.om_row_forward.step_interval) (Paper.Main.lem_ordered_middle.om_row_forward.step_prefixes) (Paper.Main.lem_ordered_middle.om_slab) (Paper.Main.sec_stage2_slab.lies_in_iff) (Paper.Main.sec_stage2_slab.layout_cover) (Paper.Main.sec_stage2_slab.layout_bounds)

theorem Paper.Main.lem_ordered_middle.om_row  :
    Paper.Statements.lem_ordered_middle.om_row :=
  Paper.Proofs.lem_ordered_middle.om_row (Paper.Main.lem_ordered_middle.om_row_forward.step_interval) (Paper.Main.lem_ordered_middle.om_row_forward.step_order)

theorem Paper.Main.lem_ordered_middle.om_forward  :
    Paper.Statements.lem_ordered_middle.om_forward :=
  Paper.Proofs.lem_ordered_middle.om_forward (Paper.Main.lem_ordered_middle.om_row_forward.step_interval) (Paper.Main.lem_ordered_middle.om_row_forward.step_order)

theorem Paper.Main.sec_prelim_digraphs.path_subgraph  :
    Paper.Statements.sec_prelim_digraphs.path_subgraph :=
  Paper.Proofs.sec_prelim_digraphs.path_subgraph

theorem Paper.Main.lem_ordered_middle.om_linkages.step_linkages  :
    Paper.Statements.lem_ordered_middle.om_linkages.step_linkages :=
  Paper.Proofs.lem_ordered_middle.om_linkages.step_linkages (Paper.Main.lem_ordered_middle.om_row) (Paper.Main.lem_ordered_middle.om_forward) (Paper.Main.sec_stage2_linkages.rows_order) (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_ordered_middle.om_linkages.step_retained  :
    Paper.Statements.lem_ordered_middle.om_linkages.step_retained :=
  Paper.Proofs.lem_ordered_middle.om_linkages.step_retained

theorem Paper.Main.eq_stage2_more.h_sub  :
    Paper.Statements.eq_stage2_more.h_sub :=
  Paper.Proofs.eq_stage2_more.h_sub (Paper.Main.sec_stage2_check.gamma_reserve)

theorem Paper.Main.lem_ordered_middle.om_linkages  :
    Paper.Statements.lem_ordered_middle.om_linkages :=
  Paper.Proofs.lem_ordered_middle.om_linkages (Paper.Main.lem_ordered_middle.om_linkages.step_linkages) (Paper.Main.lem_ordered_middle.om_linkages.step_retained) (Paper.Main.eq_stage2_more.h_sub) (Paper.Main.sec_stage2_params.setting_values)

theorem Paper.Main.clm_stage2_step1.step_counts  :
    Paper.Statements.clm_stage2_step1.step_counts :=
  Paper.Proofs.clm_stage2_step1.step_counts (Paper.Main.eq_stage2_reserves.nstar_ge) (Paper.Main.eq_stage2_reserves.gamma_ge) (Paper.Main.sec_stage2_params.setting_values) (Paper.Main.sec_stage2_linkages.rows_order) (Paper.Main.lem_ordered_middle.om_linkages)

theorem Paper.Main.clm_stage2_step1.step_hole_case  :
    Paper.Statements.clm_stage2_step1.step_hole_case :=
  Paper.Proofs.clm_stage2_step1.step_hole_case

theorem Paper.Main.def_closing_params.h0_eq  :
    Paper.Statements.def_closing_params.h0_eq :=
  Paper.Proofs.def_closing_params.h0_eq

theorem Paper.Main.eq_stage2_hole_reserves.n1_eq  :
    Paper.Statements.eq_stage2_hole_reserves.n1_eq :=
  Paper.Proofs.eq_stage2_hole_reserves.n1_eq (Paper.Main.def_closing_params.h0_eq)

theorem Paper.Main.thm_hole.step_families  :
    Paper.Statements.thm_hole.step_families :=
  Paper.Proofs.thm_hole.step_families (Paper.Main.lem_ordered_middle.om_linkages) (Paper.Main.eq_stage2_hole_reserves.n1_eq)

theorem Paper.Main.thm_hole.step_lines_meet_clusters  :
    Paper.Statements.thm_hole.step_lines_meet_clusters :=
  Paper.Proofs.thm_hole.step_lines_meet_clusters (Paper.Main.lem_ordered_middle.om_slab) (Paper.Main.eq_stage2_forward) (Paper.Main.eq_stage2_layout)

theorem Paper.Main.eq_stage2_bands  :
    Paper.Statements.eq_stage2_bands :=
  Paper.Proofs.eq_stage2_bands

theorem Paper.Main.lem_spaced_path.step_Q  :
    Paper.Statements.lem_spaced_path.step_Q :=
  Paper.Proofs.lem_spaced_path.step_Q (Paper.Main.sec_stage2_base.f_well_defined)

theorem Paper.Main.obs_full_linkage  :
    Paper.Statements.obs_full_linkage :=
  Paper.Proofs.obs_full_linkage (Paper.Main.sec_prelim_digraphs.linkage_card)

theorem Paper.Main.sec_stage2_base.joining_arcs  :
    Paper.Statements.sec_stage2_base.joining_arcs :=
  Paper.Proofs.sec_stage2_base.joining_arcs (Paper.Main.obs_full_linkage)

theorem Paper.Main.lem_spaced_path.step_arcs  :
    Paper.Statements.lem_spaced_path.step_arcs :=
  Paper.Proofs.lem_spaced_path.step_arcs (Paper.Main.sec_stage2_base.joining_arcs)

theorem Paper.Main.def_part.special  :
    Paper.Statements.def_part.special :=
  Paper.Proofs.def_part.special

theorem Paper.Main.lem_consecutive.case_eq  :
    Paper.Statements.lem_consecutive.case_eq :=
  Paper.Proofs.lem_consecutive.case_eq (Paper.Main.def_part.special)

theorem Paper.Main.sec_prelim_wl.index_shift  :
    Paper.Statements.sec_prelim_wl.index_shift :=
  Paper.Proofs.sec_prelim_wl.index_shift

theorem Paper.Main.lem_consecutive (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.lem_consecutive :=
  Paper.Proofs.lem_consecutive c_HKMM26a_lem_8_4 (Paper.Main.lem_consecutive.case_eq) (Paper.Main.sec_prelim_wl.index_shift)

theorem Paper.Main.lem_spaced_path.step_connect (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.lem_spaced_path.step_connect :=
  Paper.Proofs.lem_spaced_path.step_connect (Paper.Main.lem_consecutive c_HKMM26a_lem_8_4)

theorem Paper.Main.sec_stage2_base.part_disjoint  :
    Paper.Statements.sec_stage2_base.part_disjoint :=
  Paper.Proofs.sec_stage2_base.part_disjoint (Paper.Main.sec_stage2_base.part_vertices)

theorem Paper.Main.lem_spaced_path.step_concat  :
    Paper.Statements.lem_spaced_path.step_concat :=
  Paper.Proofs.lem_spaced_path.step_concat (Paper.Main.sec_stage2_base.part_disjoint)

theorem Paper.Main.lem_spaced_path (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.lem_spaced_path :=
  Paper.Proofs.lem_spaced_path (Paper.Main.lem_spaced_path.step_Q) (Paper.Main.lem_spaced_path.step_arcs) (Paper.Main.lem_spaced_path.step_connect c_HKMM26a_lem_8_4) (Paper.Main.lem_spaced_path.step_concat)

theorem Paper.Main.thm_hole.step_choose (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.thm_hole.step_choose :=
  Paper.Proofs.thm_hole.step_choose (Paper.Main.thm_hole.step_lines_meet_clusters) (Paper.Main.eq_stage2_bands) (Paper.Main.lem_spaced_path c_HKMM26a_lem_8_4) (Paper.Main.sec_stage2_base.f_well_defined) (Paper.Main.eq_stage2_layout)

theorem Paper.Main.thm_hole.step_sweep_exists  :
    Paper.Statements.thm_hole.step_sweep_exists :=
  Paper.Proofs.thm_hole.step_sweep_exists

theorem Paper.Main.thm_hole.step_sweep  :
    Paper.Statements.thm_hole.step_sweep :=
  Paper.Proofs.thm_hole.step_sweep (Paper.Main.thm_hole.step_families)

theorem Paper.Main.thm_hole.step_common_type  :
    Paper.Statements.thm_hole.step_common_type :=
  Paper.Proofs.thm_hole.step_common_type (Paper.Main.thm_hole.step_sweep)

theorem Paper.Main.thm_hole.step_sweeps_slab_disjoint  :
    Paper.Statements.thm_hole.step_sweeps_slab_disjoint :=
  Paper.Proofs.thm_hole.step_sweeps_slab_disjoint (Paper.Main.lem_ordered_middle.om_slab) (Paper.Main.sec_stage2_slab.windows_disjoint) (Paper.Main.sec_stage2_base.part_disjoint) (Paper.Main.eq_stage2_layout)

theorem Paper.Main.thm_hole.step_types  :
    Paper.Statements.thm_hole.step_types :=
  Paper.Proofs.thm_hole.step_types

theorem Paper.Main.thm_hole.step_groups  :
    Paper.Statements.thm_hole.step_groups :=
  Paper.Proofs.thm_hole.step_groups (Paper.Main.eq_stage2_hole_reserves.n1_eq)

theorem Paper.Main.thm_hole.step_few_groups_met  :
    Paper.Statements.thm_hole.step_few_groups_met :=
  Paper.Proofs.thm_hole.step_few_groups_met

theorem Paper.Main.thm_hole.step_many_avoided  :
    Paper.Statements.thm_hole.step_many_avoided :=
  Paper.Proofs.thm_hole.step_many_avoided

theorem Paper.Main.thm_hole.step_group_Z  :
    Paper.Statements.thm_hole.step_group_Z :=
  Paper.Proofs.thm_hole.step_group_Z

theorem Paper.Main.lem_ordered_middle.om_order.step_sides  :
    Paper.Statements.lem_ordered_middle.om_order.step_sides :=
  Paper.Proofs.lem_ordered_middle.om_order.step_sides (Paper.Main.sec_stage2_slab.bef_nested)

theorem Paper.Main.lem_ordered_middle.om_order.step_prefix  :
    Paper.Statements.lem_ordered_middle.om_order.step_prefix :=
  Paper.Proofs.lem_ordered_middle.om_order.step_prefix (Paper.Main.lem_order_at_cut.ii)

theorem Paper.Main.lem_ordered_middle.om_order  :
    Paper.Statements.lem_ordered_middle.om_order :=
  Paper.Proofs.lem_ordered_middle.om_order (Paper.Main.lem_ordered_middle.om_order.step_sides) (Paper.Main.lem_ordered_middle.om_order.step_prefix) (Paper.Main.sec_stage2_slab.lies_in_iff) (Paper.Main.sec_stage2_slab.layout_cover) (Paper.Main.sec_stage2_slab.layout_bounds)

theorem Paper.Main.thm_hole.step_order  :
    Paper.Statements.thm_hole.step_order :=
  Paper.Proofs.thm_hole.step_order (Paper.Main.eq_stage2_monotone) (Paper.Main.lem_ordered_middle.om_order) (Paper.Main.lem_ordered_middle.om_row) (Paper.Main.lem_ordered_middle.om_forward) (Paper.Main.sec_stage2_base.part_vertices) (Paper.Main.sec_stage2_base.f_well_defined) (Paper.Main.eq_stage2_layout)

theorem Paper.Main.thm_hole.step_pieces  :
    Paper.Statements.thm_hole.step_pieces :=
  Paper.Proofs.thm_hole.step_pieces (Paper.Main.thm_hole.step_order) (Paper.Main.thm_hole.step_families)

theorem Paper.Main.thm_hole.step_windows_disjoint  :
    Paper.Statements.thm_hole.step_windows_disjoint :=
  Paper.Proofs.thm_hole.step_windows_disjoint (Paper.Main.thm_hole.step_pieces) (Paper.Main.thm_hole.step_families) (Paper.Main.sec_stage2_slab.windows_disjoint) (Paper.Main.sec_stage2_base.part_disjoint) (Paper.Main.sec_stage2_slab.layout_bounds)

theorem Paper.Main.thm_hole.step_windowed_web  :
    Paper.Statements.thm_hole.step_windowed_web :=
  Paper.Proofs.thm_hole.step_windowed_web (Paper.Main.thm_hole.step_windows_disjoint) (Paper.Main.thm_hole.step_pieces) (Paper.Main.thm_hole.step_families)

theorem Paper.Main.lem_prune.step_subset  :
    Paper.Statements.lem_prune.step_subset :=
  Paper.Proofs.lem_prune.step_subset

theorem Paper.Main.lem_prune.step_not_rare  :
    Paper.Statements.lem_prune.step_not_rare :=
  Paper.Proofs.lem_prune.step_not_rare

theorem Paper.Main.lem_prune.step_chain  :
    Paper.Statements.lem_prune.step_chain :=
  Paper.Proofs.lem_prune.step_chain (Paper.Main.lem_prune.step_subset) (Paper.Main.lem_prune.step_not_rare)

theorem Paper.Main.lem_prune.step_injection  :
    Paper.Statements.lem_prune.step_injection :=
  Paper.Proofs.lem_prune.step_injection

theorem Paper.Main.lem_prune.step_sum  :
    Paper.Statements.lem_prune.step_sum :=
  Paper.Proofs.lem_prune.step_sum (Paper.Main.lem_prune.step_injection)

theorem Paper.Main.lem_prune.step_count  :
    Paper.Statements.lem_prune.step_count :=
  Paper.Proofs.lem_prune.step_count

theorem Paper.Main.lem_prune  :
    Paper.Statements.lem_prune :=
  Paper.Proofs.lem_prune (Paper.Main.lem_prune.step_chain) (Paper.Main.lem_prune.step_sum) (Paper.Main.lem_prune.step_count)

theorem Paper.Main.sec_stage2_check.hole_reserves  :
    Paper.Statements.sec_stage2_check.hole_reserves :=
  Paper.Proofs.sec_stage2_check.hole_reserves

theorem Paper.Main.eq_stage2_hole_reserves.m1_gt  :
    Paper.Statements.eq_stage2_hole_reserves.m1_gt :=
  Paper.Proofs.eq_stage2_hole_reserves.m1_gt (Paper.Main.sec_stage2_check.hole_reserves)

theorem Paper.Main.thm_hole.step_pairs_prune  :
    Paper.Statements.thm_hole.step_pairs_prune :=
  Paper.Proofs.thm_hole.step_pairs_prune (Paper.Main.thm_hole.step_windowed_web) (Paper.Main.lem_prune) (Paper.Main.eq_stage2_hole_reserves.m1_gt) (Paper.Main.thm_hole.step_families)

theorem Paper.Main.thm_hole.step_sum  :
    Paper.Statements.thm_hole.step_sum :=
  Paper.Proofs.thm_hole.step_sum (Paper.Main.thm_hole.step_families)

theorem Paper.Main.prop_grv.step_bound  :
    Paper.Statements.prop_grv.step_bound :=
  Paper.Proofs.prop_grv.step_bound (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.sec_prelim_digraphs.trivial_path  :
    Paper.Statements.sec_prelim_digraphs.trivial_path :=
  Paper.Proofs.sec_prelim_digraphs.trivial_path

theorem Paper.Main.prop_grv (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) :
    Paper.Statements.prop_grv :=
  Paper.Proofs.prop_grv c_BangJensenG02_thm_8_4_1 (Paper.Main.prop_grv.step_bound) (Paper.Main.sec_prelim_digraphs.trivial_path)

theorem Paper.Main.lem_levels.step_no_long_path  :
    Paper.Statements.lem_levels.step_no_long_path :=
  Paper.Proofs.lem_levels.step_no_long_path

theorem Paper.Main.lem_levels.step_H_no_loops  :
    Paper.Statements.lem_levels.step_H_no_loops :=
  Paper.Proofs.lem_levels.step_H_no_loops

theorem Paper.Main.lem_levels.step_grv (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) :
    Paper.Statements.lem_levels.step_grv :=
  Paper.Proofs.lem_levels.step_grv (Paper.Main.prop_grv c_BangJensenG02_thm_8_4_1) (Paper.Main.lem_levels.step_no_long_path) (Paper.Main.lem_levels.step_H_no_loops)

theorem Paper.Main.lem_levels.step_pair_count  :
    Paper.Statements.lem_levels.step_pair_count :=
  Paper.Proofs.lem_levels.step_pair_count

theorem Paper.Main.sec_chains.first_vertices_distinct  :
    Paper.Statements.sec_chains.first_vertices_distinct :=
  Paper.Proofs.sec_chains.first_vertices_distinct

theorem Paper.Main.sec_chains.line_order  :
    Paper.Statements.sec_chains.line_order :=
  Paper.Proofs.sec_chains.line_order (Paper.Main.sec_chains.first_vertices_distinct)

theorem Paper.Main.lem_levels.step_claim_up  :
    Paper.Statements.lem_levels.step_claim_up :=
  Paper.Proofs.lem_levels.step_claim_up (Paper.Main.sec_chains.line_order)

theorem Paper.Main.lem_levels.step_claim_low  :
    Paper.Statements.lem_levels.step_claim_low :=
  Paper.Proofs.lem_levels.step_claim_low (Paper.Main.sec_chains.line_order)

theorem Paper.Main.lem_levels.step_claim_legal  :
    Paper.Statements.lem_levels.step_claim_legal :=
  Paper.Proofs.lem_levels.step_claim_legal (Paper.Main.lem_levels.step_claim_up) (Paper.Main.lem_levels.step_claim_low)

theorem Paper.Main.lem_levels.level_wd  :
    Paper.Statements.lem_levels.level_wd :=
  Paper.Proofs.lem_levels.level_wd (Paper.Main.sec_chains.line_order)

theorem Paper.Main.lem_levels.step_claim  :
    Paper.Statements.lem_levels.step_claim :=
  Paper.Proofs.lem_levels.step_claim (Paper.Main.lem_levels.step_claim_legal) (Paper.Main.lem_levels.level_wd) (Paper.Main.sec_chains.line_order)

theorem Paper.Main.lem_levels.step_sum_bound  :
    Paper.Statements.lem_levels.step_sum_bound :=
  Paper.Proofs.lem_levels.step_sum_bound (Paper.Main.lem_levels.step_pair_count) (Paper.Main.lem_levels.step_claim)

theorem Paper.Main.lem_levels.step_sum_s  :
    Paper.Statements.lem_levels.step_sum_s :=
  Paper.Proofs.lem_levels.step_sum_s

theorem Paper.Main.sec_prelim_textbook.cauchy_schwarz  :
    Paper.Statements.sec_prelim_textbook.cauchy_schwarz :=
  Paper.Proofs.sec_prelim_textbook.cauchy_schwarz

theorem Paper.Main.lem_levels.step_chain_ineq  :
    Paper.Statements.lem_levels.step_chain_ineq :=
  Paper.Proofs.lem_levels.step_chain_ineq (Paper.Main.lem_levels.step_sum_bound) (Paper.Main.lem_levels.step_sum_s) (Paper.Main.sec_prelim_textbook.cauchy_schwarz)

theorem Paper.Main.lem_levels.step_s_pos  :
    Paper.Statements.lem_levels.step_s_pos :=
  Paper.Proofs.lem_levels.step_s_pos

theorem Paper.Main.lem_levels.step_contradiction  :
    Paper.Statements.lem_levels.step_contradiction :=
  Paper.Proofs.lem_levels.step_contradiction

theorem Paper.Main.lem_levels (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) :
    Paper.Statements.lem_levels :=
  Paper.Proofs.lem_levels (Paper.Main.lem_levels.step_grv c_BangJensenG02_thm_8_4_1) (Paper.Main.lem_levels.step_chain_ineq) (Paper.Main.lem_levels.step_s_pos) (Paper.Main.lem_levels.step_contradiction)

theorem Paper.Main.eq_stage2_hole_reserves.K2_gt  :
    Paper.Statements.eq_stage2_hole_reserves.K2_gt :=
  Paper.Proofs.eq_stage2_hole_reserves.K2_gt (Paper.Main.sec_stage2_check.hole_reserves)

theorem Paper.Main.eq_stage2_hole_reserves.h0_gt  :
    Paper.Statements.eq_stage2_hole_reserves.h0_gt :=
  Paper.Proofs.eq_stage2_hole_reserves.h0_gt (Paper.Main.sec_stage2_check.hole_reserves)

theorem Paper.Main.thm_hole.step_reserve_ineqs  :
    Paper.Statements.thm_hole.step_reserve_ineqs :=
  Paper.Proofs.thm_hole.step_reserve_ineqs (Paper.Main.eq_stage2_hole_reserves.n1_eq) (Paper.Main.eq_stage2_hole_reserves.K2_gt) (Paper.Main.eq_stage2_hole_reserves.h0_gt)

theorem Paper.Main.thm_hole.step_levels (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) :
    Paper.Statements.thm_hole.step_levels :=
  Paper.Proofs.thm_hole.step_levels (Paper.Main.lem_levels c_BangJensenG02_thm_8_4_1) (Paper.Main.thm_hole.step_reserve_ineqs) (Paper.Main.thm_hole.step_windowed_web)

theorem Paper.Main.lem_seqpath.step_in_union  :
    Paper.Statements.lem_seqpath.step_in_union :=
  Paper.Proofs.lem_seqpath.step_in_union (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_seqpath.step_window  :
    Paper.Statements.lem_seqpath.step_window :=
  Paper.Proofs.lem_seqpath.step_window

theorem Paper.Main.sec_chains_def.windows_increase  :
    Paper.Statements.sec_chains_def.windows_increase :=
  Paper.Proofs.sec_chains_def.windows_increase

theorem Paper.Main.sec_chains_clusters.windows_increase  :
    Paper.Statements.sec_chains_clusters.windows_increase :=
  Paper.Proofs.sec_chains_clusters.windows_increase (Paper.Main.sec_chains_def.windows_increase)

theorem Paper.Main.lem_seqpath.step_clusters_disjoint  :
    Paper.Statements.lem_seqpath.step_clusters_disjoint :=
  Paper.Proofs.lem_seqpath.step_clusters_disjoint (Paper.Main.lem_seqpath.step_window) (Paper.Main.sec_chains_clusters.windows_increase)

theorem Paper.Main.def_chain.low_wd  :
    Paper.Statements.def_chain.low_wd :=
  Paper.Proofs.def_chain.low_wd (Paper.Main.sec_chains.line_order)

theorem Paper.Main.sec_chains_clusters.U_disjoint_ordered  :
    Paper.Statements.sec_chains_clusters.U_disjoint_ordered :=
  Paper.Proofs.sec_chains_clusters.U_disjoint_ordered (Paper.Main.def_chain.low_wd)

theorem Paper.Main.sec_chains.meet_in_window  :
    Paper.Statements.sec_chains.meet_in_window :=
  Paper.Proofs.sec_chains.meet_in_window

theorem Paper.Main.sec_chains_clusters.pieces_nonempty  :
    Paper.Statements.sec_chains_clusters.pieces_nonempty :=
  Paper.Proofs.sec_chains_clusters.pieces_nonempty (Paper.Main.sec_chains.meet_in_window)

theorem Paper.Main.lem_seqpath.step_interfaces  :
    Paper.Statements.lem_seqpath.step_interfaces :=
  Paper.Proofs.lem_seqpath.step_interfaces (Paper.Main.sec_chains_clusters.U_disjoint_ordered) (Paper.Main.sec_chains_clusters.pieces_nonempty)

theorem Paper.Main.lem_seqpath.step_wl_avoid_a  :
    Paper.Statements.lem_seqpath.step_wl_avoid_a :=
  Paper.Proofs.lem_seqpath.step_wl_avoid_a (Paper.Main.sec_chains_clusters.pieces_nonempty)

theorem Paper.Main.lem_seqpath.step_wl_avoid_b  :
    Paper.Statements.lem_seqpath.step_wl_avoid_b :=
  Paper.Proofs.lem_seqpath.step_wl_avoid_b (Paper.Main.sec_chains_clusters.pieces_nonempty)

theorem Paper.Main.lem_seqpath.step_wl_crossers  :
    Paper.Statements.lem_seqpath.step_wl_crossers :=
  Paper.Proofs.lem_seqpath.step_wl_crossers (Paper.Main.sec_chains_clusters.U_disjoint_ordered)

theorem Paper.Main.lem_seqpath.step_wl_crosser_avoids  :
    Paper.Statements.lem_seqpath.step_wl_crosser_avoids :=
  Paper.Proofs.lem_seqpath.step_wl_crosser_avoids (Paper.Main.lem_seqpath.step_wl_crossers) (Paper.Main.lem_seqpath.step_interfaces)

theorem Paper.Main.lem_seqpath.step_wl_crossers_in_S  :
    Paper.Statements.lem_seqpath.step_wl_crossers_in_S :=
  Paper.Proofs.lem_seqpath.step_wl_crossers_in_S (Paper.Main.sec_chains.meet_in_window)

theorem Paper.Main.sec_prelim_digraphs.concat_wd  :
    Paper.Statements.sec_prelim_digraphs.concat_wd :=
  Paper.Proofs.sec_prelim_digraphs.concat_wd

theorem Paper.Main.lem_seqpath.step_wl_walk  :
    Paper.Statements.lem_seqpath.step_wl_walk :=
  Paper.Proofs.lem_seqpath.step_wl_walk (Paper.Main.sec_chains.meet_in_window) (Paper.Main.lem_seqpath.step_wl_crossers_in_S) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.obs_walk_path.source  :
    Paper.Statements.obs_walk_path.source :=
  Paper.Proofs.obs_walk_path.source (Paper.Main.sec_prelim_digraphs.trivial_path) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.obs_walk_path.step_vertices  :
    Paper.Statements.obs_walk_path.step_vertices :=
  Paper.Proofs.obs_walk_path.step_vertices

theorem Paper.Main.obs_walk_path  :
    Paper.Statements.obs_walk_path :=
  Paper.Proofs.obs_walk_path (Paper.Main.obs_walk_path.source) (Paper.Main.obs_walk_path.step_vertices) (Paper.Main.sec_prelim_digraphs.trivial_path)

theorem Paper.Main.lem_seqpath.step_wl_path  :
    Paper.Statements.lem_seqpath.step_wl_path :=
  Paper.Proofs.lem_seqpath.step_wl_path (Paper.Main.lem_seqpath.step_wl_avoid_a) (Paper.Main.lem_seqpath.step_wl_avoid_b) (Paper.Main.lem_seqpath.step_wl_crosser_avoids) (Paper.Main.lem_seqpath.step_wl_walk) (Paper.Main.obs_walk_path)

theorem Paper.Main.lem_seqpath.step_wl_separator  :
    Paper.Statements.lem_seqpath.step_wl_separator :=
  Paper.Proofs.lem_seqpath.step_wl_separator (Paper.Main.lem_seqpath.step_wl_path)

theorem Paper.Main.prop_menger (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.prop_menger :=
  Paper.Proofs.prop_menger c_Schrijver03_thm_9_1

theorem Paper.Main.lem_seqpath.step_wl_menger (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_seqpath.step_wl_menger :=
  Paper.Proofs.lem_seqpath.step_wl_menger (Paper.Main.lem_seqpath.step_wl_separator) (Paper.Main.prop_menger c_Schrijver03_thm_9_1) (Paper.Main.lem_seqpath.step_interfaces)

theorem Paper.Main.lem_seqpath.step_wl (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_seqpath.step_wl :=
  Paper.Proofs.lem_seqpath.step_wl (Paper.Main.lem_seqpath.step_wl_menger c_Schrijver03_thm_9_1)

theorem Paper.Main.sec_chains_clusters.gap_wd  :
    Paper.Statements.sec_chains_clusters.gap_wd :=
  Paper.Proofs.sec_chains_clusters.gap_wd (Paper.Main.sec_chains_clusters.pieces_nonempty) (Paper.Main.sec_chains_clusters.windows_increase)

theorem Paper.Main.lem_seqpath.step_gaps_linkage  :
    Paper.Statements.lem_seqpath.step_gaps_linkage :=
  Paper.Proofs.lem_seqpath.step_gaps_linkage (Paper.Main.sec_chains_clusters.gap_wd) (Paper.Main.sec_chains_clusters.pieces_nonempty) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_seqpath.step_gaps_meet_ends  :
    Paper.Statements.lem_seqpath.step_gaps_meet_ends :=
  Paper.Proofs.lem_seqpath.step_gaps_meet_ends (Paper.Main.lem_seqpath.step_window) (Paper.Main.sec_chains_clusters.windows_increase) (Paper.Main.sec_chains_clusters.pieces_nonempty) (Paper.Main.sec_chains_clusters.gap_wd) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_seqpath.step_gaps_same_line  :
    Paper.Statements.lem_seqpath.step_gaps_same_line :=
  Paper.Proofs.lem_seqpath.step_gaps_same_line (Paper.Main.sec_chains_clusters.pieces_nonempty) (Paper.Main.sec_chains_clusters.windows_increase) (Paper.Main.sec_chains_clusters.gap_wd)

theorem Paper.Main.lem_seqpath.step_gaps_consecutive  :
    Paper.Statements.lem_seqpath.step_gaps_consecutive :=
  Paper.Proofs.lem_seqpath.step_gaps_consecutive (Paper.Main.sec_chains_clusters.U_disjoint_ordered)

theorem Paper.Main.obs_wl_basic.i  :
    Paper.Statements.obs_wl_basic.i :=
  Paper.Proofs.obs_wl_basic.i

theorem Paper.Main.lem_seqpath.step_is_path (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_seqpath.step_is_path :=
  Paper.Proofs.lem_seqpath.step_is_path (Paper.Main.lem_seqpath.step_in_union) (Paper.Main.lem_seqpath.step_clusters_disjoint) (Paper.Main.lem_seqpath.step_interfaces) (Paper.Main.lem_seqpath.step_wl c_Schrijver03_thm_9_1) (Paper.Main.lem_seqpath.step_gaps_linkage) (Paper.Main.lem_seqpath.step_gaps_meet_ends) (Paper.Main.lem_seqpath.step_gaps_same_line) (Paper.Main.lem_seqpath.step_gaps_consecutive) (Paper.Main.obs_wl_basic.i)

theorem Paper.Main.lem_seqpath.step_outer_interfaces  :
    Paper.Statements.lem_seqpath.step_outer_interfaces :=
  Paper.Proofs.lem_seqpath.step_outer_interfaces (Paper.Main.sec_chains_clusters.pieces_nonempty)

theorem Paper.Main.lem_seqpath.step_gap_between  :
    Paper.Statements.lem_seqpath.step_gap_between :=
  Paper.Proofs.lem_seqpath.step_gap_between (Paper.Main.sec_chains_clusters.gap_wd)

theorem Paper.Main.lem_seqpath.step_no_before  :
    Paper.Statements.lem_seqpath.step_no_before :=
  Paper.Proofs.lem_seqpath.step_no_before (Paper.Main.lem_seqpath.step_window) (Paper.Main.lem_seqpath.step_gap_between) (Paper.Main.sec_chains_clusters.pieces_nonempty) (Paper.Main.sec_chains_clusters.windows_increase)

theorem Paper.Main.lem_seqpath.step_no_after  :
    Paper.Statements.lem_seqpath.step_no_after :=
  Paper.Proofs.lem_seqpath.step_no_after (Paper.Main.lem_seqpath.step_window) (Paper.Main.lem_seqpath.step_gap_between) (Paper.Main.sec_chains_clusters.pieces_nonempty) (Paper.Main.sec_chains_clusters.windows_increase)

theorem Paper.Main.obs_linked.ii  :
    Paper.Statements.obs_linked.ii :=
  Paper.Proofs.obs_linked.ii

theorem Paper.Main.obs_wl_basic.iii  :
    Paper.Statements.obs_wl_basic.iii :=
  Paper.Proofs.obs_wl_basic.iii (Paper.Main.obs_linked.ii)

theorem Paper.Main.lem_seqpath (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_seqpath :=
  Paper.Proofs.lem_seqpath (Paper.Main.lem_seqpath.step_is_path c_Schrijver03_thm_9_1) (Paper.Main.lem_seqpath.step_in_union) (Paper.Main.lem_seqpath.step_window) (Paper.Main.lem_seqpath.step_outer_interfaces) (Paper.Main.lem_seqpath.step_no_before) (Paper.Main.lem_seqpath.step_no_after) (Paper.Main.obs_wl_basic.iii)

theorem Paper.Main.thm_hole.step_seqpath (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_hole.step_seqpath :=
  Paper.Proofs.thm_hole.step_seqpath (Paper.Main.lem_seqpath c_Schrijver03_thm_9_1) (Paper.Main.thm_hole.step_windowed_web) (Paper.Main.sec_stage2_linkages.rows_order) (Paper.Main.obs_wl_basic.iii) (Paper.Main.lem_ordered_middle.om_row) (Paper.Main.lem_ordered_middle.om_forward) (Paper.Main.lem_ordered_middle.om_slab) (Paper.Main.sec_stage2_slab.layout_bounds) (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.thm_hole.step_D1D2 (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_hole.step_D1D2 :=
  Paper.Proofs.thm_hole.step_D1D2 (Paper.Main.lem_seqpath c_Schrijver03_thm_9_1) (Paper.Main.thm_hole.step_windowed_web) (Paper.Main.thm_hole.step_families)

theorem Paper.Main.thm_hole.step_D3 (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_hole.step_D3 :=
  Paper.Proofs.thm_hole.step_D3 (Paper.Main.lem_seqpath c_Schrijver03_thm_9_1) (Paper.Main.thm_hole.step_windowed_web) (Paper.Main.thm_hole.step_families)

theorem Paper.Main.thm_hole (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_hole :=
  Paper.Proofs.thm_hole (Paper.Main.thm_hole.step_families) (Paper.Main.thm_hole.step_choose c_HKMM26a_lem_8_4) (Paper.Main.thm_hole.step_sweep_exists) (Paper.Main.thm_hole.step_sweep) (Paper.Main.thm_hole.step_common_type) (Paper.Main.thm_hole.step_sweeps_slab_disjoint) (Paper.Main.thm_hole.step_types) (Paper.Main.thm_hole.step_groups) (Paper.Main.thm_hole.step_few_groups_met) (Paper.Main.thm_hole.step_many_avoided) (Paper.Main.thm_hole.step_group_Z) (Paper.Main.thm_hole.step_pairs_prune) (Paper.Main.thm_hole.step_sum) (Paper.Main.thm_hole.step_levels c_BangJensenG02_thm_8_4_1) (Paper.Main.thm_hole.step_seqpath c_Schrijver03_thm_9_1) (Paper.Main.thm_hole.step_D1D2 c_Schrijver03_thm_9_1) (Paper.Main.thm_hole.step_D3 c_Schrijver03_thm_9_1) (Paper.Main.lem_good_windows) (Paper.Main.eq_stage2_layout) (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.clm_stage2_step1.step_dense_choose  :
    Paper.Statements.clm_stage2_step1.step_dense_choose :=
  Paper.Proofs.clm_stage2_step1.step_dense_choose (Paper.Main.lem_ordered_middle.om_linkages) (Paper.Main.sec_stage2_check.nstar_gamma_closed)

theorem Paper.Main.lem_chain_of_cuts.step_1a_no_linkage  :
    Paper.Statements.lem_chain_of_cuts.step_1a_no_linkage :=
  Paper.Proofs.lem_chain_of_cuts.step_1a_no_linkage

theorem Paper.Main.lem_chain_of_cuts.step_1b_separator (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_chain_of_cuts.step_1b_separator :=
  Paper.Proofs.lem_chain_of_cuts.step_1b_separator (Paper.Main.prop_menger c_Schrijver03_thm_9_1)

theorem Paper.Main.lem_chain_of_cuts.step_1c_one_per_row  :
    Paper.Statements.lem_chain_of_cuts.step_1c_one_per_row :=
  Paper.Proofs.lem_chain_of_cuts.step_1c_one_per_row

theorem Paper.Main.lem_chain_of_cuts.step_1d_Z_no_end  :
    Paper.Statements.lem_chain_of_cuts.step_1d_Z_no_end :=
  Paper.Proofs.lem_chain_of_cuts.step_1d_Z_no_end

theorem Paper.Main.sec_prelim_digraphs.reach_iff_walk  :
    Paper.Statements.sec_prelim_digraphs.reach_iff_walk :=
  Paper.Proofs.sec_prelim_digraphs.reach_iff_walk (Paper.Main.obs_walk_path)

theorem Paper.Main.lem_chain_of_cuts.step_1e_rows_in_Z  :
    Paper.Statements.lem_chain_of_cuts.step_1e_rows_in_Z :=
  Paper.Proofs.lem_chain_of_cuts.step_1e_rows_in_Z (Paper.Main.sec_prelim_digraphs.reach_iff_walk) (Paper.Main.sec_prelim_digraphs.concat_wd) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_chain_of_cuts.step_1f_cut  :
    Paper.Statements.lem_chain_of_cuts.step_1f_cut :=
  Paper.Proofs.lem_chain_of_cuts.step_1f_cut (Paper.Main.sec_prelim_digraphs.reach_iff_walk) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.sec_time_cuts.cut_reach_closed  :
    Paper.Statements.sec_time_cuts.cut_reach_closed :=
  Paper.Proofs.sec_time_cuts.cut_reach_closed

theorem Paper.Main.lem_chain_of_cuts.step_1g_separates  :
    Paper.Statements.lem_chain_of_cuts.step_1g_separates :=
  Paper.Proofs.lem_chain_of_cuts.step_1g_separates (Paper.Main.sec_time_cuts.cut_reach_closed)

theorem Paper.Main.lem_chain_of_cuts.step_1 (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_chain_of_cuts.step_1 :=
  Paper.Proofs.lem_chain_of_cuts.step_1 (Paper.Main.lem_chain_of_cuts.step_1a_no_linkage) (Paper.Main.lem_chain_of_cuts.step_1b_separator c_Schrijver03_thm_9_1) (Paper.Main.lem_chain_of_cuts.step_1c_one_per_row) (Paper.Main.lem_chain_of_cuts.step_1d_Z_no_end) (Paper.Main.lem_chain_of_cuts.step_1e_rows_in_Z) (Paper.Main.lem_chain_of_cuts.step_1f_cut) (Paper.Main.lem_chain_of_cuts.step_1g_separates)

theorem Paper.Main.sec_prelim_digraphs.reach_self  :
    Paper.Statements.sec_prelim_digraphs.reach_self :=
  Paper.Proofs.sec_prelim_digraphs.reach_self (Paper.Main.sec_prelim_digraphs.trivial_path)

theorem Paper.Main.lem_chain_of_cuts.step_2_topological_chain  :
    Paper.Statements.lem_chain_of_cuts.step_2_topological_chain :=
  Paper.Proofs.lem_chain_of_cuts.step_2_topological_chain (Paper.Main.sec_prelim_digraphs.reach_self) (Paper.Main.sec_prelim_digraphs.reach_iff_walk) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_chain_of_cuts.step_3_index  :
    Paper.Statements.lem_chain_of_cuts.step_3_index :=
  Paper.Proofs.lem_chain_of_cuts.step_3_index (Paper.Main.sec_prelim_digraphs.reach_self) (Paper.Main.sec_prelim_digraphs.reach_iff_walk) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.sec_prelim_textbook.strong_component_order (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) :
    Paper.Statements.sec_prelim_textbook.strong_component_order :=
  Paper.Proofs.sec_prelim_textbook.strong_component_order c_BangJensenG02_sec_1_5 (Paper.Main.sec_prelim_digraphs.reach_iff_walk) (Paper.Main.sec_prelim_digraphs.reach_self)

theorem Paper.Main.lem_chain_of_cuts (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_chain_of_cuts :=
  Paper.Proofs.lem_chain_of_cuts (Paper.Main.lem_chain_of_cuts.step_1 c_Schrijver03_thm_9_1) (Paper.Main.lem_chain_of_cuts.step_2_topological_chain) (Paper.Main.lem_chain_of_cuts.step_3_index) (Paper.Main.sec_prelim_textbook.strong_component_order c_BangJensenG02_sec_1_5)

theorem Paper.Main.cor_timed_dense.linkages  :
    Paper.Statements.cor_timed_dense.linkages :=
  Paper.Proofs.cor_timed_dense.linkages (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.sec_time_cuts.seq_distinct  :
    Paper.Statements.sec_time_cuts.seq_distinct :=
  Paper.Proofs.sec_time_cuts.seq_distinct

theorem Paper.Main.lem_order_at_cut.step_iii_backpath  :
    Paper.Statements.lem_order_at_cut.step_iii_backpath :=
  Paper.Proofs.lem_order_at_cut.step_iii_backpath (Paper.Main.sec_time_cuts.seq_distinct)

theorem Paper.Main.lem_order_at_cut.step_iii_simple  :
    Paper.Statements.lem_order_at_cut.step_iii_simple :=
  Paper.Proofs.lem_order_at_cut.step_iii_simple (Paper.Main.lem_order_at_cut.step_iii_backpath) (Paper.Main.sec_time_cuts.cut_reach_closed) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_order_at_cut.step_iii_X_rows  :
    Paper.Statements.lem_order_at_cut.step_iii_X_rows :=
  Paper.Proofs.lem_order_at_cut.step_iii_X_rows

theorem Paper.Main.lem_order_at_cut.step_iii_card  :
    Paper.Statements.lem_order_at_cut.step_iii_card :=
  Paper.Proofs.lem_order_at_cut.step_iii_card (Paper.Main.lem_order_at_cut.step_iii_simple) (Paper.Main.lem_order_at_cut.ii) (Paper.Main.lem_order_at_cut.step_iii_X_rows)

theorem Paper.Main.lem_order_at_cut.iii  :
    Paper.Statements.lem_order_at_cut.iii :=
  Paper.Proofs.lem_order_at_cut.iii (Paper.Main.lem_order_at_cut.step_iii_simple) (Paper.Main.lem_order_at_cut.step_iii_X_rows) (Paper.Main.lem_order_at_cut.step_iii_card)

theorem Paper.Main.sec_time_cuts.cut_closed  :
    Paper.Statements.sec_time_cuts.cut_closed :=
  Paper.Proofs.sec_time_cuts.cut_closed

theorem Paper.Main.cor_timed_dense.time_def  :
    Paper.Statements.cor_timed_dense.time_def :=
  Paper.Proofs.cor_timed_dense.time_def

theorem Paper.Main.cor_timed_dense.prefix_suffix  :
    Paper.Statements.cor_timed_dense.prefix_suffix :=
  Paper.Proofs.cor_timed_dense.prefix_suffix (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.lem_order_at_cut.i) (Paper.Main.lem_order_at_cut.ii) (Paper.Main.lem_order_at_cut.iii) (Paper.Main.sec_time_cuts.cut_closed) (Paper.Main.cor_timed_dense.time_def)

theorem Paper.Main.cor_timed_dense.subpaths  :
    Paper.Statements.cor_timed_dense.subpaths :=
  Paper.Proofs.cor_timed_dense.subpaths (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.cor_timed_dense.prefix_suffix) (Paper.Main.obs_prefix.i)

theorem Paper.Main.cor_timed_dense.G1_G3  :
    Paper.Statements.cor_timed_dense.G1_G3 :=
  Paper.Proofs.cor_timed_dense.G1_G3 (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.cor_timed_dense.subpaths) (Paper.Main.cor_timed_dense.time_def) (Paper.Main.cor_timed_dense.prefix_suffix) (Paper.Main.obs_prefix.i)

theorem Paper.Main.obs_prefix.iii  :
    Paper.Statements.obs_prefix.iii :=
  Paper.Proofs.obs_prefix.iii (Paper.Main.obs_prefix.i)

theorem Paper.Main.obs_prefix.iii_levels  :
    Paper.Statements.obs_prefix.iii_levels :=
  Paper.Proofs.obs_prefix.iii_levels (Paper.Main.obs_prefix.iii) (Paper.Main.obs_prefix.ii)

theorem Paper.Main.cor_timed_dense.row_arc_raises  :
    Paper.Statements.cor_timed_dense.row_arc_raises :=
  Paper.Proofs.cor_timed_dense.row_arc_raises (Paper.Main.cor_timed_dense.time_def) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.cor_timed_dense.constant_segment  :
    Paper.Statements.cor_timed_dense.constant_segment :=
  Paper.Proofs.cor_timed_dense.constant_segment (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.cor_timed_dense.row_arc_raises)

theorem Paper.Main.cor_timed_dense.Pi_le_r  :
    Paper.Statements.cor_timed_dense.Pi_le_r :=
  Paper.Proofs.cor_timed_dense.Pi_le_r (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.cor_timed_dense.G1_G3) (Paper.Main.obs_prefix.iii_levels) (Paper.Main.cor_timed_dense.constant_segment)

theorem Paper.Main.sec_density.a_integer  :
    Paper.Statements.sec_density.a_integer :=
  Paper.Proofs.sec_density.a_integer

theorem Paper.Main.sec_density.params_pos_int  :
    Paper.Statements.sec_density.params_pos_int :=
  Paper.Proofs.sec_density.params_pos_int (Paper.Main.eq_dense_params.closed_forms) (Paper.Main.sec_density.a_integer)

theorem Paper.Main.eq_nstar  :
    Paper.Statements.eq_nstar :=
  Paper.Proofs.eq_nstar (Paper.Main.eq_dense_params.closed_forms) (Paper.Main.sec_density.params_pos_int) (Paper.Main.sec_density.a_integer)

theorem Paper.Main.cor_timed_dense.G4  :
    Paper.Statements.cor_timed_dense.G4 :=
  Paper.Proofs.cor_timed_dense.G4 (Paper.Main.eq_nstar) (Paper.Main.sec_density.params_pos_int)

theorem Paper.Main.cor_timed_dense.G2  :
    Paper.Statements.cor_timed_dense.G2 :=
  Paper.Proofs.cor_timed_dense.G2 (Paper.Main.sec_density.params_pos_int)

theorem Paper.Main.thm_density.e_mono_subadd  :
    Paper.Statements.thm_density.e_mono_subadd :=
  Paper.Proofs.thm_density.e_mono_subadd

theorem Paper.Main.thm_density.slot_bounds  :
    Paper.Statements.thm_density.slot_bounds :=
  Paper.Proofs.thm_density.slot_bounds (Paper.Main.thm_density.e_mono_subadd) (Paper.Main.sec_density.params_pos_int)

theorem Paper.Main.sec_density.K_eps_nu  :
    Paper.Statements.sec_density.K_eps_nu :=
  Paper.Proofs.sec_density.K_eps_nu

theorem Paper.Main.sec_density.eps_le_delta  :
    Paper.Statements.sec_density.eps_le_delta :=
  Paper.Proofs.sec_density.eps_le_delta

theorem Paper.Main.thm_density.d_bound  :
    Paper.Statements.thm_density.d_bound :=
  Paper.Proofs.thm_density.d_bound (Paper.Main.sec_density.params_pos_int)

theorem Paper.Main.thm_density.slots_remaining  :
    Paper.Statements.thm_density.slots_remaining :=
  Paper.Proofs.thm_density.slots_remaining (Paper.Main.thm_density.e_mono_subadd) (Paper.Main.thm_density.slot_bounds) (Paper.Main.sec_density.K_eps_nu) (Paper.Main.sec_density.eps_le_delta) (Paper.Main.sec_density.params_pos_int) (Paper.Main.thm_density.d_bound)

theorem Paper.Main.thm_density.slots_exist  :
    Paper.Statements.thm_density.slots_exist :=
  Paper.Proofs.thm_density.slots_exist (Paper.Main.thm_density.slots_remaining) (Paper.Main.sec_density.params_pos_int)

theorem Paper.Main.thm_density.ranges  :
    Paper.Statements.thm_density.ranges :=
  Paper.Proofs.thm_density.ranges

theorem Paper.Main.thm_density.breaks_block  :
    Paper.Statements.thm_density.breaks_block :=
  Paper.Proofs.thm_density.breaks_block

theorem Paper.Main.thm_density.retained  :
    Paper.Statements.thm_density.retained :=
  Paper.Proofs.thm_density.retained (Paper.Main.thm_density.d_bound)

theorem Paper.Main.thm_density.orientation_bounds  :
    Paper.Statements.thm_density.orientation_bounds :=
  Paper.Proofs.thm_density.orientation_bounds (Paper.Main.thm_density.retained) (Paper.Main.thm_density.d_bound)

theorem Paper.Main.thm_density.slot_sum  :
    Paper.Statements.thm_density.slot_sum :=
  Paper.Proofs.thm_density.slot_sum (Paper.Main.thm_density.slot_bounds) (Paper.Main.sec_density.K_eps_nu) (Paper.Main.sec_density.params_pos_int)

theorem Paper.Main.thm_density.weight_sum  :
    Paper.Statements.thm_density.weight_sum :=
  Paper.Proofs.thm_density.weight_sum (Paper.Main.thm_density.orientation_bounds) (Paper.Main.thm_density.slot_sum) (Paper.Main.sec_density.params_pos_int)

theorem Paper.Main.sec_density.eps_le_rho  :
    Paper.Statements.sec_density.eps_le_rho :=
  Paper.Proofs.sec_density.eps_le_rho (Paper.Main.sec_density.a_integer)

theorem Paper.Main.thm_density.breaks  :
    Paper.Statements.thm_density.breaks :=
  Paper.Proofs.thm_density.breaks (Paper.Main.thm_density.breaks_block) (Paper.Main.thm_density.weight_sum) (Paper.Main.sec_density.eps_le_rho)

theorem Paper.Main.thm_density.range_nobreak  :
    Paper.Statements.thm_density.range_nobreak :=
  Paper.Proofs.thm_density.range_nobreak

theorem Paper.Main.thm_density.range_count  :
    Paper.Statements.thm_density.range_count :=
  Paper.Proofs.thm_density.range_count (Paper.Main.thm_density.ranges) (Paper.Main.thm_density.breaks) (Paper.Main.thm_density.retained) (Paper.Main.thm_density.d_bound) (Paper.Main.eq_nstar) (Paper.Main.thm_density.range_nobreak)

theorem Paper.Main.sec_chains_def.chain_subset  :
    Paper.Statements.sec_chains_def.chain_subset :=
  Paper.Proofs.sec_chains_def.chain_subset

theorem Paper.Main.thm_density.cover_chains  :
    Paper.Statements.thm_density.cover_chains :=
  Paper.Proofs.thm_density.cover_chains (Paper.Main.lem_prune) (Paper.Main.sec_chains_def.chain_subset)

theorem Paper.Main.thm_density.uncovered  :
    Paper.Statements.thm_density.uncovered :=
  Paper.Proofs.thm_density.uncovered (Paper.Main.lem_prune) (Paper.Main.thm_density.cover_chains)

theorem Paper.Main.thm_density.sublevel  :
    Paper.Statements.thm_density.sublevel :=
  Paper.Proofs.thm_density.sublevel (Paper.Main.obs_prefix.iii) (Paper.Main.thm_density.retained)

theorem Paper.Main.thm_density.sublevel_nested  :
    Paper.Statements.thm_density.sublevel_nested :=
  Paper.Proofs.thm_density.sublevel_nested (Paper.Main.sec_density.params_pos_int)

theorem Paper.Main.thm_density.O1  :
    Paper.Statements.thm_density.O1 :=
  Paper.Proofs.thm_density.O1 (Paper.Main.thm_density.sublevel) (Paper.Main.thm_density.sublevel_nested) (Paper.Main.obs_prefix.ii) (Paper.Main.thm_density.retained)

theorem Paper.Main.thm_density.windows_disjoint  :
    Paper.Statements.thm_density.windows_disjoint :=
  Paper.Proofs.thm_density.windows_disjoint (Paper.Main.sec_density.params_pos_int)

theorem Paper.Main.thm_density.nested_diff_order  :
    Paper.Statements.thm_density.nested_diff_order :=
  Paper.Proofs.thm_density.nested_diff_order (Paper.Main.obs_prefix.i)

theorem Paper.Main.thm_density.O2  :
    Paper.Statements.thm_density.O2 :=
  Paper.Proofs.thm_density.O2 (Paper.Main.thm_density.O1) (Paper.Main.thm_density.sublevel) (Paper.Main.thm_density.sublevel_nested) (Paper.Main.thm_density.windows_disjoint) (Paper.Main.thm_density.nested_diff_order) (Paper.Main.thm_density.retained) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.thm_density.piece_subpath  :
    Paper.Statements.thm_density.piece_subpath :=
  Paper.Proofs.thm_density.piece_subpath (Paper.Main.thm_density.O1) (Paper.Main.sec_density.params_pos_int) (Paper.Main.thm_density.retained)

theorem Paper.Main.obs_subpath.i_order  :
    Paper.Statements.obs_subpath.i_order :=
  Paper.Proofs.obs_subpath.i_order (Paper.Main.obs_subpath.i)

theorem Paper.Main.thm_density.pieces_web  :
    Paper.Statements.thm_density.pieces_web :=
  Paper.Proofs.thm_density.pieces_web (Paper.Main.thm_density.O2) (Paper.Main.thm_density.O1) (Paper.Main.thm_density.piece_subpath) (Paper.Main.sec_chains.meet_in_window) (Paper.Main.obs_subpath.i_order) (Paper.Main.thm_density.windows_disjoint) (Paper.Main.thm_density.retained) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.eq_dens_cover  :
    Paper.Statements.eq_dens_cover :=
  Paper.Proofs.eq_dens_cover (Paper.Main.thm_density.uncovered) (Paper.Main.thm_density.O2) (Paper.Main.thm_density.pieces_web) (Paper.Main.thm_density.orientation_bounds) (Paper.Main.sec_density.params_pos_int) (Paper.Main.thm_density.retained)

theorem Paper.Main.thm_density.forward_count  :
    Paper.Statements.thm_density.forward_count :=
  Paper.Proofs.thm_density.forward_count (Paper.Main.thm_density.slot_bounds) (Paper.Main.thm_density.retained) (Paper.Main.eq_dens_cover) (Paper.Main.thm_density.d_bound)

theorem Paper.Main.thm_density.alpha  :
    Paper.Statements.thm_density.alpha :=
  Paper.Proofs.thm_density.alpha (Paper.Main.thm_density.forward_count) (Paper.Main.thm_density.retained)

theorem Paper.Main.thm_density.slot_alpha_contrib  :
    Paper.Statements.thm_density.slot_alpha_contrib :=
  Paper.Proofs.thm_density.slot_alpha_contrib (Paper.Main.thm_density.retained)

theorem Paper.Main.thm_density.slot_alpha_covered  :
    Paper.Statements.thm_density.slot_alpha_covered :=
  Paper.Proofs.thm_density.slot_alpha_covered (Paper.Main.thm_density.alpha) (Paper.Main.thm_density.slot_alpha_contrib) (Paper.Main.thm_density.retained)

theorem Paper.Main.thm_density.second_uncovered  :
    Paper.Statements.thm_density.second_uncovered :=
  Paper.Proofs.thm_density.second_uncovered (Paper.Main.eq_dens_cover) (Paper.Main.thm_density.d_bound) (Paper.Main.sec_density.params_pos_int)

theorem Paper.Main.thm_density.slot_alpha_uncovered  :
    Paper.Statements.thm_density.slot_alpha_uncovered :=
  Paper.Proofs.thm_density.slot_alpha_uncovered (Paper.Main.thm_density.slot_alpha_contrib) (Paper.Main.thm_density.second_uncovered) (Paper.Main.thm_density.forward_count) (Paper.Main.thm_density.retained)

theorem Paper.Main.thm_density.slot_alpha_bound  :
    Paper.Statements.thm_density.slot_alpha_bound :=
  Paper.Proofs.thm_density.slot_alpha_bound (Paper.Main.thm_density.slot_alpha_covered) (Paper.Main.thm_density.slot_alpha_uncovered)

theorem Paper.Main.thm_density.score_sum  :
    Paper.Statements.thm_density.score_sum :=
  Paper.Proofs.thm_density.score_sum (Paper.Main.thm_density.alpha) (Paper.Main.thm_density.breaks)

theorem Paper.Main.thm_density.cauchy_schwarz  :
    Paper.Statements.thm_density.cauchy_schwarz :=
  Paper.Proofs.thm_density.cauchy_schwarz (Paper.Main.thm_density.forward_count) (Paper.Main.sec_prelim_textbook.cauchy_schwarz) (Paper.Main.sec_density.K_eps_nu)

theorem Paper.Main.thm_density.chosen_top_mean  :
    Paper.Statements.thm_density.chosen_top_mean :=
  Paper.Proofs.thm_density.chosen_top_mean (Paper.Main.sec_density.params_pos_int)

theorem Paper.Main.thm_density.chosen_mean  :
    Paper.Statements.thm_density.chosen_mean :=
  Paper.Proofs.thm_density.chosen_mean (Paper.Main.thm_density.range_count) (Paper.Main.thm_density.score_sum) (Paper.Main.thm_density.alpha) (Paper.Main.thm_density.cauchy_schwarz) (Paper.Main.sec_density.params_pos_int) (Paper.Main.thm_density.chosen_top_mean)

theorem Paper.Main.thm_density.second_sum  :
    Paper.Statements.thm_density.second_sum :=
  Paper.Proofs.thm_density.second_sum (Paper.Main.thm_density.slot_alpha_bound) (Paper.Main.thm_density.chosen_mean) (Paper.Main.thm_density.cauchy_schwarz)

theorem Paper.Main.thm_density.sigma_ge  :
    Paper.Statements.thm_density.sigma_ge :=
  Paper.Proofs.thm_density.sigma_ge (Paper.Main.thm_density.second_sum)

theorem Paper.Main.sec_chains_clusters.choose_U  :
    Paper.Statements.sec_chains_clusters.choose_U :=
  Paper.Proofs.sec_chains_clusters.choose_U

theorem Paper.Main.thm_density.y_ge_h1  :
    Paper.Statements.thm_density.y_ge_h1 :=
  Paper.Proofs.thm_density.y_ge_h1 (Paper.Main.thm_density.d_bound) (Paper.Main.eq_nstar)

theorem Paper.Main.thm_density.replace  :
    Paper.Statements.thm_density.replace :=
  Paper.Proofs.thm_density.replace (Paper.Main.thm_density.cover_chains) (Paper.Main.thm_density.pieces_web) (Paper.Main.thm_density.breaks) (Paper.Main.thm_density.ranges) (Paper.Main.sec_chains_def.chain_subset) (Paper.Main.thm_density.O2) (Paper.Main.thm_density.y_ge_h1) (Paper.Main.sec_density.params_pos_int) (Paper.Main.thm_density.retained)

theorem Paper.Main.thm_density.M_s  :
    Paper.Statements.thm_density.M_s :=
  Paper.Proofs.thm_density.M_s (Paper.Main.thm_density.cover_chains) (Paper.Main.thm_density.replace) (Paper.Main.thm_density.O2) (Paper.Main.thm_density.pieces_web) (Paper.Main.thm_density.y_ge_h1) (Paper.Main.sec_density.params_pos_int)

theorem Paper.Main.thm_density.levels_hyp  :
    Paper.Statements.thm_density.levels_hyp :=
  Paper.Proofs.thm_density.levels_hyp (Paper.Main.thm_density.M_s) (Paper.Main.thm_density.y_ge_h1) (Paper.Main.sec_density.params_pos_int)

theorem Paper.Main.thm_density.path (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_density.path :=
  Paper.Proofs.thm_density.path (Paper.Main.lem_levels c_BangJensenG02_thm_8_4_1) (Paper.Main.sec_chains_clusters.choose_U) (Paper.Main.lem_seqpath c_Schrijver03_thm_9_1) (Paper.Main.thm_density.replace) (Paper.Main.thm_density.levels_hyp) (Paper.Main.thm_density.pieces_web)

theorem Paper.Main.thm_density.D1_inputs  :
    Paper.Statements.thm_density.D1_inputs :=
  Paper.Proofs.thm_density.D1_inputs (Paper.Main.thm_density.pieces_web) (Paper.Main.thm_density.retained) (Paper.Main.sec_chains_clusters.pieces_nonempty)

theorem Paper.Main.thm_density.D1 (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_density.D1 :=
  Paper.Proofs.thm_density.D1 (Paper.Main.lem_seqpath c_Schrijver03_thm_9_1) (Paper.Main.thm_density.pieces_web) (Paper.Main.thm_density.O2) (Paper.Main.thm_density.D1_inputs) (Paper.Main.thm_density.retained)

theorem Paper.Main.thm_density.gap_windows  :
    Paper.Statements.thm_density.gap_windows :=
  Paper.Proofs.thm_density.gap_windows (Paper.Main.thm_density.pieces_web) (Paper.Main.thm_density.retained)

theorem Paper.Main.thm_density.windows_span (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_density.windows_span :=
  Paper.Proofs.thm_density.windows_span (Paper.Main.lem_seqpath c_Schrijver03_thm_9_1) (Paper.Main.thm_density.pieces_web) (Paper.Main.sec_chains_clusters.windows_increase) (Paper.Main.thm_density.gap_windows) (Paper.Main.thm_density.O2)

theorem Paper.Main.thm_density.D2 (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_density.D2 :=
  Paper.Proofs.thm_density.D2 (Paper.Main.thm_density.D1 c_Schrijver03_thm_9_1) (Paper.Main.thm_density.windows_span c_Schrijver03_thm_9_1) (Paper.Main.thm_density.O2)

theorem Paper.Main.eq_dens_piece  :
    Paper.Statements.eq_dens_piece :=
  Paper.Proofs.eq_dens_piece (Paper.Main.thm_density.ranges) (Paper.Main.thm_density.orientation_bounds)

theorem Paper.Main.thm_density.D3_pieces  :
    Paper.Statements.thm_density.D3_pieces :=
  Paper.Proofs.thm_density.D3_pieces

theorem Paper.Main.thm_density.D3_meet  :
    Paper.Statements.thm_density.D3_meet :=
  Paper.Proofs.thm_density.D3_meet (Paper.Main.eq_dens_piece) (Paper.Main.thm_density.D3_pieces)

theorem Paper.Main.thm_density.D3_others_miss  :
    Paper.Statements.thm_density.D3_others_miss :=
  Paper.Proofs.thm_density.D3_others_miss (Paper.Main.thm_density.retained)

theorem Paper.Main.thm_density.D3_count  :
    Paper.Statements.thm_density.D3_count :=
  Paper.Proofs.thm_density.D3_count (Paper.Main.thm_density.orientation_bounds) (Paper.Main.eq_nstar)

theorem Paper.Main.thm_density.D3  :
    Paper.Statements.thm_density.D3 :=
  Paper.Proofs.thm_density.D3 (Paper.Main.thm_density.orientation_bounds) (Paper.Main.thm_density.D3_meet) (Paper.Main.thm_density.D3_others_miss) (Paper.Main.thm_density.D3_count)

theorem Paper.Main.item_dense_superset.named_paths  :
    Paper.Statements.item_dense_superset.named_paths :=
  Paper.Proofs.item_dense_superset.named_paths

theorem Paper.Main.item_dense_superset.D1_D2  :
    Paper.Statements.item_dense_superset.D1_D2 :=
  Paper.Proofs.item_dense_superset.D1_D2 (Paper.Main.item_dense_superset.named_paths)

theorem Paper.Main.item_dense_superset.D3  :
    Paper.Statements.item_dense_superset.D3 :=
  Paper.Proofs.item_dense_superset.D3

theorem Paper.Main.item_dense_superset  :
    Paper.Statements.item_dense_superset :=
  Paper.Proofs.item_dense_superset (Paper.Main.item_dense_superset.D1_D2) (Paper.Main.item_dense_superset.D3)

theorem Paper.Main.thm_density.O3_union  :
    Paper.Statements.thm_density.O3_union :=
  Paper.Proofs.thm_density.O3_union (Paper.Main.thm_density.retained)

theorem Paper.Main.thm_density.O3  :
    Paper.Statements.thm_density.O3 :=
  Paper.Proofs.thm_density.O3 (Paper.Main.item_dense_superset) (Paper.Main.obs_wl_basic.iii) (Paper.Main.thm_density.O3_union)

theorem Paper.Main.thm_density (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_density :=
  Paper.Proofs.thm_density (Paper.Main.sec_density.params_pos_int) (Paper.Main.thm_density.slots_exist) (Paper.Main.thm_density.range_count) (Paper.Main.thm_density.sigma_ge) (Paper.Main.thm_density.path c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.thm_density.pieces_web) (Paper.Main.thm_density.D1 c_Schrijver03_thm_9_1) (Paper.Main.thm_density.D2 c_Schrijver03_thm_9_1) (Paper.Main.thm_density.D3) (Paper.Main.thm_density.O3)

theorem Paper.Main.cor_timed_dense (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.cor_timed_dense :=
  Paper.Proofs.cor_timed_dense (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.lem_chain_of_cuts c_BangJensenG02_sec_1_5 c_Schrijver03_thm_9_1) (Paper.Main.cor_timed_dense.linkages) (Paper.Main.cor_timed_dense.G1_G3) (Paper.Main.cor_timed_dense.Pi_le_r) (Paper.Main.cor_timed_dense.G4) (Paper.Main.cor_timed_dense.G2) (Paper.Main.thm_density c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1)

theorem Paper.Main.clm_stage2_step1.step_dense_hyp  :
    Paper.Statements.clm_stage2_step1.step_dense_hyp :=
  Paper.Proofs.clm_stage2_step1.step_dense_hyp (Paper.Main.lem_ordered_middle.om_row) (Paper.Main.lem_ordered_middle.om_forward) (Paper.Main.lem_ordered_middle.om_linkages) (Paper.Main.sec_stage2_linkages.rows_order) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.clm_stage2_step1.step_dense_apply (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.clm_stage2_step1.step_dense_apply :=
  Paper.Proofs.clm_stage2_step1.step_dense_apply (Paper.Main.cor_timed_dense c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.clm_stage2_step1.step_dense_hyp) (Paper.Main.sec_stage2_check.dense_params_valid)

theorem Paper.Main.item_dense_superset.sub  :
    Paper.Statements.item_dense_superset.sub :=
  Paper.Proofs.item_dense_superset.sub (Paper.Main.item_dense_superset) (Paper.Main.obs_wl_basic.iii)

theorem Paper.Main.clm_stage2_step1.step_superset  :
    Paper.Statements.clm_stage2_step1.step_superset :=
  Paper.Proofs.clm_stage2_step1.step_superset (Paper.Main.item_dense_superset) (Paper.Main.item_dense_superset.sub) (Paper.Main.obs_wl_basic.iii) (Paper.Main.lem_ordered_middle.om_linkages) (Paper.Main.lem_ordered_middle.om_row) (Paper.Main.lem_ordered_middle.om_forward) (Paper.Main.sec_stage2_linkages.rows_order) (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.item_dense_extension.inter  :
    Paper.Statements.item_dense_extension.inter :=
  Paper.Proofs.item_dense_extension.inter

theorem Paper.Main.item_dense_extension  :
    Paper.Statements.item_dense_extension :=
  Paper.Proofs.item_dense_extension (Paper.Main.item_dense_extension.inter) (Paper.Main.obs_subpath.i_order) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.clm_stage2_step1.step_extension  :
    Paper.Statements.clm_stage2_step1.step_extension :=
  Paper.Proofs.clm_stage2_step1.step_extension (Paper.Main.item_dense_extension) (Paper.Main.lem_ordered_middle.om_row) (Paper.Main.lem_ordered_middle.om_forward) (Paper.Main.lem_ordered_middle.om_linkages)

theorem Paper.Main.clm_stage2_step1 (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.clm_stage2_step1 :=
  Paper.Proofs.clm_stage2_step1 (Paper.Main.clm_stage2_step1.step_counts) (Paper.Main.clm_stage2_step1.step_hole_case) (Paper.Main.thm_hole c_BangJensenG02_thm_8_4_1 c_HKMM26a_lem_8_4 c_Schrijver03_thm_9_1) (Paper.Main.clm_stage2_step1.step_dense_choose) (Paper.Main.clm_stage2_step1.step_dense_apply c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.clm_stage2_step1.step_superset) (Paper.Main.clm_stage2_step1.step_extension)

theorem Paper.Main.obs_dens_rows.mean  :
    Paper.Statements.obs_dens_rows.mean :=
  Paper.Proofs.obs_dens_rows.mean

theorem Paper.Main.obs_dens_rows  :
    Paper.Statements.obs_dens_rows :=
  Paper.Proofs.obs_dens_rows (Paper.Main.obs_dens_rows.mean)

theorem Paper.Main.cor_acyclic.rows  :
    Paper.Statements.cor_acyclic.rows :=
  Paper.Proofs.cor_acyclic.rows (Paper.Main.obs_dens_rows) (Paper.Main.sec_density.params_pos_int)

theorem Paper.Main.sec_prelim_textbook.topological_order (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) :
    Paper.Statements.sec_prelim_textbook.topological_order :=
  Paper.Proofs.sec_prelim_textbook.topological_order c_BangJensenG02_prop_1_4_3

theorem Paper.Main.cor_acyclic.time (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) :
    Paper.Statements.cor_acyclic.time :=
  Paper.Proofs.cor_acyclic.time (Paper.Main.sec_prelim_textbook.topological_order c_BangJensenG02_prop_1_4_3)

theorem Paper.Main.cor_acyclic.G1_G3  :
    Paper.Statements.cor_acyclic.G1_G3 :=
  Paper.Proofs.cor_acyclic.G1_G3

theorem Paper.Main.cor_acyclic.G4  :
    Paper.Statements.cor_acyclic.G4 :=
  Paper.Proofs.cor_acyclic.G4 (Paper.Main.sec_density.params_pos_int)

theorem Paper.Main.cor_acyclic.G2  :
    Paper.Statements.cor_acyclic.G2 :=
  Paper.Proofs.cor_acyclic.G2

theorem Paper.Main.cor_acyclic (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.cor_acyclic :=
  Paper.Proofs.cor_acyclic (Paper.Main.cor_acyclic.rows) (Paper.Main.cor_acyclic.time c_BangJensenG02_prop_1_4_3) (Paper.Main.cor_acyclic.G1_G3) (Paper.Main.cor_acyclic.G4) (Paper.Main.cor_acyclic.G2) (Paper.Main.thm_density c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.item_dense_superset.sub) (Paper.Main.sec_density.params_pos_int)

theorem Paper.Main.rem_clms.dichotomy (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) :
    Paper.Statements.rem_clms.dichotomy :=
  Paper.Proofs.rem_clms.dichotomy c_CLMS22_thm_2_17

theorem Paper.Main.rem_clms.guarded_iff_normal  :
    Paper.Statements.rem_clms.guarded_iff_normal :=
  Paper.Proofs.rem_clms.guarded_iff_normal

theorem Paper.Main.rem_clms.arborescence_iff  :
    Paper.Statements.rem_clms.arborescence_iff :=
  Paper.Proofs.rem_clms.arborescence_iff (Paper.Main.sec_prelim_digraphs.reach_self)

theorem Paper.Main.rem_clms.gt_iff_subtree  :
    Paper.Statements.rem_clms.gt_iff_subtree :=
  Paper.Proofs.rem_clms.gt_iff_subtree

theorem Paper.Main.rem_clms.arboreal_iff  :
    Paper.Statements.rem_clms.arboreal_iff :=
  Paper.Proofs.rem_clms.arboreal_iff (Paper.Main.rem_clms.guarded_iff_normal) (Paper.Main.rem_clms.arborescence_iff) (Paper.Main.rem_clms.gt_iff_subtree)

theorem Paper.Main.rem_clms.nice_is_arboreal  :
    Paper.Statements.rem_clms.nice_is_arboreal :=
  Paper.Proofs.rem_clms.nice_is_arboreal (Paper.Main.rem_clms.arboreal_iff)

theorem Paper.Main.rem_clms.width_eq  :
    Paper.Statements.rem_clms.width_eq :=
  Paper.Proofs.rem_clms.width_eq

theorem Paper.Main.def_dtw.wd  :
    Paper.Statements.def_dtw.wd :=
  Paper.Proofs.def_dtw.wd (Paper.Main.sec_prelim_digraphs.reach_self)

theorem Paper.Main.rem_clms.width_arith  :
    Paper.Statements.rem_clms.width_arith :=
  Paper.Proofs.rem_clms.width_arith

theorem Paper.Main.rem_clms.exclude  :
    Paper.Statements.rem_clms.exclude :=
  Paper.Proofs.rem_clms.exclude (Paper.Main.rem_clms.nice_is_arboreal) (Paper.Main.rem_clms.width_eq) (Paper.Main.def_dtw.wd) (Paper.Main.rem_clms.width_arith)

theorem Paper.Main.rem_clms.wl_iff_linked  :
    Paper.Statements.rem_clms.wl_iff_linked :=
  Paper.Proofs.rem_clms.wl_iff_linked

theorem Paper.Main.rem_clms.second_case (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) :
    Paper.Statements.rem_clms.second_case :=
  Paper.Proofs.rem_clms.second_case c_CLMS22_thm_2_23 (Paper.Main.rem_clms.wl_iff_linked)

theorem Paper.Main.prop_linked_path (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) :
    Paper.Statements.prop_linked_path :=
  Paper.Proofs.prop_linked_path (Paper.Main.rem_clms.dichotomy c_CLMS22_thm_2_17) (Paper.Main.rem_clms.exclude) (Paper.Main.rem_clms.second_case c_CLMS22_thm_2_23)

theorem Paper.Main.sec_density.params_poly  :
    Paper.Statements.sec_density.params_poly :=
  Paper.Proofs.sec_density.params_poly (Paper.Main.eq_dense_params.closed_forms)

theorem Paper.Main.sec_density.params_at_facts  :
    Paper.Statements.sec_density.params_at_facts :=
  Paper.Proofs.sec_density.params_at_facts (Paper.Main.sec_density.a_integer) (Paper.Main.sec_density.params_pos_int) (Paper.Main.sec_density.params_poly)

theorem Paper.Main.lem_prep_size.step_1  :
    Paper.Statements.lem_prep_size.step_1 :=
  Paper.Proofs.lem_prep_size.step_1 (Paper.Main.sec_density.params_at_facts)

theorem Paper.Main.lem_prep_size.step_2  :
    Paper.Statements.lem_prep_size.step_2 :=
  Paper.Proofs.lem_prep_size.step_2 (Paper.Main.lem_prep_size.step_1)

theorem Paper.Main.lem_prep_size.step_3  :
    Paper.Statements.lem_prep_size.step_3 :=
  Paper.Proofs.lem_prep_size.step_3 (Paper.Main.eq_dense_params.closed_forms) (Paper.Main.lem_prep_size.step_1)

theorem Paper.Main.lem_prep_size.step_4  :
    Paper.Statements.lem_prep_size.step_4 :=
  Paper.Proofs.lem_prep_size.step_4 (Paper.Main.lem_prep_size.step_3) (Paper.Main.eq_dense_params.closed_forms) (Paper.Main.lem_prep_size.step_1)

theorem Paper.Main.lem_prep_size.step_5  :
    Paper.Statements.lem_prep_size.step_5 :=
  Paper.Proofs.lem_prep_size.step_5 (Paper.Main.lem_prep_size.step_4) (Paper.Main.lem_prep_size.step_1)

theorem Paper.Main.eq_prep_density_identity  :
    Paper.Statements.eq_prep_density_identity :=
  Paper.Proofs.eq_prep_density_identity (Paper.Main.eq_dense_params.closed_forms)

theorem Paper.Main.lem_prep_size.step_6  :
    Paper.Statements.lem_prep_size.step_6 :=
  Paper.Proofs.lem_prep_size.step_6 (Paper.Main.eq_prep_density_identity) (Paper.Main.lem_prep_size.step_1)

theorem Paper.Main.lem_prep_size.step_7  :
    Paper.Statements.lem_prep_size.step_7 :=
  Paper.Proofs.lem_prep_size.step_7 (Paper.Main.lem_prep_size.step_1)

theorem Paper.Main.eq_prep_thresholds  :
    Paper.Statements.eq_prep_thresholds :=
  Paper.Proofs.eq_prep_thresholds (Paper.Main.lem_prep_size.step_5) (Paper.Main.lem_prep_size.step_6) (Paper.Main.lem_prep_size.step_7)

theorem Paper.Main.lem_prep_size.step_8  :
    Paper.Statements.lem_prep_size.step_8 :=
  Paper.Proofs.lem_prep_size.step_8 (Paper.Main.lem_prep_size.step_2) (Paper.Main.lem_prep_size.step_4)

theorem Paper.Main.eq_prep_size  :
    Paper.Statements.eq_prep_size :=
  Paper.Proofs.eq_prep_size (Paper.Main.lem_prep_size.step_8)

theorem Paper.Main.lem_prep_size.step_9  :
    Paper.Statements.lem_prep_size.step_9 :=
  Paper.Proofs.lem_prep_size.step_9 (Paper.Main.eq_dense_params.closed_forms) (Paper.Main.lem_prep_size.step_1)

theorem Paper.Main.lem_prep_size  :
    Paper.Statements.lem_prep_size :=
  Paper.Proofs.lem_prep_size (Paper.Main.lem_prep_size.step_1) (Paper.Main.lem_prep_size.step_2) (Paper.Main.eq_prep_thresholds) (Paper.Main.eq_prep_size) (Paper.Main.lem_prep_size.step_9)

theorem Paper.Main.sec_gdl.params  :
    Paper.Statements.sec_gdl.params :=
  Paper.Proofs.sec_gdl.params (Paper.Main.sec_density.a_integer) (Paper.Main.sec_density.params_pos_int) (Paper.Main.eq_dense_params.closed_forms)

theorem Paper.Main.sec_gdl.verify_pos  :
    Paper.Statements.sec_gdl.verify_pos :=
  Paper.Proofs.sec_gdl.verify_pos (Paper.Main.sec_gdl.params)

theorem Paper.Main.sec_gdl.verify_hA_ge_nA  :
    Paper.Statements.sec_gdl.verify_hA_ge_nA :=
  Paper.Proofs.sec_gdl.verify_hA_ge_nA (Paper.Main.sec_gdl.params)

theorem Paper.Main.sec_gdl.nA_hA_pos  :
    Paper.Statements.sec_gdl.nA_hA_pos :=
  Paper.Proofs.sec_gdl.nA_hA_pos (Paper.Main.sec_gdl.verify_pos) (Paper.Main.sec_gdl.verify_hA_ge_nA)

theorem Paper.Main.sec_stage1_params.positivity  :
    Paper.Statements.sec_stage1_params.positivity :=
  Paper.Proofs.sec_stage1_params.positivity (Paper.Main.sec_gdl.nA_hA_pos) (Paper.Main.lem_prep_size)

theorem Paper.Main.thm_main.linked (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) :
    Paper.Statements.thm_main.linked :=
  Paper.Proofs.thm_main.linked (Paper.Main.prop_linked_path c_CLMS22_thm_2_17 c_CLMS22_thm_2_23) (Paper.Main.lem_prep_size) (Paper.Main.sec_stage1_params.positivity)

theorem Paper.Main.lem_subcubic.assignment_exists  :
    Paper.Statements.lem_subcubic.assignment_exists :=
  Paper.Proofs.lem_subcubic.assignment_exists

theorem Paper.Main.lem_subcubic.no_loops_parallel  :
    Paper.Statements.lem_subcubic.no_loops_parallel :=
  Paper.Proofs.lem_subcubic.no_loops_parallel

theorem Paper.Main.lem_subcubic.degree  :
    Paper.Statements.lem_subcubic.degree :=
  Paper.Proofs.lem_subcubic.degree (Paper.Main.lem_subcubic.no_loops_parallel)

theorem Paper.Main.lem_subcubic.step_sv  :
    Paper.Statements.lem_subcubic.step_sv :=
  Paper.Proofs.lem_subcubic.step_sv

theorem Paper.Main.lem_subcubic.step_handshake  :
    Paper.Statements.lem_subcubic.step_handshake :=
  Paper.Proofs.lem_subcubic.step_handshake

theorem Paper.Main.lem_subcubic.counts  :
    Paper.Statements.lem_subcubic.counts :=
  Paper.Proofs.lem_subcubic.counts (Paper.Main.lem_subcubic.no_loops_parallel) (Paper.Main.lem_subcubic.step_sv) (Paper.Main.lem_subcubic.step_handshake)

theorem Paper.Main.lem_subcubic  :
    Paper.Statements.lem_subcubic :=
  Paper.Proofs.lem_subcubic (Paper.Main.lem_subcubic.no_loops_parallel) (Paper.Main.lem_subcubic.degree) (Paper.Main.lem_subcubic.counts)

theorem Paper.Main.thm_core.part_core_1.injection  :
    Paper.Statements.thm_core.part_core_1.injection :=
  Paper.Proofs.thm_core.part_core_1.injection (Paper.Main.lem_subcubic)

theorem Paper.Main.sec_prep_ears.segments_blocks  :
    Paper.Statements.sec_prep_ears.segments_blocks :=
  Paper.Proofs.sec_prep_ears.segments_blocks (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.lem_prep_size)

theorem Paper.Main.sec_prep_ears.segments_disjoint  :
    Paper.Statements.sec_prep_ears.segments_disjoint :=
  Paper.Proofs.sec_prep_ears.segments_disjoint (Paper.Main.sec_prep_ears.segments_blocks)

theorem Paper.Main.sec_prep_ears.segments_ends_in_A  :
    Paper.Statements.sec_prep_ears.segments_ends_in_A :=
  Paper.Proofs.sec_prep_ears.segments_ends_in_A (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.lem_prep_size)

theorem Paper.Main.sec_prep_ears.initial_linkage  :
    Paper.Statements.sec_prep_ears.initial_linkage :=
  Paper.Proofs.sec_prep_ears.initial_linkage (Paper.Main.sec_prep_ears.segments_disjoint) (Paper.Main.sec_prep_ears.segments_ends_in_A)

theorem Paper.Main.lem_reroute_exists.step_choice  :
    Paper.Statements.lem_reroute_exists.step_choice :=
  Paper.Proofs.lem_reroute_exists.step_choice

theorem Paper.Main.sec_time_minimal.in_other_words  :
    Paper.Statements.sec_time_minimal.in_other_words :=
  Paper.Proofs.sec_time_minimal.in_other_words (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.linkage_card)

theorem Paper.Main.lem_reroute_exists.step_G  :
    Paper.Statements.lem_reroute_exists.step_G :=
  Paper.Proofs.lem_reroute_exists.step_G (Paper.Main.sec_time_minimal.in_other_words) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.lem_reroute_exists.step_G0  :
    Paper.Statements.lem_reroute_exists.step_G0 :=
  Paper.Proofs.lem_reroute_exists.step_G0 (Paper.Main.sec_time_minimal.in_other_words) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.lem_reroute_exists  :
    Paper.Statements.lem_reroute_exists :=
  Paper.Proofs.lem_reroute_exists (Paper.Main.lem_reroute_exists.step_choice) (Paper.Main.lem_reroute_exists.step_G) (Paper.Main.lem_reroute_exists.step_G0)

theorem Paper.Main.item_H2  :
    Paper.Statements.item_H2 :=
  Paper.Proofs.item_H2 (Paper.Main.sec_prelim_digraphs.trivial_path)

theorem Paper.Main.sec_prep_ears.Qstar  :
    Paper.Statements.sec_prep_ears.Qstar :=
  Paper.Proofs.sec_prep_ears.Qstar (Paper.Main.sec_prep_ears.segments_blocks) (Paper.Main.sec_prep_ears.segments_disjoint) (Paper.Main.sec_prep_ears.segments_ends_in_A) (Paper.Main.item_H2)

theorem Paper.Main.sec_prep_ears.back_linkage  :
    Paper.Statements.sec_prep_ears.back_linkage :=
  Paper.Proofs.sec_prep_ears.back_linkage (Paper.Main.sec_prep_ears.initial_linkage) (Paper.Main.lem_reroute_exists) (Paper.Main.obs_full_linkage) (Paper.Main.sec_prep_ears.Qstar) (Paper.Main.sec_prep_ears.segments_ends_in_A) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.sec_prep_ears.dense_hypotheses  :
    Paper.Statements.sec_prep_ears.dense_hypotheses :=
  Paper.Proofs.sec_prep_ears.dense_hypotheses (Paper.Main.sec_prep_ears.Qstar) (Paper.Main.lem_prep_size) (Paper.Main.eq_prep_thresholds)

theorem Paper.Main.lem_dense_anchored.step_pairs  :
    Paper.Statements.lem_dense_anchored.step_pairs :=
  Paper.Proofs.lem_dense_anchored.step_pairs

theorem Paper.Main.lem_dense_anchored.step_2 (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_dense_anchored.step_2 :=
  Paper.Proofs.lem_dense_anchored.step_2 (Paper.Main.cor_timed_dense c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.lem_dense_anchored.step_pairs)

theorem Paper.Main.item_H1  :
    Paper.Statements.item_H1 :=
  Paper.Proofs.item_H1

theorem Paper.Main.lem_dense_anchored.step_5  :
    Paper.Statements.lem_dense_anchored.step_5 :=
  Paper.Proofs.lem_dense_anchored.step_5 (Paper.Main.item_H1) (Paper.Main.item_H2)

theorem Paper.Main.lem_return.D1_suffices  :
    Paper.Statements.lem_return.D1_suffices :=
  Paper.Proofs.lem_return.D1_suffices

theorem Paper.Main.rem_restrict.exists  :
    Paper.Statements.rem_restrict.exists :=
  Paper.Proofs.rem_restrict.exists

theorem Paper.Main.obs_wl_basic.ii  :
    Paper.Statements.obs_wl_basic.ii :=
  Paper.Proofs.obs_wl_basic.ii

theorem Paper.Main.lem_return.step_1  :
    Paper.Statements.lem_return.step_1 :=
  Paper.Proofs.lem_return.step_1 (Paper.Main.rem_restrict.exists) (Paper.Main.obs_wl_basic.ii)

theorem Paper.Main.rem_restrict.step_disjoint  :
    Paper.Statements.rem_restrict.step_disjoint :=
  Paper.Proofs.rem_restrict.step_disjoint

theorem Paper.Main.obs_linked.i  :
    Paper.Statements.obs_linked.i :=
  Paper.Proofs.obs_linked.i

theorem Paper.Main.rem_restrict  :
    Paper.Statements.rem_restrict :=
  Paper.Proofs.rem_restrict (Paper.Main.rem_restrict.step_disjoint) (Paper.Main.obs_linked.i) (Paper.Main.sec_prelim_digraphs.linkage_card)

theorem Paper.Main.lem_return.step_2 (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_return.step_2 :=
  Paper.Proofs.lem_return.step_2 (Paper.Main.rem_restrict) (Paper.Main.obs_wl_basic.ii) (Paper.Main.prop_menger c_Schrijver03_thm_9_1)

theorem Paper.Main.obs_concat.step_bijection  :
    Paper.Statements.obs_concat.step_bijection :=
  Paper.Proofs.obs_concat.step_bijection (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends)

theorem Paper.Main.obs_concat.step_partition  :
    Paper.Statements.obs_concat.step_partition :=
  Paper.Proofs.obs_concat.step_partition (Paper.Main.obs_concat.step_bijection)

theorem Paper.Main.obs_concat.step_meet_consecutive  :
    Paper.Statements.obs_concat.step_meet_consecutive :=
  Paper.Proofs.obs_concat.step_meet_consecutive (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends)

theorem Paper.Main.obs_concat.step_unique_common  :
    Paper.Statements.obs_concat.step_unique_common :=
  Paper.Proofs.obs_concat.step_unique_common (Paper.Main.obs_concat.step_meet_consecutive)

theorem Paper.Main.obs_concat.step_paths  :
    Paper.Statements.obs_concat.step_paths :=
  Paper.Proofs.obs_concat.step_paths (Paper.Main.obs_concat.step_meet_consecutive) (Paper.Main.obs_concat.step_unique_common) (Paper.Main.obs_concat.step_partition) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.obs_concat  :
    Paper.Statements.obs_concat :=
  Paper.Proofs.obs_concat (Paper.Main.obs_concat.step_partition) (Paper.Main.obs_concat.step_paths)

theorem Paper.Main.lem_return.step_3  :
    Paper.Statements.lem_return.step_3 :=
  Paper.Proofs.lem_return.step_3 (Paper.Main.obs_full_linkage) (Paper.Main.obs_wl_basic.i) (Paper.Main.obs_concat) (Paper.Main.sec_prelim_digraphs.linkage_card)

theorem Paper.Main.lem_return.step_4  :
    Paper.Statements.lem_return.step_4 :=
  Paper.Proofs.lem_return.step_4 (Paper.Main.lem_return.step_3) (Paper.Main.obs_walk_path) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.sec_prelim_digraphs.rev_walk  :
    Paper.Statements.sec_prelim_digraphs.rev_walk :=
  Paper.Proofs.sec_prelim_digraphs.rev_walk

theorem Paper.Main.sec_prelim_digraphs.rev_path  :
    Paper.Statements.sec_prelim_digraphs.rev_path :=
  Paper.Proofs.sec_prelim_digraphs.rev_path (Paper.Main.sec_prelim_digraphs.rev_walk)

theorem Paper.Main.sec_prelim_digraphs.linkage_rev  :
    Paper.Statements.sec_prelim_digraphs.linkage_rev :=
  Paper.Proofs.sec_prelim_digraphs.linkage_rev (Paper.Main.sec_prelim_digraphs.rev_path)

theorem Paper.Main.lem_reverse.step_disjoint  :
    Paper.Statements.lem_reverse.step_disjoint :=
  Paper.Proofs.lem_reverse.step_disjoint (Paper.Main.sec_prelim_digraphs.linkage_rev) (Paper.Main.sec_prelim_digraphs.rev_path)

theorem Paper.Main.obs_linked.iii  :
    Paper.Statements.obs_linked.iii :=
  Paper.Proofs.obs_linked.iii (Paper.Main.sec_prelim_digraphs.linkage_rev)

theorem Paper.Main.sec_prelim_digraphs.rev_subgraph  :
    Paper.Statements.sec_prelim_digraphs.rev_subgraph :=
  Paper.Proofs.sec_prelim_digraphs.rev_subgraph

theorem Paper.Main.lem_reverse  :
    Paper.Statements.lem_reverse :=
  Paper.Proofs.lem_reverse (Paper.Main.lem_reverse.step_disjoint) (Paper.Main.obs_linked.iii) (Paper.Main.sec_prelim_digraphs.linkage_rev) (Paper.Main.sec_prelim_digraphs.rev_subgraph)

theorem Paper.Main.lem_return.step_5  :
    Paper.Statements.lem_return.step_5 :=
  Paper.Proofs.lem_return.step_5 (Paper.Main.lem_reverse) (Paper.Main.lem_return.step_4) (Paper.Main.sec_prelim_digraphs.linkage_rev) (Paper.Main.sec_prelim_digraphs.rev_path)

theorem Paper.Main.lem_return.step_6  :
    Paper.Statements.lem_return.step_6 :=
  Paper.Proofs.lem_return.step_6 (Paper.Main.obs_walk_path) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_return (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_return :=
  Paper.Proofs.lem_return (Paper.Main.lem_return.step_1) (Paper.Main.lem_return.step_2 c_Schrijver03_thm_9_1) (Paper.Main.lem_return.step_4) (Paper.Main.lem_return.step_5) (Paper.Main.lem_return.step_6) (Paper.Main.sec_prelim_wl.index_shift)

theorem Paper.Main.lem_dense_anchored (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_dense_anchored :=
  Paper.Proofs.lem_dense_anchored (Paper.Main.lem_dense_anchored.step_2 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.lem_dense_anchored.step_5) (Paper.Main.lem_return.D1_suffices) (Paper.Main.obs_wl_basic.iii) (Paper.Main.lem_return c_Schrijver03_thm_9_1) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.sec_prep_ears.few_heavy_params  :
    Paper.Statements.sec_prep_ears.few_heavy_params :=
  Paper.Proofs.sec_prep_ears.few_heavy_params (Paper.Main.lem_prep_size)

theorem Paper.Main.sec_prep_ears.few_heavy (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_prep_ears.few_heavy :=
  Paper.Proofs.sec_prep_ears.few_heavy (Paper.Main.sec_prep_ears.dense_hypotheses) (Paper.Main.lem_dense_anchored c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.sec_prep_ears.few_heavy_params)

theorem Paper.Main.sec_prep_ears.light_block (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_prep_ears.light_block :=
  Paper.Proofs.sec_prep_ears.light_block (Paper.Main.sec_prep_ears.few_heavy c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.sec_prep_ears.segments_disjoint)

theorem Paper.Main.sec_prep_ears.bad_small (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_prep_ears.bad_small :=
  Paper.Proofs.sec_prep_ears.bad_small (Paper.Main.sec_prep_ears.few_heavy c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.sec_prep_ears.segments_disjoint)

theorem Paper.Main.par_prep_select.theta_sparse (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.par_prep_select.theta_sparse :=
  Paper.Proofs.par_prep_select.theta_sparse (Paper.Main.sec_prep_ears.bad_small c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1)

theorem Paper.Main.par_prep_select.theta_degenerate (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.par_prep_select.theta_degenerate :=
  Paper.Proofs.par_prep_select.theta_degenerate (Paper.Main.par_prep_select.theta_sparse c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1)

theorem Paper.Main.obs_greedy.step_indep  :
    Paper.Statements.obs_greedy.step_indep :=
  Paper.Proofs.obs_greedy.step_indep

theorem Paper.Main.obs_greedy (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) :
    Paper.Statements.obs_greedy :=
  Paper.Proofs.obs_greedy c_Diestel17_prop_5_2_2 (Paper.Main.obs_greedy.step_indep)

theorem Paper.Main.par_prep_select.theta_independent (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.par_prep_select.theta_independent :=
  Paper.Proofs.par_prep_select.theta_independent (Paper.Main.par_prep_select.theta_degenerate c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.obs_greedy c_Diestel17_prop_5_2_2) (Paper.Main.lem_prep_size)

theorem Paper.Main.par_prep_select.choose (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.par_prep_select.choose :=
  Paper.Proofs.par_prep_select.choose (Paper.Main.par_prep_select.theta_independent c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Diestel17_prop_5_2_2 c_Schrijver03_thm_9_1)

theorem Paper.Main.sec_prep_ears.discard  :
    Paper.Statements.sec_prep_ears.discard :=
  Paper.Proofs.sec_prep_ears.discard (Paper.Main.lem_prep_size)

theorem Paper.Main.par_prep_select.W_pm  :
    Paper.Statements.par_prep_select.W_pm :=
  Paper.Proofs.par_prep_select.W_pm (Paper.Main.sec_prep_ears.segments_blocks)

theorem Paper.Main.sec_prep_ears.remaining_ends  :
    Paper.Statements.sec_prep_ears.remaining_ends :=
  Paper.Proofs.sec_prep_ears.remaining_ends (Paper.Main.par_prep_select.W_pm)

theorem Paper.Main.def_trim.starts_in  :
    Paper.Statements.def_trim.starts_in :=
  Paper.Proofs.def_trim.starts_in

theorem Paper.Main.def_trim.wd  :
    Paper.Statements.def_trim.wd :=
  Paper.Proofs.def_trim.wd

theorem Paper.Main.sec_prelim_digraphs.trim_meets  :
    Paper.Statements.sec_prelim_digraphs.trim_meets :=
  Paper.Proofs.sec_prelim_digraphs.trim_meets (Paper.Main.def_trim.wd) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.sec_prelim_digraphs.trim_linkage.step_disjoint  :
    Paper.Statements.sec_prelim_digraphs.trim_linkage.step_disjoint :=
  Paper.Proofs.sec_prelim_digraphs.trim_linkage.step_disjoint

theorem Paper.Main.sec_prelim_digraphs.trim_linkage  :
    Paper.Statements.sec_prelim_digraphs.trim_linkage :=
  Paper.Proofs.sec_prelim_digraphs.trim_linkage (Paper.Main.def_trim.starts_in) (Paper.Main.def_trim.wd) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.trim_meets) (Paper.Main.sec_prelim_digraphs.trim_linkage.step_disjoint)

theorem Paper.Main.sec_prep_ears.ears_def  :
    Paper.Statements.sec_prep_ears.ears_def :=
  Paper.Proofs.sec_prep_ears.ears_def (Paper.Main.sec_prep_ears.discard) (Paper.Main.sec_prep_ears.remaining_ends) (Paper.Main.par_prep_select.W_pm) (Paper.Main.sec_prelim_digraphs.trim_linkage) (Paper.Main.sec_prep_ears.segments_blocks)

theorem Paper.Main.thm_pair_preparation.step_2 (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_pair_preparation.step_2 :=
  Paper.Proofs.thm_pair_preparation.step_2 (Paper.Main.sec_prep_ears.back_linkage) (Paper.Main.sec_prep_ears.light_block c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.par_prep_select.choose c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Diestel17_prop_5_2_2 c_Schrijver03_thm_9_1) (Paper.Main.sec_prep_ears.ears_def)

theorem Paper.Main.prop_mader (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) :
    Paper.Statements.prop_mader :=
  Paper.Proofs.prop_mader c_Diestel17_thm_1_4_3

theorem Paper.Main.lem_prep_conn.step_1 (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) :
    Paper.Statements.lem_prep_conn.step_1 :=
  Paper.Proofs.lem_prep_conn.step_1 (Paper.Main.prop_mader c_Diestel17_thm_1_4_3)

theorem Paper.Main.lem_prep_conn.step_2 (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) :
    Paper.Statements.lem_prep_conn.step_2 :=
  Paper.Proofs.lem_prep_conn.step_2 (Paper.Main.obs_greedy c_Diestel17_prop_5_2_2)

theorem Paper.Main.lem_prep_conn.step_2_param  :
    Paper.Statements.lem_prep_conn.step_2_param :=
  Paper.Proofs.lem_prep_conn.step_2_param

theorem Paper.Main.lem_prep_conn (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) :
    Paper.Statements.lem_prep_conn :=
  Paper.Proofs.lem_prep_conn (Paper.Main.lem_prep_conn.step_1 c_Diestel17_thm_1_4_3) (Paper.Main.lem_prep_conn.step_2 c_Diestel17_prop_5_2_2) (Paper.Main.lem_prep_conn.step_2_param)

theorem Paper.Main.lem_prep_open_system.step_1  :
    Paper.Statements.lem_prep_open_system.step_1 :=
  Paper.Proofs.lem_prep_open_system.step_1

theorem Paper.Main.sec_prep_ears.ears_trim  :
    Paper.Statements.sec_prep_ears.ears_trim :=
  Paper.Proofs.sec_prep_ears.ears_trim (Paper.Main.sec_prelim_digraphs.trim_meets) (Paper.Main.def_trim.starts_in) (Paper.Main.sec_prep_ears.remaining_ends) (Paper.Main.par_prep_select.W_pm) (Paper.Main.sec_prep_ears.segments_blocks)

theorem Paper.Main.sec_prep_ears.ears_miss  :
    Paper.Statements.sec_prep_ears.ears_miss :=
  Paper.Proofs.sec_prep_ears.ears_miss

theorem Paper.Main.eq_prep_ear  :
    Paper.Statements.eq_prep_ear :=
  Paper.Proofs.eq_prep_ear (Paper.Main.par_prep_select.W_pm) (Paper.Main.sec_prep_ears.ears_trim) (Paper.Main.sec_prep_ears.ears_miss) (Paper.Main.sec_prelim_digraphs.trim_meets) (Paper.Main.def_trim.starts_in) (Paper.Main.sec_prep_ears.remaining_ends) (Paper.Main.sec_prep_ears.segments_blocks)

theorem Paper.Main.lem_prep_open_system.step_2  :
    Paper.Statements.lem_prep_open_system.step_2 :=
  Paper.Proofs.lem_prep_open_system.step_2 (Paper.Main.eq_prep_ear) (Paper.Main.par_prep_select.W_pm) (Paper.Main.sec_prep_ears.segments_blocks) (Paper.Main.sec_prep_ears.segments_disjoint) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.sec_prep_ears.ears_disjoint  :
    Paper.Statements.sec_prep_ears.ears_disjoint :=
  Paper.Proofs.sec_prep_ears.ears_disjoint (Paper.Main.sec_prelim_digraphs.trim_linkage) (Paper.Main.sec_prep_ears.remaining_ends) (Paper.Main.par_prep_select.W_pm) (Paper.Main.sec_prep_ears.segments_blocks)

theorem Paper.Main.lem_prep_open_system.step_3 (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_prep_open_system.step_3 :=
  Paper.Proofs.lem_prep_open_system.step_3 (Paper.Main.prop_menger c_Schrijver03_thm_9_1) (Paper.Main.sec_prelim_digraphs.trim_linkage) (Paper.Main.eq_prep_ear) (Paper.Main.sec_prep_ears.segments_disjoint) (Paper.Main.par_prep_select.W_pm) (Paper.Main.sec_prep_ears.ears_disjoint)

theorem Paper.Main.lem_prep_open_system.step_4_param  :
    Paper.Statements.lem_prep_open_system.step_4_param :=
  Paper.Proofs.lem_prep_open_system.step_4_param

theorem Paper.Main.lem_prep_open_system.step_4  :
    Paper.Statements.lem_prep_open_system.step_4 :=
  Paper.Proofs.lem_prep_open_system.step_4 (Paper.Main.sec_prep_ears.segments_disjoint) (Paper.Main.lem_prep_open_system.step_4_param)

theorem Paper.Main.lem_prep_open_system.step_5_param  :
    Paper.Statements.lem_prep_open_system.step_5_param :=
  Paper.Proofs.lem_prep_open_system.step_5_param (Paper.Main.lem_prep_size) (Paper.Main.eq_prep_thresholds)

theorem Paper.Main.lem_prep_open_system.step_5_meet_Y  :
    Paper.Statements.lem_prep_open_system.step_5_meet_Y :=
  Paper.Proofs.lem_prep_open_system.step_5_meet_Y (Paper.Main.sec_prep_ears.ears_disjoint)

theorem Paper.Main.lem_prep_open_system.step_5_bad_pairs  :
    Paper.Statements.lem_prep_open_system.step_5_bad_pairs :=
  Paper.Proofs.lem_prep_open_system.step_5_bad_pairs (Paper.Main.lem_prep_open_system.step_5_meet_Y) (Paper.Main.lem_prep_size)

theorem Paper.Main.lem_prep_open_system.step_5  :
    Paper.Statements.lem_prep_open_system.step_5 :=
  Paper.Proofs.lem_prep_open_system.step_5 (Paper.Main.eq_prep_ear) (Paper.Main.sec_prep_ears.segments_disjoint) (Paper.Main.lem_prep_open_system.step_5_param) (Paper.Main.lem_prep_size) (Paper.Main.par_prep_select.W_pm) (Paper.Main.lem_prep_open_system.step_5_bad_pairs)

theorem Paper.Main.lem_prep_open_system.step_6  :
    Paper.Statements.lem_prep_open_system.step_6 :=
  Paper.Proofs.lem_prep_open_system.step_6 (Paper.Main.eq_prep_ear) (Paper.Main.par_prep_select.W_pm) (Paper.Main.obs_walk_path) (Paper.Main.sec_prep_ears.ears_disjoint) (Paper.Main.sec_prep_ears.segments_blocks) (Paper.Main.sec_prep_ears.segments_disjoint) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_prep_open_system.step_7 (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_prep_open_system.step_7 :=
  Paper.Proofs.lem_prep_open_system.step_7 (Paper.Main.lem_prep_open_system.step_3 c_Schrijver03_thm_9_1) (Paper.Main.lem_prep_open_system.step_4) (Paper.Main.lem_prep_open_system.step_5) (Paper.Main.lem_prep_open_system.step_6)

theorem Paper.Main.item_H3  :
    Paper.Statements.item_H3 :=
  Paper.Proofs.item_H3 (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_prep_open_system.step_8_ears_subpaths  :
    Paper.Statements.lem_prep_open_system.step_8_ears_subpaths :=
  Paper.Proofs.lem_prep_open_system.step_8_ears_subpaths (Paper.Main.def_trim.wd) (Paper.Main.def_trim.starts_in) (Paper.Main.sec_prep_ears.remaining_ends) (Paper.Main.par_prep_select.W_pm) (Paper.Main.sec_prep_ears.segments_blocks)

theorem Paper.Main.lem_prep_open_system.step_8  :
    Paper.Statements.lem_prep_open_system.step_8 :=
  Paper.Proofs.lem_prep_open_system.step_8 (Paper.Main.item_H3) (Paper.Main.lem_prep_open_system.step_8_ears_subpaths)

theorem Paper.Main.lem_prep_open_system (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_prep_open_system :=
  Paper.Proofs.lem_prep_open_system (Paper.Main.lem_prep_open_system.step_1) (Paper.Main.lem_prep_open_system.step_2) (Paper.Main.lem_prep_open_system.step_7 c_Schrijver03_thm_9_1) (Paper.Main.lem_prep_open_system.step_8)

theorem Paper.Main.lem_prep_cycles.step_1a  :
    Paper.Statements.lem_prep_cycles.step_1a :=
  Paper.Proofs.lem_prep_cycles.step_1a (Paper.Main.lem_prep_size)

theorem Paper.Main.lem_prep_cycles.step_1b  :
    Paper.Statements.lem_prep_cycles.step_1b :=
  Paper.Proofs.lem_prep_cycles.step_1b (Paper.Main.lem_prep_cycles.step_1a) (Paper.Main.lem_prep_size)

theorem Paper.Main.lem_prep_cycles.step_1_param  :
    Paper.Statements.lem_prep_cycles.step_1_param :=
  Paper.Proofs.lem_prep_cycles.step_1_param (Paper.Main.lem_prep_size)

theorem Paper.Main.lem_prep_cycles.step_2  :
    Paper.Statements.lem_prep_cycles.step_2 :=
  Paper.Proofs.lem_prep_cycles.step_2 (Paper.Main.lem_prep_cycles.step_1b) (Paper.Main.lem_prep_cycles.step_1_param) (Paper.Main.lem_prep_size)

theorem Paper.Main.lem_prep_cycles.step_3  :
    Paper.Statements.lem_prep_cycles.step_3 :=
  Paper.Proofs.lem_prep_cycles.step_3 (Paper.Main.eq_prep_ear) (Paper.Main.par_prep_select.W_pm) (Paper.Main.sec_prep_ears.segments_blocks) (Paper.Main.sec_prep_ears.ears_disjoint) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_prep_cycles.step_4  :
    Paper.Statements.lem_prep_cycles.step_4 :=
  Paper.Proofs.lem_prep_cycles.step_4 (Paper.Main.sec_prep_ears.segments_disjoint) (Paper.Main.sec_prep_ears.ears_miss) (Paper.Main.eq_prep_ear) (Paper.Main.par_prep_select.W_pm) (Paper.Main.sec_prep_ears.segments_blocks)

theorem Paper.Main.lem_prep_cycles  :
    Paper.Statements.lem_prep_cycles :=
  Paper.Proofs.lem_prep_cycles (Paper.Main.lem_prep_cycles.step_2) (Paper.Main.lem_prep_cycles.step_3) (Paper.Main.lem_prep_cycles.step_4)

theorem Paper.Main.lem_prep_closed.step_5  :
    Paper.Statements.lem_prep_closed.step_5 :=
  Paper.Proofs.lem_prep_closed.step_5 (Paper.Main.sec_prep_ears.segments_ends_in_A) (Paper.Main.eq_prep_thresholds)

theorem Paper.Main.lem_prep_closed.step_2  :
    Paper.Statements.lem_prep_closed.step_2 :=
  Paper.Proofs.lem_prep_closed.step_2 (Paper.Main.eq_prep_ear) (Paper.Main.par_prep_select.W_pm) (Paper.Main.sec_prep_ears.segments_blocks) (Paper.Main.sec_prep_ears.ears_disjoint) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_prep_closed.step_3  :
    Paper.Statements.lem_prep_closed.step_3 :=
  Paper.Proofs.lem_prep_closed.step_3 (Paper.Main.lem_prep_closed.step_2)

theorem Paper.Main.lem_prep_closed.step_6  :
    Paper.Statements.lem_prep_closed.step_6 :=
  Paper.Proofs.lem_prep_closed.step_6 (Paper.Main.lem_reroute_exists) (Paper.Main.lem_prep_closed.step_3) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.lem_prep_closed.step_4_on_segment  :
    Paper.Statements.lem_prep_closed.step_4_on_segment :=
  Paper.Proofs.lem_prep_closed.step_4_on_segment (Paper.Main.eq_prep_ear) (Paper.Main.par_prep_select.W_pm) (Paper.Main.sec_prep_ears.segments_blocks)

theorem Paper.Main.lem_prep_closed.step_4  :
    Paper.Statements.lem_prep_closed.step_4 :=
  Paper.Proofs.lem_prep_closed.step_4 (Paper.Main.item_H3) (Paper.Main.sec_prep_ears.segments_blocks) (Paper.Main.sec_prep_ears.segments_ends_in_A) (Paper.Main.sec_prep_ears.segments_disjoint) (Paper.Main.lem_prep_closed.step_4_on_segment) (Paper.Main.lem_prep_closed.step_2) (Paper.Main.lem_prep_closed.step_3)

theorem Paper.Main.lem_prep_closed.dense_hypotheses  :
    Paper.Statements.lem_prep_closed.dense_hypotheses :=
  Paper.Proofs.lem_prep_closed.dense_hypotheses (Paper.Main.lem_prep_closed.step_4) (Paper.Main.lem_prep_size) (Paper.Main.eq_prep_thresholds)

theorem Paper.Main.eq_prep_heavy_cycles (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.eq_prep_heavy_cycles :=
  Paper.Proofs.eq_prep_heavy_cycles (Paper.Main.lem_prep_closed.dense_hypotheses) (Paper.Main.lem_dense_anchored c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.lem_prep_closed.step_2) (Paper.Main.lem_prep_closed.step_3) (Paper.Main.lem_prep_size)

theorem Paper.Main.lem_prep_closed.step_8 (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_prep_closed.step_8 :=
  Paper.Proofs.lem_prep_closed.step_8 (Paper.Main.eq_prep_heavy_cycles c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.lem_prep_size)

theorem Paper.Main.lem_prep_closed.step_9  :
    Paper.Statements.lem_prep_closed.step_9 :=
  Paper.Proofs.lem_prep_closed.step_9

theorem Paper.Main.sec_prelim_textbook.independence_principle  :
    Paper.Statements.sec_prelim_textbook.independence_principle :=
  Paper.Proofs.sec_prelim_textbook.independence_principle

theorem Paper.Main.lem_prep_closed.step_9_indep  :
    Paper.Statements.lem_prep_closed.step_9_indep :=
  Paper.Proofs.lem_prep_closed.step_9_indep (Paper.Main.sec_prelim_textbook.independence_principle) (Paper.Main.lem_prep_closed.step_9) (Paper.Main.lem_prep_size)

theorem Paper.Main.lem_prep_closed.step_10_param  :
    Paper.Statements.lem_prep_closed.step_10_param :=
  Paper.Proofs.lem_prep_closed.step_10_param

theorem Paper.Main.prop_lll (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) :
    Paper.Statements.prop_lll :=
  Paper.Proofs.prop_lll c_AlonSpencer08_cor_5_1_2

theorem Paper.Main.sec_prelim_textbook.total_probability  :
    Paper.Statements.sec_prelim_textbook.total_probability :=
  Paper.Proofs.sec_prelim_textbook.total_probability

theorem Paper.Main.lem_prep_closed.step_10 (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_prep_closed.step_10 :=
  Paper.Proofs.lem_prep_closed.step_10 (Paper.Main.lem_prep_closed.step_8 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.lem_prep_closed.step_9) (Paper.Main.lem_prep_closed.step_9_indep) (Paper.Main.lem_prep_closed.step_10_param) (Paper.Main.prop_lll c_AlonSpencer08_cor_5_1_2) (Paper.Main.sec_prelim_textbook.total_probability) (Paper.Main.lem_prep_size)

theorem Paper.Main.sec_prelim_digraphs.cycle_outdeg  :
    Paper.Statements.sec_prelim_digraphs.cycle_outdeg :=
  Paper.Proofs.sec_prelim_digraphs.cycle_outdeg

theorem Paper.Main.sec_prelim_digraphs.cycle_segment  :
    Paper.Statements.sec_prelim_digraphs.cycle_segment :=
  Paper.Proofs.sec_prelim_digraphs.cycle_segment (Paper.Main.sec_prelim_digraphs.cycle_outdeg)

theorem Paper.Main.sec_prelim_digraphs.cycle_subgraph  :
    Paper.Statements.sec_prelim_digraphs.cycle_subgraph :=
  Paper.Proofs.sec_prelim_digraphs.cycle_subgraph

theorem Paper.Main.lem_prep_closed.step_11  :
    Paper.Statements.lem_prep_closed.step_11 :=
  Paper.Proofs.lem_prep_closed.step_11 (Paper.Main.sec_prelim_digraphs.cycle_segment) (Paper.Main.sec_prelim_digraphs.cycle_subgraph)

theorem Paper.Main.lem_prep_closed.step_12_param  :
    Paper.Statements.lem_prep_closed.step_12_param :=
  Paper.Proofs.lem_prep_closed.step_12_param (Paper.Main.eq_prep_thresholds)

theorem Paper.Main.lem_prep_closed.step_12  :
    Paper.Statements.lem_prep_closed.step_12 :=
  Paper.Proofs.lem_prep_closed.step_12 (Paper.Main.lem_prep_closed.step_11) (Paper.Main.lem_prep_closed.step_2) (Paper.Main.lem_prep_closed.step_12_param)

theorem Paper.Main.lem_prep_closed.step_13  :
    Paper.Statements.lem_prep_closed.step_13 :=
  Paper.Proofs.lem_prep_closed.step_13 (Paper.Main.sec_prelim_digraphs.trim_linkage) (Paper.Main.sec_prelim_digraphs.trim_meets) (Paper.Main.def_trim.wd) (Paper.Main.def_trim.starts_in)

theorem Paper.Main.lem_prep_closed.step_14  :
    Paper.Statements.lem_prep_closed.step_14 :=
  Paper.Proofs.lem_prep_closed.step_14 (Paper.Main.item_H3) (Paper.Main.lem_prep_closed.step_13) (Paper.Main.def_trim.wd) (Paper.Main.def_trim.starts_in)

theorem Paper.Main.lem_prep_closed (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_prep_closed :=
  Paper.Proofs.lem_prep_closed (Paper.Main.lem_prep_cycles) (Paper.Main.lem_prep_closed.step_5) (Paper.Main.lem_prep_closed.step_6) (Paper.Main.lem_prep_closed.step_10 c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.lem_prep_closed.step_11) (Paper.Main.lem_prep_closed.step_12) (Paper.Main.lem_prep_closed.step_13) (Paper.Main.lem_prep_closed.step_14)

theorem Paper.Main.thm_pair_preparation (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_pair_preparation :=
  Paper.Proofs.thm_pair_preparation (Paper.Main.thm_pair_preparation.step_2 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Diestel17_prop_5_2_2 c_Schrijver03_thm_9_1) (Paper.Main.lem_prep_conn c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3) (Paper.Main.lem_prep_open_system c_Schrijver03_thm_9_1) (Paper.Main.lem_prep_closed c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1)

theorem Paper.Main.thm_core.part_core_1.J_props  :
    Paper.Statements.thm_core.part_core_1.J_props :=
  Paper.Proofs.thm_core.part_core_1.J_props (Paper.Main.lem_subcubic)

theorem Paper.Main.thm_core.part_core_1.n_ge_two  :
    Paper.Statements.thm_core.part_core_1.n_ge_two :=
  Paper.Proofs.thm_core.part_core_1.n_ge_two

theorem Paper.Main.thm_core.part_core_1.prep (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_core.part_core_1.prep :=
  Paper.Proofs.thm_core.part_core_1.prep (Paper.Main.thm_pair_preparation c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_Schrijver03_thm_9_1) (Paper.Main.thm_core.part_core_1.J_props) (Paper.Main.sec_stage1_params.positivity) (Paper.Main.thm_core.part_core_1.n_ge_two)

theorem Paper.Main.thm_core.part_core_2.fact_b.ends  :
    Paper.Statements.thm_core.part_core_2.fact_b.ends :=
  Paper.Proofs.thm_core.part_core_2.fact_b.ends

theorem Paper.Main.thm_core.part_core_2.fact_b  :
    Paper.Statements.thm_core.part_core_2.fact_b :=
  Paper.Proofs.thm_core.part_core_2.fact_b (Paper.Main.thm_core.part_core_2.fact_b.ends)

theorem Paper.Main.thm_core.part_core_3.lift_linkage  :
    Paper.Statements.thm_core.part_core_3.lift_linkage :=
  Paper.Proofs.thm_core.part_core_3.lift_linkage (Paper.Main.thm_core.part_core_2.fact_b)

theorem Paper.Main.lem_geosystem.feasible  :
    Paper.Statements.lem_geosystem.feasible :=
  Paper.Proofs.lem_geosystem.feasible

theorem Paper.Main.lem_geosystem.optimal_exists  :
    Paper.Statements.lem_geosystem.optimal_exists :=
  Paper.Proofs.lem_geosystem.optimal_exists

theorem Paper.Main.prop_lp (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) :
    Paper.Statements.prop_lp :=
  Paper.Proofs.prop_lp c_BoydVandenberghe04_sec_5_2_3

theorem Paper.Main.lem_geosystem.dual (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) :
    Paper.Statements.lem_geosystem.dual :=
  Paper.Proofs.lem_geosystem.dual (Paper.Main.prop_lp c_BoydVandenberghe04_sec_5_2_3)

theorem Paper.Main.def_geo.path_sum  :
    Paper.Statements.def_geo.path_sum :=
  Paper.Proofs.def_geo.path_sum

theorem Paper.Main.lem_geosystem.positive_shortest  :
    Paper.Statements.lem_geosystem.positive_shortest :=
  Paper.Proofs.lem_geosystem.positive_shortest (Paper.Main.def_geo.path_sum)

theorem Paper.Main.lem_geosystem.separator_bound  :
    Paper.Statements.lem_geosystem.separator_bound :=
  Paper.Proofs.lem_geosystem.separator_bound (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.lem_geosystem.menger (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_geosystem.menger :=
  Paper.Proofs.lem_geosystem.menger (Paper.Main.lem_geosystem.separator_bound) (Paper.Main.prop_menger c_Schrijver03_thm_9_1)

theorem Paper.Main.def_geo.dist_at_source  :
    Paper.Statements.def_geo.dist_at_source :=
  Paper.Proofs.def_geo.dist_at_source (Paper.Main.sec_prelim_digraphs.trivial_path)

theorem Paper.Main.lem_shortest.finite  :
    Paper.Statements.lem_shortest.finite :=
  Paper.Proofs.lem_shortest.finite (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.def_geo.paths_finite  :
    Paper.Statements.def_geo.paths_finite :=
  Paper.Proofs.def_geo.paths_finite

theorem Paper.Main.def_geo.min_exists  :
    Paper.Statements.def_geo.min_exists :=
  Paper.Proofs.def_geo.min_exists (Paper.Main.def_geo.paths_finite)

theorem Paper.Main.sec_geo_tight.walk_path_le  :
    Paper.Statements.sec_geo_tight.walk_path_le :=
  Paper.Proofs.sec_geo_tight.walk_path_le (Paper.Main.obs_walk_path)

theorem Paper.Main.sec_geo_tight.walk_bound  :
    Paper.Statements.sec_geo_tight.walk_bound :=
  Paper.Proofs.sec_geo_tight.walk_bound (Paper.Main.sec_geo_tight.walk_path_le)

theorem Paper.Main.lem_shortest.chain  :
    Paper.Statements.lem_shortest.chain :=
  Paper.Proofs.lem_shortest.chain (Paper.Main.lem_shortest.finite) (Paper.Main.def_geo.min_exists) (Paper.Main.sec_geo_tight.walk_bound) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_shortest.prefix_suffix_eq  :
    Paper.Statements.lem_shortest.prefix_suffix_eq :=
  Paper.Proofs.lem_shortest.prefix_suffix_eq (Paper.Main.lem_shortest.chain) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_shortest.arcs_tight  :
    Paper.Statements.lem_shortest.arcs_tight :=
  Paper.Proofs.lem_shortest.arcs_tight (Paper.Main.lem_shortest.prefix_suffix_eq)

theorem Paper.Main.lem_shortest.i  :
    Paper.Statements.lem_shortest.i :=
  Paper.Proofs.lem_shortest.i (Paper.Main.lem_shortest.arcs_tight)

theorem Paper.Main.lem_shortest.telescope  :
    Paper.Statements.lem_shortest.telescope :=
  Paper.Proofs.lem_shortest.telescope (Paper.Main.def_geo.dist_at_source) (Paper.Main.lem_shortest.i)

theorem Paper.Main.lem_shortest.upper  :
    Paper.Statements.lem_shortest.upper :=
  Paper.Proofs.lem_shortest.upper (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_shortest.lower  :
    Paper.Statements.lem_shortest.lower :=
  Paper.Proofs.lem_shortest.lower

theorem Paper.Main.lem_shortest.ii  :
    Paper.Statements.lem_shortest.ii :=
  Paper.Proofs.lem_shortest.ii (Paper.Main.lem_shortest.telescope) (Paper.Main.lem_shortest.upper) (Paper.Main.lem_shortest.lower) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.lem_geosystem.shortest  :
    Paper.Statements.lem_geosystem.shortest :=
  Paper.Proofs.lem_geosystem.shortest (Paper.Main.lem_shortest.ii) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.lem_geosystem (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_geosystem :=
  Paper.Proofs.lem_geosystem (Paper.Main.lem_geosystem.feasible) (Paper.Main.lem_geosystem.optimal_exists) (Paper.Main.lem_geosystem.dual c_BoydVandenberghe04_sec_5_2_3) (Paper.Main.lem_geosystem.positive_shortest) (Paper.Main.lem_geosystem.menger c_Schrijver03_thm_9_1) (Paper.Main.lem_geosystem.shortest)

theorem Paper.Main.thm_core.part_core_3.ceil_bound  :
    Paper.Statements.thm_core.part_core_3.ceil_bound :=
  Paper.Proofs.thm_core.part_core_3.ceil_bound

theorem Paper.Main.thm_core.part_core_3.geosystem (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_core.part_core_3.geosystem :=
  Paper.Proofs.thm_core.part_core_3.geosystem (Paper.Main.thm_core.part_core_3.lift_linkage) (Paper.Main.lem_geosystem c_BoydVandenberghe04_sec_5_2_3 c_Schrijver03_thm_9_1) (Paper.Main.thm_core.part_core_3.ceil_bound)

theorem Paper.Main.thm_core.part_core_2.image_subgraph  :
    Paper.Statements.thm_core.part_core_2.image_subgraph :=
  Paper.Proofs.thm_core.part_core_2.image_subgraph

theorem Paper.Main.thm_core.part_core_2.fact_a.inner_outside  :
    Paper.Statements.thm_core.part_core_2.fact_a.inner_outside :=
  Paper.Proofs.thm_core.part_core_2.fact_a.inner_outside

theorem Paper.Main.thm_core.part_core_2.fact_a.copies  :
    Paper.Statements.thm_core.part_core_2.fact_a.copies :=
  Paper.Proofs.thm_core.part_core_2.fact_a.copies (Paper.Main.thm_core.part_core_2.fact_a.inner_outside)

theorem Paper.Main.thm_core.part_core_2.fact_a  :
    Paper.Statements.thm_core.part_core_2.fact_a :=
  Paper.Proofs.thm_core.part_core_2.fact_a (Paper.Main.thm_core.part_core_2.image_subgraph) (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.thm_core.part_core_2.fact_a.inner_outside) (Paper.Main.thm_core.part_core_2.fact_a.copies)

theorem Paper.Main.thm_core.part_core_3.image  :
    Paper.Statements.thm_core.part_core_3.image :=
  Paper.Proofs.thm_core.part_core_3.image (Paper.Main.thm_core.part_core_2.fact_a) (Paper.Main.item_H1)

theorem Paper.Main.thm_core.part_core_4.transfer  :
    Paper.Statements.thm_core.part_core_4.transfer :=
  Paper.Proofs.thm_core.part_core_4.transfer (Paper.Main.thm_core.part_core_2.fact_a) (Paper.Main.lem_shortest.i)

theorem Paper.Main.thm_gdl.rows  :
    Paper.Statements.thm_gdl.rows :=
  Paper.Proofs.thm_gdl.rows (Paper.Main.obs_dens_rows) (Paper.Main.sec_gdl.nA_hA_pos)

theorem Paper.Main.eq_geo_triangle  :
    Paper.Statements.eq_geo_triangle :=
  Paper.Proofs.eq_geo_triangle (Paper.Main.sec_geo_tight.walk_bound) (Paper.Main.def_geo.min_exists)

theorem Paper.Main.lem_monotone.phi_tight_arc  :
    Paper.Statements.lem_monotone.phi_tight_arc :=
  Paper.Proofs.lem_monotone.phi_tight_arc (Paper.Main.eq_geo_triangle)

theorem Paper.Main.lem_monotone.psi_tight_arc  :
    Paper.Statements.lem_monotone.psi_tight_arc :=
  Paper.Proofs.lem_monotone.psi_tight_arc (Paper.Main.eq_geo_triangle)

theorem Paper.Main.lem_monotone.i  :
    Paper.Statements.lem_monotone.i :=
  Paper.Proofs.lem_monotone.i (Paper.Main.lem_monotone.phi_tight_arc) (Paper.Main.lem_monotone.psi_tight_arc) (Paper.Main.sec_prelim_digraphs.monotone_on_arcs)

theorem Paper.Main.thm_gdl.time  :
    Paper.Statements.thm_gdl.time :=
  Paper.Proofs.thm_gdl.time (Paper.Main.lem_monotone.i)

theorem Paper.Main.sec_gdl.verify_nstar_theta  :
    Paper.Statements.sec_gdl.verify_nstar_theta :=
  Paper.Proofs.sec_gdl.verify_nstar_theta (Paper.Main.eq_dense_params.closed_forms) (Paper.Main.sec_gdl.params)

theorem Paper.Main.sec_gdl.verify_L2a2  :
    Paper.Statements.sec_gdl.verify_L2a2 :=
  Paper.Proofs.sec_gdl.verify_L2a2 (Paper.Main.sec_gdl.params)

theorem Paper.Main.sec_gdl.verify_a_nu  :
    Paper.Statements.sec_gdl.verify_a_nu :=
  Paper.Proofs.sec_gdl.verify_a_nu (Paper.Main.sec_gdl.verify_L2a2) (Paper.Main.sec_gdl.params)

theorem Paper.Main.sec_gdl.verify_nstar_nu  :
    Paper.Statements.sec_gdl.verify_nstar_nu :=
  Paper.Proofs.sec_gdl.verify_nstar_nu (Paper.Main.sec_gdl.verify_a_nu) (Paper.Main.eq_dense_params.closed_forms) (Paper.Main.sec_gdl.params)

theorem Paper.Main.sec_gdl.verify_8w0  :
    Paper.Statements.sec_gdl.verify_8w0 :=
  Paper.Proofs.sec_gdl.verify_8w0 (Paper.Main.sec_gdl.params)

theorem Paper.Main.sec_gdl.verify_hM_nu  :
    Paper.Statements.sec_gdl.verify_hM_nu :=
  Paper.Proofs.sec_gdl.verify_hM_nu (Paper.Main.sec_gdl.verify_a_nu) (Paper.Main.eq_dense_params.closed_forms) (Paper.Main.sec_gdl.params)

theorem Paper.Main.eq_gdl_ineq  :
    Paper.Statements.eq_gdl_ineq :=
  Paper.Proofs.eq_gdl_ineq (Paper.Main.sec_gdl.verify_nstar_theta) (Paper.Main.sec_gdl.verify_nstar_nu) (Paper.Main.sec_gdl.verify_8w0) (Paper.Main.sec_gdl.verify_hM_nu) (Paper.Main.sec_gdl.params)

theorem Paper.Main.thm_gdl.case1 (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_gdl.case1 :=
  Paper.Proofs.thm_gdl.case1 (Paper.Main.thm_density c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.thm_gdl.time) (Paper.Main.obs_prefix.iii) (Paper.Main.eq_gdl_ineq)

theorem Paper.Main.thm_gdl.case2_finite  :
    Paper.Statements.thm_gdl.case2_finite :=
  Paper.Proofs.thm_gdl.case2_finite (Paper.Main.thm_gdl.time) (Paper.Main.sec_gdl.params) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_monotone.levels_subpath  :
    Paper.Statements.lem_monotone.levels_subpath :=
  Paper.Proofs.lem_monotone.levels_subpath (Paper.Main.lem_monotone.i) (Paper.Main.obs_prefix.iii_levels)

theorem Paper.Main.lem_monotone.phi_increment  :
    Paper.Statements.lem_monotone.phi_increment :=
  Paper.Proofs.lem_monotone.phi_increment (Paper.Main.lem_monotone.levels_subpath) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_monotone.segments_linkages_acyclic  :
    Paper.Statements.lem_monotone.segments_linkages_acyclic :=
  Paper.Proofs.lem_monotone.segments_linkages_acyclic (Paper.Main.lem_monotone.levels_subpath) (Paper.Main.lem_monotone.phi_increment) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_monotone.ii  :
    Paper.Statements.lem_monotone.ii :=
  Paper.Proofs.lem_monotone.ii (Paper.Main.lem_monotone.levels_subpath) (Paper.Main.lem_monotone.segments_linkages_acyclic)

theorem Paper.Main.thm_gdl.case2_levels  :
    Paper.Statements.thm_gdl.case2_levels :=
  Paper.Proofs.thm_gdl.case2_levels (Paper.Main.lem_monotone.ii)

theorem Paper.Main.thm_gdl.case2_pairs  :
    Paper.Statements.thm_gdl.case2_pairs :=
  Paper.Proofs.thm_gdl.case2_pairs

theorem Paper.Main.thm_gdl.case2_ineq  :
    Paper.Statements.thm_gdl.case2_ineq :=
  Paper.Proofs.thm_gdl.case2_ineq (Paper.Main.eq_gdl_ineq) (Paper.Main.sec_gdl.nA_hA_pos) (Paper.Main.sec_gdl.params)

theorem Paper.Main.thm_gdl.case2_acyclic (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_gdl.case2_acyclic :=
  Paper.Proofs.thm_gdl.case2_acyclic (Paper.Main.cor_acyclic c_BangJensenG02_prop_1_4_3 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.thm_gdl.case2_levels) (Paper.Main.sec_gdl.params)

theorem Paper.Main.thm_gdl.case2_outside  :
    Paper.Statements.thm_gdl.case2_outside :=
  Paper.Proofs.thm_gdl.case2_outside

theorem Paper.Main.thm_gdl.case2_extend_segments  :
    Paper.Statements.thm_gdl.case2_extend_segments :=
  Paper.Proofs.thm_gdl.case2_extend_segments (Paper.Main.item_dense_extension) (Paper.Main.thm_gdl.case2_outside) (Paper.Main.lem_monotone.ii)

theorem Paper.Main.thm_gdl.case2_extend  :
    Paper.Statements.thm_gdl.case2_extend :=
  Paper.Proofs.thm_gdl.case2_extend (Paper.Main.item_dense_superset)

theorem Paper.Main.thm_gdl.case2_sub  :
    Paper.Statements.thm_gdl.case2_sub :=
  Paper.Proofs.thm_gdl.case2_sub (Paper.Main.obs_wl_basic.iii) (Paper.Main.lem_monotone.ii) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.thm_gdl.conclude  :
    Paper.Statements.thm_gdl.conclude :=
  Paper.Proofs.thm_gdl.conclude (Paper.Main.item_dense_superset.sub)

theorem Paper.Main.thm_gdl (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_gdl :=
  Paper.Proofs.thm_gdl (Paper.Main.thm_gdl.rows) (Paper.Main.thm_gdl.case1 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.thm_gdl.case2_finite) (Paper.Main.thm_gdl.case2_levels) (Paper.Main.thm_gdl.case2_pairs) (Paper.Main.thm_gdl.case2_ineq) (Paper.Main.thm_gdl.case2_acyclic c_BangJensenG02_prop_1_4_3 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.thm_gdl.case2_extend_segments) (Paper.Main.thm_gdl.case2_extend) (Paper.Main.thm_gdl.case2_sub) (Paper.Main.thm_gdl.conclude)

theorem Paper.Main.thm_core.part_core_4.gdl (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_core.part_core_4.gdl :=
  Paper.Proofs.thm_core.part_core_4.gdl (Paper.Main.thm_gdl c_BangJensenG02_prop_1_4_3 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.sec_stage1_params.positivity)

theorem Paper.Main.thm_core.part_core_4.image_path  :
    Paper.Statements.thm_core.part_core_4.image_path :=
  Paper.Proofs.thm_core.part_core_4.image_path (Paper.Main.thm_core.part_core_2.fact_a) (Paper.Main.thm_core.part_core_3.image)

theorem Paper.Main.thm_core.part_core_4.return_lemma (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_core.part_core_4.return_lemma :=
  Paper.Proofs.thm_core.part_core_4.return_lemma (Paper.Main.lem_return c_Schrijver03_thm_9_1) (Paper.Main.lem_return.D1_suffices) (Paper.Main.rem_restrict.exists) (Paper.Main.obs_wl_basic.ii)

theorem Paper.Main.thm_core.part_core_5.avoid  :
    Paper.Statements.thm_core.part_core_5.avoid :=
  Paper.Proofs.thm_core.part_core_5.avoid (Paper.Main.thm_core.part_core_3.image)

theorem Paper.Main.thm_core.part_core_5.sparse  :
    Paper.Statements.thm_core.part_core_5.sparse :=
  Paper.Proofs.thm_core.part_core_5.sparse

theorem Paper.Main.cor_weight.hat_path  :
    Paper.Statements.cor_weight.hat_path :=
  Paper.Proofs.cor_weight.hat_path (Paper.Main.obs_walk_path) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.sec_embed.rw12_conventions  :
    Paper.Statements.sec_embed.rw12_conventions :=
  Paper.Proofs.sec_embed.rw12_conventions

theorem Paper.Main.prop_indep_transversal (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) :
    Paper.Statements.prop_indep_transversal :=
  Paper.Proofs.prop_indep_transversal c_RW12_lem_4_2 (Paper.Main.sec_embed.rw12_conventions)

theorem Paper.Main.cor_weight.gamma_coloring  :
    Paper.Statements.cor_weight.gamma_coloring :=
  Paper.Proofs.cor_weight.gamma_coloring

theorem Paper.Main.cor_weight.edge_count  :
    Paper.Statements.cor_weight.edge_count :=
  Paper.Proofs.cor_weight.edge_count (Paper.Main.lem_subcubic) (Paper.Main.cor_weight.gamma_coloring)

theorem Paper.Main.cor_weight.transversal (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) :
    Paper.Statements.cor_weight.transversal :=
  Paper.Proofs.cor_weight.transversal (Paper.Main.prop_indep_transversal c_RW12_lem_4_2) (Paper.Main.cor_weight.gamma_coloring) (Paper.Main.cor_weight.edge_count)

theorem Paper.Main.cor_weight.embed_disjoint  :
    Paper.Statements.cor_weight.embed_disjoint :=
  Paper.Proofs.cor_weight.embed_disjoint

theorem Paper.Main.cor_weight.upsilon  :
    Paper.Statements.cor_weight.upsilon :=
  Paper.Proofs.cor_weight.upsilon (Paper.Main.lem_subcubic) (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.sec_prelim_digraphs.reach_iff_walk) (Paper.Main.sec_prelim_digraphs.concat_wd) (Paper.Main.sec_prelim_digraphs.reach_self)

theorem Paper.Main.cor_weight.added_arc_paths  :
    Paper.Statements.cor_weight.added_arc_paths :=
  Paper.Proofs.cor_weight.added_arc_paths (Paper.Main.cor_weight.upsilon)

theorem Paper.Main.cor_weight.trim_props  :
    Paper.Statements.cor_weight.trim_props :=
  Paper.Proofs.cor_weight.trim_props (Paper.Main.cor_weight.upsilon) (Paper.Main.cor_weight.added_arc_paths) (Paper.Main.def_trim.starts_in) (Paper.Main.def_trim.wd) (Paper.Main.sec_prelim_digraphs.trim_meets) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.cor_weight.trim_expansion  :
    Paper.Statements.cor_weight.trim_expansion :=
  Paper.Proofs.cor_weight.trim_expansion (Paper.Main.cor_weight.upsilon) (Paper.Main.cor_weight.trim_props)

theorem Paper.Main.cor_weight (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) :
    Paper.Statements.cor_weight :=
  Paper.Proofs.cor_weight (Paper.Main.cor_weight.hat_path) (Paper.Main.cor_weight.transversal c_RW12_lem_4_2) (Paper.Main.cor_weight.embed_disjoint) (Paper.Main.cor_weight.trim_expansion) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.thm_core.part_core_5.weight (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) :
    Paper.Statements.thm_core.part_core_5.weight :=
  Paper.Proofs.thm_core.part_core_5.weight (Paper.Main.cor_weight c_RW12_lem_4_2) (Paper.Main.sec_stage1_params.positivity)

theorem Paper.Main.thm_core (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_core :=
  Paper.Proofs.thm_core (Paper.Main.lem_subcubic.assignment_exists) (Paper.Main.thm_core.part_core_1.injection) (Paper.Main.thm_core.part_core_1.prep c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_Schrijver03_thm_9_1) (Paper.Main.thm_core.part_core_3.geosystem c_BoydVandenberghe04_sec_5_2_3 c_Schrijver03_thm_9_1) (Paper.Main.thm_core.part_core_3.image) (Paper.Main.thm_core.part_core_4.transfer) (Paper.Main.thm_core.part_core_4.gdl c_BangJensenG02_prop_1_4_3 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.thm_core.part_core_4.image_path) (Paper.Main.thm_core.part_core_4.return_lemma c_Schrijver03_thm_9_1) (Paper.Main.thm_core.part_core_5.avoid) (Paper.Main.thm_core.part_core_5.sparse) (Paper.Main.thm_core.part_core_5.weight c_RW12_lem_4_2)

theorem Paper.Main.eq_stage1_bound  :
    Paper.Statements.eq_stage1_bound :=
  Paper.Proofs.eq_stage1_bound

theorem Paper.Main.thm_main.poly  :
    Paper.Statements.thm_main.poly :=
  Paper.Proofs.thm_main.poly (Paper.Main.lem_prep_size) (Paper.Main.eq_stage1_bound) (Paper.Main.sec_density.params_poly) (Paper.Main.sec_stage1_params.positivity)

theorem Paper.Main.thm_main (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_main :=
  Paper.Proofs.thm_main (Paper.Main.thm_main.linked c_CLMS22_thm_2_17 c_CLMS22_thm_2_23) (Paper.Main.thm_core c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_RW12_lem_4_2 c_Schrijver03_thm_9_1) (Paper.Main.thm_main.poly)

theorem Paper.Main.lem_read_path.step_choose  :
    Paper.Statements.lem_read_path.step_choose :=
  Paper.Proofs.lem_read_path.step_choose

theorem Paper.Main.lem_read_path.step_clusters  :
    Paper.Statements.lem_read_path.step_clusters :=
  Paper.Proofs.lem_read_path.step_clusters

theorem Paper.Main.lem_read_path.step_linkages  :
    Paper.Statements.lem_read_path.step_linkages :=
  Paper.Proofs.lem_read_path.step_linkages

theorem Paper.Main.lem_read_path.step_route_exists  :
    Paper.Statements.lem_read_path.step_route_exists :=
  Paper.Proofs.lem_read_path.step_route_exists

theorem Paper.Main.lem_read_path.step_route  :
    Paper.Statements.lem_read_path.step_route :=
  Paper.Proofs.lem_read_path.step_route (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_read_path.step_routes_disjoint  :
    Paper.Statements.lem_read_path.step_routes_disjoint :=
  Paper.Proofs.lem_read_path.step_routes_disjoint

theorem Paper.Main.lem_read_path.step_cluster_wl  :
    Paper.Statements.lem_read_path.step_cluster_wl :=
  Paper.Proofs.lem_read_path.step_cluster_wl (Paper.Main.lem_read_path.step_linkages) (Paper.Main.lem_read_path.step_route_exists) (Paper.Main.lem_read_path.step_route) (Paper.Main.lem_read_path.step_routes_disjoint) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_read_path.step_good  :
    Paper.Statements.lem_read_path.step_good :=
  Paper.Proofs.lem_read_path.step_good (Paper.Main.lem_read_path.step_route_exists) (Paper.Main.lem_read_path.step_route) (Paper.Main.lem_read_path.step_routes_disjoint) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_read_path  :
    Paper.Statements.lem_read_path :=
  Paper.Proofs.lem_read_path (Paper.Main.lem_read_path.step_choose) (Paper.Main.lem_read_path.step_clusters) (Paper.Main.lem_read_path.step_linkages) (Paper.Main.lem_read_path.step_cluster_wl) (Paper.Main.lem_read_path.step_good) (Paper.Main.obs_wl_basic.i) (Paper.Main.obs_wl_basic.iii) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.thm_stage1.good_path (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_stage1.good_path :=
  Paper.Proofs.thm_stage1.good_path (Paper.Main.thm_main c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_RW12_lem_4_2 c_Schrijver03_thm_9_1) (Paper.Main.lem_read_path)

theorem Paper.Main.thm_stage1.gamma0_a  :
    Paper.Statements.thm_stage1.gamma0_a :=
  Paper.Proofs.thm_stage1.gamma0_a (Paper.Main.eq_dense_params.closed_forms)

theorem Paper.Main.thm_stage1.dprime_g  :
    Paper.Statements.thm_stage1.dprime_g :=
  Paper.Proofs.thm_stage1.dprime_g (Paper.Main.thm_stage1.gamma0_a)

theorem Paper.Main.thm_stage1.m_r  :
    Paper.Statements.thm_stage1.m_r :=
  Paper.Proofs.thm_stage1.m_r (Paper.Main.thm_stage1.gamma0_a) (Paper.Main.thm_stage1.dprime_g)

theorem Paper.Main.thm_stage1.N_bound  :
    Paper.Statements.thm_stage1.N_bound :=
  Paper.Proofs.thm_stage1.N_bound (Paper.Main.eq_prep_size) (Paper.Main.thm_stage1.m_r)

theorem Paper.Main.sec_prelim_expansions.Hwl_counts.classes  :
    Paper.Statements.sec_prelim_expansions.Hwl_counts.classes :=
  Paper.Proofs.sec_prelim_expansions.Hwl_counts.classes

theorem Paper.Main.sec_prelim_expansions.Hwl_counts  :
    Paper.Statements.sec_prelim_expansions.Hwl_counts :=
  Paper.Proofs.sec_prelim_expansions.Hwl_counts (Paper.Main.sec_prelim_expansions.Hwl_counts.classes)

theorem Paper.Main.eq_Hwl_count  :
    Paper.Statements.eq_Hwl_count :=
  Paper.Proofs.eq_Hwl_count (Paper.Main.sec_prelim_expansions.Hwl_counts)

theorem Paper.Main.thm_stage1.kH_count  :
    Paper.Statements.thm_stage1.kH_count :=
  Paper.Proofs.thm_stage1.kH_count (Paper.Main.eq_Hwl_count)

theorem Paper.Main.thm_stage1.final  :
    Paper.Statements.thm_stage1.final :=
  Paper.Proofs.thm_stage1.final (Paper.Main.eq_stage1_bound) (Paper.Main.thm_stage1.N_bound) (Paper.Main.thm_stage1.kH_count)

theorem Paper.Main.thm_stage1 (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_stage1 :=
  Paper.Proofs.thm_stage1 (Paper.Main.thm_stage1.good_path c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_RW12_lem_4_2 c_Schrijver03_thm_9_1) (Paper.Main.thm_stage1.final)

theorem Paper.Main.rem_closing_size.step_r2_w2  :
    Paper.Statements.rem_closing_size.step_r2_w2 :=
  Paper.Proofs.rem_closing_size.step_r2_w2 (Paper.Main.eq_stage2_closed)

theorem Paper.Main.rem_closing_size.step_P_g_s  :
    Paper.Statements.rem_closing_size.step_P_g_s :=
  Paper.Proofs.rem_closing_size.step_P_g_s (Paper.Main.sec_stage2_check.P_g_closed) (Paper.Main.rem_closing_size.step_b) (Paper.Main.eq_stage2_closed)

theorem Paper.Main.rem_closing_size.step_lower  :
    Paper.Statements.rem_closing_size.step_lower :=
  Paper.Proofs.rem_closing_size.step_lower (Paper.Main.rem_closing_size.step_b) (Paper.Main.rem_closing_size.step_P_g_s)

theorem Paper.Main.eq_stage2_ell2bound  :
    Paper.Statements.eq_stage2_ell2bound :=
  Paper.Proofs.eq_stage2_ell2bound (Paper.Main.rem_closing_size.step_b) (Paper.Main.rem_closing_size.step_P_g_s) (Paper.Main.eq_stage2_closed)

theorem Paper.Main.rem_closing_size.step_ell2_theta  :
    Paper.Statements.rem_closing_size.step_ell2_theta :=
  Paper.Proofs.rem_closing_size.step_ell2_theta (Paper.Main.rem_closing_size.step_lower) (Paper.Main.eq_stage2_ell2bound) (Paper.Main.rem_closing_size.step_r2_w2)

theorem Paper.Main.rem_closing_size  :
    Paper.Statements.rem_closing_size :=
  Paper.Proofs.rem_closing_size (Paper.Main.rem_closing_size.step_r2_w2) (Paper.Main.rem_closing_size.step_ell2_theta)

theorem Paper.Main.lem_s3_assembly.param_bounds  :
    Paper.Statements.lem_s3_assembly.param_bounds :=
  Paper.Proofs.lem_s3_assembly.param_bounds

theorem Paper.Main.lem_anchored_grid.step_param_bounds  :
    Paper.Statements.lem_anchored_grid.step_param_bounds :=
  Paper.Proofs.lem_anchored_grid.step_param_bounds (Paper.Main.lem_s3_assembly.param_bounds)

theorem Paper.Main.lem_anchored_grid.step_params_positive  :
    Paper.Statements.lem_anchored_grid.step_params_positive :=
  Paper.Proofs.lem_anchored_grid.step_params_positive (Paper.Main.lem_anchored_grid.step_param_bounds)

theorem Paper.Main.lem_anchored_grid.positive  :
    Paper.Statements.lem_anchored_grid.positive :=
  Paper.Proofs.lem_anchored_grid.positive (Paper.Main.lem_anchored_grid.step_params_positive)

theorem Paper.Main.lem_anchored_grid.step_C_bound  :
    Paper.Statements.lem_anchored_grid.step_C_bound :=
  Paper.Proofs.lem_anchored_grid.step_C_bound

theorem Paper.Main.lem_anchored_grid.C_ge_K  :
    Paper.Statements.lem_anchored_grid.C_ge_K :=
  Paper.Proofs.lem_anchored_grid.C_ge_K (Paper.Main.lem_anchored_grid.step_C_bound)

theorem Paper.Main.thm_stage3.step_params  :
    Paper.Statements.thm_stage3.step_params :=
  Paper.Proofs.thm_stage3.step_params (Paper.Main.lem_anchored_grid.C_ge_K)

theorem Paper.Main.thm_stage3.values  :
    Paper.Statements.thm_stage3.values :=
  Paper.Proofs.thm_stage3.values (Paper.Main.lem_anchored_grid.positive) (Paper.Main.lem_anchored_grid.C_ge_K) (Paper.Main.thm_stage3.step_params)

theorem Paper.Main.thm_grid_main.step_wl  :
    Paper.Statements.thm_grid_main.step_wl :=
  Paper.Proofs.thm_grid_main.step_wl (Paper.Main.thm_stage3.values)

theorem Paper.Main.lem_s3_assembly.param_degrees  :
    Paper.Statements.lem_s3_assembly.param_degrees :=
  Paper.Proofs.lem_s3_assembly.param_degrees

theorem Paper.Main.lem_anchored_grid.step_degree_table  :
    Paper.Statements.lem_anchored_grid.step_degree_table :=
  Paper.Proofs.lem_anchored_grid.step_degree_table (Paper.Main.lem_s3_assembly.param_degrees) (Paper.Main.lem_anchored_grid.step_params_positive)

theorem Paper.Main.lem_anchored_grid.degrees  :
    Paper.Statements.lem_anchored_grid.degrees :=
  Paper.Proofs.lem_anchored_grid.degrees (Paper.Main.lem_anchored_grid.step_degree_table) (Paper.Main.lem_anchored_grid.step_params_positive)

theorem Paper.Main.thm_stage3.degrees  :
    Paper.Statements.thm_stage3.degrees :=
  Paper.Proofs.thm_stage3.degrees (Paper.Main.lem_anchored_grid.degrees) (Paper.Main.thm_stage3.step_params)

theorem Paper.Main.lem_pk_degree.step_deg_stage3  :
    Paper.Statements.lem_pk_degree.step_deg_stage3 :=
  Paper.Proofs.lem_pk_degree.step_deg_stage3 (Paper.Main.thm_stage3.degrees)

theorem Paper.Main.lem_pk_degree.step_degree_rules  :
    Paper.Statements.lem_pk_degree.step_degree_rules :=
  Paper.Proofs.lem_pk_degree.step_degree_rules

theorem Paper.Main.lem_pk_degree.step_deg_wprime  :
    Paper.Statements.lem_pk_degree.step_deg_wprime :=
  Paper.Proofs.lem_pk_degree.step_deg_wprime (Paper.Main.lem_pk_degree.step_degree_rules)

theorem Paper.Main.lem_pk_degree.step_deg_lprime  :
    Paper.Statements.lem_pk_degree.step_deg_lprime :=
  Paper.Proofs.lem_pk_degree.step_deg_lprime (Paper.Main.lem_pk_degree.step_degree_rules)

theorem Paper.Main.lem_pk_degree.step_deg_p  :
    Paper.Statements.lem_pk_degree.step_deg_p :=
  Paper.Proofs.lem_pk_degree.step_deg_p (Paper.Main.lem_pk_degree.step_degree_rules)

theorem Paper.Main.lem_pk_degree.step_pos_stage3  :
    Paper.Statements.lem_pk_degree.step_pos_stage3 :=
  Paper.Proofs.lem_pk_degree.step_pos_stage3 (Paper.Main.thm_stage3.values)

theorem Paper.Main.lem_pk_degree.step_positive  :
    Paper.Statements.lem_pk_degree.step_positive :=
  Paper.Proofs.lem_pk_degree.step_positive

theorem Paper.Main.lem_pk_degree  :
    Paper.Statements.lem_pk_degree :=
  Paper.Proofs.lem_pk_degree (Paper.Main.lem_pk_degree.step_deg_stage3) (Paper.Main.lem_pk_degree.step_deg_wprime) (Paper.Main.lem_pk_degree.step_deg_lprime) (Paper.Main.lem_pk_degree.step_deg_p) (Paper.Main.lem_pk_degree.step_pos_stage3) (Paper.Main.lem_pk_degree.step_positive)

theorem Paper.Main.thm_grid_main.step_thresholds (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_grid_main.step_thresholds :=
  Paper.Proofs.thm_grid_main.step_thresholds (Paper.Main.thm_stage1 c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_RW12_lem_4_2 c_Schrijver03_thm_9_1) (Paper.Main.rem_closing_size) (Paper.Main.eq_stage2_ell2bound) (Paper.Main.thm_grid_main.step_wl) (Paper.Main.lem_pk_degree)

theorem Paper.Main.thm_grid_main.step_good_path (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_grid_main.step_good_path :=
  Paper.Proofs.thm_grid_main.step_good_path (Paper.Main.thm_stage1 c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_RW12_lem_4_2 c_Schrijver03_thm_9_1) (Paper.Main.thm_grid_main.step_thresholds c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_RW12_lem_4_2 c_Schrijver03_thm_9_1) (Paper.Main.lem_pk_degree)

theorem Paper.Main.sec_stage2_check.r2_le_w2  :
    Paper.Statements.sec_stage2_check.r2_le_w2 :=
  Paper.Proofs.sec_stage2_check.r2_le_w2 (Paper.Main.eq_stage2_closed) (Paper.Main.sec_stage2_check.nstar_gamma_closed)

theorem Paper.Main.sec_stage2_params.r2_le_w2  :
    Paper.Statements.sec_stage2_params.r2_le_w2 :=
  Paper.Proofs.sec_stage2_params.r2_le_w2 (Paper.Main.sec_stage2_check.r2_le_w2)

theorem Paper.Main.sec_stage2_check.polynomial_positive  :
    Paper.Statements.sec_stage2_check.polynomial_positive :=
  Paper.Proofs.sec_stage2_check.polynomial_positive (Paper.Main.eq_stage2_closed) (Paper.Main.sec_stage2_check.P_g_closed)

theorem Paper.Main.sec_stage2_params.thresholds_pos_int  :
    Paper.Statements.sec_stage2_params.thresholds_pos_int :=
  Paper.Proofs.sec_stage2_params.thresholds_pos_int (Paper.Main.sec_stage2_check.polynomial_positive)

theorem Paper.Main.thm_closing.step_good_linkage  :
    Paper.Statements.thm_closing.step_good_linkage :=
  Paper.Proofs.thm_closing.step_good_linkage (Paper.Main.sec_stage2_params.r2_le_w2) (Paper.Main.sec_stage2_params.thresholds_pos_int)

theorem Paper.Main.sec_stage2_params.setting_exists  :
    Paper.Statements.sec_stage2_params.setting_exists :=
  Paper.Proofs.sec_stage2_params.setting_exists (Paper.Main.sec_stage2_params.thresholds_pos_int)

theorem Paper.Main.lem_normalize.alpha_exists  :
    Paper.Statements.lem_normalize.alpha_exists :=
  Paper.Proofs.lem_normalize.alpha_exists

theorem Paper.Main.obs_wl_basic.i_particular  :
    Paper.Statements.obs_wl_basic.i_particular :=
  Paper.Proofs.obs_wl_basic.i_particular (Paper.Main.obs_wl_basic.i)

theorem Paper.Main.lem_normalize.G_disjoint  :
    Paper.Statements.lem_normalize.G_disjoint :=
  Paper.Proofs.lem_normalize.G_disjoint (Paper.Main.obs_wl_basic.i_particular)

theorem Paper.Main.lem_normalize.A_card  :
    Paper.Statements.lem_normalize.A_card :=
  Paper.Proofs.lem_normalize.A_card (Paper.Main.lem_normalize.alpha_exists) (Paper.Main.sec_prelim_digraphs.linkage_card) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_normalize.A_disj_B  :
    Paper.Statements.lem_normalize.A_disj_B :=
  Paper.Proofs.lem_normalize.A_disj_B (Paper.Main.obs_wl_basic.i_particular)

theorem Paper.Main.lem_normalize.A_wl_G  :
    Paper.Statements.lem_normalize.A_wl_G :=
  Paper.Proofs.lem_normalize.A_wl_G (Paper.Main.obs_wl_basic.i_particular) (Paper.Main.obs_full_linkage) (Paper.Main.obs_concat) (Paper.Main.sec_prelim_digraphs.linkage_card) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_normalize.S_contains_interfaces  :
    Paper.Statements.lem_normalize.S_contains_interfaces :=
  Paper.Proofs.lem_normalize.S_contains_interfaces (Paper.Main.lem_normalize.A_wl_G) (Paper.Main.lem_normalize.A_card)

theorem Paper.Main.lem_normalize.S_wl  :
    Paper.Statements.lem_normalize.S_wl :=
  Paper.Proofs.lem_normalize.S_wl (Paper.Main.lem_normalize.A_wl_G)

theorem Paper.Main.lem_normalize.strict  :
    Paper.Statements.lem_normalize.strict :=
  Paper.Proofs.lem_normalize.strict

theorem Paper.Main.lem_normalize.arcs_ok  :
    Paper.Statements.lem_normalize.arcs_ok :=
  Paper.Proofs.lem_normalize.arcs_ok (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.lem_normalize.alpha_exists) (Paper.Main.lem_normalize.G_disjoint) (Paper.Main.lem_normalize.A_card) (Paper.Main.lem_normalize.A_disj_B) (Paper.Main.lem_normalize.S_contains_interfaces) (Paper.Main.lem_normalize.S_wl) (Paper.Main.lem_normalize.strict)

theorem Paper.Main.lem_normalize  :
    Paper.Statements.lem_normalize :=
  Paper.Proofs.lem_normalize (Paper.Main.lem_normalize.arcs_ok)

theorem Paper.Main.sec_stage2_base.normalize_base  :
    Paper.Statements.sec_stage2_base.normalize_base :=
  Paper.Proofs.sec_stage2_base.normalize_base (Paper.Main.lem_normalize)

theorem Paper.Main.sec_stage2_linkages.forward_wl (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.sec_stage2_linkages.forward_wl :=
  Paper.Proofs.sec_stage2_linkages.forward_wl (Paper.Main.lem_consecutive c_HKMM26a_lem_8_4)

theorem Paper.Main.eq_stage2_reserves.h_le_wp  :
    Paper.Statements.eq_stage2_reserves.h_le_wp :=
  Paper.Proofs.eq_stage2_reserves.h_le_wp

theorem Paper.Main.sec_stage2_linkages.forward_exists (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.sec_stage2_linkages.forward_exists :=
  Paper.Proofs.sec_stage2_linkages.forward_exists (Paper.Main.sec_stage2_linkages.forward_wl c_HKMM26a_lem_8_4) (Paper.Main.eq_stage2_reserves.h_le_wp) (Paper.Main.sec_stage2_params.thresholds_pos_int)

theorem Paper.Main.sec_stage2_linkages.rows  :
    Paper.Statements.sec_stage2_linkages.rows :=
  Paper.Proofs.sec_stage2_linkages.rows (Paper.Main.lem_reroute_exists) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.sec_stage2_cuts.chain_exists (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_stage2_cuts.chain_exists :=
  Paper.Proofs.sec_stage2_cuts.chain_exists (Paper.Main.lem_chain_of_cuts c_BangJensenG02_sec_1_5 c_Schrijver03_thm_9_1)

theorem Paper.Main.sec_stage2_cuts.bef_ends  :
    Paper.Statements.sec_stage2_cuts.bef_ends :=
  Paper.Proofs.sec_stage2_cuts.bef_ends

theorem Paper.Main.sec_stage2_check.ell_gt_2r  :
    Paper.Statements.sec_stage2_check.ell_gt_2r :=
  Paper.Proofs.sec_stage2_check.ell_gt_2r (Paper.Main.sec_stage2_check.ell2_strict) (Paper.Main.sec_stage2_check.more_small)

theorem Paper.Main.eq_stage2_more.ell_gt_2r  :
    Paper.Statements.eq_stage2_more.ell_gt_2r :=
  Paper.Proofs.eq_stage2_more.ell_gt_2r (Paper.Main.sec_stage2_check.ell_gt_2r)

theorem Paper.Main.lem_slice_or_cycle.step_ends  :
    Paper.Statements.lem_slice_or_cycle.step_ends :=
  Paper.Proofs.lem_slice_or_cycle.step_ends (Paper.Main.sec_stage2_cuts.bef_ends) (Paper.Main.eq_stage2_more.ell_gt_2r) (Paper.Main.sec_stage2_params.setting_values)

theorem Paper.Main.lem_locate_cut.step_choose  :
    Paper.Statements.lem_locate_cut.step_choose :=
  Paper.Proofs.lem_locate_cut.step_choose (Paper.Main.sec_stage2_base.f_well_defined)

theorem Paper.Main.lem_spaced_routing.fact_a.step_path  :
    Paper.Statements.lem_spaced_routing.fact_a.step_path :=
  Paper.Proofs.lem_spaced_routing.fact_a.step_path (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_spaced_routing.fact_a.step_full  :
    Paper.Statements.lem_spaced_routing.fact_a.step_full :=
  Paper.Proofs.lem_spaced_routing.fact_a.step_full

theorem Paper.Main.prop_pym (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) :
    Paper.Statements.prop_pym :=
  Paper.Proofs.prop_pym c_Schrijver03_cor_9_12a

theorem Paper.Main.lem_spaced_routing.fact_a.step_pym (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) :
    Paper.Statements.lem_spaced_routing.fact_a.step_pym :=
  Paper.Proofs.lem_spaced_routing.fact_a.step_pym (Paper.Main.prop_pym c_Schrijver03_cor_9_12a)

theorem Paper.Main.lem_spaced_routing.fact_a.step_select  :
    Paper.Statements.lem_spaced_routing.fact_a.step_select :=
  Paper.Proofs.lem_spaced_routing.fact_a.step_select (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.linkage_card)

theorem Paper.Main.lem_spaced_routing.fact_a (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) :
    Paper.Statements.lem_spaced_routing.fact_a :=
  Paper.Proofs.lem_spaced_routing.fact_a (Paper.Main.lem_spaced_routing.fact_a.step_path) (Paper.Main.lem_spaced_routing.fact_a.step_full) (Paper.Main.lem_spaced_routing.fact_a.step_pym c_Schrijver03_cor_9_12a) (Paper.Main.lem_spaced_routing.fact_a.step_select)

theorem Paper.Main.lem_spaced_routing.fact_b.step_M  :
    Paper.Statements.lem_spaced_routing.fact_b.step_M :=
  Paper.Proofs.lem_spaced_routing.fact_b.step_M (Paper.Main.sec_stage2_base.joining_arcs) (Paper.Main.sec_prelim_digraphs.linkage_card)

theorem Paper.Main.lem_spaced_routing.fact_b.step_N (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.lem_spaced_routing.fact_b.step_N :=
  Paper.Proofs.lem_spaced_routing.fact_b.step_N (Paper.Main.lem_consecutive c_HKMM26a_lem_8_4) (Paper.Main.obs_full_linkage)

theorem Paper.Main.lem_s3_parts.step_joining  :
    Paper.Statements.lem_s3_parts.step_joining :=
  Paper.Proofs.lem_s3_parts.step_joining (Paper.Main.obs_wl_basic.i_particular)

theorem Paper.Main.lem_s3_parts.step_vertex_description  :
    Paper.Statements.lem_s3_parts.step_vertex_description :=
  Paper.Proofs.lem_s3_parts.step_vertex_description (Paper.Main.lem_s3_parts.step_joining)

theorem Paper.Main.lem_s3_parts.i  :
    Paper.Statements.lem_s3_parts.i :=
  Paper.Proofs.lem_s3_parts.i (Paper.Main.lem_s3_parts.step_vertex_description)

theorem Paper.Main.lem_s3_parts.ii  :
    Paper.Statements.lem_s3_parts.ii :=
  Paper.Proofs.lem_s3_parts.ii (Paper.Main.lem_s3_parts.step_vertex_description) (Paper.Main.lem_s3_parts.step_joining)

theorem Paper.Main.lem_s3_parts.step_concat_hyp  :
    Paper.Statements.lem_s3_parts.step_concat_hyp :=
  Paper.Proofs.lem_s3_parts.step_concat_hyp (Paper.Main.lem_s3_parts.i) (Paper.Main.lem_s3_parts.ii) (Paper.Main.sec_prelim_digraphs.linkage_card)

theorem Paper.Main.lem_s3_parts.iii_concat  :
    Paper.Statements.lem_s3_parts.iii_concat :=
  Paper.Proofs.lem_s3_parts.iii_concat (Paper.Main.lem_s3_parts.step_concat_hyp) (Paper.Main.obs_concat) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_s3_parts.step_pieces_in_part  :
    Paper.Statements.lem_s3_parts.step_pieces_in_part :=
  Paper.Proofs.lem_s3_parts.step_pieces_in_part (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_s3_parts.step_other_pieces_avoid  :
    Paper.Statements.lem_s3_parts.step_other_pieces_avoid :=
  Paper.Proofs.lem_s3_parts.step_other_pieces_avoid (Paper.Main.lem_s3_parts.i) (Paper.Main.lem_s3_parts.ii) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.obs_subpath.i_inter  :
    Paper.Statements.obs_subpath.i_inter :=
  Paper.Proofs.obs_subpath.i_inter (Paper.Main.obs_subpath.i_arcs)

theorem Paper.Main.lem_s3_parts.iii_inter  :
    Paper.Statements.lem_s3_parts.iii_inter :=
  Paper.Proofs.lem_s3_parts.iii_inter (Paper.Main.lem_s3_parts.step_pieces_in_part) (Paper.Main.lem_s3_parts.step_other_pieces_avoid) (Paper.Main.obs_subpath.i_inter) (Paper.Main.lem_s3_parts.iii_concat) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_spaced_routing.fact_b.step_concat  :
    Paper.Statements.lem_spaced_routing.fact_b.step_concat :=
  Paper.Proofs.lem_spaced_routing.fact_b.step_concat (Paper.Main.lem_s3_parts.iii_concat) (Paper.Main.lem_s3_parts.iii_inter)

theorem Paper.Main.lem_spaced_routing.fact_b (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.lem_spaced_routing.fact_b :=
  Paper.Proofs.lem_spaced_routing.fact_b (Paper.Main.lem_spaced_routing.fact_b.step_M) (Paper.Main.lem_spaced_routing.fact_b.step_N c_HKMM26a_lem_8_4) (Paper.Main.lem_spaced_routing.fact_b.step_concat) (Paper.Main.sec_prelim_digraphs.linkage_card)

theorem Paper.Main.lem_spaced_routing.step_X_succ (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) :
    Paper.Statements.lem_spaced_routing.step_X_succ :=
  Paper.Proofs.lem_spaced_routing.step_X_succ (Paper.Main.lem_spaced_routing.fact_a c_Schrijver03_cor_9_12a) (Paper.Main.lem_spaced_routing.fact_b c_HKMM26a_lem_8_4) (Paper.Main.sec_stage2_base.f_well_defined) (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends) (Paper.Main.sec_prelim_digraphs.linkage_card)

theorem Paper.Main.lem_spaced_routing.step_X_induction (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) :
    Paper.Statements.lem_spaced_routing.step_X_induction :=
  Paper.Proofs.lem_spaced_routing.step_X_induction (Paper.Main.lem_spaced_routing.fact_a c_Schrijver03_cor_9_12a) (Paper.Main.lem_spaced_routing.step_X_succ c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a) (Paper.Main.sec_stage2_base.f_well_defined)

theorem Paper.Main.lem_spaced_routing.step_reverse.reverse_path  :
    Paper.Statements.lem_spaced_routing.step_reverse.reverse_path :=
  Paper.Proofs.lem_spaced_routing.step_reverse.reverse_path (Paper.Main.lem_reverse) (Paper.Main.sec_prelim_digraphs.rev_path)

theorem Paper.Main.lem_spaced_routing.step_reverse.reverse_index  :
    Paper.Statements.lem_spaced_routing.step_reverse.reverse_index :=
  Paper.Proofs.lem_spaced_routing.step_reverse.reverse_index (Paper.Main.sec_stage2_base.f_well_defined)

theorem Paper.Main.lem_spaced_routing.step_reverse.reverse_part  :
    Paper.Statements.lem_spaced_routing.step_reverse.reverse_part :=
  Paper.Proofs.lem_spaced_routing.step_reverse.reverse_part

theorem Paper.Main.lem_spaced_routing.step_reverse (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) :
    Paper.Statements.lem_spaced_routing.step_reverse :=
  Paper.Proofs.lem_spaced_routing.step_reverse (Paper.Main.lem_spaced_routing.step_X_induction c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a) (Paper.Main.lem_spaced_routing.step_reverse.reverse_path) (Paper.Main.lem_spaced_routing.step_reverse.reverse_index) (Paper.Main.lem_spaced_routing.step_reverse.reverse_part) (Paper.Main.sec_prelim_digraphs.linkage_rev)

theorem Paper.Main.lem_spaced_routing.step_final (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.lem_spaced_routing.step_final :=
  Paper.Proofs.lem_spaced_routing.step_final (Paper.Main.lem_spaced_routing.fact_b c_HKMM26a_lem_8_4)

theorem Paper.Main.lem_spaced_routing (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) :
    Paper.Statements.lem_spaced_routing :=
  Paper.Proofs.lem_spaced_routing (Paper.Main.lem_spaced_routing.step_X_induction c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a) (Paper.Main.lem_spaced_routing.step_reverse c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a) (Paper.Main.lem_spaced_routing.step_final c_HKMM26a_lem_8_4)

theorem Paper.Main.sec_stage2_check.r_h  :
    Paper.Statements.sec_stage2_check.r_h :=
  Paper.Proofs.sec_stage2_check.r_h (Paper.Main.eq_stage2_closed) (Paper.Main.sec_stage2_check.r2_le_w2)

theorem Paper.Main.eq_stage2_reserves.r_lt_h  :
    Paper.Statements.eq_stage2_reserves.r_lt_h :=
  Paper.Proofs.eq_stage2_reserves.r_lt_h (Paper.Main.sec_stage2_check.r_h)

theorem Paper.Main.lem_locate_cut.step_route (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) :
    Paper.Statements.lem_locate_cut.step_route :=
  Paper.Proofs.lem_locate_cut.step_route (Paper.Main.lem_spaced_routing c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a) (Paper.Main.eq_stage2_reserves.r_lt_h) (Paper.Main.eq_stage2_reserves.h_le_wp) (Paper.Main.sec_stage2_params.setting_values)

theorem Paper.Main.lem_locate_cut.step_contradiction  :
    Paper.Statements.lem_locate_cut.step_contradiction :=
  Paper.Proofs.lem_locate_cut.step_contradiction (Paper.Main.lem_order_at_cut.iii) (Paper.Main.lem_order_at_cut.i) (Paper.Main.sec_time_cuts.cut_closed) (Paper.Main.sec_stage2_linkages.rows_order)

theorem Paper.Main.lem_locate_cut (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) :
    Paper.Statements.lem_locate_cut :=
  Paper.Proofs.lem_locate_cut (Paper.Main.lem_locate_cut.step_choose) (Paper.Main.lem_locate_cut.step_route c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a) (Paper.Main.lem_locate_cut.step_contradiction)

theorem Paper.Main.lem_slice_or_cycle.step_case1 (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) :
    Paper.Statements.lem_slice_or_cycle.step_case1 :=
  Paper.Proofs.lem_slice_or_cycle.step_case1 (Paper.Main.lem_locate_cut c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a) (Paper.Main.lem_slice_or_cycle.step_ends) (Paper.Main.lem_order_at_cut.iii) (Paper.Main.sec_time_cuts.cut_closed) (Paper.Main.sec_stage2_linkages.rows_order)

theorem Paper.Main.lem_slice_or_cycle.step_q  :
    Paper.Statements.lem_slice_or_cycle.step_q :=
  Paper.Proofs.lem_slice_or_cycle.step_q

theorem Paper.Main.lem_slice_or_cycle.step_case2_Y (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) :
    Paper.Statements.lem_slice_or_cycle.step_case2_Y :=
  Paper.Proofs.lem_slice_or_cycle.step_case2_Y (Paper.Main.lem_locate_cut c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a) (Paper.Main.sec_stage2_base.part_vertices) (Paper.Main.lem_slice_or_cycle.step_q)

theorem Paper.Main.lem_slice_or_cycle.step_splice_closed.H_closed  :
    Paper.Statements.lem_slice_or_cycle.step_splice_closed.H_closed :=
  Paper.Proofs.lem_slice_or_cycle.step_splice_closed.H_closed (Paper.Main.eq_stage2_monotone)

theorem Paper.Main.lem_slice_or_cycle.step_splice_closed.union_inter  :
    Paper.Statements.lem_slice_or_cycle.step_splice_closed.union_inter :=
  Paper.Proofs.lem_slice_or_cycle.step_splice_closed.union_inter

theorem Paper.Main.lem_slice_or_cycle.step_splice_closed  :
    Paper.Statements.lem_slice_or_cycle.step_splice_closed :=
  Paper.Proofs.lem_slice_or_cycle.step_splice_closed (Paper.Main.lem_slice_or_cycle.step_splice_closed.H_closed) (Paper.Main.lem_slice_or_cycle.step_splice_closed.union_inter)

theorem Paper.Main.lem_slice_or_cycle.step_splice_X  :
    Paper.Statements.lem_slice_or_cycle.step_splice_X :=
  Paper.Proofs.lem_slice_or_cycle.step_splice_X (Paper.Main.lem_order_at_cut.iii) (Paper.Main.sec_stage2_linkages.rows_order)

theorem Paper.Main.lem_slice_or_cycle.step_splice_def  :
    Paper.Statements.lem_slice_or_cycle.step_splice_def :=
  Paper.Proofs.lem_slice_or_cycle.step_splice_def

theorem Paper.Main.lem_slice_or_cycle.step_splice_slice.agree  :
    Paper.Statements.lem_slice_or_cycle.step_splice_slice.agree :=
  Paper.Proofs.lem_slice_or_cycle.step_splice_slice.agree (Paper.Main.lem_slice_or_cycle.step_splice_def) (Paper.Main.sec_stage2_base.f_well_defined)

theorem Paper.Main.def_slice.monotone  :
    Paper.Statements.def_slice.monotone :=
  Paper.Proofs.def_slice.monotone

theorem Paper.Main.lem_slice_or_cycle.step_splice_slice  :
    Paper.Statements.lem_slice_or_cycle.step_splice_slice :=
  Paper.Proofs.lem_slice_or_cycle.step_splice_slice (Paper.Main.lem_slice_or_cycle.step_splice_slice.agree) (Paper.Main.def_slice.monotone)

theorem Paper.Main.lem_slice_or_cycle.step_segment  :
    Paper.Statements.lem_slice_or_cycle.step_segment :=
  Paper.Proofs.lem_slice_or_cycle.step_segment (Paper.Main.lem_order_at_cut.iii)

theorem Paper.Main.lem_slice_or_cycle.step_arc_in_D0  :
    Paper.Statements.lem_slice_or_cycle.step_arc_in_D0 :=
  Paper.Proofs.lem_slice_or_cycle.step_arc_in_D0

theorem Paper.Main.lem_slice_or_cycle.step_high_suffix  :
    Paper.Statements.lem_slice_or_cycle.step_high_suffix :=
  Paper.Proofs.lem_slice_or_cycle.step_high_suffix (Paper.Main.lem_slice_or_cycle.step_arc_in_D0) (Paper.Main.sec_stage2_base.arc_index)

theorem Paper.Main.lem_slice_or_cycle.step_nonsimple  :
    Paper.Statements.lem_slice_or_cycle.step_nonsimple :=
  Paper.Proofs.lem_slice_or_cycle.step_nonsimple (Paper.Main.lem_slice_or_cycle.step_segment) (Paper.Main.lem_order_at_cut.iii) (Paper.Main.lem_slice_or_cycle.step_arc_in_D0) (Paper.Main.lem_slice_or_cycle.step_splice_def) (Paper.Main.sec_stage2_base.arc_index) (Paper.Main.lem_slice_or_cycle.step_high_suffix)

theorem Paper.Main.lem_slice_or_cycle.step_close.meet  :
    Paper.Statements.lem_slice_or_cycle.step_close.meet :=
  Paper.Proofs.lem_slice_or_cycle.step_close.meet (Paper.Main.lem_slice_or_cycle.step_segment) (Paper.Main.lem_slice_or_cycle.step_high_suffix) (Paper.Main.sec_stage2_base.part_vertices) (Paper.Main.lem_order_at_cut.iii)

theorem Paper.Main.sec_time_minimal.rerouting_keeps  :
    Paper.Statements.sec_time_minimal.rerouting_keeps :=
  Paper.Proofs.sec_time_minimal.rerouting_keeps

theorem Paper.Main.eq_stage2_rows  :
    Paper.Statements.eq_stage2_rows :=
  Paper.Proofs.eq_stage2_rows (Paper.Main.sec_time_minimal.rerouting_keeps) (Paper.Main.sec_stage2_base.normalized_base_path) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.eq_stage2_reserves.r_ge_3w  :
    Paper.Statements.eq_stage2_reserves.r_ge_3w :=
  Paper.Proofs.eq_stage2_reserves.r_ge_3w (Paper.Main.sec_stage2_check.r_h)

theorem Paper.Main.lem_close_rows.step_params  :
    Paper.Statements.lem_close_rows.step_params :=
  Paper.Proofs.lem_close_rows.step_params (Paper.Main.eq_stage2_reserves.r_ge_3w) (Paper.Main.eq_stage2_reserves.r_lt_h) (Paper.Main.eq_stage2_reserves.h_le_wp)

theorem Paper.Main.lem_close_rows.step_X1 (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.lem_close_rows.step_X1 :=
  Paper.Proofs.lem_close_rows.step_X1 (Paper.Main.lem_consecutive c_HKMM26a_lem_8_4) (Paper.Main.sec_stage2_base.joining_arcs) (Paper.Main.eq_stage2_rows) (Paper.Main.lem_close_rows.step_params) (Paper.Main.sec_stage2_base.part_disjoint) (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.linkage_card) (Paper.Main.sec_prelim_digraphs.trivial_path) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends)

theorem Paper.Main.lem_close_rows.step_X2 (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.lem_close_rows.step_X2 :=
  Paper.Proofs.lem_close_rows.step_X2 (Paper.Main.lem_consecutive c_HKMM26a_lem_8_4) (Paper.Main.sec_stage2_base.joining_arcs) (Paper.Main.eq_stage2_rows) (Paper.Main.lem_close_rows.step_params) (Paper.Main.sec_stage2_base.part_disjoint) (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.linkage_card) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends)

theorem Paper.Main.lem_close_rows.step_walks  :
    Paper.Statements.lem_close_rows.step_walks :=
  Paper.Proofs.lem_close_rows.step_walks (Paper.Main.sec_prelim_digraphs.concat_wd) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_close_rows.step_visits  :
    Paper.Statements.lem_close_rows.step_visits :=
  Paper.Proofs.lem_close_rows.step_visits (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_close_rows.step_congestion  :
    Paper.Statements.lem_close_rows.step_congestion :=
  Paper.Proofs.lem_close_rows.step_congestion (Paper.Main.sec_stage2_base.part_disjoint) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends)

theorem Paper.Main.lem_close_congestion.step_paths  :
    Paper.Statements.lem_close_congestion.step_paths :=
  Paper.Proofs.lem_close_congestion.step_paths (Paper.Main.obs_walk_path)

theorem Paper.Main.lem_close_congestion.step_separator  :
    Paper.Statements.lem_close_congestion.step_separator :=
  Paper.Proofs.lem_close_congestion.step_separator

theorem Paper.Main.lem_close_congestion.step_linkage (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_close_congestion.step_linkage :=
  Paper.Proofs.lem_close_congestion.step_linkage (Paper.Main.prop_menger c_Schrijver03_thm_9_1)

theorem Paper.Main.lem_close_congestion.step_degrees  :
    Paper.Statements.lem_close_congestion.step_degrees :=
  Paper.Proofs.lem_close_congestion.step_degrees

theorem Paper.Main.lem_close_congestion.step_meet_ends  :
    Paper.Statements.lem_close_congestion.step_meet_ends :=
  Paper.Proofs.lem_close_congestion.step_meet_ends

theorem Paper.Main.lem_close_congestion.step_cycle  :
    Paper.Statements.lem_close_congestion.step_cycle :=
  Paper.Proofs.lem_close_congestion.step_cycle (Paper.Main.rem_restrict) (Paper.Main.rem_restrict.exists) (Paper.Main.obs_wl_basic.iii) (Paper.Main.sec_prelim_wl.index_shift) (Paper.Main.sec_prelim_digraphs.linkage_card) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.lem_close_congestion (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_close_congestion :=
  Paper.Proofs.lem_close_congestion (Paper.Main.lem_close_congestion.step_paths) (Paper.Main.lem_close_congestion.step_separator) (Paper.Main.lem_close_congestion.step_linkage c_Schrijver03_thm_9_1) (Paper.Main.lem_close_congestion.step_degrees) (Paper.Main.lem_close_congestion.step_meet_ends) (Paper.Main.lem_close_congestion.step_cycle)

theorem Paper.Main.lem_close_rows.step_apply (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_close_rows.step_apply :=
  Paper.Proofs.lem_close_rows.step_apply (Paper.Main.lem_close_congestion c_Schrijver03_thm_9_1) (Paper.Main.obs_wl_basic.ii) (Paper.Main.obs_wl_basic.iii) (Paper.Main.eq_stage2_rows) (Paper.Main.lem_close_rows.step_params) (Paper.Main.sec_prelim_wl.index_shift) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.lem_close_rows (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_close_rows :=
  Paper.Proofs.lem_close_rows (Paper.Main.lem_close_rows.step_X1 c_HKMM26a_lem_8_4) (Paper.Main.lem_close_rows.step_X2 c_HKMM26a_lem_8_4) (Paper.Main.lem_close_rows.step_walks) (Paper.Main.lem_close_rows.step_visits) (Paper.Main.lem_close_rows.step_congestion) (Paper.Main.lem_close_rows.step_apply c_Schrijver03_thm_9_1)

theorem Paper.Main.lem_slice_or_cycle.step_close (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_slice_or_cycle.step_close :=
  Paper.Proofs.lem_slice_or_cycle.step_close (Paper.Main.lem_slice_or_cycle.step_nonsimple) (Paper.Main.lem_slice_or_cycle.step_close.meet) (Paper.Main.lem_close_rows c_HKMM26a_lem_8_4 c_Schrijver03_thm_9_1)

theorem Paper.Main.lem_slice_or_cycle.step_single (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_slice_or_cycle.step_single :=
  Paper.Proofs.lem_slice_or_cycle.step_single (Paper.Main.lem_slice_or_cycle.step_ends) (Paper.Main.lem_slice_or_cycle.step_case1 c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a) (Paper.Main.lem_slice_or_cycle.step_case2_Y c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a) (Paper.Main.lem_slice_or_cycle.step_splice_closed) (Paper.Main.lem_slice_or_cycle.step_splice_X) (Paper.Main.lem_slice_or_cycle.step_splice_slice) (Paper.Main.lem_slice_or_cycle.step_close c_HKMM26a_lem_8_4 c_Schrijver03_thm_9_1) (Paper.Main.sec_time_cuts.cut_closed)

theorem Paper.Main.lem_slice_or_cycle.step_nesting  :
    Paper.Statements.lem_slice_or_cycle.step_nesting :=
  Paper.Proofs.lem_slice_or_cycle.step_nesting (Paper.Main.lem_slice_or_cycle.step_ends) (Paper.Main.def_slice.monotone) (Paper.Main.lem_slice_or_cycle.step_splice_def)

theorem Paper.Main.lem_slice_or_cycle (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_slice_or_cycle :=
  Paper.Proofs.lem_slice_or_cycle (Paper.Main.lem_slice_or_cycle.step_single c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.lem_slice_or_cycle.step_nesting)

theorem Paper.Main.eq_stage2_nested.spacers  :
    Paper.Statements.eq_stage2_nested.spacers :=
  Paper.Proofs.eq_stage2_nested.spacers (Paper.Main.eq_stage2_layout)

theorem Paper.Main.eq_stage2_nested (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.eq_stage2_nested :=
  Paper.Proofs.eq_stage2_nested (Paper.Main.lem_slice_or_cycle c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.eq_stage2_nested.spacers)

theorem Paper.Main.sec_stage2_slab.fix_end_windows  :
    Paper.Statements.sec_stage2_slab.fix_end_windows :=
  Paper.Proofs.sec_stage2_slab.fix_end_windows (Paper.Main.lem_good_windows)

theorem Paper.Main.thm_closing.step_setting (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_closing.step_setting :=
  Paper.Proofs.thm_closing.step_setting (Paper.Main.sec_stage2_base.normalize_base) (Paper.Main.sec_stage2_linkages.forward_exists c_HKMM26a_lem_8_4) (Paper.Main.sec_stage2_linkages.rows) (Paper.Main.sec_stage2_cuts.chain_exists c_BangJensenG02_sec_1_5 c_Schrijver03_thm_9_1) (Paper.Main.eq_stage2_nested c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.sec_stage2_slab.fix_end_windows)

theorem Paper.Main.lem_ordered_middle.om_rows.step_bands (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_ordered_middle.om_rows.step_bands :=
  Paper.Proofs.lem_ordered_middle.om_rows.step_bands (Paper.Main.lem_close_rows c_HKMM26a_lem_8_4 c_Schrijver03_thm_9_1) (Paper.Main.eq_stage2_layout) (Paper.Main.sec_stage2_slab.lies_in_iff)

theorem Paper.Main.eq_stage2_more.h0_ge  :
    Paper.Statements.eq_stage2_more.h0_ge :=
  Paper.Proofs.eq_stage2_more.h0_ge (Paper.Main.sec_stage2_check.more_small)

theorem Paper.Main.lem_ordered_middle.om_rows.step_slab (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_ordered_middle.om_rows.step_slab :=
  Paper.Proofs.lem_ordered_middle.om_rows.step_slab (Paper.Main.eq_stage2_more.P_pos) (Paper.Main.lem_good_windows) (Paper.Main.sec_stage2_slab.bef_nested) (Paper.Main.lem_ordered_middle.om_rows.step_bands c_HKMM26a_lem_8_4 c_Schrijver03_thm_9_1) (Paper.Main.eq_stage2_more.h0_ge) (Paper.Main.sec_stage2_slab.lies_in_iff) (Paper.Main.eq_stage2_layout)

theorem Paper.Main.sec_prelim_textbook.union_bound_card  :
    Paper.Statements.sec_prelim_textbook.union_bound_card :=
  Paper.Proofs.sec_prelim_textbook.union_bound_card

theorem Paper.Main.lem_ordered_middle.om_rows.step_union  :
    Paper.Statements.lem_ordered_middle.om_rows.step_union :=
  Paper.Proofs.lem_ordered_middle.om_rows.step_union (Paper.Main.sec_prelim_textbook.union_bound_card)

theorem Paper.Main.lem_ordered_middle.om_rows.step_union_arith  :
    Paper.Statements.lem_ordered_middle.om_rows.step_union_arith :=
  Paper.Proofs.lem_ordered_middle.om_rows.step_union_arith

theorem Paper.Main.sec_stage2_slab.bands_exist  :
    Paper.Statements.sec_stage2_slab.bands_exist :=
  Paper.Proofs.sec_stage2_slab.bands_exist (Paper.Main.eq_stage2_more.h0_ge)

theorem Paper.Main.lem_ordered_middle.om_rows (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_ordered_middle.om_rows :=
  Paper.Proofs.lem_ordered_middle.om_rows (Paper.Main.lem_ordered_middle.om_rows.step_bands c_HKMM26a_lem_8_4 c_Schrijver03_thm_9_1) (Paper.Main.lem_ordered_middle.om_rows.step_slab c_HKMM26a_lem_8_4 c_Schrijver03_thm_9_1) (Paper.Main.lem_ordered_middle.om_rows.step_union) (Paper.Main.lem_ordered_middle.om_rows.step_union_arith) (Paper.Main.sec_stage2_slab.bands_exist)

theorem Paper.Main.def_slab.Fret_linkage  :
    Paper.Statements.def_slab.Fret_linkage :=
  Paper.Proofs.def_slab.Fret_linkage

theorem Paper.Main.thm_closing.step_choose_paths  :
    Paper.Statements.thm_closing.step_choose_paths :=
  Paper.Proofs.thm_closing.step_choose_paths (Paper.Main.sec_stage2_linkages.rows_order) (Paper.Main.def_slab.Fret_linkage)

theorem Paper.Main.thm_closing.step_bands_met  :
    Paper.Statements.thm_closing.step_bands_met :=
  Paper.Proofs.thm_closing.step_bands_met (Paper.Main.eq_stage2_forward) (Paper.Main.sec_stage2_slab.bands_exist) (Paper.Main.eq_stage2_layout) (Paper.Main.sec_stage2_base.f_well_defined)

theorem Paper.Main.sec_stage2_slab.bands_spaced  :
    Paper.Statements.sec_stage2_slab.bands_spaced :=
  Paper.Proofs.sec_stage2_slab.bands_spaced (Paper.Main.eq_stage2_bands)

theorem Paper.Main.thm_closing.step_terminals  :
    Paper.Statements.thm_closing.step_terminals :=
  Paper.Proofs.thm_closing.step_terminals (Paper.Main.eq_stage2_bands) (Paper.Main.sec_stage2_slab.bands_spaced) (Paper.Main.sec_stage2_slab.bands_exist)

theorem Paper.Main.thm_closing.step_routing (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) :
    Paper.Statements.thm_closing.step_routing :=
  Paper.Proofs.thm_closing.step_routing (Paper.Main.thm_closing.step_terminals) (Paper.Main.lem_spaced_routing c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a) (Paper.Main.eq_stage2_reserves.r_ge_3w) (Paper.Main.eq_stage2_reserves.r_lt_h) (Paper.Main.eq_stage2_reserves.h_le_wp) (Paper.Main.sec_stage2_slab.bands_exist)

theorem Paper.Main.thm_closing.step_orders  :
    Paper.Statements.thm_closing.step_orders :=
  Paper.Proofs.thm_closing.step_orders (Paper.Main.lem_ordered_middle.om_row) (Paper.Main.lem_ordered_middle.om_forward)

theorem Paper.Main.thm_closing.step_walks  :
    Paper.Statements.thm_closing.step_walks :=
  Paper.Proofs.thm_closing.step_walks (Paper.Main.thm_closing.step_orders) (Paper.Main.obs_full_linkage) (Paper.Main.lem_ordered_middle.om_row) (Paper.Main.lem_ordered_middle.om_forward) (Paper.Main.sec_stage2_slab.bands_exist) (Paper.Main.sec_stage2_slab.layout_bounds) (Paper.Main.sec_stage2_linkages.rows_order) (Paper.Main.def_slab.Fret_linkage) (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.concat_wd) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends)

theorem Paper.Main.thm_closing.step_visit_ends  :
    Paper.Statements.thm_closing.step_visit_ends :=
  Paper.Proofs.thm_closing.step_visit_ends (Paper.Main.lem_ordered_middle.om_slab) (Paper.Main.thm_closing.step_walks) (Paper.Main.sec_stage2_linkages.rows_order) (Paper.Main.def_slab.Fret_linkage) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.item_dense_ends.ne  :
    Paper.Statements.item_dense_ends.ne :=
  Paper.Proofs.item_dense_ends.ne

theorem Paper.Main.item_dense_ends.precedes  :
    Paper.Statements.item_dense_ends.precedes :=
  Paper.Proofs.item_dense_ends.precedes (Paper.Main.item_dense_ends.ne)

theorem Paper.Main.item_dense_ends.disjoint  :
    Paper.Statements.item_dense_ends.disjoint :=
  Paper.Proofs.item_dense_ends.disjoint

theorem Paper.Main.item_dense_ends  :
    Paper.Statements.item_dense_ends :=
  Paper.Proofs.item_dense_ends (Paper.Main.item_dense_superset.named_paths) (Paper.Main.item_dense_ends.ne) (Paper.Main.item_dense_ends.precedes) (Paper.Main.item_dense_ends.disjoint) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.thm_closing.step_congestion  :
    Paper.Statements.thm_closing.step_congestion :=
  Paper.Proofs.thm_closing.step_congestion (Paper.Main.item_dense_ends) (Paper.Main.thm_closing.step_walks) (Paper.Main.sec_stage2_slab.windows_disjoint) (Paper.Main.sec_stage2_base.part_disjoint) (Paper.Main.sec_stage2_slab.layout_bounds) (Paper.Main.sec_stage2_linkages.rows_order) (Paper.Main.def_slab.Fret_linkage) (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.concat_wd) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends)

theorem Paper.Main.thm_closing.step_in_barD  :
    Paper.Statements.thm_closing.step_in_barD :=
  Paper.Proofs.thm_closing.step_in_barD (Paper.Main.eq_stage2_rows) (Paper.Main.thm_closing.step_walks) (Paper.Main.sec_stage2_slab.layout_bounds) (Paper.Main.sec_stage2_linkages.rows_order) (Paper.Main.def_slab.Fret_linkage) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.thm_closing.step_close (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_closing.step_close :=
  Paper.Proofs.thm_closing.step_close (Paper.Main.lem_close_congestion c_Schrijver03_thm_9_1) (Paper.Main.obs_wl_basic.iii) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.sec_stage2_params.reduction  :
    Paper.Statements.sec_stage2_params.reduction :=
  Paper.Proofs.sec_stage2_params.reduction (Paper.Main.obs_wl_basic.iii)

theorem Paper.Main.thm_closing (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_closing :=
  Paper.Proofs.thm_closing (Paper.Main.sec_stage2_params.setting_exists) (Paper.Main.thm_closing.step_setting c_BangJensenG02_sec_1_5 c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.lem_ordered_middle.om_rows c_HKMM26a_lem_8_4 c_Schrijver03_thm_9_1) (Paper.Main.clm_stage2_step1 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_HKMM26a_lem_8_4 c_Schrijver03_thm_9_1) (Paper.Main.thm_closing.step_choose_paths) (Paper.Main.thm_closing.step_bands_met) (Paper.Main.thm_closing.step_routing c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a) (Paper.Main.thm_closing.step_walks) (Paper.Main.thm_closing.step_visit_ends) (Paper.Main.thm_closing.step_congestion) (Paper.Main.thm_closing.step_in_barD) (Paper.Main.thm_closing.step_close c_Schrijver03_thm_9_1) (Paper.Main.sec_stage2_params.reduction)

theorem Paper.Main.thm_closing.step_apply  :
    Paper.Statements.thm_closing.step_apply :=
  Paper.Proofs.thm_closing.step_apply (Paper.Main.obs_wl_basic.iii) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.thm_closing.good (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_closing.good :=
  Paper.Proofs.thm_closing.good (Paper.Main.thm_closing.step_good_linkage) (Paper.Main.thm_closing c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.thm_closing.step_apply)

theorem Paper.Main.thm_grid_main.step_cycle (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_grid_main.step_cycle :=
  Paper.Proofs.thm_grid_main.step_cycle (Paper.Main.thm_closing.good c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.thm_grid_main.step_wl) (Paper.Main.thm_grid_main.step_thresholds c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_RW12_lem_4_2 c_Schrijver03_thm_9_1)

theorem Paper.Main.lem_anchored_grid.step_restrict  :
    Paper.Statements.lem_anchored_grid.step_restrict :=
  Paper.Proofs.lem_anchored_grid.step_restrict (Paper.Main.rem_restrict.exists) (Paper.Main.rem_restrict)

theorem Paper.Main.lem_anchored_grid.step_partition  :
    Paper.Statements.lem_anchored_grid.step_partition :=
  Paper.Proofs.lem_anchored_grid.step_partition (Paper.Main.lem_anchored_grid.step_params_positive)

theorem Paper.Main.lem_s3_walks.step_monotone  :
    Paper.Statements.lem_s3_walks.step_monotone :=
  Paper.Proofs.lem_s3_walks.step_monotone

theorem Paper.Main.def_s3_temporal.refs_linkage  :
    Paper.Statements.def_s3_temporal.refs_linkage :=
  Paper.Proofs.def_s3_temporal.refs_linkage (Paper.Main.lem_s3_parts.iii_concat) (Paper.Main.obs_full_linkage) (Paper.Main.def_part.special) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_s3_lift.strong_step_1  :
    Paper.Statements.lem_s3_lift.strong_step_1 :=
  Paper.Proofs.lem_s3_lift.strong_step_1 (Paper.Main.def_s3_temporal.refs_linkage)

theorem Paper.Main.def_s3_temporal.segment  :
    Paper.Statements.def_s3_temporal.segment :=
  Paper.Proofs.def_s3_temporal.segment (Paper.Main.def_s3_temporal.refs_linkage) (Paper.Main.lem_s3_parts.iii_inter) (Paper.Main.obs_full_linkage) (Paper.Main.def_part.special) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_s3_lift.strong_step_2  :
    Paper.Statements.lem_s3_lift.strong_step_2 :=
  Paper.Proofs.lem_s3_lift.strong_step_2 (Paper.Main.def_s3_temporal.segment)

theorem Paper.Main.lem_s3_lift.strong_step_3  :
    Paper.Statements.lem_s3_lift.strong_step_3 :=
  Paper.Proofs.lem_s3_lift.strong_step_3 (Paper.Main.def_s3_temporal.refs_linkage) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_s3_lift.item_s3_lift_strong  :
    Paper.Statements.lem_s3_lift.item_s3_lift_strong :=
  Paper.Proofs.lem_s3_lift.item_s3_lift_strong (Paper.Main.lem_s3_lift.strong_step_1) (Paper.Main.lem_s3_lift.strong_step_2) (Paper.Main.lem_s3_lift.strong_step_3) (Paper.Main.obs_walk_path) (Paper.Main.sec_prelim_digraphs.reach_self)

theorem Paper.Main.lem_s3_walks.step_grow  :
    Paper.Statements.lem_s3_walks.step_grow :=
  Paper.Proofs.lem_s3_walks.step_grow (Paper.Main.lem_s3_lift.item_s3_lift_strong) (Paper.Main.lem_s3_walks.step_monotone)

theorem Paper.Main.lem_s3_walks.step_count  :
    Paper.Statements.lem_s3_walks.step_count :=
  Paper.Proofs.lem_s3_walks.step_count (Paper.Main.lem_s3_walks.step_monotone) (Paper.Main.lem_s3_walks.step_grow) (Paper.Main.def_s3_temporal.refs_linkage)

theorem Paper.Main.lem_s3_walks  :
    Paper.Statements.lem_s3_walks :=
  Paper.Proofs.lem_s3_walks (Paper.Main.lem_s3_walks.step_count)

theorem Paper.Main.lem_s3_column.param_b  :
    Paper.Statements.lem_s3_column.param_b :=
  Paper.Proofs.lem_s3_column.param_b

theorem Paper.Main.lem_s3_column.step_walks  :
    Paper.Statements.lem_s3_column.step_walks :=
  Paper.Proofs.lem_s3_column.step_walks (Paper.Main.lem_s3_walks) (Paper.Main.lem_s3_column.param_b)

theorem Paper.Main.lem_s3_column.step_walk_all  :
    Paper.Statements.lem_s3_column.step_walk_all :=
  Paper.Proofs.lem_s3_column.step_walk_all (Paper.Main.lem_s3_column.step_walks) (Paper.Main.lem_s3_column.param_b) (Paper.Main.def_s3_temporal.refs_linkage)

theorem Paper.Main.def_s3_temporal.lift_exists  :
    Paper.Statements.def_s3_temporal.lift_exists :=
  Paper.Proofs.def_s3_temporal.lift_exists

theorem Paper.Main.lem_s3_lift.path_step_1  :
    Paper.Statements.lem_s3_lift.path_step_1 :=
  Paper.Proofs.lem_s3_lift.path_step_1 (Paper.Main.def_s3_temporal.segment) (Paper.Main.def_s3_temporal.refs_linkage) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.def_s3_temporal.joins  :
    Paper.Statements.def_s3_temporal.joins :=
  Paper.Proofs.def_s3_temporal.joins (Paper.Main.lem_s3_parts.iii_inter) (Paper.Main.obs_full_linkage) (Paper.Main.def_part.special) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_s3_lift.path_step_2  :
    Paper.Statements.lem_s3_lift.path_step_2 :=
  Paper.Proofs.lem_s3_lift.path_step_2 (Paper.Main.def_s3_temporal.joins) (Paper.Main.def_s3_temporal.segment) (Paper.Main.obs_full_linkage)

theorem Paper.Main.lem_s3_lift.path_step_3  :
    Paper.Statements.lem_s3_lift.path_step_3 :=
  Paper.Proofs.lem_s3_lift.path_step_3 (Paper.Main.lem_s3_lift.path_step_1) (Paper.Main.lem_s3_lift.path_step_2) (Paper.Main.lem_s3_parts.iii_concat) (Paper.Main.def_part.special)

theorem Paper.Main.lem_s3_lift.path_step_4  :
    Paper.Statements.lem_s3_lift.path_step_4 :=
  Paper.Proofs.lem_s3_lift.path_step_4 (Paper.Main.lem_s3_lift.path_step_1) (Paper.Main.lem_s3_lift.path_step_2)

theorem Paper.Main.lem_s3_lift.item_s3_lift_path  :
    Paper.Statements.lem_s3_lift.item_s3_lift_path :=
  Paper.Proofs.lem_s3_lift.item_s3_lift_path (Paper.Main.lem_s3_lift.path_step_3) (Paper.Main.lem_s3_lift.path_step_4) (Paper.Main.def_s3_temporal.segment)

theorem Paper.Main.lem_s3_lift.acyclic_step_2  :
    Paper.Statements.lem_s3_lift.acyclic_step_2 :=
  Paper.Proofs.lem_s3_lift.acyclic_step_2 (Paper.Main.def_s3_temporal.refs_linkage) (Paper.Main.lem_s3_lift.path_step_3)

theorem Paper.Main.lem_s3_lift.acyclic_step_1  :
    Paper.Statements.lem_s3_lift.acyclic_step_1 :=
  Paper.Proofs.lem_s3_lift.acyclic_step_1 (Paper.Main.lem_s3_lift.path_step_1) (Paper.Main.lem_s3_lift.path_step_2) (Paper.Main.def_s3_temporal.segment) (Paper.Main.def_s3_temporal.joins) (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.concat_wd) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_s3_lift.acyclic_step_3  :
    Paper.Statements.lem_s3_lift.acyclic_step_3 :=
  Paper.Proofs.lem_s3_lift.acyclic_step_3 (Paper.Main.lem_s3_lift.acyclic_step_1) (Paper.Main.lem_s3_lift.acyclic_step_2) (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.cycle_subgraph) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_s3_lift.acyclic_step_4  :
    Paper.Statements.lem_s3_lift.acyclic_step_4 :=
  Paper.Proofs.lem_s3_lift.acyclic_step_4 (Paper.Main.lem_s3_lift.acyclic_step_1) (Paper.Main.lem_s3_lift.acyclic_step_2) (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.cycle_subgraph) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_s3_lift.acyclic_step_5  :
    Paper.Statements.lem_s3_lift.acyclic_step_5 :=
  Paper.Proofs.lem_s3_lift.acyclic_step_5 (Paper.Main.lem_s3_lift.acyclic_step_2) (Paper.Main.lem_s3_lift.acyclic_step_3) (Paper.Main.lem_s3_lift.acyclic_step_4) (Paper.Main.def_s3_temporal.segment) (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.cycle_subgraph) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_s3_lift.acyclic_step_6  :
    Paper.Statements.lem_s3_lift.acyclic_step_6 :=
  Paper.Proofs.lem_s3_lift.acyclic_step_6 (Paper.Main.lem_s3_lift.acyclic_step_1) (Paper.Main.lem_s3_lift.acyclic_step_5) (Paper.Main.sec_prelim_digraphs.cycle_subgraph)

theorem Paper.Main.lem_s3_lift.acyclic_step_7  :
    Paper.Statements.lem_s3_lift.acyclic_step_7 :=
  Paper.Proofs.lem_s3_lift.acyclic_step_7 (Paper.Main.lem_s3_lift.acyclic_step_6) (Paper.Main.def_s3_temporal.refs_linkage)

theorem Paper.Main.lem_s3_lift.acyclic_step_8  :
    Paper.Statements.lem_s3_lift.acyclic_step_8 :=
  Paper.Proofs.lem_s3_lift.acyclic_step_8 (Paper.Main.lem_s3_lift.acyclic_step_6) (Paper.Main.def_s3_temporal.refs_linkage)

theorem Paper.Main.lem_s3_lift.item_s3_lift_acyclic  :
    Paper.Statements.lem_s3_lift.item_s3_lift_acyclic :=
  Paper.Proofs.lem_s3_lift.item_s3_lift_acyclic (Paper.Main.lem_s3_lift.acyclic_step_5) (Paper.Main.lem_s3_lift.acyclic_step_7) (Paper.Main.lem_s3_lift.acyclic_step_8)

theorem Paper.Main.lem_s3_column.step_lift  :
    Paper.Statements.lem_s3_column.step_lift :=
  Paper.Proofs.lem_s3_column.step_lift (Paper.Main.def_s3_temporal.lift_exists) (Paper.Main.lem_s3_lift.item_s3_lift_path) (Paper.Main.lem_s3_lift.item_s3_lift_acyclic)

theorem Paper.Main.sec_s3_prep.rrst_acyclic  :
    Paper.Statements.sec_s3_prep.rrst_acyclic :=
  Paper.Proofs.sec_s3_prep.rrst_acyclic

theorem Paper.Main.sec_s3_prep.rrst_paths  :
    Paper.Statements.sec_s3_prep.rrst_paths :=
  Paper.Proofs.sec_s3_prep.rrst_paths (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.prop_rrst_column (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) :
    Paper.Statements.prop_rrst_column :=
  Paper.Proofs.prop_rrst_column c_ReedRST96_4_6 (Paper.Main.sec_s3_prep.rrst_acyclic) (Paper.Main.sec_s3_prep.rrst_paths)

theorem Paper.Main.lem_s3_column.param_rrst  :
    Paper.Statements.lem_s3_column.param_rrst :=
  Paper.Proofs.lem_s3_column.param_rrst

theorem Paper.Main.lem_s3_column.step_rrst (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) :
    Paper.Statements.lem_s3_column.step_rrst :=
  Paper.Proofs.lem_s3_column.step_rrst (Paper.Main.prop_rrst_column c_ReedRST96_4_6) (Paper.Main.lem_s3_column.param_rrst) (Paper.Main.def_s3_temporal.refs_linkage) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.sec_s3_grids.meets_subpaths  :
    Paper.Statements.sec_s3_grids.meets_subpaths :=
  Paper.Proofs.sec_s3_grids.meets_subpaths (Paper.Main.obs_subpath.i)

theorem Paper.Main.obs_subpath.ii  :
    Paper.Statements.obs_subpath.ii :=
  Paper.Proofs.obs_subpath.ii

theorem Paper.Main.sec_s3_grids.meets_dichotomy  :
    Paper.Statements.sec_s3_grids.meets_dichotomy :=
  Paper.Proofs.sec_s3_grids.meets_dichotomy (Paper.Main.sec_s3_grids.meets_subpaths) (Paper.Main.obs_subpath.ii)

theorem Paper.Main.lem_s3_column.step_order  :
    Paper.Statements.lem_s3_column.step_order :=
  Paper.Proofs.lem_s3_column.step_order (Paper.Main.sec_s3_grids.meets_dichotomy) (Paper.Main.obs_subpath.i) (Paper.Main.obs_subpath.ii)

theorem Paper.Main.lem_s3_column (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) :
    Paper.Statements.lem_s3_column :=
  Paper.Proofs.lem_s3_column (Paper.Main.lem_s3_column.step_walk_all) (Paper.Main.lem_s3_column.step_lift) (Paper.Main.lem_s3_column.step_rrst c_ReedRST96_4_6) (Paper.Main.lem_s3_column.step_order) (Paper.Main.def_s3_temporal.refs_linkage)

theorem Paper.Main.obs_s3_blocks.step_disjoint_blocks  :
    Paper.Statements.obs_s3_blocks.step_disjoint_blocks :=
  Paper.Proofs.obs_s3_blocks.step_disjoint_blocks (Paper.Main.lem_s3_parts.i)

theorem Paper.Main.obs_s3_blocks.step_interfaces (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.obs_s3_blocks.step_interfaces :=
  Paper.Proofs.obs_s3_blocks.step_interfaces (Paper.Main.lem_consecutive c_HKMM26a_lem_8_4) (Paper.Main.obs_linked.i)

theorem Paper.Main.obs_s3_blocks.step_avoid_other_blocks  :
    Paper.Statements.obs_s3_blocks.step_avoid_other_blocks :=
  Paper.Proofs.obs_s3_blocks.step_avoid_other_blocks (Paper.Main.lem_s3_parts.i)

theorem Paper.Main.obs_s3_blocks.step_joint_parts  :
    Paper.Statements.obs_s3_blocks.step_joint_parts :=
  Paper.Proofs.obs_s3_blocks.step_joint_parts (Paper.Main.lem_s3_parts.i)

theorem Paper.Main.obs_s3_blocks.step_meet_blocks  :
    Paper.Statements.obs_s3_blocks.step_meet_blocks :=
  Paper.Proofs.obs_s3_blocks.step_meet_blocks

theorem Paper.Main.obs_s3_blocks.step_linkages_disjoint (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.obs_s3_blocks.step_linkages_disjoint :=
  Paper.Proofs.obs_s3_blocks.step_linkages_disjoint (Paper.Main.obs_s3_blocks.step_joint_parts) (Paper.Main.obs_s3_blocks.step_meet_blocks) (Paper.Main.obs_s3_blocks.step_interfaces c_HKMM26a_lem_8_4)

theorem Paper.Main.obs_s3_blocks (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.obs_s3_blocks :=
  Paper.Proofs.obs_s3_blocks (Paper.Main.obs_s3_blocks.step_disjoint_blocks) (Paper.Main.obs_s3_blocks.step_interfaces c_HKMM26a_lem_8_4) (Paper.Main.obs_s3_blocks.step_avoid_other_blocks) (Paper.Main.obs_s3_blocks.step_linkages_disjoint c_HKMM26a_lem_8_4) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.obs_s3_blocks.step_link  :
    Paper.Statements.obs_s3_blocks.step_link :=
  Paper.Proofs.obs_s3_blocks.step_link (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.linkage_card)

theorem Paper.Main.obs_s3_blocks.step_concat  :
    Paper.Statements.obs_s3_blocks.step_concat :=
  Paper.Proofs.obs_s3_blocks.step_concat (Paper.Main.lem_s3_parts.iii_concat) (Paper.Main.lem_s3_parts.iii_inter) (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.linkage_card) (Paper.Main.sec_prelim_digraphs.trivial_path) (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.obs_s3_blocks.joint_linkage  :
    Paper.Statements.obs_s3_blocks.joint_linkage :=
  Paper.Proofs.obs_s3_blocks.joint_linkage (Paper.Main.obs_s3_blocks.step_link) (Paper.Main.obs_s3_blocks.step_concat)

theorem Paper.Main.lem_s3_clean_columns.step_intervals  :
    Paper.Statements.lem_s3_clean_columns.step_intervals :=
  Paper.Proofs.lem_s3_clean_columns.step_intervals

theorem Paper.Main.lem_s3_clean_columns.param_block_size  :
    Paper.Statements.lem_s3_clean_columns.param_block_size :=
  Paper.Proofs.lem_s3_clean_columns.param_block_size

theorem Paper.Main.def_s3_temporal.refs_exist  :
    Paper.Statements.def_s3_temporal.refs_exist :=
  Paper.Proofs.def_s3_temporal.refs_exist

theorem Paper.Main.lem_s3_clean_columns.step_columns (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) :
    Paper.Statements.lem_s3_clean_columns.step_columns :=
  Paper.Proofs.lem_s3_clean_columns.step_columns (Paper.Main.lem_s3_column c_ReedRST96_4_6) (Paper.Main.obs_s3_blocks c_HKMM26a_lem_8_4) (Paper.Main.obs_s3_blocks.joint_linkage) (Paper.Main.lem_s3_clean_columns.step_intervals) (Paper.Main.lem_s3_clean_columns.param_block_size) (Paper.Main.def_s3_temporal.refs_exist) (Paper.Main.def_s3_temporal.refs_linkage) (Paper.Main.obs_wl_basic.ii) (Paper.Main.sec_prelim_wl.index_shift)

theorem Paper.Main.par_s3_between  :
    Paper.Statements.par_s3_between :=
  Paper.Proofs.par_s3_between (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_s3_clean_columns.step_shift_path  :
    Paper.Statements.lem_s3_clean_columns.step_shift_path :=
  Paper.Proofs.lem_s3_clean_columns.step_shift_path (Paper.Main.par_s3_between) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_s3_clean_columns.step_disjoint  :
    Paper.Statements.lem_s3_clean_columns.step_disjoint :=
  Paper.Proofs.lem_s3_clean_columns.step_disjoint (Paper.Main.par_s3_between) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.def_s3_ordered.identity_outside_shift  :
    Paper.Statements.def_s3_ordered.identity_outside_shift :=
  Paper.Proofs.def_s3_ordered.identity_outside_shift

theorem Paper.Main.lem_s3_clean_columns.step_oneshift  :
    Paper.Statements.lem_s3_clean_columns.step_oneshift :=
  Paper.Proofs.lem_s3_clean_columns.step_oneshift (Paper.Main.lem_s3_clean_columns.step_shift_path) (Paper.Main.lem_s3_clean_columns.step_disjoint) (Paper.Main.def_s3_ordered.identity_outside_shift)

theorem Paper.Main.lem_s3_clean_columns (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) :
    Paper.Statements.lem_s3_clean_columns :=
  Paper.Proofs.lem_s3_clean_columns (Paper.Main.lem_s3_clean_columns.step_columns c_HKMM26a_lem_8_4 c_ReedRST96_4_6) (Paper.Main.lem_s3_clean_columns.step_oneshift)

theorem Paper.Main.def_s3_ordered.identity_required  :
    Paper.Statements.def_s3_ordered.identity_required :=
  Paper.Proofs.def_s3_ordered.identity_required

theorem Paper.Main.def_s3_oneshift_refs.identity_exists  :
    Paper.Statements.def_s3_oneshift_refs.identity_exists :=
  Paper.Proofs.def_s3_oneshift_refs.identity_exists (Paper.Main.def_s3_ordered.identity_required)

theorem Paper.Main.thm_s3_extraction.step_N  :
    Paper.Statements.thm_s3_extraction.step_N :=
  Paper.Proofs.thm_s3_extraction.step_N

theorem Paper.Main.sec_s3_pairing.refs_bijective  :
    Paper.Statements.sec_s3_pairing.refs_bijective :=
  Paper.Proofs.sec_s3_pairing.refs_bijective (Paper.Main.def_s3_temporal.segment) (Paper.Main.def_s3_temporal.refs_linkage)

theorem Paper.Main.def_s3_oneshift_refs.local_order  :
    Paper.Statements.def_s3_oneshift_refs.local_order :=
  Paper.Proofs.def_s3_oneshift_refs.local_order (Paper.Main.sec_s3_pairing.refs_bijective)

theorem Paper.Main.lem_s3_window.step_touch  :
    Paper.Statements.lem_s3_window.step_touch :=
  Paper.Proofs.lem_s3_window.step_touch (Paper.Main.def_s3_oneshift_refs.local_order)

theorem Paper.Main.lem_s3_window.step_few_chords  :
    Paper.Statements.lem_s3_window.step_few_chords :=
  Paper.Proofs.lem_s3_window.step_few_chords (Paper.Main.lem_s3_window.step_touch) (Paper.Main.def_s3_oneshift_refs.local_order)

theorem Paper.Main.lem_s3_window.step_missing_edges  :
    Paper.Statements.lem_s3_window.step_missing_edges :=
  Paper.Proofs.lem_s3_window.step_missing_edges (Paper.Main.lem_s3_window.step_few_chords) (Paper.Main.def_s3_oneshift_refs.local_order)

theorem Paper.Main.lem_s3_window.step_edge_in_segments  :
    Paper.Statements.lem_s3_window.step_edge_in_segments :=
  Paper.Proofs.lem_s3_window.step_edge_in_segments

theorem Paper.Main.lem_s3_window.step_failing_segments  :
    Paper.Statements.lem_s3_window.step_failing_segments :=
  Paper.Proofs.lem_s3_window.step_failing_segments (Paper.Main.lem_s3_window.step_missing_edges) (Paper.Main.lem_s3_window.step_edge_in_segments)

theorem Paper.Main.lem_s3_window.step_failing_bound  :
    Paper.Statements.lem_s3_window.step_failing_bound :=
  Paper.Proofs.lem_s3_window.step_failing_bound

theorem Paper.Main.lem_s3_window.step_segment_count  :
    Paper.Statements.lem_s3_window.step_segment_count :=
  Paper.Proofs.lem_s3_window.step_segment_count

theorem Paper.Main.lem_s3_window.step_averaging  :
    Paper.Statements.lem_s3_window.step_averaging :=
  Paper.Proofs.lem_s3_window.step_averaging (Paper.Main.lem_s3_window.step_failing_segments) (Paper.Main.lem_s3_window.step_failing_bound) (Paper.Main.lem_s3_window.step_segment_count)

theorem Paper.Main.lem_s3_window.step_direction  :
    Paper.Statements.lem_s3_window.step_direction :=
  Paper.Proofs.lem_s3_window.step_direction (Paper.Main.def_s3_oneshift_refs.local_order)

theorem Paper.Main.sec_s3_pairing.pos_formula  :
    Paper.Statements.sec_s3_pairing.pos_formula :=
  Paper.Proofs.sec_s3_pairing.pos_formula (Paper.Main.sec_s3_pairing.refs_bijective) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends)

theorem Paper.Main.item_s3_OS.step_matching  :
    Paper.Statements.item_s3_OS.step_matching :=
  Paper.Proofs.item_s3_OS.step_matching (Paper.Main.sec_s3_pairing.pos_formula) (Paper.Main.sec_s3_pairing.refs_bijective)

theorem Paper.Main.item_s3_OS  :
    Paper.Statements.item_s3_OS :=
  Paper.Proofs.item_s3_OS (Paper.Main.item_s3_OS.step_matching) (Paper.Main.sec_s3_pairing.refs_bijective)

theorem Paper.Main.lem_s3_window.step_moves  :
    Paper.Statements.lem_s3_window.step_moves :=
  Paper.Proofs.lem_s3_window.step_moves (Paper.Main.item_s3_OS)

theorem Paper.Main.sec_s3_pairing.refs_disjoint  :
    Paper.Statements.sec_s3_pairing.refs_disjoint :=
  Paper.Proofs.sec_s3_pairing.refs_disjoint (Paper.Main.def_s3_temporal.refs_linkage)

theorem Paper.Main.lem_s3_parts.step_uv_on_pieces  :
    Paper.Statements.lem_s3_parts.step_uv_on_pieces :=
  Paper.Proofs.lem_s3_parts.step_uv_on_pieces (Paper.Main.lem_s3_parts.iii_inter)

theorem Paper.Main.lem_s3_parts.iii_order  :
    Paper.Statements.lem_s3_parts.iii_order :=
  Paper.Proofs.lem_s3_parts.iii_order (Paper.Main.lem_s3_parts.iii_concat) (Paper.Main.lem_s3_parts.step_pieces_in_part) (Paper.Main.lem_s3_parts.i) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_s3_parts.step_subpath_in_Q  :
    Paper.Statements.lem_s3_parts.step_subpath_in_Q :=
  Paper.Proofs.lem_s3_parts.step_subpath_in_Q (Paper.Main.lem_s3_parts.iii_order) (Paper.Main.lem_s3_parts.step_pieces_in_part) (Paper.Main.lem_s3_parts.iii_concat)

theorem Paper.Main.lem_s3_parts.iii_subpath  :
    Paper.Statements.lem_s3_parts.iii_subpath :=
  Paper.Proofs.lem_s3_parts.iii_subpath (Paper.Main.lem_s3_parts.step_uv_on_pieces) (Paper.Main.lem_s3_parts.step_subpath_in_Q) (Paper.Main.lem_s3_parts.step_pieces_in_part)

theorem Paper.Main.sec_s3_pairing.refs_in_part  :
    Paper.Statements.sec_s3_pairing.refs_in_part :=
  Paper.Proofs.sec_s3_pairing.refs_in_part (Paper.Main.lem_s3_parts.iii_subpath) (Paper.Main.def_s3_temporal.segment) (Paper.Main.obs_full_linkage) (Paper.Main.sec_s3_pairing.refs_disjoint) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.item_s3_join_id  :
    Paper.Statements.item_s3_join_id :=
  Paper.Proofs.item_s3_join_id (Paper.Main.sec_s3_pairing.refs_disjoint) (Paper.Main.sec_s3_pairing.refs_in_part) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.sec_s3_pairing.refs_pass  :
    Paper.Statements.sec_s3_pairing.refs_pass :=
  Paper.Proofs.sec_s3_pairing.refs_pass (Paper.Main.def_s3_temporal.segment) (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.item_s3_join_comp  :
    Paper.Statements.item_s3_join_comp :=
  Paper.Proofs.item_s3_join_comp (Paper.Main.lem_s3_parts.iii_concat) (Paper.Main.sec_s3_pairing.refs_pass) (Paper.Main.sec_s3_pairing.refs_bijective) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.item_s3_join_ext  :
    Paper.Statements.item_s3_join_ext :=
  Paper.Proofs.item_s3_join_ext (Paper.Main.item_s3_join_id) (Paper.Main.item_s3_join_comp)

theorem Paper.Main.lem_s3_window.step_compose  :
    Paper.Statements.lem_s3_window.step_compose :=
  Paper.Proofs.lem_s3_window.step_compose (Paper.Main.item_s3_join_id) (Paper.Main.item_s3_join_comp) (Paper.Main.item_s3_join_ext)

theorem Paper.Main.lem_s3_window  :
    Paper.Statements.lem_s3_window :=
  Paper.Proofs.lem_s3_window (Paper.Main.lem_s3_window.step_averaging) (Paper.Main.lem_s3_window.step_direction) (Paper.Main.lem_s3_window.step_moves) (Paper.Main.lem_s3_window.step_compose)

theorem Paper.Main.thm_s3_extraction.step_wl (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.thm_s3_extraction.step_wl :=
  Paper.Proofs.thm_s3_extraction.step_wl (Paper.Main.lem_consecutive c_HKMM26a_lem_8_4) (Paper.Main.obs_linked.i)

theorem Paper.Main.thm_s3_extraction.step_layout  :
    Paper.Statements.thm_s3_extraction.step_layout :=
  Paper.Proofs.thm_s3_extraction.step_layout

theorem Paper.Main.thm_s3_extraction.step_case_no_long_pair (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.thm_s3_extraction.step_case_no_long_pair :=
  Paper.Proofs.thm_s3_extraction.step_case_no_long_pair (Paper.Main.lem_s3_window) (Paper.Main.item_s3_join_ext) (Paper.Main.sec_s3_pairing.refs_bijective) (Paper.Main.thm_s3_extraction.step_wl c_HKMM26a_lem_8_4) (Paper.Main.thm_s3_extraction.step_layout)

theorem Paper.Main.item_s3_join_size.step_linkage (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.item_s3_join_size.step_linkage :=
  Paper.Proofs.item_s3_join_size.step_linkage (Paper.Main.lem_consecutive c_HKMM26a_lem_8_4) (Paper.Main.sec_s3_pairing.refs_bijective) (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends)

theorem Paper.Main.item_s3_join_size (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.item_s3_join_size :=
  Paper.Proofs.item_s3_join_size (Paper.Main.item_s3_join_size.step_linkage c_HKMM26a_lem_8_4)

theorem Paper.Main.lem_s3_growth.step_bounds  :
    Paper.Statements.lem_s3_growth.step_bounds :=
  Paper.Proofs.lem_s3_growth.step_bounds (Paper.Main.item_s3_join_ext)

theorem Paper.Main.lem_s3_growth.step_letter  :
    Paper.Statements.lem_s3_growth.step_letter :=
  Paper.Proofs.lem_s3_growth.step_letter (Paper.Main.item_s3_join_comp) (Paper.Main.item_s3_join_ext) (Paper.Main.lem_s3_growth.step_bounds)

theorem Paper.Main.lem_s3_growth.step_word  :
    Paper.Statements.lem_s3_growth.step_word :=
  Paper.Proofs.lem_s3_growth.step_word (Paper.Main.lem_s3_growth.step_letter)

theorem Paper.Main.lem_s3_growth.step_expectation_upper  :
    Paper.Statements.lem_s3_growth.step_expectation_upper :=
  Paper.Proofs.lem_s3_growth.step_expectation_upper (Paper.Main.lem_s3_growth.step_word) (Paper.Main.lem_s3_growth.step_bounds)

theorem Paper.Main.lem_s3_growth.step_average  :
    Paper.Statements.lem_s3_growth.step_average :=
  Paper.Proofs.lem_s3_growth.step_average

theorem Paper.Main.lem_s3_growth.step_expectation_lower  :
    Paper.Statements.lem_s3_growth.step_expectation_lower :=
  Paper.Proofs.lem_s3_growth.step_expectation_lower

theorem Paper.Main.lem_s3_growth.step_conclude  :
    Paper.Statements.lem_s3_growth.step_conclude :=
  Paper.Proofs.lem_s3_growth.step_conclude

theorem Paper.Main.lem_s3_growth  :
    Paper.Statements.lem_s3_growth :=
  Paper.Proofs.lem_s3_growth (Paper.Main.lem_s3_growth.step_bounds) (Paper.Main.lem_s3_growth.step_expectation_upper) (Paper.Main.lem_s3_growth.step_average) (Paper.Main.lem_s3_growth.step_expectation_lower) (Paper.Main.lem_s3_growth.step_conclude)

theorem Paper.Main.lem_s3_short_words.step_N  :
    Paper.Statements.lem_s3_short_words.step_N :=
  Paper.Proofs.lem_s3_short_words.step_N

theorem Paper.Main.lem_s3_short_words.step_select  :
    Paper.Statements.lem_s3_short_words.step_select :=
  Paper.Proofs.lem_s3_short_words.step_select (Paper.Main.def_s3_oneshift_refs.local_order)

theorem Paper.Main.lem_s3_short_words.step_hs_word  :
    Paper.Statements.lem_s3_short_words.step_hs_word :=
  Paper.Proofs.lem_s3_short_words.step_hs_word (Paper.Main.item_s3_OS) (Paper.Main.item_s3_join_ext) (Paper.Main.def_s3_oneshift_refs.local_order)

theorem Paper.Main.lem_s3_short_words.step_hs_pattern  :
    Paper.Statements.lem_s3_short_words.step_hs_pattern :=
  Paper.Proofs.lem_s3_short_words.step_hs_pattern

theorem Paper.Main.sec_prelim_textbook.adjacent_transpositions.length_eq_inv  :
    Paper.Statements.sec_prelim_textbook.adjacent_transpositions.length_eq_inv :=
  Paper.Proofs.sec_prelim_textbook.adjacent_transpositions.length_eq_inv

theorem Paper.Main.sec_prelim_textbook.adjacent_transpositions.inv_le  :
    Paper.Statements.sec_prelim_textbook.adjacent_transpositions.inv_le :=
  Paper.Proofs.sec_prelim_textbook.adjacent_transpositions.inv_le

theorem Paper.Main.sec_prelim_textbook.adjacent_transpositions  :
    Paper.Statements.sec_prelim_textbook.adjacent_transpositions :=
  Paper.Proofs.sec_prelim_textbook.adjacent_transpositions (Paper.Main.sec_prelim_textbook.adjacent_transpositions.length_eq_inv) (Paper.Main.sec_prelim_textbook.adjacent_transpositions.inv_le)

theorem Paper.Main.lem_s3_short_words.step_factor  :
    Paper.Statements.lem_s3_short_words.step_factor :=
  Paper.Proofs.lem_s3_short_words.step_factor (Paper.Main.sec_prelim_textbook.adjacent_transpositions)

theorem Paper.Main.lem_s3_normalization.step_move  :
    Paper.Statements.lem_s3_normalization.step_move :=
  Paper.Proofs.lem_s3_normalization.step_move (Paper.Main.item_s3_OS) (Paper.Main.item_s3_join_ext)

theorem Paper.Main.sec_s3_pairing.word_compose  :
    Paper.Statements.sec_s3_pairing.word_compose :=
  Paper.Proofs.sec_s3_pairing.word_compose

theorem Paper.Main.lem_s3_normalization.step_pack  :
    Paper.Statements.lem_s3_normalization.step_pack :=
  Paper.Proofs.lem_s3_normalization.step_pack (Paper.Main.lem_s3_normalization.step_move) (Paper.Main.sec_s3_pairing.word_compose) (Paper.Main.def_s3_oneshift_refs.local_order)

theorem Paper.Main.sec_s3_pairing.word_inverse  :
    Paper.Statements.sec_s3_pairing.word_inverse :=
  Paper.Proofs.sec_s3_pairing.word_inverse (Paper.Main.sec_s3_pairing.word_compose)

theorem Paper.Main.lem_s3_normalization.increasing_unique  :
    Paper.Statements.lem_s3_normalization.increasing_unique :=
  Paper.Proofs.lem_s3_normalization.increasing_unique (Paper.Main.def_s3_oneshift_refs.local_order)

theorem Paper.Main.lem_s3_normalization.step_compose  :
    Paper.Statements.lem_s3_normalization.step_compose :=
  Paper.Proofs.lem_s3_normalization.step_compose (Paper.Main.sec_s3_pairing.word_inverse) (Paper.Main.sec_s3_pairing.word_compose) (Paper.Main.lem_s3_normalization.increasing_unique) (Paper.Main.def_s3_oneshift_refs.local_order)

theorem Paper.Main.lem_s3_normalization  :
    Paper.Statements.lem_s3_normalization :=
  Paper.Proofs.lem_s3_normalization (Paper.Main.lem_s3_normalization.step_pack) (Paper.Main.lem_s3_normalization.step_compose)

theorem Paper.Main.item_s3_P1.comp  :
    Paper.Statements.item_s3_P1.comp :=
  Paper.Proofs.item_s3_P1.comp

theorem Paper.Main.item_s3_P1.incr  :
    Paper.Statements.item_s3_P1.incr :=
  Paper.Proofs.item_s3_P1.incr

theorem Paper.Main.item_s3_P1.unique  :
    Paper.Statements.item_s3_P1.unique :=
  Paper.Proofs.item_s3_P1.unique

theorem Paper.Main.lem_s3_short_words.step_compose  :
    Paper.Statements.lem_s3_short_words.step_compose :=
  Paper.Proofs.lem_s3_short_words.step_compose (Paper.Main.lem_s3_normalization) (Paper.Main.lem_s3_normalization.increasing_unique) (Paper.Main.item_s3_P1.comp) (Paper.Main.item_s3_P1.incr) (Paper.Main.item_s3_P1.unique) (Paper.Main.sec_s3_pairing.word_compose) (Paper.Main.def_s3_oneshift_refs.local_order)

theorem Paper.Main.lem_s3_short_words.step_length  :
    Paper.Statements.lem_s3_short_words.step_length :=
  Paper.Proofs.lem_s3_short_words.step_length

theorem Paper.Main.lem_s3_short_words  :
    Paper.Statements.lem_s3_short_words :=
  Paper.Proofs.lem_s3_short_words (Paper.Main.lem_s3_short_words.step_N) (Paper.Main.lem_s3_short_words.step_select) (Paper.Main.lem_s3_short_words.step_hs_word) (Paper.Main.lem_s3_short_words.step_hs_pattern) (Paper.Main.lem_s3_short_words.step_factor) (Paper.Main.lem_s3_short_words.step_compose) (Paper.Main.lem_s3_short_words.step_length)

theorem Paper.Main.thm_s3_extraction.step_words_L  :
    Paper.Statements.thm_s3_extraction.step_words_L :=
  Paper.Proofs.thm_s3_extraction.step_words_L (Paper.Main.lem_s3_short_words) (Paper.Main.thm_s3_extraction.step_layout)

theorem Paper.Main.thm_s3_extraction.step_eta (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.thm_s3_extraction.step_eta :=
  Paper.Proofs.thm_s3_extraction.step_eta (Paper.Main.item_s3_join_size c_HKMM26a_lem_8_4) (Paper.Main.item_s3_join_comp) (Paper.Main.thm_s3_extraction.step_layout)

theorem Paper.Main.thm_s3_extraction.step_growth (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.thm_s3_extraction.step_growth :=
  Paper.Proofs.thm_s3_extraction.step_growth (Paper.Main.item_s3_join_ext) (Paper.Main.item_s3_join_size c_HKMM26a_lem_8_4) (Paper.Main.lem_s3_growth) (Paper.Main.thm_s3_extraction.step_words_L) (Paper.Main.thm_s3_extraction.step_eta c_HKMM26a_lem_8_4) (Paper.Main.thm_s3_extraction.step_layout) (Paper.Main.thm_s3_extraction.step_N)

theorem Paper.Main.sec_prelim_textbook.binomial  :
    Paper.Statements.sec_prelim_textbook.binomial :=
  Paper.Proofs.sec_prelim_textbook.binomial

theorem Paper.Main.thm_s3_extraction.step_binomial  :
    Paper.Statements.thm_s3_extraction.step_binomial :=
  Paper.Proofs.thm_s3_extraction.step_binomial (Paper.Main.sec_prelim_textbook.binomial)

theorem Paper.Main.thm_s3_extraction.step_contradiction  :
    Paper.Statements.thm_s3_extraction.step_contradiction :=
  Paper.Proofs.thm_s3_extraction.step_contradiction (Paper.Main.thm_s3_extraction.step_binomial)

theorem Paper.Main.thm_s3_extraction.step_large_fiber (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.thm_s3_extraction.step_large_fiber :=
  Paper.Proofs.thm_s3_extraction.step_large_fiber (Paper.Main.thm_s3_extraction.step_growth c_HKMM26a_lem_8_4) (Paper.Main.thm_s3_extraction.step_contradiction) (Paper.Main.item_s3_join_size c_HKMM26a_lem_8_4) (Paper.Main.thm_s3_extraction.step_N)

theorem Paper.Main.thm_s3_extraction.step_fibers  :
    Paper.Statements.thm_s3_extraction.step_fibers :=
  Paper.Proofs.thm_s3_extraction.step_fibers

theorem Paper.Main.thm_s3_extraction.step_all_bijections (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.thm_s3_extraction.step_all_bijections :=
  Paper.Proofs.thm_s3_extraction.step_all_bijections (Paper.Main.item_s3_join_size c_HKMM26a_lem_8_4) (Paper.Main.item_s3_join_comp) (Paper.Main.thm_s3_extraction.step_fibers)

theorem Paper.Main.item_s3_join_restr  :
    Paper.Statements.item_s3_join_restr :=
  Paper.Proofs.item_s3_join_restr

theorem Paper.Main.thm_s3_extraction.step_smaller_rank  :
    Paper.Statements.thm_s3_extraction.step_smaller_rank :=
  Paper.Proofs.thm_s3_extraction.step_smaller_rank (Paper.Main.item_s3_join_restr) (Paper.Main.thm_s3_extraction.step_N)

theorem Paper.Main.thm_s3_extraction.step_final (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.thm_s3_extraction.step_final :=
  Paper.Proofs.thm_s3_extraction.step_final (Paper.Main.thm_s3_extraction.step_wl c_HKMM26a_lem_8_4) (Paper.Main.sec_s3_pairing.refs_bijective) (Paper.Main.thm_s3_extraction.step_N)

theorem Paper.Main.thm_s3_extraction (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.thm_s3_extraction :=
  Paper.Proofs.thm_s3_extraction (Paper.Main.def_s3_oneshift_refs.identity_exists) (Paper.Main.def_s3_temporal.refs_linkage) (Paper.Main.thm_s3_extraction.step_N) (Paper.Main.thm_s3_extraction.step_case_no_long_pair c_HKMM26a_lem_8_4) (Paper.Main.thm_s3_extraction.step_large_fiber c_HKMM26a_lem_8_4) (Paper.Main.thm_s3_extraction.step_fibers) (Paper.Main.thm_s3_extraction.step_all_bijections c_HKMM26a_lem_8_4) (Paper.Main.thm_s3_extraction.step_smaller_rank) (Paper.Main.thm_s3_extraction.step_final c_HKMM26a_lem_8_4)

theorem Paper.Main.lem_anchored_grid.step_buffer_params  :
    Paper.Statements.lem_anchored_grid.step_buffer_params :=
  Paper.Proofs.lem_anchored_grid.step_buffer_params (Paper.Main.lem_s3_assembly.param_bounds) (Paper.Main.lem_anchored_grid.step_param_bounds)

theorem Paper.Main.lem_anchored_grid.step_buffers (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) :
    Paper.Statements.lem_anchored_grid.step_buffers :=
  Paper.Proofs.lem_anchored_grid.step_buffers (Paper.Main.lem_s3_clean_columns c_HKMM26a_lem_8_4 c_ReedRST96_4_6) (Paper.Main.thm_s3_extraction c_HKMM26a_lem_8_4) (Paper.Main.lem_anchored_grid.step_buffer_params) (Paper.Main.obs_linked.ii) (Paper.Main.sec_prelim_wl.index_shift)

theorem Paper.Main.lem_anchored_grid.step_active_params  :
    Paper.Statements.lem_anchored_grid.step_active_params :=
  Paper.Proofs.lem_anchored_grid.step_active_params (Paper.Main.lem_anchored_grid.step_param_bounds)

theorem Paper.Main.lem_anchored_grid.step_actives (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) :
    Paper.Statements.lem_anchored_grid.step_actives :=
  Paper.Proofs.lem_anchored_grid.step_actives (Paper.Main.rem_restrict.exists) (Paper.Main.rem_restrict) (Paper.Main.lem_s3_column c_ReedRST96_4_6) (Paper.Main.def_s3_temporal.refs_exist) (Paper.Main.def_s3_temporal.refs_linkage) (Paper.Main.lem_consecutive c_HKMM26a_lem_8_4) (Paper.Main.obs_linked.i) (Paper.Main.obs_linked.ii) (Paper.Main.lem_anchored_grid.step_active_params) (Paper.Main.sec_prelim_wl.index_shift) (Paper.Main.sec_prelim_digraphs.linkage_card)

theorem Paper.Main.lem_s3_assembly.step_ends  :
    Paper.Statements.lem_s3_assembly.step_ends :=
  Paper.Proofs.lem_s3_assembly.step_ends (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends)

theorem Paper.Main.lem_erdos_szekeres (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) :
    Paper.Statements.lem_erdos_szekeres :=
  Paper.Proofs.lem_erdos_szekeres c_ErdosSzekeres35_eq_8

theorem Paper.Main.par_s3_reverse_orders.step_char  :
    Paper.Statements.par_s3_reverse_orders.step_char :=
  Paper.Proofs.par_s3_reverse_orders.step_char

theorem Paper.Main.par_s3_reverse_orders.step_reverse  :
    Paper.Statements.par_s3_reverse_orders.step_reverse :=
  Paper.Proofs.par_s3_reverse_orders.step_reverse

theorem Paper.Main.par_s3_reverse_orders  :
    Paper.Statements.par_s3_reverse_orders :=
  Paper.Proofs.par_s3_reverse_orders (Paper.Main.par_s3_reverse_orders.step_char) (Paper.Main.par_s3_reverse_orders.step_reverse)

theorem Paper.Main.lem_s3_assembly.param_es  :
    Paper.Statements.lem_s3_assembly.param_es :=
  Paper.Proofs.lem_s3_assembly.param_es

theorem Paper.Main.lem_s3_assembly.step_align (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) :
    Paper.Statements.lem_s3_assembly.step_align :=
  Paper.Proofs.lem_s3_assembly.step_align (Paper.Main.lem_erdos_szekeres c_ErdosSzekeres35_eq_8) (Paper.Main.par_s3_reverse_orders) (Paper.Main.lem_s3_assembly.step_ends) (Paper.Main.lem_s3_assembly.param_es)

theorem Paper.Main.lem_s3_assembly.step_marks (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) :
    Paper.Statements.lem_s3_assembly.step_marks :=
  Paper.Proofs.lem_s3_assembly.step_marks (Paper.Main.lem_erdos_szekeres c_ErdosSzekeres35_eq_8) (Paper.Main.sec_s3_grids.meets_dichotomy) (Paper.Main.obs_subpath.ii)

theorem Paper.Main.lem_s3_assembly.step_direction  :
    Paper.Statements.lem_s3_assembly.step_direction :=
  Paper.Proofs.lem_s3_assembly.step_direction

theorem Paper.Main.lem_s3_assembly.step_reverse  :
    Paper.Statements.lem_s3_assembly.step_reverse :=
  Paper.Proofs.lem_s3_assembly.step_reverse

theorem Paper.Main.lem_s3_assembly.step_select  :
    Paper.Statements.lem_s3_assembly.step_select :=
  Paper.Proofs.lem_s3_assembly.step_select

theorem Paper.Main.lem_s3_assembly.step_buffer_matching  :
    Paper.Statements.lem_s3_assembly.step_buffer_matching :=
  Paper.Proofs.lem_s3_assembly.step_buffer_matching

theorem Paper.Main.lem_s3_assembly.step_outer  :
    Paper.Statements.lem_s3_assembly.step_outer :=
  Paper.Proofs.lem_s3_assembly.step_outer (Paper.Main.lem_s3_assembly.param_bounds)

theorem Paper.Main.lem_s3_assembly.step_connections  :
    Paper.Statements.lem_s3_assembly.step_connections :=
  Paper.Proofs.lem_s3_assembly.step_connections (Paper.Main.par_s3_between)

theorem Paper.Main.lem_s3_assembly.step_rows  :
    Paper.Statements.lem_s3_assembly.step_rows :=
  Paper.Proofs.lem_s3_assembly.step_rows (Paper.Main.lem_s3_parts.iii_concat) (Paper.Main.lem_s3_parts.iii_inter) (Paper.Main.lem_s3_parts.iii_subpath) (Paper.Main.def_part.special) (Paper.Main.lem_s3_assembly.step_connections) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_s3_assembly.step_columns  :
    Paper.Statements.lem_s3_assembly.step_columns :=
  Paper.Proofs.lem_s3_assembly.step_columns (Paper.Main.lem_s3_parts.i) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_s3_assembly.step_grid  :
    Paper.Statements.lem_s3_assembly.step_grid :=
  Paper.Proofs.lem_s3_assembly.step_grid (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_s3_assembly (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) :
    Paper.Statements.lem_s3_assembly :=
  Paper.Proofs.lem_s3_assembly (Paper.Main.lem_s3_assembly.step_ends) (Paper.Main.lem_s3_assembly.step_align c_ErdosSzekeres35_eq_8) (Paper.Main.lem_s3_assembly.step_marks c_ErdosSzekeres35_eq_8) (Paper.Main.lem_s3_assembly.step_direction) (Paper.Main.lem_s3_assembly.step_reverse) (Paper.Main.lem_s3_assembly.step_select) (Paper.Main.lem_s3_assembly.step_buffer_matching) (Paper.Main.lem_s3_assembly.step_outer) (Paper.Main.lem_s3_assembly.step_rows) (Paper.Main.lem_s3_assembly.step_columns) (Paper.Main.lem_s3_assembly.step_grid) (Paper.Main.par_s3_reverse_orders) (Paper.Main.lem_s3_assembly.param_es) (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.linkage_card) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.lem_anchored_grid.step_join_and_assemble (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.lem_anchored_grid.step_join_and_assemble :=
  Paper.Proofs.lem_anchored_grid.step_join_and_assemble (Paper.Main.obs_s3_blocks.joint_linkage) (Paper.Main.obs_s3_blocks c_HKMM26a_lem_8_4) (Paper.Main.lem_s3_assembly c_ErdosSzekeres35_eq_8) (Paper.Main.lem_anchored_grid.step_partition) (Paper.Main.sec_prelim_wl.index_shift)

theorem Paper.Main.lem_anchored_grid.grid (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) :
    Paper.Statements.lem_anchored_grid.grid :=
  Paper.Proofs.lem_anchored_grid.grid (Paper.Main.lem_anchored_grid.step_restrict) (Paper.Main.lem_anchored_grid.step_partition) (Paper.Main.lem_anchored_grid.step_buffers c_HKMM26a_lem_8_4 c_ReedRST96_4_6) (Paper.Main.lem_anchored_grid.step_actives c_HKMM26a_lem_8_4 c_ReedRST96_4_6) (Paper.Main.lem_anchored_grid.step_join_and_assemble c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4) (Paper.Main.sec_prelim_wl.index_shift) (Paper.Main.obs_wl_basic.ii)

theorem Paper.Main.thm_stage3.step_path_and_grid (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) :
    Paper.Statements.thm_stage3.step_path_and_grid :=
  Paper.Proofs.thm_stage3.step_path_and_grid (Paper.Main.lem_anchored_grid.grid c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_ReedRST96_4_6) (Paper.Main.obs_wl_basic.ii) (Paper.Main.thm_stage3.step_params)

theorem Paper.Main.rem_cycle.step_path_linkages  :
    Paper.Statements.rem_cycle.step_path_linkages :=
  Paper.Proofs.rem_cycle.step_path_linkages

theorem Paper.Main.rem_cycle.step_return_meets  :
    Paper.Statements.rem_cycle.step_return_meets :=
  Paper.Proofs.rem_cycle.step_return_meets

theorem Paper.Main.rem_cycle.step_interfaces  :
    Paper.Statements.rem_cycle.step_interfaces :=
  Paper.Proofs.rem_cycle.step_interfaces

theorem Paper.Main.rem_cycle.step_ends_off_paths  :
    Paper.Statements.rem_cycle.step_ends_off_paths :=
  Paper.Proofs.rem_cycle.step_ends_off_paths (Paper.Main.obs_wl_basic.i_particular) (Paper.Main.rem_cycle.step_interfaces)

theorem Paper.Main.rem_cycle.step_conclude  :
    Paper.Statements.rem_cycle.step_conclude :=
  Paper.Proofs.rem_cycle.step_conclude (Paper.Main.rem_cycle.step_return_meets) (Paper.Main.rem_cycle.step_ends_off_paths)

theorem Paper.Main.rem_cycle  :
    Paper.Statements.rem_cycle :=
  Paper.Proofs.rem_cycle (Paper.Main.rem_cycle.step_path_linkages) (Paper.Main.rem_cycle.step_conclude)

theorem Paper.Main.thm_stage3.step_return_linkage  :
    Paper.Statements.thm_stage3.step_return_linkage :=
  Paper.Proofs.thm_stage3.step_return_linkage (Paper.Main.rem_cycle) (Paper.Main.obs_concat) (Paper.Main.thm_stage3.step_params) (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.linkage_card) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.lem_close_grid.step_pairing  :
    Paper.Statements.lem_close_grid.step_pairing :=
  Paper.Proofs.lem_close_grid.step_pairing (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends)

theorem Paper.Main.lem_close_grid.step_arc_contractible  :
    Paper.Statements.lem_close_grid.step_arc_contractible :=
  Paper.Proofs.lem_close_grid.step_arc_contractible

theorem Paper.Main.def_s3_grid.cell_subpath  :
    Paper.Statements.def_s3_grid.cell_subpath :=
  Paper.Proofs.def_s3_grid.cell_subpath (Paper.Main.obs_subpath.i) (Paper.Main.obs_subpath.i_order)

theorem Paper.Main.lem_close_grid.step_contract_common  :
    Paper.Statements.lem_close_grid.step_contract_common :=
  Paper.Proofs.lem_close_grid.step_contract_common (Paper.Main.lem_close_grid.step_arc_contractible) (Paper.Main.def_s3_grid.cell_subpath) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends) (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.lem_close_grid.step_contract_row_ends  :
    Paper.Statements.lem_close_grid.step_contract_row_ends :=
  Paper.Proofs.lem_close_grid.step_contract_row_ends (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.lem_close_grid.step_suppress  :
    Paper.Statements.lem_close_grid.step_suppress :=
  Paper.Proofs.lem_close_grid.step_suppress (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends)

theorem Paper.Main.lem_close_grid.step_es_count  :
    Paper.Statements.lem_close_grid.step_es_count :=
  Paper.Proofs.lem_close_grid.step_es_count

theorem Paper.Main.lem_close_grid.step_monotone_returns (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) :
    Paper.Statements.lem_close_grid.step_monotone_returns :=
  Paper.Proofs.lem_close_grid.step_monotone_returns (Paper.Main.lem_erdos_szekeres c_ErdosSzekeres35_eq_8) (Paper.Main.lem_close_grid.step_es_count)

theorem Paper.Main.lem_close_grid.step_params  :
    Paper.Statements.lem_close_grid.step_params :=
  Paper.Proofs.lem_close_grid.step_params

theorem Paper.Main.lem_close_grid.step_staircases  :
    Paper.Statements.lem_close_grid.step_staircases :=
  Paper.Proofs.lem_close_grid.step_staircases (Paper.Main.lem_close_grid.step_params)

theorem Paper.Main.lem_close_grid.step_staircase_monotone  :
    Paper.Statements.lem_close_grid.step_staircase_monotone :=
  Paper.Proofs.lem_close_grid.step_staircase_monotone

theorem Paper.Main.lem_close_grid.step_staircase_is_path  :
    Paper.Statements.lem_close_grid.step_staircase_is_path :=
  Paper.Proofs.lem_close_grid.step_staircase_is_path (Paper.Main.lem_close_grid.step_staircase_monotone)

theorem Paper.Main.lem_close_grid.step_phase_order  :
    Paper.Statements.lem_close_grid.step_phase_order :=
  Paper.Proofs.lem_close_grid.step_phase_order (Paper.Main.lem_close_grid.step_params)

theorem Paper.Main.lem_close_grid.step_jump_position  :
    Paper.Statements.lem_close_grid.step_jump_position :=
  Paper.Proofs.lem_close_grid.step_jump_position (Paper.Main.lem_close_grid.step_params)

theorem Paper.Main.lem_close_grid.step_later_phases  :
    Paper.Statements.lem_close_grid.step_later_phases :=
  Paper.Proofs.lem_close_grid.step_later_phases (Paper.Main.lem_close_grid.step_params)

theorem Paper.Main.lem_close_grid.step_vertical_horizontal  :
    Paper.Statements.lem_close_grid.step_vertical_horizontal :=
  Paper.Proofs.lem_close_grid.step_vertical_horizontal (Paper.Main.lem_close_grid.step_phase_order) (Paper.Main.lem_close_grid.step_jump_position) (Paper.Main.lem_close_grid.step_later_phases)

theorem Paper.Main.lem_close_grid.step_rows_distinct  :
    Paper.Statements.lem_close_grid.step_rows_distinct :=
  Paper.Proofs.lem_close_grid.step_rows_distinct (Paper.Main.lem_close_grid.step_params)

theorem Paper.Main.lem_close_grid.step_staircases_disjoint  :
    Paper.Statements.lem_close_grid.step_staircases_disjoint :=
  Paper.Proofs.lem_close_grid.step_staircases_disjoint (Paper.Main.lem_close_grid.step_vertical_horizontal) (Paper.Main.lem_close_grid.step_rows_distinct)

theorem Paper.Main.lem_close_grid.step_cycles  :
    Paper.Statements.lem_close_grid.step_cycles :=
  Paper.Proofs.lem_close_grid.step_cycles (Paper.Main.lem_close_grid.step_staircases) (Paper.Main.lem_close_grid.step_staircase_is_path) (Paper.Main.lem_close_grid.step_staircases_disjoint)

theorem Paper.Main.lem_close_grid.step_P_meets  :
    Paper.Statements.lem_close_grid.step_P_meets :=
  Paper.Proofs.lem_close_grid.step_P_meets (Paper.Main.lem_close_grid.step_params)

theorem Paper.Main.lem_close_grid.step_high_staircases  :
    Paper.Statements.lem_close_grid.step_high_staircases :=
  Paper.Proofs.lem_close_grid.step_high_staircases (Paper.Main.lem_close_grid.step_params)

theorem Paper.Main.lem_close_grid.step_P_misses  :
    Paper.Statements.lem_close_grid.step_P_misses :=
  Paper.Proofs.lem_close_grid.step_P_misses (Paper.Main.lem_close_grid.step_high_staircases)

theorem Paper.Main.lem_close_grid.step_cycle_order  :
    Paper.Statements.lem_close_grid.step_cycle_order :=
  Paper.Proofs.lem_close_grid.step_cycle_order (Paper.Main.lem_close_grid.step_P_meets) (Paper.Main.lem_close_grid.step_P_misses) (Paper.Main.lem_close_grid.step_staircases) (Paper.Main.lem_close_grid.step_staircase_monotone)

theorem Paper.Main.lem_close_grid.step_P_rows  :
    Paper.Statements.lem_close_grid.step_P_rows :=
  Paper.Proofs.lem_close_grid.step_P_rows

theorem Paper.Main.lem_close_grid.step_P_disjoint  :
    Paper.Statements.lem_close_grid.step_P_disjoint :=
  Paper.Proofs.lem_close_grid.step_P_disjoint (Paper.Main.lem_close_grid.step_params) (Paper.Main.lem_close_grid.step_P_rows)

theorem Paper.Main.lem_close_grid.step_subdivision  :
    Paper.Statements.lem_close_grid.step_subdivision :=
  Paper.Proofs.lem_close_grid.step_subdivision (Paper.Main.lem_close_grid.step_cycles) (Paper.Main.lem_close_grid.step_cycle_order) (Paper.Main.lem_close_grid.step_P_disjoint) (Paper.Main.sec_prelim_digraphs.cycle_subgraph) (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.sec_prelim_digraphs.cycle_segment) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.cycle_outdeg)

theorem Paper.Main.lem_close_grid.step_gk_minor  :
    Paper.Statements.lem_close_grid.step_gk_minor :=
  Paper.Proofs.lem_close_grid.step_gk_minor (Paper.Main.lem_close_grid.step_subdivision)

theorem Paper.Main.par_butterfly_compose.step_swap  :
    Paper.Statements.par_butterfly_compose.step_swap :=
  Paper.Proofs.par_butterfly_compose.step_swap

theorem Paper.Main.par_butterfly_compose.step_delete_new  :
    Paper.Statements.par_butterfly_compose.step_delete_new :=
  Paper.Proofs.par_butterfly_compose.step_delete_new

theorem Paper.Main.par_butterfly_compose.step_iterate  :
    Paper.Statements.par_butterfly_compose.step_iterate :=
  Paper.Proofs.par_butterfly_compose.step_iterate (Paper.Main.par_butterfly_compose.step_swap) (Paper.Main.par_butterfly_compose.step_delete_new)

theorem Paper.Main.par_butterfly_compose  :
    Paper.Statements.par_butterfly_compose :=
  Paper.Proofs.par_butterfly_compose (Paper.Main.par_butterfly_compose.step_iterate)

theorem Paper.Main.par_butterfly_compose.iso_transport  :
    Paper.Statements.par_butterfly_compose.iso_transport :=
  Paper.Proofs.par_butterfly_compose.iso_transport

theorem Paper.Main.par_butterfly_compose.trans  :
    Paper.Statements.par_butterfly_compose.trans :=
  Paper.Proofs.par_butterfly_compose.trans (Paper.Main.par_butterfly_compose) (Paper.Main.par_butterfly_compose.iso_transport)

theorem Paper.Main.lem_close_grid (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) :
    Paper.Statements.lem_close_grid :=
  Paper.Proofs.lem_close_grid (Paper.Main.lem_close_grid.step_pairing) (Paper.Main.lem_close_grid.step_contract_common) (Paper.Main.lem_close_grid.step_contract_row_ends) (Paper.Main.lem_close_grid.step_suppress) (Paper.Main.lem_close_grid.step_monotone_returns c_ErdosSzekeres35_eq_8) (Paper.Main.lem_close_grid.step_gk_minor) (Paper.Main.par_butterfly_compose.trans)

theorem Paper.Main.thm_stage3.step_K_bound  :
    Paper.Statements.thm_stage3.step_K_bound :=
  Paper.Proofs.thm_stage3.step_K_bound

theorem Paper.Main.thm_stage3.step_close (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) :
    Paper.Statements.thm_stage3.step_close :=
  Paper.Proofs.thm_stage3.step_close (Paper.Main.lem_close_grid c_ErdosSzekeres35_eq_8) (Paper.Main.thm_stage3.step_K_bound) (Paper.Main.sec_prelim_digraphs.path_subgraph)

theorem Paper.Main.thm_stage3 (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) :
    Paper.Statements.thm_stage3 :=
  Paper.Proofs.thm_stage3 (Paper.Main.thm_stage3.step_path_and_grid c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_ReedRST96_4_6) (Paper.Main.thm_stage3.step_return_linkage) (Paper.Main.thm_stage3.step_close c_ErdosSzekeres35_eq_8)

theorem Paper.Main.thm_grid_main.step_grid (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) :
    Paper.Statements.thm_grid_main.step_grid :=
  Paper.Proofs.thm_grid_main.step_grid (Paper.Main.thm_stage3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_ReedRST96_4_6)

theorem Paper.Main.sec_main.grid_main_p (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_main.grid_main_p :=
  Paper.Proofs.sec_main.grid_main_p (Paper.Main.thm_grid_main.step_good_path c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_RW12_lem_4_2 c_Schrijver03_thm_9_1) (Paper.Main.thm_grid_main.step_cycle c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_HKMM26a_lem_8_4 c_RW12_lem_4_2 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.thm_grid_main.step_grid c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_ReedRST96_4_6) (Paper.Main.lem_pk_degree)

theorem Paper.Main.cor_strong_pattern.step_grid (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.cor_strong_pattern.step_grid :=
  Paper.Proofs.cor_strong_pattern.step_grid (Paper.Main.sec_main.grid_main_p c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_RW12_lem_4_2 c_ReedRST96_4_6 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1)

theorem Paper.Main.cor_strong_pattern.step_blocks_degrees  :
    Paper.Statements.cor_strong_pattern.step_blocks_degrees :=
  Paper.Proofs.cor_strong_pattern.step_blocks_degrees

theorem Paper.Main.cor_strong_pattern.step_blocks  :
    Paper.Statements.cor_strong_pattern.step_blocks :=
  Paper.Proofs.cor_strong_pattern.step_blocks (Paper.Main.cor_strong_pattern.step_blocks_degrees)

theorem Paper.Main.cor_strong_pattern.step_models  :
    Paper.Statements.cor_strong_pattern.step_models :=
  Paper.Proofs.cor_strong_pattern.step_models (Paper.Main.par_butterfly_compose.iso_transport)

theorem Paper.Main.cor_strong_pattern.step_preimages  :
    Paper.Statements.cor_strong_pattern.step_preimages :=
  Paper.Proofs.cor_strong_pattern.step_preimages (Paper.Main.par_butterfly_compose.step_swap) (Paper.Main.par_butterfly_compose.step_delete_new)

theorem Paper.Main.cor_strong_pattern.step_lift  :
    Paper.Statements.cor_strong_pattern.step_lift :=
  Paper.Proofs.cor_strong_pattern.step_lift (Paper.Main.cor_strong_pattern.step_preimages) (Paper.Main.par_butterfly_compose.trans)

theorem Paper.Main.cor_strong_pattern.step_small_dtw  :
    Paper.Statements.cor_strong_pattern.step_small_dtw :=
  Paper.Proofs.cor_strong_pattern.step_small_dtw (Paper.Main.lem_pk_degree)

theorem Paper.Main.sec_main_patterns.decomp_compat  :
    Paper.Statements.sec_main_patterns.decomp_compat :=
  Paper.Proofs.sec_main_patterns.decomp_compat (Paper.Main.def_dtw.wd) (Paper.Main.sec_prelim_digraphs.reach_iff_walk) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.prop_akkw (c_AKKW16_lem_4_2_bound : Paper.Cited.AKKW16_lem_4_2_bound) :
    Paper.Statements.prop_akkw :=
  Paper.Proofs.prop_akkw c_AKKW16_lem_4_2_bound (Paper.Main.sec_main_patterns.decomp_compat)

theorem Paper.Main.cor_strong_pattern.step_akkw (c_AKKW16_lem_4_2_bound : Paper.Cited.AKKW16_lem_4_2_bound) :
    Paper.Statements.cor_strong_pattern.step_akkw :=
  Paper.Proofs.cor_strong_pattern.step_akkw (Paper.Main.prop_akkw c_AKKW16_lem_4_2_bound) (Paper.Main.lem_pk_degree)

theorem Paper.Main.cor_strong_pattern.step_degree  :
    Paper.Statements.cor_strong_pattern.step_degree :=
  Paper.Proofs.cor_strong_pattern.step_degree (Paper.Main.lem_pk_degree)

theorem Paper.Main.cor_strong_pattern (c_AKKW16_lem_4_2_bound : Paper.Cited.AKKW16_lem_4_2_bound) (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.cor_strong_pattern :=
  Paper.Proofs.cor_strong_pattern (Paper.Main.cor_strong_pattern.step_grid c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_RW12_lem_4_2 c_ReedRST96_4_6 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.cor_strong_pattern.step_blocks) (Paper.Main.cor_strong_pattern.step_models) (Paper.Main.cor_strong_pattern.step_lift) (Paper.Main.par_butterfly_compose.trans) (Paper.Main.cor_strong_pattern.step_small_dtw) (Paper.Main.cor_strong_pattern.step_akkw c_AKKW16_lem_4_2_bound) (Paper.Main.cor_strong_pattern.step_degree)

theorem Paper.Main.cor_younger.step_acyclic  :
    Paper.Statements.cor_younger.step_acyclic :=
  Paper.Proofs.cor_younger.step_acyclic

theorem Paper.Main.cor_younger.step_k_ge_2  :
    Paper.Statements.cor_younger.step_k_ge_2 :=
  Paper.Proofs.cor_younger.step_k_ge_2

theorem Paper.Main.lem_butterfly_cycles.step_reduce  :
    Paper.Statements.lem_butterfly_cycles.step_reduce :=
  Paper.Proofs.lem_butterfly_cycles.step_reduce

theorem Paper.Main.lem_butterfly_cycles.step_iso  :
    Paper.Statements.lem_butterfly_cycles.step_iso :=
  Paper.Proofs.lem_butterfly_cycles.step_iso

theorem Paper.Main.lem_butterfly_cycles.step_others  :
    Paper.Statements.lem_butterfly_cycles.step_others :=
  Paper.Proofs.lem_butterfly_cycles.step_others

theorem Paper.Main.lem_butterfly_cycles.step_lift_out  :
    Paper.Statements.lem_butterfly_cycles.step_lift_out :=
  Paper.Proofs.lem_butterfly_cycles.step_lift_out

theorem Paper.Main.lem_butterfly_cycles.step_lift_in  :
    Paper.Statements.lem_butterfly_cycles.step_lift_in :=
  Paper.Proofs.lem_butterfly_cycles.step_lift_in (Paper.Main.lem_butterfly_cycles.step_lift_out) (Paper.Main.sec_prelim_digraphs.rev_path)

theorem Paper.Main.lem_butterfly_cycles.step_undo  :
    Paper.Statements.lem_butterfly_cycles.step_undo :=
  Paper.Proofs.lem_butterfly_cycles.step_undo (Paper.Main.lem_butterfly_cycles.step_others) (Paper.Main.lem_butterfly_cycles.step_lift_out) (Paper.Main.lem_butterfly_cycles.step_lift_in)

theorem Paper.Main.lem_butterfly_cycles.step_iterate  :
    Paper.Statements.lem_butterfly_cycles.step_iterate :=
  Paper.Proofs.lem_butterfly_cycles.step_iterate (Paper.Main.lem_butterfly_cycles.step_undo)

theorem Paper.Main.lem_butterfly_cycles  :
    Paper.Statements.lem_butterfly_cycles :=
  Paper.Proofs.lem_butterfly_cycles (Paper.Main.lem_butterfly_cycles.step_reduce) (Paper.Main.lem_butterfly_cycles.step_iso) (Paper.Main.lem_butterfly_cycles.step_iterate)

theorem Paper.Main.sec_prelim_grid.vertices_distinct  :
    Paper.Statements.sec_prelim_grid.vertices_distinct :=
  Paper.Proofs.sec_prelim_grid.vertices_distinct

theorem Paper.Main.sec_prelim_grid.no_other  :
    Paper.Statements.sec_prelim_grid.no_other :=
  Paper.Proofs.sec_prelim_grid.no_other (Paper.Main.sec_prelim_grid.vertices_distinct)

theorem Paper.Main.sec_prelim_grid.iso_unique  :
    Paper.Statements.sec_prelim_grid.iso_unique :=
  Paper.Proofs.sec_prelim_grid.iso_unique (Paper.Main.sec_prelim_grid.vertices_distinct) (Paper.Main.sec_prelim_grid.no_other)

theorem Paper.Main.sec_prelim_grid.Gk  :
    Paper.Statements.sec_prelim_grid.Gk :=
  Paper.Proofs.sec_prelim_grid.Gk (Paper.Main.sec_prelim_grid.iso_unique)

theorem Paper.Main.cor_younger.step_grid_cycles  :
    Paper.Statements.cor_younger.step_grid_cycles :=
  Paper.Proofs.cor_younger.step_grid_cycles (Paper.Main.sec_prelim_grid.Gk) (Paper.Main.sec_prelim_grid.vertices_distinct)

theorem Paper.Main.cor_younger.step_no_grid  :
    Paper.Statements.cor_younger.step_no_grid :=
  Paper.Proofs.cor_younger.step_no_grid (Paper.Main.lem_butterfly_cycles) (Paper.Main.cor_younger.step_grid_cycles)

theorem Paper.Main.cor_younger.step_dtw_lt (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.cor_younger.step_dtw_lt :=
  Paper.Proofs.cor_younger.step_dtw_lt (Paper.Main.sec_main.grid_main_p c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_RW12_lem_4_2 c_ReedRST96_4_6 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1)

theorem Paper.Main.prop_cycle_packing.step_empty  :
    Paper.Statements.prop_cycle_packing.step_empty :=
  Paper.Proofs.prop_cycle_packing.step_empty

theorem Paper.Main.prop_cycle_packing.step_gamma  :
    Paper.Statements.prop_cycle_packing.step_gamma :=
  Paper.Proofs.prop_cycle_packing.step_gamma (Paper.Main.def_dtw.wd)

theorem Paper.Main.prop_cycle_packing.step_acyclic  :
    Paper.Statements.prop_cycle_packing.step_acyclic :=
  Paper.Proofs.prop_cycle_packing.step_acyclic

theorem Paper.Main.prop_cycle_packing.step_root  :
    Paper.Statements.prop_cycle_packing.step_root :=
  Paper.Proofs.prop_cycle_packing.step_root

theorem Paper.Main.prop_cycle_packing.step_farther  :
    Paper.Statements.prop_cycle_packing.step_farther :=
  Paper.Proofs.prop_cycle_packing.step_farther

theorem Paper.Main.prop_cycle_packing.step_choose_y  :
    Paper.Statements.prop_cycle_packing.step_choose_y :=
  Paper.Proofs.prop_cycle_packing.step_choose_y (Paper.Main.prop_cycle_packing.step_root) (Paper.Main.prop_cycle_packing.step_farther)

theorem Paper.Main.prop_cycle_packing.step_claim_decomp  :
    Paper.Statements.prop_cycle_packing.step_claim_decomp :=
  Paper.Proofs.prop_cycle_packing.step_claim_decomp (Paper.Main.sec_prelim_digraphs.reach_self) (Paper.Main.sec_prelim_digraphs.reach_iff_walk) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.fig_normal.reformulation  :
    Paper.Statements.fig_normal.reformulation :=
  Paper.Proofs.fig_normal.reformulation

theorem Paper.Main.fig_normal.cycle_in_normal  :
    Paper.Statements.fig_normal.cycle_in_normal :=
  Paper.Proofs.fig_normal.cycle_in_normal (Paper.Main.fig_normal.reformulation)

theorem Paper.Main.prop_cycle_packing.step_claim_normal  :
    Paper.Statements.prop_cycle_packing.step_claim_normal :=
  Paper.Proofs.prop_cycle_packing.step_claim_normal (Paper.Main.fig_normal.cycle_in_normal)

theorem Paper.Main.prop_cycle_packing.step_claim  :
    Paper.Statements.prop_cycle_packing.step_claim :=
  Paper.Proofs.prop_cycle_packing.step_claim (Paper.Main.prop_cycle_packing.step_claim_decomp) (Paper.Main.prop_cycle_packing.step_claim_normal)

theorem Paper.Main.prop_cycle_packing.step_cycles_in_S'  :
    Paper.Statements.prop_cycle_packing.step_cycles_in_S' :=
  Paper.Proofs.prop_cycle_packing.step_cycles_in_S'

theorem Paper.Main.def_nu_tau.nu_well_defined  :
    Paper.Statements.def_nu_tau.nu_well_defined :=
  Paper.Proofs.def_nu_tau.nu_well_defined

theorem Paper.Main.prop_cycle_packing.step_nu_drop  :
    Paper.Statements.prop_cycle_packing.step_nu_drop :=
  Paper.Proofs.prop_cycle_packing.step_nu_drop (Paper.Main.def_nu_tau.nu_well_defined)

theorem Paper.Main.sec_main_younger.tau_well_defined  :
    Paper.Statements.sec_main_younger.tau_well_defined :=
  Paper.Proofs.sec_main_younger.tau_well_defined

theorem Paper.Main.prop_cycle_packing.step_IH  :
    Paper.Statements.prop_cycle_packing.step_IH :=
  Paper.Proofs.prop_cycle_packing.step_IH (Paper.Main.sec_main_younger.tau_well_defined)

theorem Paper.Main.prop_cycle_packing.step_fvs  :
    Paper.Statements.prop_cycle_packing.step_fvs :=
  Paper.Proofs.prop_cycle_packing.step_fvs

theorem Paper.Main.prop_cycle_packing.step_induction  :
    Paper.Statements.prop_cycle_packing.step_induction :=
  Paper.Proofs.prop_cycle_packing.step_induction (Paper.Main.prop_cycle_packing.step_acyclic) (Paper.Main.prop_cycle_packing.step_choose_y) (Paper.Main.prop_cycle_packing.step_claim) (Paper.Main.prop_cycle_packing.step_cycles_in_S') (Paper.Main.prop_cycle_packing.step_nu_drop) (Paper.Main.prop_cycle_packing.step_IH) (Paper.Main.prop_cycle_packing.step_fvs) (Paper.Main.prop_cycle_packing.step_gamma)

theorem Paper.Main.prop_cycle_packing.step_whole  :
    Paper.Statements.prop_cycle_packing.step_whole :=
  Paper.Proofs.prop_cycle_packing.step_whole

theorem Paper.Main.prop_cycle_packing  :
    Paper.Statements.prop_cycle_packing :=
  Paper.Proofs.prop_cycle_packing (Paper.Main.prop_cycle_packing.step_empty) (Paper.Main.prop_cycle_packing.step_gamma) (Paper.Main.prop_cycle_packing.step_induction) (Paper.Main.prop_cycle_packing.step_whole)

theorem Paper.Main.cor_younger.step_nu_le  :
    Paper.Statements.cor_younger.step_nu_le :=
  Paper.Proofs.cor_younger.step_nu_le (Paper.Main.def_nu_tau.nu_well_defined)

theorem Paper.Main.cor_younger.step_bound  :
    Paper.Statements.cor_younger.step_bound :=
  Paper.Proofs.cor_younger.step_bound (Paper.Main.prop_cycle_packing) (Paper.Main.cor_younger.step_nu_le)

theorem Paper.Main.cor_younger.i (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.cor_younger.i :=
  Paper.Proofs.cor_younger.i (Paper.Main.cor_younger.step_acyclic) (Paper.Main.cor_younger.step_k_ge_2) (Paper.Main.cor_younger.step_no_grid) (Paper.Main.cor_younger.step_dtw_lt c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_RW12_lem_4_2 c_ReedRST96_4_6 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.cor_younger.step_bound) (Paper.Main.lem_pk_degree)

theorem Paper.Main.cor_younger.step_nu_form (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.cor_younger.step_nu_form :=
  Paper.Proofs.cor_younger.step_nu_form (Paper.Main.cor_younger.i c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_RW12_lem_4_2 c_ReedRST96_4_6 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.def_nu_tau.nu_well_defined)

theorem Paper.Main.cor_younger.step_degree  :
    Paper.Statements.cor_younger.step_degree :=
  Paper.Proofs.cor_younger.step_degree (Paper.Main.lem_pk_degree)

theorem Paper.Main.cor_younger (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.cor_younger :=
  Paper.Proofs.cor_younger (Paper.Main.cor_younger.i c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_RW12_lem_4_2 c_ReedRST96_4_6 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.cor_younger.step_nu_form c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_RW12_lem_4_2 c_ReedRST96_4_6 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.cor_younger.step_degree)

theorem Paper.Main.def_closing_params.dense_applicable  :
    Paper.Statements.def_closing_params.dense_applicable :=
  Paper.Proofs.def_closing_params.dense_applicable (Paper.Main.sec_stage2_check.dense_params_valid)

theorem Paper.Main.def_cuts.closed_iff  :
    Paper.Statements.def_cuts.closed_iff :=
  Paper.Proofs.def_cuts.closed_iff

theorem Paper.Main.def_geo.dist_to_sum  :
    Paper.Statements.def_geo.dist_to_sum :=
  Paper.Proofs.def_geo.dist_to_sum (Paper.Main.def_geo.path_sum)

theorem Paper.Main.def_nu_tau.nu_zero_iff_acyclic  :
    Paper.Statements.def_nu_tau.nu_zero_iff_acyclic :=
  Paper.Proofs.def_nu_tau.nu_zero_iff_acyclic (Paper.Main.def_nu_tau.nu_well_defined)

theorem Paper.Main.def_s3_grid.union_acyclic  :
    Paper.Statements.def_s3_grid.union_acyclic :=
  Paper.Proofs.def_s3_grid.union_acyclic (Paper.Main.def_s3_grid.cell_subpath)

theorem Paper.Main.fig_s3_web  :
    Paper.Statements.fig_s3_web :=
  Paper.Proofs.fig_s3_web

theorem Paper.Main.def_s3_grid.w1_w2_not_w3  :
    Paper.Statements.def_s3_grid.w1_w2_not_w3 :=
  Paper.Proofs.def_s3_grid.w1_w2_not_w3 (Paper.Main.fig_s3_web)

theorem Paper.Main.def_slab.subset_Gamma  :
    Paper.Statements.def_slab.subset_Gamma :=
  Paper.Proofs.def_slab.subset_Gamma

theorem Paper.Main.def_slice.no_condition  :
    Paper.Statements.def_slice.no_condition :=
  Paper.Proofs.def_slice.no_condition

theorem Paper.Main.def_wl_cycle.equiv_source  :
    Paper.Statements.def_wl_cycle.equiv_source :=
  Paper.Proofs.def_wl_cycle.equiv_source (Paper.Main.rem_cycle)

theorem Paper.Main.fig_butterfly  :
    Paper.Statements.fig_butterfly :=
  Paper.Proofs.fig_butterfly

theorem Paper.Main.fig_jrst_example.decomp  :
    Paper.Statements.fig_jrst_example.decomp :=
  Paper.Proofs.fig_jrst_example.decomp (Paper.Main.sec_prelim_digraphs.reach_self) (Paper.Main.sec_prelim_digraphs.reach_iff_walk) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.fig_jrst_example.nice  :
    Paper.Statements.fig_jrst_example.nice :=
  Paper.Proofs.fig_jrst_example.nice (Paper.Main.fig_jrst_example.decomp) (Paper.Main.sec_prelim_digraphs.reach_self)

theorem Paper.Main.fig_jrst_example.no_numbering  :
    Paper.Statements.fig_jrst_example.no_numbering :=
  Paper.Proofs.fig_jrst_example.no_numbering (Paper.Main.sec_prelim_digraphs.reach_self)

theorem Paper.Main.fig_levels  :
    Paper.Statements.fig_levels :=
  Paper.Proofs.fig_levels (Paper.Main.sec_chains.line_order)

theorem Paper.Main.fig_minimal.detour  :
    Paper.Statements.fig_minimal.detour :=
  Paper.Proofs.fig_minimal.detour

theorem Paper.Main.fig_minimal.new_path_minimal  :
    Paper.Statements.fig_minimal.new_path_minimal :=
  Paper.Proofs.fig_minimal.new_path_minimal

theorem Paper.Main.fig_minimal.setup  :
    Paper.Statements.fig_minimal.setup :=
  Paper.Proofs.fig_minimal.setup

theorem Paper.Main.fig_minimal.not_minimal  :
    Paper.Statements.fig_minimal.not_minimal :=
  Paper.Proofs.fig_minimal.not_minimal (Paper.Main.fig_minimal.setup) (Paper.Main.fig_minimal.detour)

theorem Paper.Main.fig_normal.subtree  :
    Paper.Statements.fig_normal.subtree :=
  Paper.Proofs.fig_normal.subtree

theorem Paper.Main.fig_parts_concat  :
    Paper.Statements.fig_parts_concat :=
  Paper.Proofs.fig_parts_concat (Paper.Main.lem_s3_parts.ii) (Paper.Main.lem_s3_parts.iii_inter)

theorem Paper.Main.fig_prep_cut_cycle  :
    Paper.Statements.fig_prep_cut_cycle :=
  Paper.Proofs.fig_prep_cut_cycle (Paper.Main.lem_prep_closed.step_2) (Paper.Main.lem_prep_closed.step_4) (Paper.Main.eq_prep_ear) (Paper.Main.par_prep_select.W_pm) (Paper.Main.sec_prep_ears.segments_ends_in_A) (Paper.Main.sec_prep_ears.segments_blocks) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.fig_residual.backward_rows  :
    Paper.Statements.fig_residual.backward_rows :=
  Paper.Proofs.fig_residual.backward_rows

theorem Paper.Main.fig_residual.residual_arcs  :
    Paper.Statements.fig_residual.residual_arcs :=
  Paper.Proofs.fig_residual.residual_arcs

theorem Paper.Main.fig_residual_clock.G1_G3  :
    Paper.Statements.fig_residual_clock.G1_G3 :=
  Paper.Proofs.fig_residual_clock.G1_G3

theorem Paper.Main.fig_residual_clock.Q2_not_suffix  :
    Paper.Statements.fig_residual_clock.Q2_not_suffix :=
  Paper.Proofs.fig_residual_clock.Q2_not_suffix

theorem Paper.Main.fig_residual_clock.Q_minimal  :
    Paper.Statements.fig_residual_clock.Q_minimal :=
  Paper.Proofs.fig_residual_clock.Q_minimal

theorem Paper.Main.fig_residual_clock.bef3  :
    Paper.Statements.fig_residual_clock.bef3 :=
  Paper.Proofs.fig_residual_clock.bef3

theorem Paper.Main.fig_residual_clock.chain  :
    Paper.Statements.fig_residual_clock.chain :=
  Paper.Proofs.fig_residual_clock.chain

theorem Paper.Main.fig_residual_clock.column_arcs  :
    Paper.Statements.fig_residual_clock.column_arcs :=
  Paper.Proofs.fig_residual_clock.column_arcs

theorem Paper.Main.fig_residual_clock.cycle  :
    Paper.Statements.fig_residual_clock.cycle :=
  Paper.Proofs.fig_residual_clock.cycle

theorem Paper.Main.fig_residual_clock.hits  :
    Paper.Statements.fig_residual_clock.hits :=
  Paper.Proofs.fig_residual_clock.hits

theorem Paper.Main.fig_residual_clock.raise_only_if_X  :
    Paper.Statements.fig_residual_clock.raise_only_if_X :=
  Paper.Proofs.fig_residual_clock.raise_only_if_X (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.cor_timed_dense.time_def) (Paper.Main.sec_time_cuts.cut_closed)

theorem Paper.Main.fig_residual_clock.raised_head_hit  :
    Paper.Statements.fig_residual_clock.raised_head_hit :=
  Paper.Proofs.fig_residual_clock.raised_head_hit (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.fig_residual_clock.raise_only_if_X) (Paper.Main.lem_order_at_cut.iii) (Paper.Main.cor_timed_dense.time_def)

theorem Paper.Main.fig_residual_clock.row_arcs_raise  :
    Paper.Statements.fig_residual_clock.row_arcs_raise :=
  Paper.Proofs.fig_residual_clock.row_arcs_raise

theorem Paper.Main.fig_residual_clock.shared_arc  :
    Paper.Statements.fig_residual_clock.shared_arc :=
  Paper.Proofs.fig_residual_clock.shared_arc

theorem Paper.Main.sec_time_cuts.no_residual_path (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_time_cuts.no_residual_path :=
  Paper.Proofs.sec_time_cuts.no_residual_path (Paper.Main.lem_chain_of_cuts c_BangJensenG02_sec_1_5 c_Schrijver03_thm_9_1) (Paper.Main.sec_time_cuts.cut_reach_closed)

theorem Paper.Main.fig_residual_cycle.G_paths_excluded (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.fig_residual_cycle.G_paths_excluded :=
  Paper.Proofs.fig_residual_cycle.G_paths_excluded (Paper.Main.sec_time_cuts.no_residual_path c_BangJensenG02_sec_1_5 c_Schrijver03_thm_9_1) (Paper.Main.sec_time_cuts.seq_distinct)

theorem Paper.Main.fig_residual_cycle.no_uv_path  :
    Paper.Statements.fig_residual_cycle.no_uv_path :=
  Paper.Proofs.fig_residual_cycle.no_uv_path

theorem Paper.Main.fig_residual_cycle.rerouted_linkage  :
    Paper.Statements.fig_residual_cycle.rerouted_linkage :=
  Paper.Proofs.fig_residual_cycle.rerouted_linkage

theorem Paper.Main.fig_residual_cycle.not_minimal  :
    Paper.Statements.fig_residual_cycle.not_minimal :=
  Paper.Proofs.fig_residual_cycle.not_minimal (Paper.Main.fig_residual_cycle.rerouted_linkage) (Paper.Main.fig_residual_cycle.no_uv_path)

theorem Paper.Main.fig_residual_cycle.other_row  :
    Paper.Statements.fig_residual_cycle.other_row :=
  Paper.Proofs.fig_residual_cycle.other_row

theorem Paper.Main.fig_residual_cycle.residual_cycle  :
    Paper.Statements.fig_residual_cycle.residual_cycle :=
  Paper.Proofs.fig_residual_cycle.residual_cycle

theorem Paper.Main.fig_s3_blocks (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) :
    Paper.Statements.fig_s3_blocks :=
  Paper.Proofs.fig_s3_blocks (Paper.Main.lem_s3_parts.i) (Paper.Main.obs_s3_blocks.step_linkages_disjoint c_HKMM26a_lem_8_4) (Paper.Main.obs_s3_blocks.step_meet_blocks)

theorem Paper.Main.fig_s3_column  :
    Paper.Statements.fig_s3_column :=
  Paper.Proofs.fig_s3_column (Paper.Main.lem_s3_assembly.step_connections) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.fig_s3_cycles  :
    Paper.Statements.fig_s3_cycles :=
  Paper.Proofs.fig_s3_cycles

theorem Paper.Main.fig_s3_extraction  :
    Paper.Statements.fig_s3_extraction :=
  Paper.Proofs.fig_s3_extraction

theorem Paper.Main.fig_s3_hops  :
    Paper.Statements.fig_s3_hops :=
  Paper.Proofs.fig_s3_hops (Paper.Main.sec_prelim_digraphs.reach_self)

theorem Paper.Main.fig_s3_marks  :
    Paper.Statements.fig_s3_marks :=
  Paper.Proofs.fig_s3_marks

theorem Paper.Main.fig_s3_oneshift  :
    Paper.Statements.fig_s3_oneshift :=
  Paper.Proofs.fig_s3_oneshift

theorem Paper.Main.fig_s3_scales  :
    Paper.Statements.fig_s3_scales :=
  Paper.Proofs.fig_s3_scales

theorem Paper.Main.fig_s3_shift_route  :
    Paper.Statements.fig_s3_shift_route :=
  Paper.Proofs.fig_s3_shift_route (Paper.Main.lem_s3_clean_columns.step_shift_path) (Paper.Main.lem_s3_clean_columns.step_disjoint) (Paper.Main.par_s3_between)

theorem Paper.Main.fig_s3_staircase  :
    Paper.Statements.fig_s3_staircase :=
  Paper.Proofs.fig_s3_staircase

theorem Paper.Main.fig_s3_temporal  :
    Paper.Statements.fig_s3_temporal :=
  Paper.Proofs.fig_s3_temporal (Paper.Main.lem_s3_lift.item_s3_lift_acyclic) (Paper.Main.lem_s3_lift.path_step_1) (Paper.Main.lem_s3_lift.path_step_2) (Paper.Main.def_s3_temporal.segment) (Paper.Main.def_s3_temporal.joins) (Paper.Main.def_s3_temporal.refs_linkage) (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.fig_s3_tokens  :
    Paper.Statements.fig_s3_tokens :=
  Paper.Proofs.fig_s3_tokens

theorem Paper.Main.fig_s3_window  :
    Paper.Statements.fig_s3_window :=
  Paper.Proofs.fig_s3_window

theorem Paper.Main.fig_separator_cut.Z  :
    Paper.Statements.fig_separator_cut.Z :=
  Paper.Proofs.fig_separator_cut.Z

theorem Paper.Main.fig_separator_cut.cut  :
    Paper.Statements.fig_separator_cut.cut :=
  Paper.Proofs.fig_separator_cut.cut (Paper.Main.fig_separator_cut.Z)

theorem Paper.Main.fig_separator_cut.leaving  :
    Paper.Statements.fig_separator_cut.leaving :=
  Paper.Proofs.fig_separator_cut.leaving (Paper.Main.fig_separator_cut.Z)

theorem Paper.Main.fig_separator_cut.minimal  :
    Paper.Statements.fig_separator_cut.minimal :=
  Paper.Proofs.fig_separator_cut.minimal

theorem Paper.Main.fig_separator_cut.separator  :
    Paper.Statements.fig_separator_cut.separator :=
  Paper.Proofs.fig_separator_cut.separator

theorem Paper.Main.fig_simple_row.example  :
    Paper.Statements.fig_simple_row.example :=
  Paper.Proofs.fig_simple_row.example

theorem Paper.Main.fig_simple_row.positive_end  :
    Paper.Statements.fig_simple_row.positive_end :=
  Paper.Proofs.fig_simple_row.positive_end (Paper.Main.lem_order_at_cut.step_ii_X)

theorem Paper.Main.fig_stage2_hole_web.misses  :
    Paper.Statements.fig_stage2_hole_web.misses :=
  Paper.Proofs.fig_stage2_hole_web.misses

theorem Paper.Main.fig_stage2_hole_web.order  :
    Paper.Statements.fig_stage2_hole_web.order :=
  Paper.Proofs.fig_stage2_hole_web.order

theorem Paper.Main.fig_stage2_hole_web.pieces  :
    Paper.Statements.fig_stage2_hole_web.pieces :=
  Paper.Proofs.fig_stage2_hole_web.pieces

theorem Paper.Main.fig_stage2_hole_web.sweeps  :
    Paper.Statements.fig_stage2_hole_web.sweeps :=
  Paper.Proofs.fig_stage2_hole_web.sweeps

theorem Paper.Main.fig_stage2_layout.window_bands  :
    Paper.Statements.fig_stage2_layout.window_bands :=
  Paper.Proofs.fig_stage2_layout.window_bands

theorem Paper.Main.fig_stage2_normal.caption  :
    Paper.Statements.fig_stage2_normal.caption :=
  Paper.Proofs.fig_stage2_normal.caption (Paper.Main.sec_stage2_base.arc_index) (Paper.Main.sec_stage2_base.f_well_defined)

theorem Paper.Main.fig_stage2_return.order  :
    Paper.Statements.fig_stage2_return.order :=
  Paper.Proofs.fig_stage2_return.order (Paper.Main.lem_ordered_middle.om_row) (Paper.Main.lem_ordered_middle.om_forward)

theorem Paper.Main.fig_stage2_slice.caption  :
    Paper.Statements.fig_stage2_slice.caption :=
  Paper.Proofs.fig_stage2_slice.caption (Paper.Main.sec_stage2_base.joining_arcs) (Paper.Main.eq_stage2_reserves.h_le_wp) (Paper.Main.eq_stage2_more.h_sub) (Paper.Main.sec_stage2_params.setting_values)

theorem Paper.Main.fig_stage2_spaced.caption_indices  :
    Paper.Statements.fig_stage2_spaced.caption_indices :=
  Paper.Proofs.fig_stage2_spaced.caption_indices

theorem Paper.Main.fig_stage2_spaced.caption_top  :
    Paper.Statements.fig_stage2_spaced.caption_top :=
  Paper.Proofs.fig_stage2_spaced.caption_top (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.concat_wd) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.fig_stage2_splice.caption_arc  :
    Paper.Statements.fig_stage2_splice.caption_arc :=
  Paper.Proofs.fig_stage2_splice.caption_arc (Paper.Main.lem_slice_or_cycle.step_arc_in_D0) (Paper.Main.sec_stage2_base.arc_index)

theorem Paper.Main.fig_stage2_splice.caption_sample  :
    Paper.Statements.fig_stage2_splice.caption_sample :=
  Paper.Proofs.fig_stage2_splice.caption_sample

theorem Paper.Main.fig_stage2_sweep.forward_type  :
    Paper.Statements.fig_stage2_sweep.forward_type :=
  Paper.Proofs.fig_stage2_sweep.forward_type

theorem Paper.Main.fig_strong_pattern_blocks  :
    Paper.Statements.fig_strong_pattern_blocks :=
  Paper.Proofs.fig_strong_pattern_blocks (Paper.Main.cor_strong_pattern.step_blocks) (Paper.Main.cor_strong_pattern.step_blocks_degrees)

theorem Paper.Main.fig_transition  :
    Paper.Statements.fig_transition :=
  Paper.Proofs.fig_transition (Paper.Main.sec_chains.line_order)

theorem Paper.Main.fig_trim  :
    Paper.Statements.fig_trim :=
  Paper.Proofs.fig_trim

theorem Paper.Main.fig_windowed  :
    Paper.Statements.fig_windowed :=
  Paper.Proofs.fig_windowed

theorem Paper.Main.item_s3_P1.id  :
    Paper.Statements.item_s3_P1.id :=
  Paper.Proofs.item_s3_P1.id

theorem Paper.Main.item_s3_P1.inv  :
    Paper.Statements.item_s3_P1.inv :=
  Paper.Proofs.item_s3_P1.inv

theorem Paper.Main.lem_anchored_grid (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) :
    Paper.Statements.lem_anchored_grid :=
  Paper.Proofs.lem_anchored_grid (Paper.Main.lem_anchored_grid.degrees) (Paper.Main.lem_anchored_grid.positive) (Paper.Main.lem_anchored_grid.C_ge_K) (Paper.Main.lem_anchored_grid.grid c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_ReedRST96_4_6)

theorem Paper.Main.lem_close_grid.step_P_avoid_returns  :
    Paper.Statements.lem_close_grid.step_P_avoid_returns :=
  Paper.Proofs.lem_close_grid.step_P_avoid_returns (Paper.Main.lem_close_grid.step_params)

theorem Paper.Main.lem_consecutive.source_false_case.reach  :
    Paper.Statements.lem_consecutive.source_false_case.reach :=
  Paper.Proofs.lem_consecutive.source_false_case.reach (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends)

theorem Paper.Main.lem_consecutive.source_false_case  :
    Paper.Statements.lem_consecutive.source_false_case :=
  Paper.Proofs.lem_consecutive.source_false_case (Paper.Main.lem_consecutive.source_false_case.reach)

theorem Paper.Main.lem_consecutive.source_false_exists  :
    Paper.Statements.lem_consecutive.source_false_exists :=
  Paper.Proofs.lem_consecutive.source_false_exists (Paper.Main.lem_consecutive.source_false_case)

theorem Paper.Main.lem_prep_closed.carriers (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_prep_closed.carriers :=
  Paper.Proofs.lem_prep_closed.carriers (Paper.Main.lem_prep_cycles) (Paper.Main.lem_prep_closed.step_5) (Paper.Main.lem_prep_closed.step_6) (Paper.Main.lem_prep_closed.step_10 c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.lem_prep_closed.step_11) (Paper.Main.lem_prep_closed.step_12) (Paper.Main.lem_prep_closed.step_13) (Paper.Main.lem_prep_closed.step_14)

theorem Paper.Main.lem_prep_open_system.carriers (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.lem_prep_open_system.carriers :=
  Paper.Proofs.lem_prep_open_system.carriers (Paper.Main.lem_prep_open_system.step_1) (Paper.Main.lem_prep_open_system.step_2) (Paper.Main.lem_prep_open_system.step_7 c_Schrijver03_thm_9_1) (Paper.Main.lem_prep_open_system.step_8)

theorem Paper.Main.obs_full_linkage.unique  :
    Paper.Statements.obs_full_linkage.unique :=
  Paper.Proofs.obs_full_linkage.unique (Paper.Main.obs_full_linkage) (Paper.Main.sec_prelim_digraphs.linkage_distinct_ends)

theorem Paper.Main.par_jrst_correctness.exponent  :
    Paper.Statements.par_jrst_correctness.exponent :=
  Paper.Proofs.par_jrst_correctness.exponent

theorem Paper.Main.par_jrst_correctness.general_fail  :
    Paper.Statements.par_jrst_correctness.general_fail :=
  Paper.Proofs.par_jrst_correctness.general_fail (Paper.Main.fig_jrst_example.decomp) (Paper.Main.fig_jrst_example.no_numbering) (Paper.Main.sec_prelim_digraphs.reach_self)

theorem Paper.Main.par_jrst_correctness.numbering_exists (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) :
    Paper.Statements.par_jrst_correctness.numbering_exists :=
  Paper.Proofs.par_jrst_correctness.numbering_exists (Paper.Main.sec_prelim_textbook.strong_component_order c_BangJensenG02_sec_1_5)

theorem Paper.Main.par_jrst_correctness.not_from_nice (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) :
    Paper.Statements.par_jrst_correctness.not_from_nice :=
  Paper.Proofs.par_jrst_correctness.not_from_nice (Paper.Main.fig_jrst_example.decomp) (Paper.Main.fig_jrst_example.nice) (Paper.Main.fig_jrst_example.no_numbering) (Paper.Main.par_jrst_correctness.numbering_exists c_BangJensenG02_sec_1_5)

theorem Paper.Main.par_jrst_correctness.predecomp_insufficient  :
    Paper.Statements.par_jrst_correctness.predecomp_insufficient :=
  Paper.Proofs.par_jrst_correctness.predecomp_insufficient (Paper.Main.fig_jrst_example.decomp) (Paper.Main.fig_jrst_example.nice) (Paper.Main.fig_jrst_example.no_numbering)

theorem Paper.Main.par_jrst_correctness.sc_normal_iff_component  :
    Paper.Statements.par_jrst_correctness.sc_normal_iff_component :=
  Paper.Proofs.par_jrst_correctness.sc_normal_iff_component (Paper.Main.sec_prelim_digraphs.reach_iff_walk) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.par_jrst_correctness.step_B_disjoint  :
    Paper.Statements.par_jrst_correctness.step_B_disjoint :=
  Paper.Proofs.par_jrst_correctness.step_B_disjoint

theorem Paper.Main.par_jrst_correctness.step_B_component  :
    Paper.Statements.par_jrst_correctness.step_B_component :=
  Paper.Proofs.par_jrst_correctness.step_B_component (Paper.Main.par_jrst_correctness.step_B_disjoint) (Paper.Main.sec_prelim_digraphs.reach_iff_walk) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.par_jrst_correctness.step_cover  :
    Paper.Statements.par_jrst_correctness.step_cover :=
  Paper.Proofs.par_jrst_correctness.step_cover (Paper.Main.sec_prelim_digraphs.reach_self) (Paper.Main.sec_prelim_digraphs.reach_iff_walk) (Paper.Main.sec_prelim_digraphs.concat_wd) (Paper.Main.par_jrst_correctness.step_B_disjoint)

theorem Paper.Main.par_jrst_correctness.step_later_iterations  :
    Paper.Statements.par_jrst_correctness.step_later_iterations :=
  Paper.Proofs.par_jrst_correctness.step_later_iterations (Paper.Main.par_jrst_correctness.step_cover) (Paper.Main.sec_prelim_digraphs.reach_self) (Paper.Main.sec_prelim_digraphs.reach_iff_walk) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.par_jrst_correctness.refinement_is_decomp  :
    Paper.Statements.par_jrst_correctness.refinement_is_decomp :=
  Paper.Proofs.par_jrst_correctness.refinement_is_decomp (Paper.Main.par_jrst_correctness.sc_normal_iff_component) (Paper.Main.par_jrst_correctness.step_B_disjoint) (Paper.Main.par_jrst_correctness.step_B_component) (Paper.Main.par_jrst_correctness.step_later_iterations) (Paper.Main.par_jrst_correctness.step_cover) (Paper.Main.sec_prelim_digraphs.reach_self) (Paper.Main.sec_prelim_digraphs.reach_iff_walk) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.par_jrst_correctness.step_theta_y  :
    Paper.Statements.par_jrst_correctness.step_theta_y :=
  Paper.Proofs.par_jrst_correctness.step_theta_y (Paper.Main.par_jrst_correctness.step_cover)

theorem Paper.Main.par_jrst_correctness.width_test_property  :
    Paper.Statements.par_jrst_correctness.width_test_property :=
  Paper.Proofs.par_jrst_correctness.width_test_property (Paper.Main.par_jrst_correctness.refinement_is_decomp) (Paper.Main.par_jrst_correctness.step_theta_y) (Paper.Main.par_jrst_correctness.step_B_component) (Paper.Main.par_jrst_correctness.step_later_iterations) (Paper.Main.par_jrst_correctness.step_B_disjoint) (Paper.Main.sec_prelim_digraphs.reach_self)

theorem Paper.Main.sec_algorithms.clms_havens  :
    Paper.Statements.sec_algorithms.clms_havens :=
  Paper.Proofs.sec_algorithms.clms_havens (Paper.Main.sec_prelim_digraphs.reach_iff_walk)

theorem Paper.Main.prop_clms_width_test (c_CLMS22_thm_2_19 : Paper.Cited.CLMS22_thm_2_19) :
    Paper.Statements.prop_clms_width_test :=
  Paper.Proofs.prop_clms_width_test c_CLMS22_thm_2_19 (Paper.Main.sec_algorithms.clms_havens) (Paper.Main.rem_clms.arboreal_iff) (Paper.Main.rem_clms.width_eq)

theorem Paper.Main.prop_dtw_bidirected.jrst_dtw  :
    Paper.Statements.prop_dtw_bidirected.jrst_dtw :=
  Paper.Proofs.prop_dtw_bidirected.jrst_dtw (Paper.Main.def_dtw.wd) (Paper.Main.sec_prelim_digraphs.reach_iff_walk) (Paper.Main.sec_prelim_digraphs.reach_self)

theorem Paper.Main.prop_dtw_bidirected.empty  :
    Paper.Statements.prop_dtw_bidirected.empty :=
  Paper.Proofs.prop_dtw_bidirected.empty

theorem Paper.Main.prop_dtw_bidirected (c_Johnson2001_2_1 : Paper.Cited.Johnson2001_2_1) :
    Paper.Statements.prop_dtw_bidirected :=
  Paper.Proofs.prop_dtw_bidirected c_Johnson2001_2_1 (Paper.Main.prop_dtw_bidirected.jrst_dtw) (Paper.Main.prop_dtw_bidirected.empty)

theorem Paper.Main.prop_rst_lower.simplify_tw  :
    Paper.Statements.prop_rst_lower.simplify_tw :=
  Paper.Proofs.prop_rst_lower.simplify_tw

theorem Paper.Main.prop_rst_lower.simplify_minor  :
    Paper.Statements.prop_rst_lower.simplify_minor :=
  Paper.Proofs.prop_rst_lower.simplify_minor

theorem Paper.Main.prop_rst_lower.extend_range.arith  :
    Paper.Statements.prop_rst_lower.extend_range.arith :=
  Paper.Proofs.prop_rst_lower.extend_range.arith

theorem Paper.Main.prop_rst_lower.extend_range.K2_tw  :
    Paper.Statements.prop_rst_lower.extend_range.K2_tw :=
  Paper.Proofs.prop_rst_lower.extend_range.K2_tw

theorem Paper.Main.sec_prelim_grid.minor_card  :
    Paper.Statements.sec_prelim_grid.minor_card :=
  Paper.Proofs.sec_prelim_grid.minor_card

theorem Paper.Main.prop_rst_lower.extend_range.K2_no_grid  :
    Paper.Statements.prop_rst_lower.extend_range.K2_no_grid :=
  Paper.Proofs.prop_rst_lower.extend_range.K2_no_grid (Paper.Main.sec_prelim_grid.minor_card)

theorem Paper.Main.prop_rst_lower.extend_range  :
    Paper.Statements.prop_rst_lower.extend_range :=
  Paper.Proofs.prop_rst_lower.extend_range (Paper.Main.prop_rst_lower.extend_range.arith) (Paper.Main.prop_rst_lower.extend_range.K2_tw) (Paper.Main.prop_rst_lower.extend_range.K2_no_grid)

theorem Paper.Main.prop_rst_lower.exists_small_const  :
    Paper.Statements.prop_rst_lower.exists_small_const :=
  Paper.Proofs.prop_rst_lower.exists_small_const

theorem Paper.Main.prop_rst_lower (c_RST94_sec_1 : Paper.Cited.RST94_sec_1) :
    Paper.Statements.prop_rst_lower :=
  Paper.Proofs.prop_rst_lower c_RST94_sec_1 (Paper.Main.prop_rst_lower.simplify_tw) (Paper.Main.prop_rst_lower.simplify_minor) (Paper.Main.prop_rst_lower.extend_range) (Paper.Main.prop_rst_lower.exists_small_const)

theorem Paper.Main.prop_grid_lower_bound.step_sub  :
    Paper.Statements.prop_grid_lower_bound.step_sub :=
  Paper.Proofs.prop_grid_lower_bound.step_sub

theorem Paper.Main.prop_grid_lower_bound.step_contract  :
    Paper.Statements.prop_grid_lower_bound.step_contract :=
  Paper.Proofs.prop_grid_lower_bound.step_contract

theorem Paper.Main.sec_prelim_grid.subgraph_is_minor  :
    Paper.Statements.sec_prelim_grid.subgraph_is_minor :=
  Paper.Proofs.sec_prelim_grid.subgraph_is_minor

theorem Paper.Main.prop_grid_lower_bound.step_iso  :
    Paper.Statements.prop_grid_lower_bound.step_iso :=
  Paper.Proofs.prop_grid_lower_bound.step_iso (Paper.Main.sec_prelim_grid.subgraph_is_minor)

theorem Paper.Main.sec_prelim_grid.minor_trans  :
    Paper.Statements.sec_prelim_grid.minor_trans :=
  Paper.Proofs.sec_prelim_grid.minor_trans

theorem Paper.Main.prop_grid_lower_bound.step_underlying_minor  :
    Paper.Statements.prop_grid_lower_bound.step_underlying_minor :=
  Paper.Proofs.prop_grid_lower_bound.step_underlying_minor (Paper.Main.prop_grid_lower_bound.step_sub) (Paper.Main.prop_grid_lower_bound.step_contract) (Paper.Main.prop_grid_lower_bound.step_iso) (Paper.Main.sec_prelim_grid.subgraph_is_minor) (Paper.Main.sec_prelim_grid.minor_trans)

theorem Paper.Main.prop_grid_lower_bound.step_grid_in_Gk  :
    Paper.Statements.prop_grid_lower_bound.step_grid_in_Gk :=
  Paper.Proofs.prop_grid_lower_bound.step_grid_in_Gk

theorem Paper.Main.prop_grid_lower_bound.step_not_minor  :
    Paper.Statements.prop_grid_lower_bound.step_not_minor :=
  Paper.Proofs.prop_grid_lower_bound.step_not_minor (Paper.Main.prop_grid_lower_bound.step_underlying_minor) (Paper.Main.prop_grid_lower_bound.step_grid_in_Gk) (Paper.Main.sec_prelim_grid.subgraph_is_minor) (Paper.Main.sec_prelim_grid.minor_trans)

theorem Paper.Main.prop_grid_lower_bound (c_Johnson2001_2_1 : Paper.Cited.Johnson2001_2_1) (c_RST94_sec_1 : Paper.Cited.RST94_sec_1) :
    Paper.Statements.prop_grid_lower_bound :=
  Paper.Proofs.prop_grid_lower_bound (Paper.Main.prop_rst_lower c_RST94_sec_1) (Paper.Main.prop_dtw_bidirected c_Johnson2001_2_1) (Paper.Main.prop_grid_lower_bound.step_not_minor)

theorem Paper.Main.prop_haven_dtw (c_Johnson2001_3_1 : Paper.Cited.Johnson2001_3_1) :
    Paper.Statements.prop_haven_dtw :=
  Paper.Proofs.prop_haven_dtw c_Johnson2001_3_1 (Paper.Main.sec_main_patterns.decomp_compat)

theorem Paper.Main.prop_jrst_linkage.step_problem_inclusion  :
    Paper.Statements.prop_jrst_linkage.step_problem_inclusion :=
  Paper.Proofs.prop_jrst_linkage.step_problem_inclusion

theorem Paper.Main.prop_jrst_linkage.step_nonempty  :
    Paper.Statements.prop_jrst_linkage.step_nonempty :=
  Paper.Proofs.prop_jrst_linkage.step_nonempty

theorem Paper.Main.prop_jrst_linkage.step_no_haven (c_Johnson2001_3_1 : Paper.Cited.Johnson2001_3_1) :
    Paper.Statements.prop_jrst_linkage.step_no_haven :=
  Paper.Proofs.prop_jrst_linkage.step_no_haven (Paper.Main.prop_haven_dtw c_Johnson2001_3_1) (Paper.Main.def_dtw.wd)

theorem Paper.Main.prop_jrst_linkage.step_width  :
    Paper.Statements.prop_jrst_linkage.step_width :=
  Paper.Proofs.prop_jrst_linkage.step_width

theorem Paper.Main.prop_jrst_linkage.step_exponent  :
    Paper.Statements.prop_jrst_linkage.step_exponent :=
  Paper.Proofs.prop_jrst_linkage.step_exponent

theorem Paper.Main.prop_jrst_linkage.step_jrst_bound  :
    Paper.Statements.prop_jrst_linkage.step_jrst_bound :=
  Paper.Proofs.prop_jrst_linkage.step_jrst_bound

theorem Paper.Main.prop_jrst_linkage (c_CLMS22_thm_2_19 : Paper.Cited.CLMS22_thm_2_19) (c_Johnson2001_3_1 : Paper.Cited.Johnson2001_3_1) (c_Johnson2001_4_8 : Paper.Cited.Johnson2001_4_8) :
    Paper.Statements.prop_jrst_linkage :=
  Paper.Proofs.prop_jrst_linkage c_Johnson2001_4_8 (Paper.Main.prop_clms_width_test c_CLMS22_thm_2_19) (Paper.Main.prop_jrst_linkage.step_problem_inclusion) (Paper.Main.prop_jrst_linkage.step_nonempty) (Paper.Main.prop_jrst_linkage.step_no_haven c_Johnson2001_3_1) (Paper.Main.prop_jrst_linkage.step_width) (Paper.Main.prop_jrst_linkage.step_exponent) (Paper.Main.sec_main_patterns.decomp_compat) (Paper.Main.prop_jrst_linkage.step_jrst_bound) (Paper.Main.par_jrst_correctness.width_test_property)

theorem Paper.Main.rem_clms.dtw_eq  :
    Paper.Statements.rem_clms.dtw_eq :=
  Paper.Proofs.rem_clms.dtw_eq (Paper.Main.def_dtw.wd) (Paper.Main.rem_clms.arboreal_iff) (Paper.Main.rem_clms.width_eq)

theorem Paper.Main.thm_long_cycle_algorithm.step_dtw_Dprime (c_Johnson2001_3_1 : Paper.Cited.Johnson2001_3_1) :
    Paper.Statements.thm_long_cycle_algorithm.step_dtw_Dprime :=
  Paper.Proofs.thm_long_cycle_algorithm.step_dtw_Dprime (Paper.Main.prop_haven_dtw c_Johnson2001_3_1)

theorem Paper.Main.thm_long_cycle_algorithm.step_minor_of_subgraph  :
    Paper.Statements.thm_long_cycle_algorithm.step_minor_of_subgraph :=
  Paper.Proofs.thm_long_cycle_algorithm.step_minor_of_subgraph

theorem Paper.Main.thm_long_cycle_algorithm.step_grid_cycles  :
    Paper.Statements.thm_long_cycle_algorithm.step_grid_cycles :=
  Paper.Proofs.thm_long_cycle_algorithm.step_grid_cycles (Paper.Main.sec_prelim_grid.Gk) (Paper.Main.sec_prelim_grid.vertices_distinct)

theorem Paper.Main.thm_long_cycle_algorithm.step_b_pos  :
    Paper.Statements.thm_long_cycle_algorithm.step_b_pos :=
  Paper.Proofs.thm_long_cycle_algorithm.step_b_pos (Paper.Main.lem_pk_degree)

theorem Paper.Main.thm_long_cycle_algorithm.step_haven_branch (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Johnson2001_3_1 : Paper.Cited.Johnson2001_3_1) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_long_cycle_algorithm.step_haven_branch :=
  Paper.Proofs.thm_long_cycle_algorithm.step_haven_branch (Paper.Main.thm_long_cycle_algorithm.step_dtw_Dprime c_Johnson2001_3_1) (Paper.Main.sec_main.grid_main_p c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_RW12_lem_4_2 c_ReedRST96_4_6 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.thm_long_cycle_algorithm.step_minor_of_subgraph) (Paper.Main.lem_butterfly_cycles) (Paper.Main.thm_long_cycle_algorithm.step_grid_cycles) (Paper.Main.thm_long_cycle_algorithm.step_b_pos)

theorem Paper.Main.thm_long_cycle_algorithm.step_ends_distinct  :
    Paper.Statements.thm_long_cycle_algorithm.step_ends_distinct :=
  Paper.Proofs.thm_long_cycle_algorithm.step_ends_distinct

theorem Paper.Main.thm_long_cycle_algorithm.step_yes_correct  :
    Paper.Statements.thm_long_cycle_algorithm.step_yes_correct :=
  Paper.Proofs.thm_long_cycle_algorithm.step_yes_correct (Paper.Main.thm_long_cycle_algorithm.step_ends_distinct) (Paper.Main.sec_prelim_digraphs.concat_wd)

theorem Paper.Main.thm_long_cycle_algorithm.step_no_correct  :
    Paper.Statements.thm_long_cycle_algorithm.step_no_correct :=
  Paper.Proofs.thm_long_cycle_algorithm.step_no_correct (Paper.Main.sec_prelim_digraphs.cycle_segment) (Paper.Main.sec_prelim_digraphs.cycle_subgraph)

theorem Paper.Main.thm_long_cycle_algorithm.step_Dprime_verts  :
    Paper.Statements.thm_long_cycle_algorithm.step_Dprime_verts :=
  Paper.Proofs.thm_long_cycle_algorithm.step_Dprime_verts

theorem Paper.Main.thm_long_cycle_algorithm.step_decomp_width  :
    Paper.Statements.thm_long_cycle_algorithm.step_decomp_width :=
  Paper.Proofs.thm_long_cycle_algorithm.step_decomp_width

theorem Paper.Main.thm_long_cycle_algorithm.step_decision_correct (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Johnson2001_3_1 : Paper.Cited.Johnson2001_3_1) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_long_cycle_algorithm.step_decision_correct :=
  Paper.Proofs.thm_long_cycle_algorithm.step_decision_correct (Paper.Main.thm_long_cycle_algorithm.step_haven_branch c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_Johnson2001_3_1 c_RW12_lem_4_2 c_ReedRST96_4_6 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.thm_long_cycle_algorithm.step_yes_correct) (Paper.Main.thm_long_cycle_algorithm.step_no_correct) (Paper.Main.thm_long_cycle_algorithm.step_Dprime_verts) (Paper.Main.thm_long_cycle_algorithm.step_decomp_width)

theorem Paper.Main.thm_long_cycle_algorithm.step_monotone  :
    Paper.Statements.thm_long_cycle_algorithm.step_monotone :=
  Paper.Proofs.thm_long_cycle_algorithm.step_monotone

theorem Paper.Main.thm_long_cycle_algorithm.step_minimal  :
    Paper.Statements.thm_long_cycle_algorithm.step_minimal :=
  Paper.Proofs.thm_long_cycle_algorithm.step_minimal (Paper.Main.thm_long_cycle_algorithm.step_monotone)

theorem Paper.Main.thm_long_cycle_algorithm.step_read_cycles  :
    Paper.Statements.thm_long_cycle_algorithm.step_read_cycles :=
  Paper.Proofs.thm_long_cycle_algorithm.step_read_cycles (Paper.Main.sec_prelim_digraphs.cycle_segment) (Paper.Main.sec_prelim_digraphs.cycle_subgraph)

theorem Paper.Main.thm_long_cycle_algorithm.step_poly_exponent  :
    Paper.Statements.thm_long_cycle_algorithm.step_poly_exponent :=
  Paper.Proofs.thm_long_cycle_algorithm.step_poly_exponent (Paper.Main.lem_pk_degree)

theorem Paper.Main.thm_long_cycle_algorithm.step_enum_count  :
    Paper.Statements.thm_long_cycle_algorithm.step_enum_count :=
  Paper.Proofs.thm_long_cycle_algorithm.step_enum_count

theorem Paper.Main.thm_long_cycle_algorithm.step_cost_per_family  :
    Paper.Statements.thm_long_cycle_algorithm.step_cost_per_family :=
  Paper.Proofs.thm_long_cycle_algorithm.step_cost_per_family

theorem Paper.Main.thm_long_cycle_algorithm.step_decision_time  :
    Paper.Statements.thm_long_cycle_algorithm.step_decision_time :=
  Paper.Proofs.thm_long_cycle_algorithm.step_decision_time

theorem Paper.Main.thm_long_cycle_algorithm.step_calls  :
    Paper.Statements.thm_long_cycle_algorithm.step_calls :=
  Paper.Proofs.thm_long_cycle_algorithm.step_calls

theorem Paper.Main.thm_long_cycle_algorithm.step_total  :
    Paper.Statements.thm_long_cycle_algorithm.step_total :=
  Paper.Proofs.thm_long_cycle_algorithm.step_total

theorem Paper.Main.thm_long_cycle_algorithm (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_19 : Paper.Cited.CLMS22_thm_2_19) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Johnson2001_3_1 : Paper.Cited.Johnson2001_3_1) (c_Johnson2001_4_8 : Paper.Cited.Johnson2001_4_8) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_long_cycle_algorithm :=
  Paper.Proofs.thm_long_cycle_algorithm (Paper.Main.prop_clms_width_test c_CLMS22_thm_2_19) (Paper.Main.prop_jrst_linkage c_CLMS22_thm_2_19 c_Johnson2001_3_1 c_Johnson2001_4_8) (Paper.Main.thm_long_cycle_algorithm.step_decision_correct c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_Johnson2001_3_1 c_RW12_lem_4_2 c_ReedRST96_4_6 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.thm_long_cycle_algorithm.step_minimal) (Paper.Main.thm_long_cycle_algorithm.step_read_cycles) (Paper.Main.thm_long_cycle_algorithm.step_poly_exponent) (Paper.Main.lem_pk_degree) (Paper.Main.thm_long_cycle_algorithm.step_b_pos) (Paper.Main.thm_long_cycle_algorithm.step_enum_count) (Paper.Main.thm_long_cycle_algorithm.step_cost_per_family) (Paper.Main.thm_long_cycle_algorithm.step_decision_time) (Paper.Main.thm_long_cycle_algorithm.step_calls) (Paper.Main.thm_long_cycle_algorithm.step_total)

theorem Paper.Main.sec_algorithms.cycle_packing_l2 (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_19 : Paper.Cited.CLMS22_thm_2_19) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Johnson2001_3_1 : Paper.Cited.Johnson2001_3_1) (c_Johnson2001_4_8 : Paper.Cited.Johnson2001_4_8) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_algorithms.cycle_packing_l2 :=
  Paper.Proofs.sec_algorithms.cycle_packing_l2 (Paper.Main.thm_long_cycle_algorithm c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_19 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_Johnson2001_3_1 c_Johnson2001_4_8 c_RW12_lem_4_2 c_ReedRST96_4_6 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1)

theorem Paper.Main.sec_algorithms.haven_gives_grid (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Johnson2001_3_1 : Paper.Cited.Johnson2001_3_1) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_algorithms.haven_gives_grid :=
  Paper.Proofs.sec_algorithms.haven_gives_grid (Paper.Main.prop_haven_dtw c_Johnson2001_3_1) (Paper.Main.sec_main.grid_main_p c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_RW12_lem_4_2 c_ReedRST96_4_6 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1)

theorem Paper.Main.sec_algorithms.nonempty_components_required  :
    Paper.Statements.sec_algorithms.nonempty_components_required :=
  Paper.Proofs.sec_algorithms.nonempty_components_required (Paper.Main.def_dtw.wd) (Paper.Main.sec_prelim_digraphs.reach_self)

theorem Paper.Main.sec_anchor.anchored_iff_linkages  :
    Paper.Statements.sec_anchor.anchored_iff_linkages :=
  Paper.Proofs.sec_anchor.anchored_iff_linkages (Paper.Main.sec_prelim_digraphs.linkage_card)

theorem Paper.Main.sec_anchor.heads_tails_distinct  :
    Paper.Statements.sec_anchor.heads_tails_distinct :=
  Paper.Proofs.sec_anchor.heads_tails_distinct

theorem Paper.Main.sec_chains.shared_remark  :
    Paper.Statements.sec_chains.shared_remark :=
  Paper.Proofs.sec_chains.shared_remark

theorem Paper.Main.sec_chains_levels.kst_remark  :
    Paper.Statements.sec_chains_levels.kst_remark :=
  Paper.Proofs.sec_chains_levels.kst_remark (Paper.Main.lem_levels.step_claim)

theorem Paper.Main.sec_geo.gdl_applies_cogeodesic (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_geo.gdl_applies_cogeodesic :=
  Paper.Proofs.sec_geo.gdl_applies_cogeodesic (Paper.Main.thm_gdl c_BangJensenG02_prop_1_4_3 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1) (Paper.Main.lem_shortest.i)

theorem Paper.Main.sec_geo_tight.subpaths_shortest  :
    Paper.Statements.sec_geo_tight.subpaths_shortest :=
  Paper.Proofs.sec_geo_tight.subpaths_shortest (Paper.Main.lem_shortest.prefix_suffix_eq) (Paper.Main.sec_prelim_digraphs.subpath_wd)

theorem Paper.Main.sec_intro.bramble_from_grid (c_CLNS26_sec_1_grid_bramble : Paper.Cited.CLNS26_sec_1_grid_bramble) :
    Paper.Statements.sec_intro.bramble_from_grid :=
  Paper.Proofs.sec_intro.bramble_from_grid c_CLNS26_sec_1_grid_bramble

theorem Paper.Main.sec_intro.long_cycle_width  :
    Paper.Statements.sec_intro.long_cycle_width :=
  Paper.Proofs.sec_intro.long_cycle_width (Paper.Main.lem_pk_degree) (Paper.Main.thm_long_cycle_algorithm.step_poly_exponent)

theorem Paper.Main.thm_grid_main.step_deg  :
    Paper.Statements.thm_grid_main.step_deg :=
  Paper.Proofs.thm_grid_main.step_deg (Paper.Main.lem_pk_degree)

theorem Paper.Main.thm_grid_main (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_grid_main :=
  Paper.Proofs.thm_grid_main (Paper.Main.thm_grid_main.step_deg) (Paper.Main.thm_grid_main.step_good_path c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_RW12_lem_4_2 c_Schrijver03_thm_9_1) (Paper.Main.thm_grid_main.step_cycle c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_HKMM26a_lem_8_4 c_RW12_lem_4_2 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.thm_grid_main.step_grid c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_ReedRST96_4_6)

theorem Paper.Main.sec_intro.poly_dgt (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_intro.poly_dgt :=
  Paper.Proofs.sec_intro.poly_dgt (Paper.Main.thm_grid_main c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_RW12_lem_4_2 c_ReedRST96_4_6 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1)

theorem Paper.Main.sec_intro.webs_questions.obs61  :
    Paper.Statements.sec_intro.webs_questions.obs61 :=
  Paper.Proofs.sec_intro.webs_questions.obs61

theorem Paper.Main.sec_intro.webs_questions.grid_web_minimal  :
    Paper.Statements.sec_intro.webs_questions.grid_web_minimal :=
  Paper.Proofs.sec_intro.webs_questions.grid_web_minimal (Paper.Main.sec_intro.webs_questions.obs61)

theorem Paper.Main.sec_intro.webs_questions.obs26 (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_intro.webs_questions.obs26 :=
  Paper.Proofs.sec_intro.webs_questions.obs26 (Paper.Main.prop_menger c_Schrijver03_thm_9_1) (Paper.Main.obs_walk_path) (Paper.Main.lem_chain_of_cuts.step_1c_one_per_row)

theorem Paper.Main.sec_intro.webs_questions.grid_web_weakly_minimal (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_intro.webs_questions.grid_web_weakly_minimal :=
  Paper.Proofs.sec_intro.webs_questions.grid_web_weakly_minimal (Paper.Main.sec_intro.webs_questions.grid_web_minimal) (Paper.Main.sec_intro.webs_questions.obs26 c_Schrijver03_thm_9_1)

theorem Paper.Main.sec_intro.webs_questions.q62 (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_HKMM26b_sec_6_remark : Paper.Cited.HKMM26b_sec_6_remark) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_intro.webs_questions.q62 :=
  Paper.Proofs.sec_intro.webs_questions.q62 (Paper.Main.sec_intro.poly_dgt c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_RW12_lem_4_2 c_ReedRST96_4_6 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) c_HKMM26b_sec_6_remark

theorem Paper.Main.sec_intro.webs_questions.q64_remark (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_intro.webs_questions.q64_remark :=
  Paper.Proofs.sec_intro.webs_questions.q64_remark (Paper.Main.sec_intro.webs_questions.grid_web_minimal) (Paper.Main.sec_intro.webs_questions.obs26 c_Schrijver03_thm_9_1) (Paper.Main.sec_main_patterns.decomp_compat) (Paper.Main.sec_prelim_digraphs.reach_self)

theorem Paper.Main.sec_intro.webs_questions.q64 (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_intro.webs_questions.q64 :=
  Paper.Proofs.sec_intro.webs_questions.q64 (Paper.Main.sec_intro.poly_dgt c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_RW12_lem_4_2 c_ReedRST96_4_6 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.sec_intro.webs_questions.q64_remark c_Schrijver03_thm_9_1)

theorem Paper.Main.sec_intro.younger_answers_q10_1 (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_intro.younger_answers_q10_1 :=
  Paper.Proofs.sec_intro.younger_answers_q10_1 (Paper.Main.cor_younger c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_RW12_lem_4_2 c_ReedRST96_4_6 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.lem_pk_degree) (Paper.Main.sec_main_younger.tau_well_defined)

theorem Paper.Main.sec_intro_stages.formal_defs  :
    Paper.Statements.sec_intro_stages.formal_defs :=
  Paper.Proofs.sec_intro_stages.formal_defs (Paper.Main.obs_wl_basic.i)

theorem Paper.Main.sec_intro_stages.good_routable  :
    Paper.Statements.sec_intro_stages.good_routable :=
  Paper.Proofs.sec_intro_stages.good_routable

theorem Paper.Main.sec_main.closing_thresholds_met (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_main.closing_thresholds_met :=
  Paper.Proofs.sec_main.closing_thresholds_met (Paper.Main.thm_grid_main.step_thresholds c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_RW12_lem_4_2 c_Schrijver03_thm_9_1)

theorem Paper.Main.sec_main.p_is_stage1_bound  :
    Paper.Statements.sec_main.p_is_stage1_bound :=
  Paper.Proofs.sec_main.p_is_stage1_bound

theorem Paper.Main.sec_main_patterns.hits_iff  :
    Paper.Statements.sec_main_patterns.hits_iff :=
  Paper.Proofs.sec_main_patterns.hits_iff

theorem Paper.Main.sec_main_patterns.ep_polynomial (c_AKKW16_lem_4_2_bound : Paper.Cited.AKKW16_lem_4_2_bound) (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_main_patterns.ep_polynomial :=
  Paper.Proofs.sec_main_patterns.ep_polynomial (Paper.Main.cor_strong_pattern c_AKKW16_lem_4_2_bound c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_RW12_lem_4_2 c_ReedRST96_4_6 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.sec_main_patterns.hits_iff)

theorem Paper.Main.sec_main_younger.c2_model_iff_cycle  :
    Paper.Statements.sec_main_younger.c2_model_iff_cycle :=
  Paper.Proofs.sec_main_younger.c2_model_iff_cycle (Paper.Main.lem_butterfly_cycles) (Paper.Main.sec_prelim_digraphs.cycle_outdeg) (Paper.Main.sec_prelim_digraphs.cycle_subgraph)

theorem Paper.Main.sec_main_younger.akkw_c2_weaker (c_AKKW16_lem_4_2_bound : Paper.Cited.AKKW16_lem_4_2_bound) :
    Paper.Statements.sec_main_younger.akkw_c2_weaker :=
  Paper.Proofs.sec_main_younger.akkw_c2_weaker (Paper.Main.prop_akkw c_AKKW16_lem_4_2_bound) (Paper.Main.sec_main_younger.c2_model_iff_cycle) (Paper.Main.def_nu_tau.nu_well_defined) (Paper.Main.sec_main_younger.tau_well_defined) (Paper.Main.sec_prelim_digraphs.reach_self)

theorem Paper.Main.sec_main_younger.nu_le_tau.step_meets  :
    Paper.Statements.sec_main_younger.nu_le_tau.step_meets :=
  Paper.Proofs.sec_main_younger.nu_le_tau.step_meets

theorem Paper.Main.sec_main_younger.nu_le_tau  :
    Paper.Statements.sec_main_younger.nu_le_tau :=
  Paper.Proofs.sec_main_younger.nu_le_tau (Paper.Main.def_nu_tau.nu_well_defined) (Paper.Main.sec_main_younger.tau_well_defined) (Paper.Main.sec_main_younger.nu_le_tau.step_meets)

theorem Paper.Main.sec_prelim_digraphs.cycle_length  :
    Paper.Statements.sec_prelim_digraphs.cycle_length :=
  Paper.Proofs.sec_prelim_digraphs.cycle_length

theorem Paper.Main.sec_prelim_digraphs.inter_is_subgraph  :
    Paper.Statements.sec_prelim_digraphs.inter_is_subgraph :=
  Paper.Proofs.sec_prelim_digraphs.inter_is_subgraph

theorem Paper.Main.sec_prelim_digraphs.meet_iff_inter  :
    Paper.Statements.sec_prelim_digraphs.meet_iff_inter :=
  Paper.Proofs.sec_prelim_digraphs.meet_iff_inter

theorem Paper.Main.sec_prelim_digraphs.nonincr_iff_rev  :
    Paper.Statements.sec_prelim_digraphs.nonincr_iff_rev :=
  Paper.Proofs.sec_prelim_digraphs.nonincr_iff_rev

theorem Paper.Main.sec_prelim_digraphs.separator_contains_inter  :
    Paper.Statements.sec_prelim_digraphs.separator_contains_inter :=
  Paper.Proofs.sec_prelim_digraphs.separator_contains_inter (Paper.Main.sec_prelim_digraphs.trivial_path)

theorem Paper.Main.sec_prelim_digraphs.suffix_eq_prefix_rev  :
    Paper.Statements.sec_prelim_digraphs.suffix_eq_prefix_rev :=
  Paper.Proofs.sec_prelim_digraphs.suffix_eq_prefix_rev (Paper.Main.sec_prelim_digraphs.rev_path)

theorem Paper.Main.sec_prelim_digraphs.union_arcs  :
    Paper.Statements.sec_prelim_digraphs.union_arcs :=
  Paper.Proofs.sec_prelim_digraphs.union_arcs

theorem Paper.Main.sec_prelim_grid.path_order  :
    Paper.Statements.sec_prelim_grid.path_order :=
  Paper.Proofs.sec_prelim_grid.path_order (Paper.Main.sec_prelim_grid.vertices_distinct)

theorem Paper.Main.sec_prelim_textbook.linearity_expectation  :
    Paper.Statements.sec_prelim_textbook.linearity_expectation :=
  Paper.Proofs.sec_prelim_textbook.linearity_expectation

theorem Paper.Main.sec_prelim_textbook.union_bound  :
    Paper.Statements.sec_prelim_textbook.union_bound :=
  Paper.Proofs.sec_prelim_textbook.union_bound

theorem Paper.Main.sec_prelim_wl.cluster_count  :
    Paper.Statements.sec_prelim_wl.cluster_count :=
  Paper.Proofs.sec_prelim_wl.cluster_count

theorem Paper.Main.sec_prelim_wl.linked_not_self_wl  :
    Paper.Statements.sec_prelim_wl.linked_not_self_wl :=
  Paper.Proofs.sec_prelim_wl.linked_not_self_wl (Paper.Main.obs_full_linkage)

theorem Paper.Main.sec_prep.carriers_remark (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.sec_prep.carriers_remark :=
  Paper.Proofs.sec_prep.carriers_remark (Paper.Main.thm_pair_preparation.step_2 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Diestel17_prop_5_2_2 c_Schrijver03_thm_9_1) (Paper.Main.lem_prep_conn c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3) (Paper.Main.lem_prep_open_system.carriers c_Schrijver03_thm_9_1) (Paper.Main.lem_prep_closed.carriers c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_Schrijver03_thm_9_1)

theorem Paper.Main.sec_prep.node_system_examples  :
    Paper.Statements.sec_prep.node_system_examples :=
  Paper.Proofs.sec_prep.node_system_examples (Paper.Main.sec_prelim_digraphs.path_subgraph) (Paper.Main.sec_prelim_digraphs.cycle_subgraph) (Paper.Main.sec_prelim_digraphs.subpath_wd) (Paper.Main.sec_prelim_digraphs.cycle_segment)

theorem Paper.Main.sec_s3_growth.bounds_polynomial  :
    Paper.Statements.sec_s3_growth.bounds_polynomial :=
  Paper.Proofs.sec_s3_growth.bounds_polynomial

theorem Paper.Main.sec_s3_pairing.inverse_not_realized  :
    Paper.Statements.sec_s3_pairing.inverse_not_realized :=
  Paper.Proofs.sec_s3_pairing.inverse_not_realized

theorem Paper.Main.sec_s3_pairing.pattern_example  :
    Paper.Statements.sec_s3_pairing.pattern_example :=
  Paper.Proofs.sec_s3_pairing.pattern_example

theorem Paper.Main.sec_s3_prep.rrst_meets  :
    Paper.Statements.sec_s3_prep.rrst_meets :=
  Paper.Proofs.sec_s3_prep.rrst_meets

theorem Paper.Main.sec_s3_proper.long_pair_restatement  :
    Paper.Statements.sec_s3_proper.long_pair_restatement :=
  Paper.Proofs.sec_s3_proper.long_pair_restatement (Paper.Main.def_s3_oneshift_refs.local_order)

theorem Paper.Main.sec_stage2_base.part_normal_form  :
    Paper.Statements.sec_stage2_base.part_normal_form :=
  Paper.Proofs.sec_stage2_base.part_normal_form (Paper.Main.obs_wl_basic.ii)

theorem Paper.Main.sec_stage2_cuts.gamma_sub  :
    Paper.Statements.sec_stage2_cuts.gamma_sub :=
  Paper.Proofs.sec_stage2_cuts.gamma_sub (Paper.Main.eq_stage2_rows)

theorem Paper.Main.sec_stage2_params.roles_window  :
    Paper.Statements.sec_stage2_params.roles_window :=
  Paper.Proofs.sec_stage2_params.roles_window

theorem Paper.Main.sec_stage2_params.thresholds_poly  :
    Paper.Statements.sec_stage2_params.thresholds_poly :=
  Paper.Proofs.sec_stage2_params.thresholds_poly (Paper.Main.sec_stage2_check.polynomial_positive)

theorem Paper.Main.sec_time.intro_summary  :
    Paper.Statements.sec_time.intro_summary :=
  Paper.Proofs.sec_time.intro_summary (Paper.Main.lem_order_at_cut.i) (Paper.Main.lem_order_at_cut.ii) (Paper.Main.lem_order_at_cut.iii) (Paper.Main.sec_time_cuts.cut_closed)

theorem Paper.Main.sec_time_cuts.arcs_bipartite  :
    Paper.Statements.sec_time_cuts.arcs_bipartite :=
  Paper.Proofs.sec_time_cuts.arcs_bipartite

theorem Paper.Main.sec_time_cuts.flow_residual  :
    Paper.Statements.sec_time_cuts.flow_residual :=
  Paper.Proofs.sec_time_cuts.flow_residual (Paper.Main.sec_time_cuts.arcs_bipartite)

theorem Paper.Main.sec_time_cuts.kk15_lemma_2_15 (c_KawarabayashiK15_lem_2_15 : Paper.Cited.KawarabayashiK15_lem_2_15) :
    Paper.Statements.sec_time_cuts.kk15_lemma_2_15 :=
  Paper.Proofs.sec_time_cuts.kk15_lemma_2_15 c_KawarabayashiK15_lem_2_15

theorem Paper.Main.sec_time_cuts.no_loops  :
    Paper.Statements.sec_time_cuts.no_loops :=
  Paper.Proofs.sec_time_cuts.no_loops (Paper.Main.sec_time_cuts.arcs_bipartite)

theorem Paper.Main.sec_time_cuts.row_flow  :
    Paper.Statements.sec_time_cuts.row_flow :=
  Paper.Proofs.sec_time_cuts.row_flow

theorem Paper.Main.sec_time_minimal.rerouting_may_change  :
    Paper.Statements.sec_time_minimal.rerouting_may_change :=
  Paper.Proofs.sec_time_minimal.rerouting_may_change

theorem Paper.Main.thm_closing.sizes  :
    Paper.Statements.thm_closing.sizes :=
  Paper.Proofs.thm_closing.sizes (Paper.Main.rem_closing_size)

theorem Paper.Main.thm_intro_stage1.step_O_bound  :
    Paper.Statements.thm_intro_stage1.step_O_bound :=
  Paper.Proofs.thm_intro_stage1.step_O_bound

theorem Paper.Main.thm_intro_stage1 (c_AlonSpencer08_cor_5_1_2 : Paper.Cited.AlonSpencer08_cor_5_1_2) (c_BangJensenG02_prop_1_4_3 : Paper.Cited.BangJensenG02_prop_1_4_3) (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_BoydVandenberghe04_sec_5_2_3 : Paper.Cited.BoydVandenberghe04_sec_5_2_3) (c_CLMS22_thm_2_17 : Paper.Cited.CLMS22_thm_2_17) (c_CLMS22_thm_2_23 : Paper.Cited.CLMS22_thm_2_23) (c_Diestel17_prop_5_2_2 : Paper.Cited.Diestel17_prop_5_2_2) (c_Diestel17_thm_1_4_3 : Paper.Cited.Diestel17_thm_1_4_3) (c_RW12_lem_4_2 : Paper.Cited.RW12_lem_4_2) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_intro_stage1 :=
  Paper.Proofs.thm_intro_stage1 (Paper.Main.thm_stage1 c_AlonSpencer08_cor_5_1_2 c_BangJensenG02_prop_1_4_3 c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_BoydVandenberghe04_sec_5_2_3 c_CLMS22_thm_2_17 c_CLMS22_thm_2_23 c_Diestel17_prop_5_2_2 c_Diestel17_thm_1_4_3 c_RW12_lem_4_2 c_Schrijver03_thm_9_1) (Paper.Main.thm_intro_stage1.step_O_bound)

theorem Paper.Main.thm_intro_stage2 (c_BangJensenG02_sec_1_5 : Paper.Cited.BangJensenG02_sec_1_5) (c_BangJensenG02_thm_8_4_1 : Paper.Cited.BangJensenG02_thm_8_4_1) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_Schrijver03_cor_9_12a : Paper.Cited.Schrijver03_cor_9_12a) (c_Schrijver03_thm_9_1 : Paper.Cited.Schrijver03_thm_9_1) :
    Paper.Statements.thm_intro_stage2 :=
  Paper.Proofs.thm_intro_stage2 (Paper.Main.thm_closing.good c_BangJensenG02_sec_1_5 c_BangJensenG02_thm_8_4_1 c_HKMM26a_lem_8_4 c_Schrijver03_cor_9_12a c_Schrijver03_thm_9_1) (Paper.Main.thm_closing.sizes)

theorem Paper.Main.thm_intro_stage3 (c_ErdosSzekeres35_eq_8 : Paper.Cited.ErdosSzekeres35_eq_8) (c_HKMM26a_lem_8_4 : Paper.Cited.HKMM26a_lem_8_4) (c_ReedRST96_4_6 : Paper.Cited.ReedRST96_4_6) :
    Paper.Statements.thm_intro_stage3 :=
  Paper.Proofs.thm_intro_stage3 (Paper.Main.thm_stage3 c_ErdosSzekeres35_eq_8 c_HKMM26a_lem_8_4 c_ReedRST96_4_6) (Paper.Main.thm_stage3.degrees)

theorem Paper.Main.thm_long_cycle_algorithm.step_remark_direct  :
    Paper.Statements.thm_long_cycle_algorithm.step_remark_direct :=
  Paper.Proofs.thm_long_cycle_algorithm.step_remark_direct (Paper.Main.par_jrst_correctness.width_test_property)

theorem Paper.Main.thm_stage1.tP_wd  :
    Paper.Statements.thm_stage1.tP_wd :=
  Paper.Proofs.thm_stage1.tP_wd (Paper.Main.thm_stage1.kH_count)
