import Paper.Statements.Density
import Paper.Checks.Density
import Paper.Checks.DensityGrid
import Paper.Checks.DensitySteps
import Paper.Checks.DensityCor
import Paper.Checks.DensityForward

/-!
# Checks for Section 6 (`sec:density`): the witnesses fit the statements

For every statement `X` of `Paper.Statements.Density` with hypotheses, the example below applies `X`
to the instance of the theorem `Paper.Checks.X_hyps` (with `.` replaced by `_`) and its hypotheses,
in the order of the statement. This checks mechanically that the conjunction of `X_hyps` is exactly
the list of the hypotheses of `X` (up to definitional unfolding), so that `X_hyps` is a non-vacuity
witness for `X`. Statements whose only hypotheses are types and instances
(`thm_density.e_mono_subadd`, the instance claims of `fig:residual-clock`) need no witness.
-/

namespace Paper.Checks

open Paper.Defs Paper.Statements

/-! ### Parameters -/

example (hX : eq_dense_params.closed_forms) : True := by
  obtain ⟨w0, L, δ, h1, h2, h3⟩ := eq_dense_params_closed_forms_hyps
  exact (fun _ => trivial) (hX w0 L δ h1 h2 h3)
example (hX : sec_density.a_integer) : True := by
  obtain ⟨w0, L, δ, h1, h2, h3⟩ := sec_density_a_integer_hyps
  exact (fun _ => trivial) (hX w0 L δ h1 h2 h3)
example (hX : sec_density.params_pos_int) : True := by
  obtain ⟨w0, L, δ, h1, h2, h3⟩ := sec_density_params_pos_int_hyps
  exact (fun _ => trivial) (hX w0 L δ h1 h2 h3)
example (hX : sec_density.params_poly) : True := by
  obtain ⟨w0, L, δ, h1, h2, h3⟩ := sec_density_params_poly_hyps
  exact (fun _ => trivial) (hX w0 L δ h1 h2 h3)
example (hX : sec_density.eps_le_delta) : True := by
  obtain ⟨w0, L, δ, h1, h2, h3⟩ := sec_density_eps_le_delta_hyps
  exact (fun _ => trivial) (hX w0 L δ h1 h2 h3)
example (hX : sec_density.eps_le_rho) : True := by
  obtain ⟨w0, L, δ, h1, h2, h3⟩ := sec_density_eps_le_rho_hyps
  exact (fun _ => trivial) (hX w0 L δ h1 h2 h3)
example (hX : sec_density.K_eps_nu) : True := by
  obtain ⟨w0, L, δ, h1, h2, h3⟩ := sec_density_K_eps_nu_hyps
  exact (fun _ => trivial) (hX w0 L δ h1 h2 h3)
example (hX : eq_nstar) : True := by
  obtain ⟨w0, L, δ, h1, h2, h3⟩ := eq_nstar_hyps
  exact (fun _ => trivial) (hX w0 L δ h1 h2 h3)
example (hX : sec_density.params_at_facts) : True := by
  obtain ⟨w0, L, δ, h1, h2, h3⟩ := sec_density_params_at_facts_hyps
  exact (fun _ => trivial) (hX w0 L δ h1 h2 h3)

/-! ### `rem:dense-D` -/

example (hX : item_dense_superset.named_paths) : True := by
  obtain ⟨F, G, p, w, a, b, X, X', h1, h2, h3, h4⟩ := item_dense_superset_named_paths_hyps
  exact (fun _ => trivial) (hX ℕ F G p w a b X X' h1 h2 h3 h4)
example (hX : item_dense_superset.D1_D2) : True := by
  obtain ⟨F, G, p, w, a, b, X, X', h1, h2, h3, h4, h5⟩ := item_dense_superset_D1_D2_hyps
  exact (fun _ => trivial) (hX ℕ F G p w a b X X' h1 h2 h3 h4 h5)
example (hX : item_dense_superset.D3) : True := by
  obtain ⟨F, G, p, w, a, b, Y, Y', h1, h2, h3, h4, h5⟩ := item_dense_superset_D3_hyps
  exact (fun _ => trivial) (hX ℕ F G p w a b Y Y' h1 h2 h3 h4 h5)
example (hX : item_dense_superset) : True := by
  obtain ⟨F, G, p, w, a, b, X, X', Y, Y', h1, h2, h3, h4, h5, h6, h7, h8⟩ := item_dense_superset_hyps
  exact (fun _ => trivial) (hX ℕ F G p w a b X X' Y Y' h1 h2 h3 h4 h5 h6 h7 h8)
example (hX : item_dense_superset.sub) : True := by
  obtain ⟨D, T, T', C, p, w, a, b, h1, h2, h3, h4, h5⟩ := item_dense_superset_sub_hyps
  exact (fun _ => trivial) (hX ℕ D T T' C p w a b h1 h2 h3 h4 h5)
example (hX : item_dense_extension) : True := by
  obtain ⟨F, G, G', p, w, a, b, X, Y, φ, ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    item_dense_extension_hyps
  exact (fun _ => trivial) (hX ℕ F G G' p w a b X Y φ ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
example (hX : item_dense_ends) : True := by
  obtain ⟨F, G, p, w, a, b, X, h1, h2, h3, h4⟩ := item_dense_ends_hyps
  exact (fun _ => trivial) (hX ℕ F G p w a b X h1 h2 h3 h4)
example (hX : item_dense_ends.ne) : True := by
  obtain ⟨F, p, w, a, b, c, c', h1, h2, h3⟩ := item_dense_ends_ne_hyps
  exact (fun _ => trivial) (hX ℕ F p w a b c c' h1 h2 h3)
example (hX : item_dense_ends.precedes) : True := by
  obtain ⟨F, G, p, w, a, b, X, P, c, c', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    item_dense_ends_precedes_hyps
  exact (fun _ => trivial) (hX ℕ F G p w a b X P c c' h1 h2 h3 h4 h5 h6 h7 h8 h9)
example (hX : item_dense_ends.disjoint) : True := by
  obtain ⟨G, P, c, c', h1, h2⟩ := item_dense_ends_disjoint_hyps
  exact (fun _ => trivial) (hX ℕ G P c c' h1 h2)

/-! ### `thm:density` and the steps of its proof -/

example (hX : thm_density) : True := by
  obtain ⟨w0, L, δ, ξ, D, T, C, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := thm_density_hyps
  exact (fun _ => trivial) (hX w0 L δ ξ h1 h2 h3 h4 _ D T C t h5 h6 h7 h8 h9 h10 h11)
example (hX : thm_density.d_bound) : True := by
  obtain ⟨w0, L, δ, ξ, D, T, C, t, h1⟩ := thm_density_d_bound_hyps
  exact (fun _ => trivial) (hX w0 L δ ξ _ D T C t h1)
example (hX : thm_density.slot_bounds) : True := by
  obtain ⟨w0, L, δ, ξ, D, T, C, t, τp, τ, h1, h2⟩ := thm_density_slot_bounds_hyps
  exact (fun _ => trivial) (hX w0 L δ ξ _ D T C t h1 τp τ h2)
example (hX : thm_density.slots_remaining) : True := by
  obtain ⟨w0, L, δ, ξ, D, T, C, t, Kn, τ, i, h1, h2, h3, h4, h5, h6⟩ :=
    thm_density_slots_remaining_hyps
  exact (fun _ => trivial) (hX w0 L δ ξ _ D T C t h1 Kn h2 τ i h3 h4 h5 h6)
example (hX : thm_density.slots_exist) : True := by
  obtain ⟨w0, L, δ, ξ, D, T, C, t, Kn, h1, h2⟩ := thm_density_slots_exist_hyps
  exact (fun _ => trivial) (hX w0 L δ ξ _ D T C t h1 Kn h2)
example (hX : thm_density.slot_sum) : True := by
  obtain ⟨S, h1⟩ := thm_density_slot_sum_hyps; exact (fun _ => trivial) (hX _ S h1)
example (hX : thm_density.retained) : True := by
  obtain ⟨S, h1⟩ := thm_density_retained_hyps; exact (fun _ => trivial) (hX _ S h1)
example (hX : thm_density.sublevel) : True := by
  obtain ⟨S, j, h1, h2⟩ := thm_density_sublevel_hyps; exact (fun _ => trivial) (hX _ S h1 j h2)
example (hX : thm_density.orientation_bounds) : True := by
  obtain ⟨S, h1⟩ := thm_density_orientation_bounds_hyps; exact (fun _ => trivial) (hX _ S h1)
example (hX : thm_density.O1) : True := by
  obtain ⟨S, i, j, x, h1, h2, h3, h4⟩ := thm_density_O1_hyps
  exact (fun _ => trivial) (hX _ S h1 i j h2 h3 x h4)
example (hX : thm_density.O2) : True := by
  obtain ⟨S, h1⟩ := thm_density_O2_hyps; exact (fun _ => trivial) (hX _ S h1)
example (hX : thm_density.O3) : True := by
  obtain ⟨S, fwd, F, p, h1, h2, h3, h4⟩ := thm_density_O3_hyps
  exact (fun _ => trivial) (hX _ S h1 fwd F p h2 h3 h4)
example (hX : thm_density.weight_sum) : True := by
  obtain ⟨S, h1⟩ := thm_density_weight_sum_hyps; exact (fun _ => trivial) (hX _ S h1)
example (hX : thm_density.breaks_block) : True := by
  obtain ⟨ρ, m, K, h1, h2⟩ := thm_density_breaks_block_hyps
  exact (fun _ => trivial) (hX ρ m K h1 h2)
example (hX : thm_density.breaks) : True := by
  obtain ⟨S, h1⟩ := thm_density_breaks_hyps; exact (fun _ => trivial) (hX _ S h1)
example (hX : thm_density.ranges) : True := by
  obtain ⟨ρ, m, K, h1, h2⟩ := thm_density_ranges_hyps
  exact (fun _ => trivial) (hX ρ m K h1 h2)
example (hX : thm_density.piece_subpath) : True := by
  obtain ⟨S, fwd, xΛ, h1, h2⟩ := thm_density_piece_subpath_hyps
  exact (fun _ => trivial) (hX _ S h1 fwd xΛ h2)
example (hX : eq_dens_piece) : True := by
  obtain ⟨S, fwd, xΛ, h1, h2⟩ := eq_dens_piece_hyps
  exact (fun _ => trivial) (hX _ S h1 fwd xΛ h2)
example (hX : thm_density.pieces_web) : True := by
  obtain ⟨S, h1⟩ := thm_density_pieces_web_hyps; exact (fun _ => trivial) (hX _ S h1)
example (hX : thm_density.cover_chains) : True := by
  obtain ⟨D, W, w0, k, Ycal, y, ν, ord, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    thm_density_cover_chains_hyps
  exact (fun _ => trivial) (hX ℕ D W w0 k Ycal y ν ord h1 h2 h3 h4 h5 h6 h7 h8 h9)
example (hX : thm_density.uncovered) : True := by
  obtain ⟨D, W, w0, k, Ycal, y, ν, rB, ord, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    thm_density_uncovered_hyps
  exact (fun _ => trivial) (hX ℕ D W w0 k Ycal y ν rB ord h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
example (hX : eq_dens_cover) : True := by
  obtain ⟨S, fwd, pc, Ycal, y, ord, i, h1, h2, h3, h4, h5, h6⟩ := eq_dens_cover_hyps
  exact (fun _ => trivial) (hX _ S h1 fwd pc Ycal y ord i h2 h3 h4 h5 h6)
example (hX : thm_density.forward_count) : True := by
  obtain ⟨S, ord, h1, h2⟩ := thm_density_forward_count_hyps
  exact (fun _ => trivial) (hX _ S h1 ord h2)
example (hX : thm_density.cauchy_schwarz) : True := by
  obtain ⟨S, ord, h1, h2, h3⟩ := thm_density_cauchy_schwarz_hyps
  exact (fun _ => trivial) (hX _ S h1 ord h2 h3)
example (hX : thm_density.alpha) : True := by
  obtain ⟨S, ord, h1, h2⟩ := thm_density_alpha_hyps
  exact (fun _ => trivial) (hX _ S h1 ord h2)
example (hX : thm_density.score_sum) : True := by
  obtain ⟨S, ord, h1, h2⟩ := thm_density_score_sum_hyps
  exact (fun _ => trivial) (hX _ S h1 ord h2)
example (hX : thm_density.range_count) : True := by
  obtain ⟨S, h1⟩ := thm_density_range_count_hyps; exact (fun _ => trivial) (hX _ S h1)
example (hX : thm_density.chosen_mean) : True := by
  obtain ⟨S, ord, chosen, h1, h2, h3, h4⟩ := thm_density_chosen_mean_hyps
  exact (fun _ => trivial) (hX _ S h1 ord h2 h3 chosen h4)
example (hX : thm_density.second_uncovered) : True := by
  obtain ⟨S, chosen, ord2, i, h1, h2, h3, h4, h5⟩ := thm_density_second_uncovered_hyps
  exact (fun _ => trivial) (hX _ S h1 chosen h2 h3 ord2 h4 i h5)
example (hX : thm_density.slot_alpha_bound) : True := by
  obtain ⟨S, ord, chosen, ord2, i, h1, h2, h3, h4, h5⟩ := thm_density_slot_alpha_bound_hyps
  exact (fun _ => trivial) (hX _ S h1 ord h2 chosen h3 ord2 h4 i h5)
example (hX : thm_density.second_sum) : True := by
  obtain ⟨S, ord, chosen, ord2, h1, h2, h3, h4, h5⟩ := thm_density_second_sum_hyps
  exact (fun _ => trivial) (hX _ S h1 ord h2 h3 chosen h4 ord2 h5)
example (hX : thm_density.y_ge_h1) : True := by
  obtain ⟨S, h1⟩ := thm_density_y_ge_h1_hyps; exact (fun _ => trivial) (hX _ S h1)
example (hX : thm_density.sigma_ge) : True := by
  obtain ⟨S, ord, h1, h2⟩ := thm_density_sigma_ge_hyps
  exact (fun _ => trivial) (hX _ S h1 ord h2)
/-- Both branches of `thm_density.sigma_ge` have satisfiable hypotheses: the first one on the
transposed instance (`∑_i f_i ≥ 5L`), the second one on the grid instance (`∑_i f_i < 5L`). -/
example (hX : thm_density.sigma_ge) : True := by
  obtain ⟨S, ord, h1, h2, h3⟩ := thm_density_sigma_ge_forward_hyps
  exact (fun _ => trivial) ((hX _ S h1 ord h2).1 h3)
example (hX : thm_density.sigma_ge) : True := by
  obtain ⟨S, ord, chosen, ord2, h1, h2, h3, h4, h5⟩ := thm_density_second_sum_hyps
  exact (fun _ => trivial) ((hX _ S h1 ord h2).2 h3 chosen h4 ord2 h5)
/-- The forward covering of the transposed instance satisfies the hypotheses of `thm_density.M_s`. -/
example (hX : thm_density.M_s) : True := by
  obtain ⟨S, fwd, Ycal, y, ord, h1, h2, h3⟩ := covering_forward_ge_hyps
  exact (fun _ => trivial) (hX _ S h1 fwd Ycal y ord h2 h3)
example (hX : thm_density.replace) : True := by
  obtain ⟨S, fwd, Ycal, y, ord, h1, h2⟩ := thm_density_replace_hyps
  exact (fun _ => trivial) (hX _ S h1 fwd Ycal y ord h2)
example (hX : thm_density.M_s) : True := by
  obtain ⟨S, fwd, Ycal, y, ord, h1, h2, h3⟩ := thm_density_M_s_hyps
  exact (fun _ => trivial) (hX _ S h1 fwd Ycal y ord h2 h3)
example (hX : thm_density.levels_hyp) : True := by
  obtain ⟨S, fwd, Ycal, y, ord, h1, h2, h3⟩ := thm_density_levels_hyp_hyps
  exact (fun _ => trivial) (hX _ S h1 fwd Ycal y ord h2 h3)
example (hX : thm_density.path) : True := by
  obtain ⟨S, fwd, Ycal, y, ord, h1, h2, h3⟩ := thm_density_path_hyps
  exact (fun _ => trivial) (hX _ S h1 fwd Ycal y ord h2 h3)
example (hX : thm_density.windows_span) : True := by
  obtain ⟨S, fwd, Ch, s, U, h1, h2⟩ := thm_density_windows_span_hyps
  exact (fun _ => trivial) (hX _ S h1 fwd Ch s U h2)
example (hX : thm_density.D1) : True := by
  obtain ⟨S, fwd, Ch, s, U, h1, h2⟩ := thm_density_D1_hyps
  exact (fun _ => trivial) (hX _ S h1 fwd Ch s U h2)
example (hX : thm_density.D2) : True := by
  obtain ⟨S, fwd, Ch, s, U, h1, h2⟩ := thm_density_D2_hyps
  exact (fun _ => trivial) (hX _ S h1 fwd Ch s U h2)
example (hX : thm_density.D3) : True := by
  obtain ⟨S, fwd, Ch, s, U, h1, h2⟩ := thm_density_D3_hyps
  exact (fun _ => trivial) (hX _ S h1 fwd Ch s U h2)

/-! ### `cor:timed-dense` and the steps of its proof -/

example (hX : cor_timed_dense) : True := by
  obtain ⟨w0, L, δ, D, Q, R, T, C, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    cor_timed_dense_hyps
  exact (fun _ => trivial) (hX w0 L δ h1 h2 h3 _ D Q R T C c h4 h5 h6 h7 h8 h9 h10)
example (hX : cor_timed_dense.linkages) : True := by
  obtain ⟨D, Q, R, T, C, h1, h2, h3⟩ := cor_timed_dense_linkages_hyps
  exact (fun _ => trivial) (hX ℕ D Q R T C h1 h2 h3)
example (hX : cor_timed_dense.time_def) : True := by
  obtain ⟨D, Q, R, M, Ω, h1, h2⟩ := cor_timed_dense_time_def_hyps
  exact (fun _ => trivial) (hX ℕ D Q R M Ω h1 h2)
example (hX : cor_timed_dense.prefix_suffix) : True := by
  obtain ⟨D, Q, R, c, M, Ω, h1, h2, h3⟩ := cor_timed_dense_prefix_suffix_hyps
  exact (fun _ => trivial) (hX ℕ D Q R c M Ω h1 h2 h3)
example (hX : cor_timed_dense.subpaths) : True := by
  obtain ⟨D, Q, R, T, C, c, M, Ω, h1, h2, h3, h4, h5⟩ := cor_timed_dense_subpaths_hyps
  exact (fun _ => trivial) (hX ℕ D Q R T C c M Ω h1 h2 h3 h4 h5)
example (hX : cor_timed_dense.G1_G3) : True := by
  obtain ⟨D, Q, R, T, C, c, M, Ω, h1, h2, h3, h4, h5⟩ := cor_timed_dense_G1_G3_hyps
  exact (fun _ => trivial) (hX ℕ D Q R T C c M Ω h1 h2 h3 h4 h5)
example (hX : cor_timed_dense.row_arc_raises) : True := by
  obtain ⟨D, Q, R, T, M, Ω, h1, h2, h3, h4, P, hP, e, he, hne⟩ :=
    cor_timed_dense_row_arc_raises_hyps
  exact (fun _ => trivial) (hX ℕ D Q R T M Ω h1 h2 h3 h4 P hP e he hne)
example (hX : cor_timed_dense.constant_segment) : True := by
  obtain ⟨D, Q, R, T, C, M, Ω, h1, h2, h3, h4, h5, P, hP, σ, hσ, hc⟩ :=
    cor_timed_dense_constant_segment_hyps
  exact (fun _ => trivial) (hX ℕ D Q R T C M Ω h1 h2 h3 h4 h5 P hP σ hσ hc)
example (hX : cor_timed_dense.Pi_le_r) : True := by
  obtain ⟨D, Q, R, T, C, M, Ω, h1, h2, h3, h4, h5⟩ := cor_timed_dense_Pi_le_r_hyps
  exact (fun _ => trivial) (hX ℕ D Q R T C M Ω h1 h2 h3 h4 h5)
example (hX : cor_timed_dense.G4) : True := by
  obtain ⟨w0, L, δ, R, T, C, c, h1, h2, h3, h4, h5, h6⟩ := cor_timed_dense_G4_hyps
  exact (fun _ => trivial) (hX w0 L δ h1 h2 h3 ℕ R T C c h4 h5 h6)
example (hX : cor_timed_dense.G2) : True := by
  obtain ⟨w0, L, δ, T, C, t, c, h1, h2, h3, h4, h5, h6⟩ := cor_timed_dense_G2_hyps
  exact (fun _ => trivial) (hX w0 L δ h1 h2 h3 ℕ T C t c h4 h5 h6)
example (hX : fig_residual_clock.raise_only_if_X) : True := by
  obtain ⟨D, Q, R, M, Ω, h1, h2, h3, e, he, hlt⟩ := fig_residual_clock_raise_only_if_X_hyps
  exact (fun _ => trivial) (hX ℕ D Q R M Ω h1 h2 h3 e he hlt)
example (hX : fig_residual_clock.raised_head_hit) : True := by
  obtain ⟨D, Q, R, M, Ω, h1, h2, h3, e, he, hlt⟩ := fig_residual_clock_raised_head_hit_hyps
  exact (fun _ => trivial) (hX ℕ D Q R M Ω h1 h2 h3 e he hlt)

/-! ### `obs:dens-rows`, `cor:acyclic` and the steps of its proof -/

example (hX : obs_dens_rows) : True := by
  obtain ⟨D, T, C, T', n, h1, h2, h3, h4, h5⟩ := obs_dens_rows_hyps
  exact (fun _ => trivial) (hX ℕ D T C T' n h1 h2 h3 h4 h5)
example (hX : cor_acyclic) : True := by
  obtain ⟨w0, L, δ, D, T, C, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := cor_acyclic_hyps
  exact (fun _ => trivial) (hX w0 L δ h1 h2 h3 _ D T C h4 h5 h6 h7 h8 h9)
example (hX : cor_acyclic.rows) : True := by
  obtain ⟨w0, L, δ, D, T, C, T', n, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := cor_acyclic_rows_hyps
  exact (fun _ => trivial) (hX w0 L δ h1 h2 h3 _ D T C T' n h4 h5 h6 h7 h8 h9)
example (hX : cor_acyclic.time) : True := by
  obtain ⟨T, C, T', h1, h2⟩ := cor_acyclic_time_hyps
  exact (fun _ => trivial) (hX ℕ T C T' h1 h2)
example (hX : cor_acyclic.G1_G3) : True := by
  obtain ⟨D, T', C, t, h1, h2, h3⟩ := cor_acyclic_G1_G3_hyps
  exact (fun _ => trivial) (hX ℕ D T' C t h1 h2 h3)
example (hX : cor_acyclic.G4) : True := by
  obtain ⟨w0, L, δ, r, h, h1, h2, h3, h4, h5⟩ := cor_acyclic_G4_hyps
  exact (fun _ => trivial) (hX w0 L δ h1 h2 h3 r h h4 h5)
example (hX : cor_acyclic.G2) : True := by
  obtain ⟨D, T', C, t, ν, h1, h2, h3, h4⟩ := cor_acyclic_G2_hyps
  exact (fun _ => trivial) (hX ℕ D T' C t ν h1 h2 h3 h4)

/-! ### Statements added after the review -/

example (hX : item_dense_extension.inter) : True := by
  obtain ⟨F, p, w, a, b, Z, χ, h1, h2, h3⟩ := item_dense_extension_inter_hyps
  exact (fun _ => trivial) (hX ℕ F p w a b Z χ h1 h2 h3)
example (hX : thm_density.sublevel_nested) : True := by
  obtain ⟨S, i, j, x, h1, h2, h3, h4⟩ := thm_density_sublevel_nested_hyps
  exact (fun _ => trivial) (hX _ S h1 i j h2 h3 x h4)
example (hX : thm_density.windows_disjoint) : True := by
  obtain ⟨S, i, i', h1, h2, h3, h4⟩ := thm_density_windows_disjoint_hyps
  exact (fun _ => trivial) (hX _ S h1 i h2 i' h3 h4)
/-- Both parts of `thm_density.nested_diff_order` have satisfiable hypotheses. -/
example (hX : thm_density.nested_diff_order) : True := by
  obtain ⟨D, Q, X, X', h1, h2, h3, h4⟩ := thm_density_nested_diff_order_hyps
  exact (fun _ => trivial) ((hX ℕ D Q X X' h1 h2).1 h3 h4)
example (hX : thm_density.nested_diff_order) : True := by
  obtain ⟨D, Q, X, X', h1, h2, h3, h4⟩ := thm_density_nested_diff_order_suffix_hyps
  exact (fun _ => trivial) ((hX ℕ D Q X X' h1 h2).2 h3 h4)
example (hX : thm_density.O3_union) : True := by
  obtain ⟨S, h1⟩ := thm_density_O3_union_hyps; exact (fun _ => trivial) (hX _ S h1 true)
example (hX : thm_density.range_nobreak) : True := by
  obtain ⟨K, h1⟩ := thm_density_range_nobreak_hyps; exact (fun _ => trivial) (hX K h1)
example (hX : thm_density.slot_alpha_contrib) : True := by
  obtain ⟨S, ord, chosen, i, xΛ, h1, h2, h3, h4, h5, h6⟩ := thm_density_slot_alpha_contrib_hyps
  exact (fun _ => trivial) (hX _ S h1 ord h2 chosen h3 i h4 xΛ h5 h6)
example (hX : thm_density.slot_alpha_covered) : True := by
  obtain ⟨S, ord, chosen, ord2, i, h1, h2, h3, h4, h5⟩ := thm_density_slot_alpha_covered_hyps
  exact (fun _ => trivial) (hX _ S h1 ord h2 chosen h3 ord2 h4 i h5)
example (hX : thm_density.slot_alpha_uncovered) : True := by
  obtain ⟨S, ord, chosen, ord2, i, h1, h2, h3, h4, h5⟩ := thm_density_slot_alpha_uncovered_hyps
  exact (fun _ => trivial) (hX _ S h1 ord h2 chosen h3 ord2 h4 i h5)
example (hX : thm_density.gap_windows) : True := by
  obtain ⟨S, fwd, Ch, s, U, i, h1, h2, h3⟩ := thm_density_gap_windows_hyps
  exact (fun _ => trivial) (hX _ S h1 fwd Ch s U h2 i h3)
example (hX : thm_density.D1_inputs) : True := by
  obtain ⟨S, fwd, Ch, s, U, h1, h2⟩ := thm_density_D1_inputs_hyps
  exact (fun _ => trivial) (hX _ S h1 fwd Ch s U h2)
example (hX : thm_density.D3_pieces) : True := by
  obtain ⟨S, fwd, Ch, s, U, h1, h2⟩ := thm_density_D3_pieces_hyps
  exact (fun _ => trivial) (hX _ S h1 fwd Ch s U h2)
example (hX : thm_density.D3_meet) : True := by
  obtain ⟨S, fwd, Ch, s, U, h1, h2⟩ := thm_density_D3_meet_hyps
  exact (fun _ => trivial) (hX _ S h1 fwd Ch s U h2)
example (hX : thm_density.D3_others_miss) : True := by
  obtain ⟨S, fwd, Ch, s, U, h1, h2⟩ := thm_density_D3_others_miss_hyps
  exact (fun _ => trivial) (hX _ S h1 fwd Ch s U h2)
example (hX : thm_density.D3_count) : True := by
  obtain ⟨S, h1⟩ := thm_density_D3_count_hyps; exact (fun _ => trivial) (hX _ S h1 true)
example (hX : obs_dens_rows.mean) : True := by
  obtain ⟨D, T, C, T', n, h1, h2, h3, h4, h5⟩ := obs_dens_rows_mean_hyps
  exact (fun _ => trivial) (hX ℕ D T C T' n h1 h2 h3 h4 h5)
example (hX : thm_density.chosen_top_mean) : True := by
  obtain ⟨S, ord, chosen, h1, h2, h3, h4⟩ := thm_density_chosen_top_mean_hyps
  exact (fun _ => trivial) (hX _ S h1 ord h2 h3 chosen h4)

end Paper.Checks
