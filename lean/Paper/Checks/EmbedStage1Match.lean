import Paper.Checks.Stage1ImagePath
import Paper.Checks.Stage1Gdl

/-!
# Matching the witnesses of Sections 10 and 11 with the statements

Each `example` below applies a statement of `Paper.Statements.Embed`, `Paper.Statements.Stage1` or
`Paper.Cited.RW12` (taken as a hypothesis `h`) to the instance of the corresponding witness
`Paper.Checks.<name>_hyps`. That these applications typecheck shows that each witness supplies exactly
the hypotheses of its statement, instance arguments included. The examples add no declaration.
-/

namespace Paper.Checks

open Paper.Defs Paper.Statements


example (h : lem_subcubic) : True := by
  obtain ⟨H, ⟨α⟩⟩ := lem_subcubic_hyps; have := h ℕ H α; trivial
example (h : lem_subcubic.no_loops_parallel) : True := by
  obtain ⟨H, ⟨α⟩⟩ := lem_subcubic_no_loops_parallel_hyps; have := h ℕ H α; trivial
example (h : lem_subcubic.degree) : True := by
  obtain ⟨H, ⟨α⟩⟩ := lem_subcubic_degree_hyps; have := h ℕ H α; trivial
example (h : lem_subcubic.counts) : True := by
  obtain ⟨H, ⟨α⟩⟩ := lem_subcubic_counts_hyps; have := h ℕ H α; trivial
example (h : lem_subcubic.step_sv) : True := by
  obtain ⟨H, v, hv⟩ := lem_subcubic_step_sv_hyps; have := h ℕ H v hv; trivial
example (h : lem_subcubic.step_handshake) : True := by
  obtain ⟨H, -⟩ := lem_subcubic_step_handshake_hyps; have := h ℕ H; trivial
example (h : prop_indep_transversal) : True := by
  obtain ⟨U, i1, i2, Γ, inst, r, c, t, ht, h1, h2⟩ := prop_indep_transversal_hyps; have := h U Γ r c t ht h1 h2; trivial
example (h : Paper.Cited.RW12_lem_4_2) : True := by
  obtain ⟨U, i1, i2, Γ, inst, r, c, t, ht, h1, h2⟩ := RW12_lem_4_2_hyps; have := h U Γ r c t ht h1 h2; trivial
example (h : cor_weight) : True := by
  obtain ⟨H, hH, α, n, d, hn, hd, D, N, hN, x, hx, R, hR, hm⟩ := cor_weight_hyps
  have := h ℕ H hH α n d hn hd ℕ D N hN x hx R hR hm; trivial
example (h : cor_weight.hat_path) : True := by
  obtain ⟨D, n, N, hN, i, j, R, h1, h2⟩ := cor_weight_hat_path_hyps
  have := h ℕ D n N hN i j R h1 h2; trivial
example (h : cor_weight.gamma_coloring) : True := by
  obtain ⟨E, R, d, h1⟩ := cor_weight_gamma_coloring_hyps
  have := h _ ℕ E R d h1; trivial
example (h : cor_weight.edge_count) : True := by
  obtain ⟨H, hH, α, d, hd, R, h1, h2⟩ := cor_weight_edge_count_hyps
  have := h ℕ H hH α d hd ℕ R h1 h2; trivial
example (h : cor_weight.transversal) : True := by
  obtain ⟨H, hH, α, d, hd, R, h1, h2⟩ := cor_weight_transversal_hyps
  have := h ℕ H hH α d hd ℕ R h1 h2; trivial
example (h : cor_weight.embed_disjoint) : True := by
  obtain ⟨H, α, n, d, D, N, hN, x, hx, R, hR, Rs, Q, h1, h2, h3⟩ := cor_weight_embed_disjoint_hyps
  have := h ℕ H α n d ℕ D N hN x hx R hR Rs Q h1 h2 h3; trivial
example (h : cor_weight.upsilon) : True := by
  obtain ⟨H, α, n, D, z, x, Q, h1, h2⟩ := cor_weight_upsilon_hyps
  have := h ℕ H α n ℕ D z x Q h1 h2; trivial
example (h : cor_weight.added_arc_paths) : True := by
  obtain ⟨H, α, n, D, z, x, Q, h1, h2⟩ := cor_weight_added_arc_paths_hyps
  have := h ℕ H α n ℕ D z x Q h1 h2; trivial
example (h : cor_weight.trim_props) : True := by
  obtain ⟨H, α, n, D, z, x, Q, h1, h2⟩ := cor_weight_trim_props_hyps
  have := h ℕ H α n ℕ D z x Q h1 h2; trivial
example (h : cor_weight.trim_expansion) : True := by
  obtain ⟨H, α, n, D, z, x, Q, h1, h2⟩ := cor_weight_trim_expansion_hyps
  have := h ℕ H α n ℕ D z x Q h1 h2; trivial
-- Stage 1
example (h : thm_main) : True := by
  obtain ⟨H, hH, w, ℓ, hw, hl, n, hd⟩ := thm_main_hyps
  have := h.1 ℕ H hH w ℓ hw hl _ (completeD n) hd; trivial
example (h : thm_stage1) : True := by
  obtain ⟨w, ℓ, hw, hl, n, hd⟩ := thm_stage1_hyps
  have := (h w ℓ hw hl).1 _ (completeD n) hd; trivial
example (h : sec_stage1_params.positivity) : True := by
  obtain ⟨k, w, ℓ, h1, h2, h3⟩ := sec_stage1_params_positivity_hyps; have := h k w ℓ h1 h2 h3; trivial
example (h : thm_core) : True := by
  obtain ⟨H, hH, w, ℓ, hw, hl, D, P, A, h1, h2, h3, h4⟩ := thm_core_hyps
  have := h ℕ H hH w ℓ hw hl ℕ D P A h1 h2 h3 h4; trivial
example (h : thm_core.part_core_1.injection) : True := by
  obtain ⟨H, hH, ⟨α⟩⟩ := thm_core_part_core_1_injection_hyps; have := h ℕ H hH α; trivial
example (h : thm_core.part_core_1.J_props) : True := by
  obtain ⟨H, α, n, x, hx⟩ := thm_core_part_core_1_J_props_hyps; have := h ℕ H α n x hx; trivial
example (h : thm_core.part_core_1.prep) : True := by
  obtain ⟨H, hH, w, ℓ, hw, hl, D, P, A, ⟨h1, h2, h3, h4⟩, α, x, hx⟩ := thm_core_part_core_1_prep_hyps
  have := h ℕ H hH w ℓ hw hl ℕ D P A h1 h2 h3 h4 α x hx; trivial
example (h : thm_core.part_core_2.image_subgraph) : True := by
  obtain ⟨D, A, n, g, N, J, C, h1, h2, F, hF⟩ := thm_core_part_core_2_image_subgraph_hyps
  have := h ℕ D A n g N J C h1 h2 F hF; trivial
example (h : thm_core.part_core_2.fact_a) : True := by
  obtain ⟨D, A, n, g, N, J, C, h1, h2, I₁, I₂, hI, F, hF⟩ := thm_core_part_core_2_fact_a_hyps
  have := h ℕ D A n g N J C h1 h2 I₁ I₂ hI F hF; trivial
example (h : thm_core.part_core_1.n_ge_two) : True := by
  obtain ⟨k, hk⟩ := thm_core_part_core_1_n_ge_two_hyps; have := h k hk; trivial
example (h : thm_core.part_core_2.fact_a.inner_outside) : True := by
  obtain ⟨D, A, n, g, N, J, C, h1, h2, p, hp, Q, hQ, hXY⟩ :=
    thm_core_part_core_2_fact_a_inner_outside_hyps
  have := (h ℕ D A n g N J C h1 h2).2 p hp Q hQ hXY; trivial
example (h : thm_core.part_core_2.fact_a.copies) : True := by
  obtain ⟨D, A, n, g, N, J, C, h1, h2, F, hF, u, hu, u', hu', hb, hne⟩ :=
    thm_core_part_core_2_fact_a_copies_hyps
  have := h ℕ D A n g N J C h1 h2 F hF u hu u' hu' hb hne; trivial
example (h : thm_core.part_core_2.fact_b.ends) : True := by
  obtain ⟨D, A, n, g, N, J, C, h1, h2, p, hp, R, hR⟩ := thm_core_part_core_2_fact_b_ends_hyps
  have := h ℕ D A n g N J C h1 h2 p hp R hR; trivial
example (h : thm_core.part_core_2.fact_b) : True := by
  obtain ⟨D, A, n, g, N, J, C, h1, h2⟩ := thm_core_part_core_2_fact_b_hyps
  have := h ℕ D A n g N J C h1 h2; trivial
example (h : thm_core.part_core_3.lift_linkage) : True := by
  obtain ⟨D, A, n, g, N, J, C, h1, h2⟩ := thm_core_part_core_3_lift_linkage_hyps
  have := h ℕ D A n g N J C h1 h2; trivial
example (h : thm_core.part_core_3.ceil_bound) : True := by
  obtain ⟨n, d, q, h1, h2, h3⟩ := thm_core_part_core_3_ceil_bound_hyps; have := h n d q h1 h2 h3; trivial
example (h : thm_core.part_core_3.geosystem) : True := by
  obtain ⟨D, A, n, d, N, J, C, h1, h2, h3, h4⟩ := thm_core_part_core_3_geosystem_hyps
  have := h ℕ D A n d N J C h1 h2 h3 h4; trivial
example (h : thm_core.part_core_3.image) : True := by
  obtain ⟨D, A, n, g, N, J, C, h0, h0', h1, h2, d, G, hG⟩ := thm_core_part_core_3_image_hyps
  have := h ℕ D A n g N J C h0 h0' h1 h2 d G hG; trivial
example (h : thm_core.part_core_4.transfer) : True := by
  obtain ⟨D, A, n, g, N, J, C, h1, h2, ω, d, G, hω, hG, θ, p, p', hd⟩ := thm_core_part_core_4_transfer_hyps
  have := h ℕ D A n g N J C h1 h2 ω d G hω hG θ p p' hd; trivial
example (h : thm_core.part_core_4.gdl) : True := by
  obtain ⟨k, w, ℓ, hk, hw, hl, G, ω, S, T, 𝒯, 𝒱, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    thm_core_part_core_4_gdl_hyps
  have := h k w ℓ hk hw hl _ G ω S T 𝒯 𝒱 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; trivial
example (h : thm_core.part_core_4.image_path) : True := by
  obtain ⟨D, A, n, g, N, J, C, h0, h0', h1, h2, d, G, hG, p, p', hp, hp', hnd, w, ℓ, q, Y, hY, hq, hD1⟩ :=
    thm_core_part_core_4_image_path_hyps
  have := h ℕ D A n g N J C h0 h0' h1 h2 d G hG p p' hp hp' hnd w ℓ q Y hY hq hD1; trivial
example (h : thm_core.part_core_4.return_lemma) : True := by
  obtain ⟨D, A, h0, h0', w, ℓ, hw, hl, q, Y, h1, h2, h3⟩ := thm_core_part_core_4_return_lemma_hyps
  have := h _ D A h0 h0' w ℓ hw hl q Y h1 h2 h3; trivial
example (h : thm_core.part_core_5.avoid) : True := by
  obtain ⟨D, A, n, g, N, J, C, h0, h0', h1, h2, d, G, hG⟩ := thm_core_part_core_5_avoid_hyps
  have := h ℕ D A n g N J C h0 h0' h1 h2 d G hG; trivial
example (h : thm_core.part_core_5.sparse) : True := by
  obtain ⟨H, hH, α, w, ℓ, hw, hl, x, hx, G, hG⟩ := thm_core_part_core_5_sparse_hyps
  have := h ℕ H hH α w ℓ hw hl ℕ x hx G hG; trivial
example (h : thm_core.part_core_5.weight) : True := by
  obtain ⟨H, hH, α, w, ℓ, hw, hl, D, N, hN, x, hx, G, hR, hm⟩ := thm_core_part_core_5_weight_hyps
  have := h ℕ H hH α w ℓ hw hl ℕ D N hN x hx G hR hm; trivial
example (h : thm_main.linked) : True := by
  obtain ⟨k, w, ℓ, hk, hw, hl, n, hd⟩ := thm_main_linked_hyps
  have := h k w ℓ hk hw hl _ (completeD n) hd; trivial
example (h : eq_stage1_bound) : True := by
  obtain ⟨k, w, ℓ, h1, h2, h3⟩ := eq_stage1_bound_hyps; have := h k w ℓ h1 h2 h3; trivial
example (h : thm_stage1.tP_wd) : True := by
  obtain ⟨w, ℓ, hw, hl, ⟨σ⟩⟩ := thm_stage1_tP_wd_hyps; have := h w ℓ hw hl σ; trivial
example (h : thm_stage1.good_path) : True := by
  obtain ⟨w, ℓ, hw, hl, n, hd⟩ := thm_stage1_good_path_hyps
  have := h w ℓ hw hl _ (completeD n) hd; trivial
example (h : thm_stage1.kH_count) : True := by
  obtain ⟨w, ℓ, hw, hl, ⟨σ⟩⟩ := thm_stage1_kH_count_hyps; have := h w ℓ hw hl σ; trivial
example (h : thm_stage1.gamma0_a) : True := by
  obtain ⟨k, w, ℓ, h1, h2, h3, h4⟩ := thm_stage1_gamma0_a_hyps; have := h k w ℓ h1 h2 h3 h4; trivial
example (h : thm_stage1.dprime_g) : True := by
  obtain ⟨k, w, ℓ, h1, h2, h3, h4⟩ := thm_stage1_dprime_g_hyps; have := h k w ℓ h1 h2 h3 h4; trivial
example (h : thm_stage1.m_r) : True := by
  obtain ⟨k, w, ℓ, h1, h2, h3, h4⟩ := thm_stage1_m_r_hyps; have := h k w ℓ h1 h2 h3 h4; trivial
example (h : thm_stage1.N_bound) : True := by
  obtain ⟨k, w, ℓ, h1, h2, h3, h4, h5⟩ := thm_stage1_N_bound_hyps; have := h k w ℓ h1 h2 h3 h4 h5; trivial
example (h : thm_stage1.final) : True := by
  obtain ⟨w, ℓ, hw, hl⟩ := thm_stage1_final_hyps; have := h w ℓ hw hl; trivial
example (h : thm_core.part_core_4.transfer) : True := by
  obtain ⟨D, A, n, g, N, J, C, h1, h2, ω, d, G, hω, hG, θ, p, p', -, -, hd⟩ :=
    thm_core_part_core_4_transfer_hyps_dense
  have := h ℕ D A n g N J C h1 h2 ω d G hω hG θ p p' hd; trivial

end Paper.Checks
