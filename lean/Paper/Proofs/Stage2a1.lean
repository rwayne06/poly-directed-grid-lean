import Paper.Statements.Stage2a
import Paper.Statements.Stage2b
import Paper.Statements.PrelimWL
import Paper.Lib.Stage2a1

/-!
# Proofs of Section 12, first half (part 1)

`thm:closing` and its last assertion, the parameter facts of `sec:stage2-params`, and the
well-definedness of the setting. Each proof takes as hypotheses exactly the claims that the paper's proof uses.
-/

open Paper.Defs

/-! ## Parameters (`sec:stage2-params`, `def:closing-params`) -/

/-- `thm:closing`, orders of magnitude: shown in `rem:closing-size`. -/
theorem Paper.Proofs.thm_closing.sizes (h : Paper.Statements.rem_closing_size) :
    Paper.Statements.thm_closing.sizes :=
  ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Line 6552: the count of indices of a window (interval arithmetic). -/
theorem Paper.Proofs.sec_stage2_params.roles_window : Paper.Statements.sec_stage2_params.roles_window := by
  intro w ℓ a _ _
  refine ⟨?_, by simp⟩
  -- the `p`-th block is `[a+(p-1)L+1, a+pL]`; the blocks `p = 1, …, h₀` tile `[a+1, a+h₀L]`
  show _ = Finset.Icc (a + 1) (a + closingH0 w ℓ * (ℓ + 1))
  generalize closingH0 w ℓ = H
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨p, ⟨hp1, hpH⟩, h⟩
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have h1 : (q + 1) * (ℓ + 1) = q * (ℓ + 1) + ℓ + 1 := by ring
    have h2 : (q + 1) * (ℓ + 1) ≤ H * (ℓ + 1) := Nat.mul_le_mul_right _ hpH
    simp only [Nat.add_sub_cancel] at h
    omega
  · rintro ⟨h1, h2⟩
    obtain ⟨k, r, hr, hdm⟩ : ∃ k r, r < ℓ + 1 ∧ x - a - 1 = k * (ℓ + 1) + r :=
      ⟨(x - a - 1) / (ℓ + 1), (x - a - 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos ℓ), by
        rw [mul_comm]; exact (Nat.div_add_mod _ _).symm⟩
    have hk : k < H := by
      by_contra hk
      have : H * (ℓ + 1) ≤ k * (ℓ + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    refine ⟨k + 1, ⟨by omega, by omega⟩, ?_⟩
    simp only [Nat.add_sub_cancel]
    have e1 : (k + 1) * (ℓ + 1) = k * (ℓ + 1) + ℓ + 1 := by ring
    by_cases hrl : r < ℓ
    · left; omega
    · right; omega

/-- `def:closing-params`: `h₀ = n₁/(4w₀) = 2^{10}w²L²` (arithmetic). -/
theorem Paper.Proofs.def_closing_params.h0_eq : Paper.Statements.def_closing_params.h0_eq := by
  intro w ℓ hw _
  have hw' : (w : ℝ) ≠ 0 := by positivity
  simp only [closingN1, closingW0, closingH0, closingL]
  push_cast
  field_simp
  ring

/-- `def:closing-params`, tacit applicability of the density parameters, checked at lines 8000-8002. -/
theorem Paper.Proofs.def_closing_params.dense_applicable
    (h : Paper.Statements.sec_stage2_check.dense_params_valid) :
    Paper.Statements.def_closing_params.dense_applicable := by
  intro w ℓ hw hℓ
  obtain ⟨h1, h2, -, -, h5⟩ := h w ℓ hw hℓ
  exact ⟨h1, h2, h5⟩

/-- Line 6576, polynomial part: checked at lines 8015-8016 (`sec_stage2_check.polynomial_positive`).
A polynomial with natural-number coefficients is mapped to one with integer coefficients. -/
theorem Paper.Proofs.sec_stage2_params.thresholds_poly
    (h : Paper.Statements.sec_stage2_check.polynomial_positive) :
    Paper.Statements.sec_stage2_params.thresholds_poly := by
  have key : ∀ (F : ℕ → ℕ → ℝ), IsPosIntPoly F → ∃ P : MvPolynomial (Fin 2) ℤ, ∀ w ℓ : ℕ, 1 ≤ w →
      2 ≤ ℓ → ((MvPolynomial.eval ![(w : ℤ), (ℓ : ℤ)] P : ℤ) : ℝ) = F w ℓ := by
    rintro F ⟨p, hp⟩
    refine ⟨MvPolynomial.map (Nat.castRingHom ℤ) p, fun w ℓ hw hℓ => ?_⟩
    have hv : ![(w : ℤ), (ℓ : ℤ)] = (Nat.castRingHom ℤ) ∘ ![w, ℓ] := by
      funext i; fin_cases i <;> rfl
    rw [hv, ← MvPolynomial.map_eval, (hp w ℓ hw hℓ).1]
    simp
  exact ⟨key _ h.1, key _ h.2.1, key _ h.2.2.1⟩

/-- Line 6576, positivity and integrality: checked at lines 8015-8016. -/
theorem Paper.Proofs.sec_stage2_params.thresholds_pos_int
    (h : Paper.Statements.sec_stage2_check.polynomial_positive) :
    Paper.Statements.sec_stage2_params.thresholds_pos_int := by
  intro w ℓ hw hℓ
  obtain ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩, ⟨p3, hp3⟩, -⟩ := h
  exact ⟨⟨_, (hp1 w ℓ hw hℓ).2, (hp1 w ℓ hw hℓ).1⟩, ⟨_, (hp2 w ℓ hw hℓ).2, (hp2 w ℓ hw hℓ).1⟩,
    ⟨_, (hp3 w ℓ hw hℓ).2, (hp3 w ℓ hw hℓ).1⟩⟩

/-- Line 6576, `r₂ ≤ w₂'`: checked at line 8017. -/
theorem Paper.Proofs.sec_stage2_params.r2_le_w2 (h : Paper.Statements.sec_stage2_check.r2_le_w2) :
    Paper.Statements.sec_stage2_params.r2_le_w2 :=
  fun w ℓ hw hℓ => (h w ℓ hw hℓ).2.2

/-- Lines 6583-6585: `𝓡₀ ⊆ 𝓚` with `|𝓡₀| = r₂` exists, since `r₂` is a natural number at most `|𝓚|`. -/
theorem Paper.Proofs.sec_stage2_params.setting_exists
    (hint : Paper.Statements.sec_stage2_params.thresholds_pos_int) :
    Paper.Statements.sec_stage2_params.setting_exists := by
  intro V _ D w ℓ hw hℓ p w' ℓ' hp hw' hℓ' K hK hKc
  obtain ⟨⟨n, -, hn⟩, -, -⟩ := hint w ℓ hw hℓ
  rw [hn] at hKc
  obtain ⟨R0, hR0, hR0c⟩ := Finset.exists_subset_card_eq (s := K) (n := n) (by exact_mod_cast hKc)
  have hKc' : closingR2 w ℓ ≤ (K.card : ℝ) := by rw [hn]; exact_mod_cast hKc
  have hRc : (R0.card : ℝ) = closingR2 w ℓ := by rw [hR0c, hn]
  exact ⟨⟨D, w, ℓ, hw, hℓ, p, w', ℓ', hp, hw', hℓ', K, hK, hKc', R0, hR0, hRc⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Line 6584 and lines 6571-6572: `r = r₂`, `s`, `b` (from `|𝓡₀| = r₂`). -/
theorem Paper.Proofs.sec_stage2_params.setting_values :
    Paper.Statements.sec_stage2_params.setting_values := by
  intro V _ σ
  have hr : (σ.r : ℝ) = closingR2 σ.w σ.ℓ := σ.hR0card
  refine ⟨hr, ?_, ?_⟩
  · rw [Stage2Setting.s.eq_1, stage2SOf, closingS]
    push_cast
    rw [hr]
  · rw [Stage2Setting.b.eq_1, closingB]
    push_cast
    rw [hr]

/-- Line 6589: `D̄ ⊆ D((𝓢,𝓟) ∪ 𝓚)`, so a cycle in `D̄` is one in `D((𝓢,𝓟) ∪ 𝓚)` (tacitly,
`obs:wl-basic`(iii) for the path of the cycle). -/
theorem Paper.Proofs.sec_stage2_params.reduction (hiii : Paper.Statements.obs_wl_basic.iii) :
    Paper.Statements.sec_stage2_params.reduction := by
  intro V _ σ ⟨c, hc⟩
  have hsub : σ.Dbar.IsSubgraph (linkUnion σ.K (σ.base.part 0 σ.ℓ')) := by
    refine Paper.Lib.union_isSubgraph ?_ (Paper.Lib.isSubgraph_union_right _ _)
    exact Paper.Lib.IsSubgraph.trans (Paper.Lib.linkGraph_mono σ.hR0)
      (Paper.Lib.isSubgraph_union_left _ _)
  exact ⟨c, Paper.Lib.Stage2a1.isWLCycle_mono hsub (fun h => (hiii _ _ _ c _ _ _ hsub).1 h) hc⟩

/-- `eq:stage2-reserves`, `3w ≤ r`: line 8042. -/
theorem Paper.Proofs.eq_stage2_reserves.r_ge_3w (h : Paper.Statements.sec_stage2_check.r_h) :
    Paper.Statements.eq_stage2_reserves.r_ge_3w :=
  fun w ℓ hw hℓ => (h w ℓ hw hℓ).2.1

/-- `eq:stage2-reserves`, `r < h`: line 8042. -/
theorem Paper.Proofs.eq_stage2_reserves.r_lt_h (h : Paper.Statements.sec_stage2_check.r_h) :
    Paper.Statements.eq_stage2_reserves.r_lt_h :=
  fun w ℓ hw hℓ => (h w ℓ hw hℓ).2.2.2

/-- `eq:stage2-reserves`, `h ≤ w'`: by hypothesis (line 8040). -/
theorem Paper.Proofs.eq_stage2_reserves.h_le_wp : Paper.Statements.eq_stage2_reserves.h_le_wp :=
  fun _ _ σ => σ.hw'

/-- `eq:stage2-reserves`, `n_* ≥ n₁ + 3w(P+2) + 36w²`: line 8043. -/
theorem Paper.Proofs.eq_stage2_reserves.nstar_ge (h : Paper.Statements.sec_stage2_check.nstar_reserve) :
    Paper.Statements.eq_stage2_reserves.nstar_ge :=
  fun w ℓ hw hℓ => le_of_lt (h w ℓ hw hℓ).2.2.2.2.2.2

/-- `eq:stage2-reserves`, `γ ≥ 2n₁`: line 8044. -/
theorem Paper.Proofs.eq_stage2_reserves.gamma_ge (h : Paper.Statements.sec_stage2_check.gamma_reserve) :
    Paper.Statements.eq_stage2_reserves.gamma_ge := by
  intro w ℓ hw hℓ
  obtain ⟨-, h2, h3, -⟩ := h w ℓ hw hℓ
  linarith

/-- `eq:stage2-more`, `h - 4r ≥ γr`: line 8044. -/
theorem Paper.Proofs.eq_stage2_more.h_sub (h : Paper.Statements.sec_stage2_check.gamma_reserve) :
    Paper.Statements.eq_stage2_more.h_sub :=
  fun w ℓ hw hℓ => (h w ℓ hw hℓ).2.2.2.2.2

/-- `eq:stage2-more`, `P ≥ 1`: line 8045. -/
theorem Paper.Proofs.eq_stage2_more.P_pos (h : Paper.Statements.sec_stage2_check.more_small) :
    Paper.Statements.eq_stage2_more.P_pos :=
  fun w ℓ hw hℓ => (h w ℓ hw hℓ).2.1

/-- `eq:stage2-more`, `h₀ ≥ 6w`: line 8045. -/
theorem Paper.Proofs.eq_stage2_more.h0_ge (h : Paper.Statements.sec_stage2_check.more_small) :
    Paper.Statements.eq_stage2_more.h0_ge :=
  fun w ℓ hw hℓ => (h w ℓ hw hℓ).2.2.2.1

/-- `eq:stage2-more`, `bg ≥ 2r`: line 8045 (`bg ≥ b ≥ 4r ≥ 2r`). -/
theorem Paper.Proofs.eq_stage2_more.bg_ge (h : Paper.Statements.sec_stage2_check.more_small) :
    Paper.Statements.eq_stage2_more.bg_ge := by
  intro w ℓ hw hℓ
  obtain ⟨-, -, -, -, h5, h6, h7⟩ := h w ℓ hw hℓ
  linarith

/-- `eq:stage2-more`, `ℓ' ≥ ℓ₂'`: by hypothesis (line 8040). -/
theorem Paper.Proofs.eq_stage2_more.ell_ge : Paper.Statements.eq_stage2_more.ell_ge :=
  fun _ _ σ => σ.hℓ'

/-- `eq:stage2-more`, `ℓ₂' > (P+2)bg + (P+1)s`: line 8046. -/
theorem Paper.Proofs.eq_stage2_more.ell2_gt (h : Paper.Statements.sec_stage2_check.ell2_strict) :
    Paper.Statements.eq_stage2_more.ell2_gt :=
  fun w ℓ hw hℓ => (h w ℓ hw hℓ).2.2

/-- `eq:stage2-more`, `ℓ' > 2r`: line 8047 (with `ℓ' ≥ ℓ₂'`, a field of the setting). -/
theorem Paper.Proofs.eq_stage2_more.ell_gt_2r (h : Paper.Statements.sec_stage2_check.ell_gt_2r) :
    Paper.Statements.eq_stage2_more.ell_gt_2r := by
  intro V _ σ
  obtain ⟨h1, h2⟩ := h σ.w σ.ℓ σ.ℓ' σ.hw σ.hℓ σ.hℓ'
  linarith

/-- `eq:stage2-hole-reserves`, `n₁ = 4w₀h₀`: "Its first identity is the definition of `h₀`" (line 8050),
that is, `h₀ = n₁/(4w₀)` (`def_closing_params.h0_eq`). -/
theorem Paper.Proofs.eq_stage2_hole_reserves.n1_eq (h : Paper.Statements.def_closing_params.h0_eq) :
    Paper.Statements.eq_stage2_hole_reserves.n1_eq := by
  intro w ℓ hw hℓ
  have h1 := h w ℓ hw hℓ
  have hw0 : (0 : ℝ) < 4 * (closingW0 w : ℝ) := by
    unfold closingW0; push_cast; have : (1 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  rw [div_eq_iff hw0.ne'] at h1
  have : ((closingN1 w ℓ : ℕ) : ℝ) = ((4 * closingW0 w * closingH0 w ℓ : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

/-- `eq:stage2-hole-reserves`, `m₁ > 2(w₀-1)n₁²/h₀`: lines 8051-8056. -/
theorem Paper.Proofs.eq_stage2_hole_reserves.m1_gt (h : Paper.Statements.sec_stage2_check.hole_reserves) :
    Paper.Statements.eq_stage2_hole_reserves.m1_gt := by
  intro w ℓ hw hℓ
  obtain ⟨-, h2, h3, -⟩ := h w ℓ hw hℓ
  have hm : (0 : ℝ) < closingM1 w ℓ := by
    unfold closingM1 closingL; positivity
  have hh : (0 : ℝ) < closingH0 w ℓ := by
    unfold closingH0 closingL; have : 0 < w := hw; positivity
  have hX : ((closingW0 w : ℝ) - 1) * (closingN1 w ℓ : ℝ) ^ 2 / (closingH0 w ℓ : ℝ) <
      (closingM1 w ℓ : ℝ) / 2 := by
    rw [div_lt_iff₀ hh]
    rw [div_lt_iff₀ (mul_pos hm hh)] at h2
    nlinarith
  calc 2 * ((closingW0 w : ℝ) - 1) * (closingN1 w ℓ : ℝ) ^ 2 / (closingH0 w ℓ : ℝ)
      = 2 * (((closingW0 w : ℝ) - 1) * (closingN1 w ℓ : ℝ) ^ 2 / (closingH0 w ℓ : ℝ)) := by ring
    _ < 2 * ((closingM1 w ℓ : ℝ) / 2) := by linarith
    _ = closingM1 w ℓ := by ring

/-- `eq:stage2-hole-reserves`, `K₂ > 16w₀L`: lines 8051-8056. -/
theorem Paper.Proofs.eq_stage2_hole_reserves.K2_gt (h : Paper.Statements.sec_stage2_check.hole_reserves) :
    Paper.Statements.eq_stage2_hole_reserves.K2_gt := by
  intro w ℓ hw hℓ
  obtain ⟨-, -, -, h4, h5, -⟩ := h w ℓ hw hℓ
  have hk : (0 : ℝ) < closingK2 w ℓ := by
    unfold closingK2 closingL; have : 0 < w := hw; positivity
  rw [div_eq_iff hk.ne'] at h4
  have : ((16 * closingW0 w * closingL ℓ : ℕ) : ℝ) < ((closingK2 w ℓ : ℕ) : ℝ) := by
    push_cast; nlinarith
  exact_mod_cast this

/-- `eq:stage2-hole-reserves`, `h₀ > 32w₀²L²`: lines 8051-8056. -/
theorem Paper.Proofs.eq_stage2_hole_reserves.h0_gt (h : Paper.Statements.sec_stage2_check.hole_reserves) :
    Paper.Statements.eq_stage2_hole_reserves.h0_gt := by
  intro w ℓ hw hℓ
  obtain ⟨-, -, -, -, -, h6, h7⟩ := h w ℓ hw hℓ
  have hk : (0 : ℝ) < closingH0 w ℓ := by
    unfold closingH0 closingL; have : 0 < w := hw; positivity
  rw [div_eq_iff hk.ne'] at h6
  have : ((32 * closingW0 w ^ 2 * closingL ℓ ^ 2 : ℕ) : ℝ) < ((closingH0 w ℓ : ℕ) : ℝ) := by
    push_cast; nlinarith
  exact_mod_cast this

/-! ## `thm:closing` -/

/-- Lines 6535-6537: a good path gives a `B(S_ℓ')`-`A(S₀)`-linkage of order `r₂`, since both sets have
`w' ≥ w₂' ≥ r₂` vertices (`r₂` a natural number) and `B(S_ℓ')` is well-linked to `A(S₀)` in `D`. -/
theorem Paper.Proofs.thm_closing.step_good_linkage
    (hle : Paper.Statements.sec_stage2_params.r2_le_w2)
    (hint : Paper.Statements.sec_stage2_params.thresholds_pos_int) :
    Paper.Statements.thm_closing.step_good_linkage := by
  intro V _ D w ℓ hw hℓ p w' ℓ' hp hw' _
  obtain ⟨⟨n, -, hn⟩, -, -⟩ := hint w ℓ hw hℓ
  have hnw : n ≤ w' := by
    have := (hle w ℓ hw hℓ).trans hw'
    rw [hn] at this
    exact_mod_cast this
  have hB : (p.B ℓ').card = w' := (hp.1.2.2.2.2.1 ℓ' (Nat.zero_le _) le_rfl).2.2.2.2.1
  have hA : (p.A 0).card = w' := (hp.1.2.2.2.2.1 0 le_rfl (Nat.zero_le _)).2.2.2.1
  obtain ⟨X, hX, hXc⟩ := Finset.exists_subset_card_eq (s := p.B ℓ') (n := n) (by omega)
  obtain ⟨Y, hY, hYc⟩ := Finset.exists_subset_card_eq (s := p.A 0) (n := n) (by omega)
  obtain ⟨K, hK, hKc⟩ := hp.2 X hX Y hY (by rw [hXc, hYc])
  exact ⟨K, Paper.Lib.IsXYLinkage.mono_sets hX hY hK, by rw [hKc, hXc, hn]⟩

/-- Lines 6538-6539: the cycle in `D((𝓢,𝓟) ∪ 𝓚) ⊆ D` is one in `D` (tacitly, `obs:wl-basic`(iii) for
the path of the cycle). Tacit use: `D((𝓢,𝓟) ∪ 𝓚) ⊆ D` because the paths of `𝓚` and the joining paths
are subgraphs of `D` (`sec_prelim_digraphs.path_subgraph`). -/
theorem Paper.Proofs.thm_closing.step_apply (hiii : Paper.Statements.obs_wl_basic.iii)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.thm_closing.step_apply := by
  intro V _ D w ℓ p w' ℓ' K hp hK ⟨c, hc⟩
  have hsub : (linkUnion K (p.part 0 ℓ')).IsSubgraph D :=
    Paper.Lib.union_isSubgraph (Paper.Lib.IsLinkage.linkGraph_isSubgraph hps hK.1)
      (Paper.Lib.Stage2a1.part_isSubgraph hps hp)
  exact ⟨c, Paper.Lib.Stage2a1.isWLCycle_mono hsub (fun h => (hiii _ _ _ c _ _ _ hsub).1 h) hc⟩

/-- `thm:closing`, last assertion (lines 6535-6539). -/
theorem Paper.Proofs.thm_closing.good (hlink : Paper.Statements.thm_closing.step_good_linkage)
    (hfirst : Paper.Statements.thm_closing) (happly : Paper.Statements.thm_closing.step_apply) :
    Paper.Statements.thm_closing.good := by
  intro V _ D w ℓ hw hℓ p w' ℓ' hp hw' hℓ'
  obtain ⟨K, hK, hKc⟩ := hlink V D w ℓ hw hℓ p w' ℓ' hp hw' hℓ'
  exact happly V D w ℓ p w' ℓ' K hp.1 hK
    (hfirst V D w ℓ hw hℓ p w' ℓ' hp.1 hw' hℓ' K hK (le_of_eq hKc.symm))

/-- `thm:closing`, first assertion: the proof of `sec:stage2-proof` (lines 7910-7995), in the setting of
`sec:stage2-params` (whose existence is `sec_stage2_params.setting_exists`) with the constructions of the
subsequent subsections (`thm_closing.step_setting`), assembled from its steps. -/
theorem Paper.Proofs.thm_closing
    (hexists : Paper.Statements.sec_stage2_params.setting_exists)
    (hsetting : Paper.Statements.thm_closing.step_setting)
    (hrows : Paper.Statements.lem_ordered_middle.om_rows)
    (hstep1 : Paper.Statements.clm_stage2_step1)
    (hchoose : Paper.Statements.thm_closing.step_choose_paths)
    (hbands : Paper.Statements.thm_closing.step_bands_met)
    (hrouting : Paper.Statements.thm_closing.step_routing)
    (hwalks : Paper.Statements.thm_closing.step_walks)
    (hvisit : Paper.Statements.thm_closing.step_visit_ends)
    (hcong : Paper.Statements.thm_closing.step_congestion)
    (hbarD : Paper.Statements.thm_closing.step_in_barD)
    (hclose : Paper.Statements.thm_closing.step_close)
    (hred : Paper.Statements.sec_stage2_params.reduction) :
    Paper.Statements.thm_closing := by
  intro V _ D w ℓ hw hℓ p w' ℓ' hp hw' hℓ' K hK hKc
  obtain ⟨σ, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hexists V D w ℓ hw hℓ p w' ℓ' hp hw' hℓ' K hK hKc
  refine hred V σ ?_
  rcases hsetting V σ with hc | ⟨τ, rfl⟩
  · exact hc
  rcases hrows V τ with hc | hbound
  · exact hc
  obtain ⟨p'', hpath, hslab, hem⟩ := hstep1 V τ hbound
  obtain ⟨side, hS1⟩ : ∃ side, τ.IsStep1Path p'' side := by
    rcases hem with h | h
    · exact ⟨true, hpath, hslab, by simpa [Stage2Slab.Xfam, Stage2Slab.Yfam] using h⟩
    · exact ⟨false, hpath, hslab, by simpa [Stage2Slab.Xfam, Stage2Slab.Yfam] using h⟩
  obtain ⟨c, hc⟩ := hchoose V τ p'' side hS1
  -- the terminals exist, since every chosen path meets the first `2w₀` bands of both windows
  have hfam : ∀ Q, (Q ∈ τ.Xfam side ∨ Q ∈ τ.Yfam side) → Q ∈ τ.goodRows ∪ τ.Fret := by
    intro Q hQ
    cases side <;> simp only [Stage2Slab.Xfam, Stage2Slab.Yfam] at hQ <;>
      simp only [Finset.mem_union] <;> tauto
  have hband : ∀ Q, (Q ∈ τ.Xfam side ∨ Q ∈ τ.Yfam side) → ∀ q ∈ Finset.Icc 1 (2 * τ.w0),
      τ.MeetsIv Q (τ.BU side q) ∧ τ.MeetsIv Q (τ.BU' side q) := by
    intro Q hQ q hq
    have h := (hbands V τ).2 Q (hfam Q hQ) q hq
    cases side
    · exact ⟨h.2, h.1⟩
    · exact h
  have hc1 := hc.2.2.1
  have hc2 := hc.2.2.2.2.1
  have hc3 := hc.2.2.2.2.2.2.1
  have hj1 : ∀ j ∈ Finset.Icc 1 τ.w0, j ∈ Finset.Icc 1 (2 * τ.w0) := by
    intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  have hj2 : ∀ j ∈ Finset.Icc 1 τ.w0, τ.w0 + j ∈ Finset.Icc 1 (2 * τ.w0) := by
    intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  have ex : ∀ j, ∃ t : V × V × V × V, j ∈ Finset.Icc 1 τ.w0 →
      (t.1 ∈ c.X j ∧ τ.LiesIn t.1 (τ.BU side j)) ∧
      (t.2.1 ∈ c.Y j ∧ τ.LiesIn t.2.1 (τ.BU side (τ.w0 + j))) ∧
      (t.2.2.1 ∈ c.Y j ∧ τ.LiesIn t.2.2.1 (τ.BU' side j)) ∧
      (t.2.2.2 ∈ c.X' j ∧ τ.LiesIn t.2.2.2 (τ.BU' side (τ.w0 + j))) := by
    intro j
    by_cases hj : j ∈ Finset.Icc 1 τ.w0
    · obtain ⟨x, hx1, hx2⟩ := (hband (c.X j) (Or.inl (hc1 j hj).1) j (hj1 j hj)).1
      obtain ⟨y, hy1, hy2⟩ := (hband (c.Y j) (Or.inr (hc3 j hj).1) (τ.w0 + j) (hj2 j hj)).1
      obtain ⟨y', hy1', hy2'⟩ := (hband (c.Y j) (Or.inr (hc3 j hj).1) j (hj1 j hj)).2
      obtain ⟨x', hx1', hx2'⟩ :=
        (hband (c.X' j) (Or.inl (hc2 j hj).1) (τ.w0 + j) (hj2 j hj)).2
      exact ⟨(x, y, y', x'), fun _ => ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hy1', hy2'⟩, ⟨hx1', hx2'⟩⟩⟩
    · exact ⟨(c.bv 0, c.bv 0, c.bv 0, c.bv 0), fun h => absurd h hj⟩
  choose t ht using ex
  let tm : Terminals V := ⟨fun j => (t j).1, fun j => (t j).2.1, fun j => (t j).2.2.1,
    fun j => (t j).2.2.2⟩
  have htm : τ.IsTerminals side c tm := fun j hj => ht j hj
  obtain ⟨-, M, M', hM, hMc, hM', hM'c⟩ := hrouting V τ p'' side c tm hS1 hc htm
  obtain ⟨-, -, -, -, -, hWc, -, hWst, hWinj1, hWen, hWinj2⟩ :=
    hwalks V τ p'' side c tm M M' hS1 hc htm hM hMc hM' hM'c
  have hWvis := (hvisit V τ p'' side c tm M M' hS1 hc htm hM hMc hM' hM'c).2.2.2.2
  have hWcong := (hcong V τ p'' side c tm M M' hS1 hc htm hM hMc hM' hM'c).2.2.2
  have hWbar : ∀ Λ ∈ τ.returnWalks c tm M M', IsWalk τ.Dbar Λ :=
    fun Λ hΛ => (hbarD V τ p'' side c tm M M' hS1 hc htm hM hMc hM' hM'c Λ hΛ).2
  exact hclose V τ p'' side _ hS1 hWc hWbar hWst hWinj1 hWen hWinj2 hWcong hWvis
