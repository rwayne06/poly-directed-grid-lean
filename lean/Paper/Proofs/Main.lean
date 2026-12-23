import Paper.Statements.Main
import Paper.Statements.Stage1
import Paper.Statements.Stage2a
import Paper.Statements.Stage2b
import Paper.Statements.Stage3a
import Paper.Lib.Main

/-!
# Proofs of Section 14: the parameters `w'`, `ℓ'`, `p`, `lem:pk-degree` and the proof of `thm:grid-main`
-/

open Paper.Defs Polynomial

namespace Paper.Proofs

theorem sec_main.p_is_stage1_bound : Paper.Statements.sec_main.p_is_stage1_bound := by
  intro k
  unfold pk
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]

theorem lem_pk_degree.step_deg_stage3 (h : Paper.Statements.thm_stage3.degrees) :
    Paper.Statements.lem_pk_degree.step_deg_stage3 := by
  obtain ⟨P₃, Q₃, hP, hQ, he⟩ := h
  refine ⟨⟨P₃.map (Int.castRingHom ℚ), ?_, fun k hk => ?_⟩, ⟨Q₃.map (Int.castRingHom ℚ), ?_, fun k hk => ?_⟩⟩
  · rw [natDegree_map_eq_of_injective Int.cast_injective, hP]
  · rw [eval_natCast_map, (he k hk).1]; simp
  · rw [natDegree_map_eq_of_injective Int.cast_injective, hQ]
  · rw [eval_natCast_map, (he k hk).2]; simp

theorem lem_pk_degree.step_degree_rules : Paper.Statements.lem_pk_degree.step_degree_rules :=
  ⟨fun _ _ hP hQ => natDegree_mul hP hQ, fun P n => natDegree_pow P n, fun _ _ _ => natDegree_add_C⟩

theorem lem_pk_degree.step_deg_wprime (hr : Paper.Statements.lem_pk_degree.step_degree_rules) :
    Paper.Statements.lem_pk_degree.step_deg_wprime := by
  intro P₃ L₃ hP hL hPe hLe
  have hL1 : (L₃ + 1).natDegree = 58 := by
    rw [← C_1, hr.2.2 L₃ 1 (by rw [hL]; norm_num), hL]
  have hPp : (P₃ ^ 29).natDegree = 29 * 20 := by rw [hr.2.1, hP]
  have hLp : ((L₃ + 1) ^ 30).natDegree = 30 * 58 := by rw [hr.2.1, hL1]
  have hc : C (2 ^ 211 * 3 ^ 11 : ℚ) ≠ 0 := by rw [Ne, C_eq_zero]; positivity
  have hPp0 : P₃ ^ 29 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hPp]; norm_num)
  have hLp0 : (L₃ + 1) ^ 30 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hLp]; norm_num)
  have h1 : (C (2 ^ 211 * 3 ^ 11 : ℚ) * P₃ ^ 29).natDegree = 29 * 20 := by
    rw [hr.1 _ _ hc hPp0, natDegree_C, hPp, zero_add]
  have h10 : C (2 ^ 211 * 3 ^ 11 : ℚ) * P₃ ^ 29 ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [h1]; norm_num)
  refine ⟨?_, by norm_num, fun k hk => ?_⟩
  · rw [hr.1 _ _ h10 hLp0, h1, hLp]
  · simp only [eval_mul, eval_pow, eval_C, eval_add, eval_one]
    rw [hPe k hk, hLe k hk, wPrime]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]

theorem lem_pk_degree.step_deg_lprime (hr : Paper.Statements.lem_pk_degree.step_degree_rules) :
    Paper.Statements.lem_pk_degree.step_deg_lprime := by
  intro P₃ L₃ hP hL hPe hLe
  have hL1 : (L₃ + 1).natDegree = 58 := by
    rw [← C_1, hr.2.2 L₃ 1 (by rw [hL]; norm_num), hL]
  have hPp : (P₃ ^ 23).natDegree = 23 * 20 := by rw [hr.2.1, hP]
  have hLp : ((L₃ + 1) ^ 24).natDegree = 24 * 58 := by rw [hr.2.1, hL1]
  have hc : C (2 ^ 162 * 3 ^ 8 : ℚ) ≠ 0 := by rw [Ne, C_eq_zero]; positivity
  have hPp0 : P₃ ^ 23 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hPp]; norm_num)
  have hLp0 : (L₃ + 1) ^ 24 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hLp]; norm_num)
  have h1 : (C (2 ^ 162 * 3 ^ 8 : ℚ) * P₃ ^ 23).natDegree = 23 * 20 := by
    rw [hr.1 _ _ hc hPp0, natDegree_C, hPp, zero_add]
  have h10 : C (2 ^ 162 * 3 ^ 8 : ℚ) * P₃ ^ 23 ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [h1]; norm_num)
  refine ⟨?_, by norm_num, fun k hk => ?_⟩
  · rw [hr.1 _ _ h10 hLp0, h1, hLp]
  · simp only [eval_mul, eval_pow, eval_C, eval_add, eval_one]
    rw [hPe k hk, hLe k hk, lPrime]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]

theorem lem_pk_degree.step_deg_p (hr : Paper.Statements.lem_pk_degree.step_degree_rules) :
    Paper.Statements.lem_pk_degree.step_deg_p := by
  intro W' L' hW hL hWe hLe
  have h4 : (4 : ℚ[X]) = C 4 := (map_ofNat C 4).symm
  have hL4 : (L' + 4).natDegree = 1852 := by
    rw [h4, hr.2.2 L' 4 (by rw [hL]; norm_num), hL]
  have hWp : (W' ^ 4512).natDegree = 4512 * 2320 := by rw [hr.2.1, hW]
  have hLp : (L' ^ 2100).natDegree = 2100 * 1852 := by rw [hr.2.1, hL]
  have hL4p : ((L' + 4) ^ 3064).natDegree = 3064 * 1852 := by rw [hr.2.1, hL4]
  have hc : C (6 * 2 ^ 54126 : ℚ) ≠ 0 := by rw [Ne, C_eq_zero]; positivity
  have hWp0 : W' ^ 4512 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hWp]; norm_num)
  have hLp0 : L' ^ 2100 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hLp]; norm_num)
  have hL4p0 : (L' + 4) ^ 3064 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hL4p]; norm_num)
  have h1 : (C (6 * 2 ^ 54126 : ℚ) * W' ^ 4512).natDegree = 4512 * 2320 := by
    rw [hr.1 _ _ hc hWp0, natDegree_C, hWp, zero_add]
  have h10 : C (6 * 2 ^ 54126 : ℚ) * W' ^ 4512 ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [h1]; norm_num)
  have h2 : (C (6 * 2 ^ 54126 : ℚ) * W' ^ 4512 * L' ^ 2100).natDegree =
      4512 * 2320 + 2100 * 1852 := by
    rw [hr.1 _ _ h10 hLp0, h1, hLp]
  have h20 : C (6 * 2 ^ 54126 : ℚ) * W' ^ 4512 * L' ^ 2100 ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [h2]; norm_num)
  refine ⟨?_, by norm_num, fun k hk => ?_⟩
  · rw [hr.1 _ _ h20 hL4p0, h2, hL4p]
  · simp only [eval_mul, eval_pow, eval_C, eval_add, eval_ofNat]
    rw [hWe k hk, hLe k hk, pk]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]

theorem lem_pk_degree.step_pos_stage3 (h : Paper.Statements.thm_stage3.values) :
    Paper.Statements.lem_pk_degree.step_pos_stage3 :=
  fun k hk => ⟨(h k hk).1, (h k hk).2.1⟩

theorem lem_pk_degree.step_positive : Paper.Statements.lem_pk_degree.step_positive := by
  intro k hw hl
  have hw' : 0 < wPrime k := by unfold wPrime; positivity
  have hl' : 0 < lPrime k := by unfold lPrime; positivity
  refine ⟨hw', hl', ?_⟩
  unfold pk
  positivity


theorem lem_pk_degree (h3 : Paper.Statements.lem_pk_degree.step_deg_stage3)
    (hw : Paper.Statements.lem_pk_degree.step_deg_wprime)
    (hl : Paper.Statements.lem_pk_degree.step_deg_lprime)
    (hp : Paper.Statements.lem_pk_degree.step_deg_p)
    (hs : Paper.Statements.lem_pk_degree.step_pos_stage3)
    (hpos : Paper.Statements.lem_pk_degree.step_positive) : Paper.Statements.lem_pk_degree := by
  obtain ⟨⟨P₃, hP, hPe⟩, ⟨L₃, hL, hLe⟩⟩ := h3
  obtain ⟨hdw, hnw, hew⟩ := hw P₃ L₃ hP hL hPe hLe
  obtain ⟨hdl, hnl, hel⟩ := hl P₃ L₃ hP hL hPe hLe
  obtain ⟨hdp, hnp, hep⟩ := hp _ _ (hdw.trans hnw) (hdl.trans hnl) hew hel
  refine ⟨⟨_, hdw.trans hnw, hew⟩, ⟨_, hdl.trans hnl, hel⟩, ⟨_, hdp.trans hnp, hep⟩, ?_⟩
  intro k hk
  obtain ⟨a, b⟩ := hs k hk
  exact hpos k a b

theorem thm_grid_main.step_wl (h : Paper.Statements.thm_stage3.values) :
    Paper.Statements.thm_grid_main.step_wl :=
  fun k hk => ⟨(h k hk).1, (h k hk).2.2⟩

theorem thm_grid_main.step_thresholds (h1 : Paper.Statements.thm_stage1)
    (hr : Paper.Statements.rem_closing_size) (he : Paper.Statements.eq_stage2_ell2bound)
    (hwl : Paper.Statements.thm_grid_main.step_wl) (hpk : Paper.Statements.lem_pk_degree) :
    Paper.Statements.thm_grid_main.step_thresholds := by
  intro k hk
  obtain ⟨hw, hl⟩ := hwl k hk
  obtain ⟨hw', hl', -⟩ := hpk.2.2.2 k hk
  refine ⟨?_, ?_, ?_⟩
  · have hb := (h1 (wPrime k) (lPrime k) hw' hl').2
    have hp : (pk k : ℤ) = 6 * 2 ^ 54126 * (wPrime k : ℤ) ^ 4512 * (lPrime k : ℤ) ^ 2100 *
        ((lPrime k : ℤ) + 4) ^ 3064 := by
      unfold pk
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    rw [hp]
    exact hb
  · rw [(hr.1 (w₃ k) (ℓ₃ k) hw hl).2, wPrime]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  · refine ((he (w₃ k) (ℓ₃ k) hw hl).2.1.trans_eq (he (w₃ k) (ℓ₃ k) hw hl).2.2).trans_eq ?_
    rw [lPrime, closingL]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]

theorem sec_main.closing_thresholds_met (h : Paper.Statements.thm_grid_main.step_thresholds) :
    Paper.Statements.sec_main.closing_thresholds_met := by
  intro k hk
  obtain ⟨-, h1, h2⟩ := h k hk
  exact ⟨h1.le, h2⟩

theorem thm_grid_main.step_deg (hpk : Paper.Statements.lem_pk_degree) :
    Paper.Statements.thm_grid_main.step_deg := by
  obtain ⟨P, hP, hPe⟩ := hpk.2.2.1
  -- a polynomial is bounded at every `x ≥ 1` by the sum of the absolute values of its coefficients
  -- (rounded up to a natural number) times `x^d`
  obtain ⟨C, hC⟩ : ∃ C : ℕ, ∀ x : ℚ, 1 ≤ x → |P.eval x| ≤ C * x ^ P.natDegree := by
    refine ⟨⌈∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|⌉₊, fun x hx => ?_⟩
    have hx0 : 0 ≤ x := le_trans zero_le_one hx
    rw [eval_eq_sum_range]
    calc |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i|
        ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * x ^ P.natDegree := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_pow, abs_of_nonneg hx0]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact pow_le_pow_right₀ hx (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      _ = (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * x ^ P.natDegree := by
          rw [Finset.sum_mul]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right (Nat.le_ceil _) (pow_nonneg hx0 _)
  refine ⟨C, fun k hk => ?_⟩
  have h1 : (1 : ℚ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have := hC k h1
  rw [hPe k hk, hP, abs_of_nonneg (by positivity)] at this
  exact_mod_cast this

theorem thm_grid_main.step_good_path (h1 : Paper.Statements.thm_stage1)
    (ht : Paper.Statements.thm_grid_main.step_thresholds) (hpk : Paper.Statements.lem_pk_degree) :
    Paper.Statements.thm_grid_main.step_good_path := by
  intro k hk V _ D hD
  obtain ⟨hw', hl', -⟩ := hpk.2.2.2 k hk
  exact (h1 _ _ hw' hl').1 V D ((ht k hk).1.trans hD)

theorem thm_grid_main.step_cycle (hc : Paper.Statements.thm_closing.good)
    (hwl : Paper.Statements.thm_grid_main.step_wl)
    (ht : Paper.Statements.thm_grid_main.step_thresholds) :
    Paper.Statements.thm_grid_main.step_cycle := by
  intro k hk V _ D ⟨p, hp⟩
  obtain ⟨hw, hl⟩ := hwl k hk
  obtain ⟨-, h2, h3⟩ := ht k hk
  exact hc V D _ _ hw hl p _ _ hp h2.le h3

theorem thm_grid_main.step_grid (h3 : Paper.Statements.thm_stage3) :
    Paper.Statements.thm_grid_main.step_grid := by
  intro k hk V _ D ⟨p, hp⟩
  exact (h3 k hk V D p _ _ le_rfl le_rfl hp).2

/-- Lines 9950-9951: the proof of `thm:grid-main` (its steps `step_good_path`, `step_cycle`,
`step_grid`) gives `f(k) = p(k)`. The sentence also invokes `lem:pk-degree` ("Since, by `lem:pk-degree`, the
polynomial `p` has degree `20 031 568` and `p(k)` is a positive integer"); it is kept as a hypothesis,
although this form does not need it (`pk` is `ℕ`-valued, and the degree serves the `O`-bound of
`thm_grid_main`). -/
theorem sec_main.grid_main_p (hg : Paper.Statements.thm_grid_main.step_good_path)
    (hc : Paper.Statements.thm_grid_main.step_cycle) (hgr : Paper.Statements.thm_grid_main.step_grid)
    (_hpk : Paper.Statements.lem_pk_degree) :
    Paper.Statements.sec_main.grid_main_p := by
  intro k hk V _ D hD
  exact hgr k hk V D (hc k hk V D (hg k hk V D hD))

end Paper.Proofs
