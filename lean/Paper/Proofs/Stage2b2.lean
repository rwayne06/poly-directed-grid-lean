import Paper.Statements.Stage2b
import Paper.Statements.Stage2a
import Paper.Statements.Density
import Paper.Lib.Stage2b2

/-!
# Proofs of Section 12, second half, part 2: the verification of the parameters

One theorem `Paper.Proofs.X` for each claim `Paper.Statements.X` of `sec:stage2-check` (lines
7996-8061), of `rem:closing-size`, and of the parameter step `thm_hole.step_reserve_ineqs`, whose
hypotheses are the claims that the paper's proof of `X` uses.

All computations are symbolic: the closed forms are compared monomial by monomial, and no large
power is evaluated.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib.Stage2b2

/-! ## Elementary facts about `w` and `L = ℓ + 1` -/

private theorem castL (ℓ : ℕ) : (closingL ℓ : ℝ) = ℓ + 1 := by
  unfold closingL; push_cast; ring

private theorem L_ge (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : (3 : ℝ) ≤ closingL ℓ := by
  rw [castL]
  have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  linarith

private theorem castN1 (w ℓ : ℕ) :
    (closingN1 w ℓ : ℝ) = 3 * 2 ^ 12 * (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 2 := by
  unfold closingN1; push_cast; ring

private theorem castW0 (w : ℕ) : (closingW0 w : ℝ) = 3 * w := by
  unfold closingW0; push_cast; ring

private theorem castM1 (w ℓ : ℕ) :
    (closingM1 w ℓ : ℝ) = 2 ^ 20 * (w : ℝ) ^ 5 * (closingL ℓ : ℝ) ^ 2 := by
  unfold closingM1; push_cast; ring

private theorem castH0 (w ℓ : ℕ) :
    (closingH0 w ℓ : ℝ) = 2 ^ 10 * (w : ℝ) ^ 2 * (closingL ℓ : ℝ) ^ 2 := by
  unfold closingH0; push_cast; ring

private theorem castK2 (w ℓ : ℕ) : (closingK2 w ℓ : ℝ) = 2 ^ 6 * (w : ℝ) * (closingL ℓ : ℝ) := by
  unfold closingK2; push_cast; ring

/-! ## The parameters of the density lemma at `(w₀, L, δ)` (lines 8001-8009) -/

/-- Lines 8001-8003. -/
theorem sec_stage2_check.dense_params_valid : Paper.Statements.sec_stage2_check.dense_params_valid := by
  intro w ℓ hw hℓ
  have hn : (0 : ℝ) < closingN1 w ℓ := by
    have : 0 < closingN1 w ℓ := by unfold closingN1 closingL; positivity
    exact_mod_cast this
  have hinv : 1 / closingDelta w ℓ = ((4 * closingN1 w ℓ : ℕ) : ℝ) := by
    unfold closingDelta; push_cast; field_simp
  refine ⟨?_, ?_, ?_, hinv, ?_, ?_⟩
  · unfold closingW0; omega
  · unfold closingL; omega
  · unfold closingDelta; positivity
  · unfold closingDelta; positivity
  · refine ⟨((4 * closingN1 w ℓ : ℕ) : ℤ), ?_⟩
    rw [hinv]; push_cast; ring

/-- Line 8004. -/
theorem sec_stage2_check.a_value
    (hdpv : Paper.Statements.sec_stage2_check.dense_params_valid) :
    Paper.Statements.sec_stage2_check.a_value := by
  intro w ℓ hw hℓ
  obtain ⟨-, -, -, hinv, -⟩ := hdpv w ℓ hw hℓ
  have hW : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hL := L_ge ℓ hℓ
  have hL1 : (1 : ℝ) ≤ closingL ℓ := by linarith
  have h4 : 4 / closingDelta w ℓ = 16 * (closingN1 w ℓ : ℝ) := by
    rw [show 4 / closingDelta w ℓ = 4 * (1 / closingDelta w ℓ) by ring, hinv]; push_cast; ring
  have hn1 : 16 * (closingN1 w ℓ : ℝ) = 3 * 2 ^ 16 * (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 2 := by
    rw [castN1]; ring
  have hle : 3 * 2 ^ 11 * (w : ℝ) * closingL ℓ ≤
      3 * 2 ^ 16 * (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 2 := by
    have := mono_monomial (c := 3 * 2 ^ 11) (d := 3 * 2 ^ 16) (a := 1) (a' := 3) (b := 1) (b' := 2)
      hW hL1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa using this
  have heq : 3 * 2 ^ 11 * (w : ℝ) * closingL ℓ = 2 ^ 11 * (closingW0 w : ℝ) * closingL ℓ := by
    rw [castW0]; ring
  refine ⟨h4, hn1, hle, heq, ?_⟩
  unfold closingA densA
  rw [h4, hn1, ← heq]
  exact max_eq_left hle

/-- Lines 8005-8009. -/
theorem sec_stage2_check.nstar_gamma_closed
    (hcf : Paper.Statements.eq_dense_params.closed_forms)
    (hdpv : Paper.Statements.sec_stage2_check.dense_params_valid)
    (hav : Paper.Statements.sec_stage2_check.a_value) :
    Paper.Statements.sec_stage2_check.nstar_gamma_closed := by
  intro w ℓ hw hℓ
  obtain ⟨h1, h3, -, -, hD⟩ := hdpv w ℓ hw hℓ
  obtain ⟨-, -, -, -, ha⟩ := hav w ℓ hw hℓ
  obtain ⟨-, -, -, -, hns, -, hg⟩ := hcf (closingW0 w) (closingL ℓ) (closingDelta w ℓ) h1 h3 hD
  have hns' : closingNStar w ℓ =
      2 ^ 42 * (closingW0 w : ℝ) ^ 2 * (closingL ℓ : ℝ) ^ 8 * closingA w ℓ ^ 6 := hns
  have hg' : closingGamma w ℓ = 2 ^ 23 * (closingL ℓ : ℝ) ^ 4 * closingA w ℓ ^ 3 := hg
  rw [ha, castW0] at hns'
  rw [ha] at hg'
  refine ⟨by rw [hns']; ring, by rw [hns']; ring, by rw [hg']; ring, by rw [hg']; ring⟩

/-- `eq:stage2-closed` (lines 8010-8013). -/
theorem eq_stage2_closed (hng : Paper.Statements.sec_stage2_check.nstar_gamma_closed) :
    Paper.Statements.eq_stage2_closed := by
  intro w ℓ hw hℓ
  obtain ⟨-, hns, -, hg⟩ := hng w ℓ hw hℓ
  have hr : closingR2 w ℓ = 2 ^ 139 * 3 ^ 8 * (w : ℝ) ^ 20 * (closingL ℓ : ℝ) ^ 20 := by
    unfold closingR2; rw [hns]; ring
  refine ⟨hr, rfl, ?_⟩
  unfold closingW2; rw [hr, hg]; ring

/-- Line 8014. -/
theorem sec_stage2_check.P_g_closed : Paper.Statements.sec_stage2_check.P_g_closed := by
  intro w ℓ _ _
  constructor
  · unfold closingP closingK2; ring
  · unfold closingG closingH0; ring

/-- Lines 8015-8016. The polynomials are written out from the closed forms of `r₂`, `w₂'`
(`eq:stage2-closed`), `P`, `g` (line 8014) and the defining formulas of `def:closing-params`. -/
theorem sec_stage2_check.polynomial_positive (hcl : Paper.Statements.eq_stage2_closed)
    (hpg : Paper.Statements.sec_stage2_check.P_g_closed) :
    Paper.Statements.sec_stage2_check.polynomial_positive := by
  open MvPolynomial in
  have key : ∀ (q : MvPolynomial (Fin 2) ℕ) (F : ℕ → ℕ → ℝ) (f : ℕ → ℕ → ℕ),
      (∀ w ℓ : ℕ, MvPolynomial.eval ![w, ℓ] q = f w ℓ) →
      (∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → F w ℓ = (f w ℓ : ℝ) ∧ f w ℓ ≠ 0) → IsPosIntPoly F := by
    intro q F f hq hF
    refine ⟨q, fun w ℓ hw hℓ => ?_⟩
    rw [hq]
    exact ⟨(hF w ℓ hw hℓ).1, Nat.one_le_iff_ne_zero.mpr (hF w ℓ hw hℓ).2⟩
  have castP : ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → (closingP w ℓ : ℝ) = 2 ^ 8 * (w : ℝ) * ((ℓ : ℝ) + 1) := by
    intro w ℓ hw hℓ; rw [(hpg w ℓ hw hℓ).1]; unfold closingL; push_cast; ring
  have castG : ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
      (closingG w ℓ : ℝ) = 2 ^ 10 * (w : ℝ) ^ 2 * ((ℓ : ℝ) + 1) ^ 3 := by
    intro w ℓ hw hℓ; rw [(hpg w ℓ hw hℓ).2]; unfold closingL; push_cast; ring
  have castR : ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
      closingR2 w ℓ = 2 ^ 139 * 3 ^ 8 * (w : ℝ) ^ 20 * ((ℓ : ℝ) + 1) ^ 20 := by
    intro w ℓ hw hℓ; rw [(hcl w ℓ hw hℓ).1, castL]
  have castM : ∀ w ℓ : ℕ, (closingM1 w ℓ : ℝ) = 2 ^ 20 * (w : ℝ) ^ 5 * ((ℓ : ℝ) + 1) ^ 2 := by
    intro w ℓ; rw [castM1, castL]
  let X0 : MvPolynomial (Fin 2) ℕ := MvPolynomial.X 0
  let L1 : MvPolynomial (Fin 2) ℕ := MvPolynomial.X 1 + 1
  let pr2 : MvPolynomial (Fin 2) ℕ := 2 ^ 139 * 3 ^ 8 * X0 ^ 20 * L1 ^ 20
  let pm1 : MvPolynomial (Fin 2) ℕ := 2 ^ 20 * X0 ^ 5 * L1 ^ 2
  let pg : MvPolynomial (Fin 2) ℕ := 2 ^ 10 * X0 ^ 2 * L1 ^ 3
  let pP : MvPolynomial (Fin 2) ℕ := 2 ^ 8 * X0 * L1
  have e0 : ∀ w ℓ : ℕ, MvPolynomial.eval ![w, ℓ] X0 = w := fun w ℓ => by simp [X0]
  have e1 : ∀ w ℓ : ℕ, MvPolynomial.eval ![w, ℓ] L1 = ℓ + 1 := fun w ℓ => by simp [L1]
  have e2 : ∀ w ℓ : ℕ, MvPolynomial.eval ![w, ℓ] (MvPolynomial.X 1) = ℓ := fun w ℓ => by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine key pr2 _ (fun w ℓ => 2 ^ 139 * 3 ^ 8 * w ^ 20 * (ℓ + 1) ^ 20)
      (fun w ℓ => by simp only [pr2, map_mul, map_pow, map_ofNat, e0, e1]) ?_
    intro w ℓ hw hℓ
    refine ⟨?_, by positivity⟩
    rw [castR w ℓ hw hℓ]; push_cast; ring
  · refine key (2 ^ 211 * 3 ^ 11 * X0 ^ 29 * L1 ^ 30) _
      (fun w ℓ => 2 ^ 211 * 3 ^ 11 * w ^ 29 * (ℓ + 1) ^ 30)
      (fun w ℓ => by simp only [map_mul, map_pow, map_ofNat, e0, e1]) ?_
    intro w ℓ hw hℓ
    refine ⟨?_, by positivity⟩
    rw [(hcl w ℓ hw hℓ).2.2, castL]; push_cast; ring
  · refine key ((pP + 2) * ((4 * pr2 + 4 * pm1) * pg + (2 * pr2 + 1) * MvPolynomial.X 1 + 4)) _
      (fun w ℓ => (2 ^ 8 * w * (ℓ + 1) + 2) *
        ((4 * (2 ^ 139 * 3 ^ 8 * w ^ 20 * (ℓ + 1) ^ 20) + 4 * (2 ^ 20 * w ^ 5 * (ℓ + 1) ^ 2)) *
            (2 ^ 10 * w ^ 2 * (ℓ + 1) ^ 3) +
          (2 * (2 ^ 139 * 3 ^ 8 * w ^ 20 * (ℓ + 1) ^ 20) + 1) * ℓ + 4))
      (fun w ℓ => by
        simp only [pP, pr2, pm1, pg, map_mul, map_add, map_pow, map_ofNat, map_one, e0, e1, e2]) ?_
    intro w ℓ hw hℓ
    refine ⟨?_, by positivity⟩
    unfold closingEll2 closingB closingS
    rw [castP w ℓ hw hℓ, castG w ℓ hw hℓ, castR w ℓ hw hℓ, castM]; push_cast; ring
  · refine key ((2 * pr2 + 1) * MvPolynomial.X 1 + 4) _
      (fun w ℓ => (2 * (2 ^ 139 * 3 ^ 8 * w ^ 20 * (ℓ + 1) ^ 20) + 1) * ℓ + 4)
      (fun w ℓ => by simp only [pr2, map_mul, map_add, map_pow, map_ofNat, map_one, e0, e1, e2]) ?_
    intro w ℓ hw hℓ
    refine ⟨?_, by positivity⟩
    unfold closingS
    rw [castR w ℓ hw hℓ]; push_cast; ring
  · refine key (2 ^ 10 * X0 ^ 2 * L1 ^ 2) _ (fun w ℓ => 2 ^ 10 * w ^ 2 * (ℓ + 1) ^ 2)
      (fun w ℓ => by simp only [map_mul, map_pow, map_ofNat, e0, e1]) ?_
    intro w ℓ hw hℓ
    refine ⟨?_, by positivity⟩
    unfold closingH0 closingL; push_cast; ring
  · refine key (2 ^ 6 * X0 * L1) _ (fun w ℓ => 2 ^ 6 * w * (ℓ + 1))
      (fun w ℓ => by simp only [map_mul, map_pow, map_ofNat, e0, e1]) ?_
    intro w ℓ hw hℓ
    refine ⟨?_, by positivity⟩
    unfold closingK2 closingL; push_cast; ring
  · refine key pm1 _ (fun w ℓ => 2 ^ 20 * w ^ 5 * (ℓ + 1) ^ 2)
      (fun w ℓ => by simp only [pm1, map_mul, map_pow, map_ofNat, e0, e1]) ?_
    intro w ℓ hw hℓ
    refine ⟨?_, by positivity⟩
    rw [castM]; push_cast; ring
  · refine key pP _ (fun w ℓ => 2 ^ 8 * w * (ℓ + 1))
      (fun w ℓ => by simp only [pP, map_mul, map_pow, map_ofNat, e0, e1]) ?_
    intro w ℓ hw hℓ
    refine ⟨?_, by positivity⟩
    rw [castP w ℓ hw hℓ]; push_cast; ring
  · refine key (4 * pr2 + 4 * pm1) _
      (fun w ℓ => 4 * (2 ^ 139 * 3 ^ 8 * w ^ 20 * (ℓ + 1) ^ 20) + 4 * (2 ^ 20 * w ^ 5 * (ℓ + 1) ^ 2))
      (fun w ℓ => by simp only [pr2, pm1, map_mul, map_add, map_pow, map_ofNat, e0, e1]) ?_
    intro w ℓ hw hℓ
    refine ⟨?_, by positivity⟩
    unfold closingB
    rw [castR w ℓ hw hℓ, castM]; push_cast; ring
  · refine key pg _ (fun w ℓ => 2 ^ 10 * w ^ 2 * (ℓ + 1) ^ 3)
      (fun w ℓ => by simp only [pg, map_mul, map_pow, map_ofNat, e0, e1]) ?_
    intro w ℓ hw hℓ
    refine ⟨?_, by positivity⟩
    rw [castG w ℓ hw hℓ]; push_cast; ring

/-- Line 8017. -/
theorem sec_stage2_check.r2_le_w2 (hcl : Paper.Statements.eq_stage2_closed)
    (hng : Paper.Statements.sec_stage2_check.nstar_gamma_closed) :
    Paper.Statements.sec_stage2_check.r2_le_w2 := by
  intro w ℓ hw hℓ
  obtain ⟨hr, hw2, -⟩ := hcl w ℓ hw hℓ
  obtain ⟨-, -, -, hg⟩ := hng w ℓ hw hℓ
  have hW : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hL := L_ge ℓ hℓ
  have hL1 : (1 : ℝ) ≤ closingL ℓ := by linarith
  have hγ : 1 ≤ closingGamma w ℓ := by
    rw [hg]
    have := mono_monomial (c := 1) (d := 2 ^ 71 * 3 ^ 3) (a := 0) (a' := 9) (b := 0) (b' := 10)
      hW hL1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa using this
  have hr0 : 0 ≤ closingR2 w ℓ := by rw [hr]; positivity
  refine ⟨hw2, hγ, ?_⟩
  have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * closingGamma w ℓ by linarith) hr0
  rw [hw2]; linarith

/-! ## `rem:closing-size` (lines 8019-8038) -/

/-- Lines 8022-8024. -/
theorem rem_closing_size.step_r2_w2 (hcl : Paper.Statements.eq_stage2_closed) :
    Paper.Statements.rem_closing_size.step_r2_w2 := by
  intro w ℓ hw hℓ
  obtain ⟨hr, -, hw2⟩ := hcl w ℓ hw hℓ
  have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  refine ⟨by rw [hr, castL], by rw [hw2, castL], by rw [castL]; linarith, castL ℓ, ?_⟩
  rw [castL]; linarith

/-- Line 8025. -/
theorem rem_closing_size.step_b (hcl : Paper.Statements.eq_stage2_closed) :
    Paper.Statements.rem_closing_size.step_b := by
  intro w ℓ hw hℓ
  obtain ⟨hr, -, -⟩ := hcl w ℓ hw hℓ
  have hW : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hL := L_ge ℓ hℓ
  have hL1 : (1 : ℝ) ≤ closingL ℓ := by linarith
  have h4m : 4 * (closingM1 w ℓ : ℝ) ≤ closingR2 w ℓ := by
    rw [castM1, hr]
    have := mono_monomial (c := 4 * 2 ^ 20) (d := 2 ^ 139 * 3 ^ 8) (a := 5) (a' := 20) (b := 2)
      (b' := 20) hW hL1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hr0 : 0 ≤ closingR2 w ℓ := by rw [hr]; positivity
  have hm0 : (0 : ℝ) ≤ closingM1 w ℓ := by positivity
  refine ⟨rfl, h4m, ?_, ?_, ?_⟩
  · unfold closingB; linarith
  · unfold closingB; linarith
  · linarith

/-- Line 8026. -/
theorem rem_closing_size.step_P_g_s (hpg : Paper.Statements.sec_stage2_check.P_g_closed)
    (hb : Paper.Statements.rem_closing_size.step_b) (hcl : Paper.Statements.eq_stage2_closed) :
    Paper.Statements.rem_closing_size.step_P_g_s := by
  intro w ℓ hw hℓ
  obtain ⟨hP, hG⟩ := hpg w ℓ hw hℓ
  obtain ⟨-, -, h4b, -, -⟩ := hb w ℓ hw hℓ
  obtain ⟨hr, -, -⟩ := hcl w ℓ hw hℓ
  have hW : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hL := L_ge ℓ hℓ
  have hL1 : (1 : ℝ) ≤ closingL ℓ := by linarith
  refine ⟨hP, hG, ?_, ?_, ?_⟩
  · rw [hP]
    have : 1 ≤ w * closingL ℓ := Nat.one_le_iff_ne_zero.mpr (by unfold closingL; positivity)
    have e1 : 2 ^ 8 * w * closingL ℓ = 2 ^ 8 * (w * closingL ℓ) := by ring
    have e2 : 2 ^ 9 * w * closingL ℓ = 2 ^ 9 * (w * closingL ℓ) := by ring
    rw [e1, e2]; omega
  · have hr4 : 4 ≤ closingR2 w ℓ := by
      rw [hr]
      have := mono_monomial (c := 4) (d := 2 ^ 139 * 3 ^ 8) (a := 0) (a' := 20) (b := 0)
        (b' := 20) hW hL1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      simpa using this
    have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    unfold closingS; rw [castL]
    clear hr h4b
    generalize closingR2 w ℓ = r at hr4 ⊢
    have := mul_le_mul_of_nonneg_left (show (0 : ℝ) ≤ ℓ by linarith) (show 0 ≤ r - 1 by linarith)
    nlinarith
  · have hGr : (closingG w ℓ : ℝ) = 2 ^ 10 * (w : ℝ) ^ 2 * (closingL ℓ : ℝ) ^ 3 := by
      rw [hG]; push_cast; ring
    have hgL : (closingL ℓ : ℝ) ≤ closingG w ℓ := by
      rw [hGr]
      have := mono_monomial (c := 1) (d := 2 ^ 10) (a := 0) (a' := 2) (b := 1) (b' := 3)
        hW hL1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      simpa using this
    have hr0 : 0 ≤ closingR2 w ℓ := by rw [hr]; positivity
    have hb0 : 0 ≤ closingB w ℓ := by linarith
    have hL0 : (0 : ℝ) ≤ closingL ℓ := by positivity
    calc 4 * closingR2 w ℓ * closingL ℓ ≤ closingB w ℓ * closingL ℓ := by gcongr
      _ ≤ closingB w ℓ * closingG w ℓ := by gcongr

/-- Lines 8027-8030. -/
theorem rem_closing_size.step_lower (hb : Paper.Statements.rem_closing_size.step_b)
    (hpgs : Paper.Statements.rem_closing_size.step_P_g_s) :
    Paper.Statements.rem_closing_size.step_lower := by
  intro w ℓ hw hℓ
  obtain ⟨-, -, h4b, -, h58⟩ := hb w ℓ hw hℓ
  obtain ⟨hP, hG, -, -, -⟩ := hpgs w ℓ hw hℓ
  have hr0 : 0 ≤ closingR2 w ℓ := by linarith
  have hb0 : 0 ≤ closingB w ℓ := by linarith
  have hs0 : 0 ≤ closingS w ℓ := by unfold closingS; positivity
  have hPr : (closingP w ℓ : ℝ) = 2 ^ 8 * (w : ℝ) * closingL ℓ := by rw [hP]; push_cast; ring
  have hGr : (closingG w ℓ : ℝ) = 2 ^ 10 * (w : ℝ) ^ 2 * (closingL ℓ : ℝ) ^ 3 := by
    rw [hG]; push_cast; ring
  have hP0 : (0 : ℝ) ≤ closingP w ℓ := by positivity
  have hG0 : (0 : ℝ) ≤ closingG w ℓ := by positivity
  constructor
  · unfold closingEll2
    have h1 : 0 ≤ 2 * (closingB w ℓ * closingG w ℓ) + ((closingP w ℓ : ℝ) + 2) * closingS w ℓ := by
      positivity
    have e : ((closingP w ℓ : ℝ) + 2) * (closingB w ℓ * closingG w ℓ + closingS w ℓ) =
        (closingP w ℓ : ℝ) * closingB w ℓ * closingG w ℓ +
          (2 * (closingB w ℓ * closingG w ℓ) + ((closingP w ℓ : ℝ) + 2) * closingS w ℓ) := by ring
    rw [e]; linarith
  · have key : (closingP w ℓ : ℝ) * closingB w ℓ * closingG w ℓ =
        2 ^ 18 * ((w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 4) * closingB w ℓ := by rw [hPr, hGr]; ring
    have hwl : 0 ≤ (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 4 := by positivity
    rw [key]
    calc 2 ^ 20 * (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 4 * closingR2 w ℓ =
        2 ^ 18 * ((w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 4) * (4 * closingR2 w ℓ) := by ring
      _ ≤ 2 ^ 18 * ((w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 4) * closingB w ℓ := by gcongr

/-- `eq:stage2-ell2bound` (lines 8031-8036). -/
theorem eq_stage2_ell2bound (hb : Paper.Statements.rem_closing_size.step_b)
    (hpgs : Paper.Statements.rem_closing_size.step_P_g_s)
    (hcl : Paper.Statements.eq_stage2_closed) :
    Paper.Statements.eq_stage2_ell2bound := by
  intro w ℓ hw hℓ
  obtain ⟨-, -, h4b, hb5, h58⟩ := hb w ℓ hw hℓ
  obtain ⟨-, hG, hP2, hs, hsb⟩ := hpgs w ℓ hw hℓ
  obtain ⟨hr, -, -⟩ := hcl w ℓ hw hℓ
  have hr0 : 0 ≤ closingR2 w ℓ := by linarith
  have hb0 : 0 ≤ closingB w ℓ := by linarith
  have hs0 : 0 ≤ closingS w ℓ := by unfold closingS; positivity
  have hGr : (closingG w ℓ : ℝ) = 2 ^ 10 * (w : ℝ) ^ 2 * (closingL ℓ : ℝ) ^ 3 := by
    rw [hG]; push_cast; ring
  have hG0 : (0 : ℝ) ≤ closingG w ℓ := by positivity
  have hP2r : (closingP w ℓ : ℝ) + 2 ≤ 2 ^ 9 * (w : ℝ) * closingL ℓ := by exact_mod_cast hP2
  have h1 : closingB w ℓ * closingG w ℓ + closingS w ℓ ≤ 2 * (8 * closingR2 w ℓ) * closingG w ℓ := by
    have : closingB w ℓ * closingG w ℓ ≤ 8 * closingR2 w ℓ * closingG w ℓ := by gcongr; linarith
    linarith
  have h0 : 0 ≤ closingB w ℓ * closingG w ℓ + closingS w ℓ := by positivity
  have hwl : (0 : ℝ) ≤ 2 ^ 9 * (w : ℝ) * closingL ℓ := by positivity
  refine ⟨rfl, ?_, by rw [hr]; ring⟩
  unfold closingEll2
  calc ((closingP w ℓ : ℝ) + 2) * (closingB w ℓ * closingG w ℓ + closingS w ℓ) ≤
      (2 ^ 9 * (w : ℝ) * closingL ℓ) * (2 * (8 * closingR2 w ℓ) * closingG w ℓ) :=
        mul_le_mul hP2r h1 h0 hwl
    _ = 2 ^ 23 * (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 4 * closingR2 w ℓ := by rw [hGr]; ring

/-- Line 8037. -/
theorem rem_closing_size.step_ell2_theta (hlow : Paper.Statements.rem_closing_size.step_lower)
    (hell : Paper.Statements.eq_stage2_ell2bound)
    (hrw : Paper.Statements.rem_closing_size.step_r2_w2) :
    Paper.Statements.rem_closing_size.step_ell2_theta := by
  refine ⟨2 ^ 159 * 3 ^ 8, 2 ^ 186 * 3 ^ 8, by positivity, by positivity, fun w ℓ hw hℓ => ?_⟩
  obtain ⟨hl1, hl2⟩ := hlow w ℓ hw hℓ
  obtain ⟨-, hu, hue⟩ := hell w ℓ hw hℓ
  obtain ⟨hr, -, hlt, hLc, hL2⟩ := hrw w ℓ hw hℓ
  have hℓ0 : (0 : ℝ) ≤ ℓ := by positivity
  have hW0 : (0 : ℝ) ≤ w := by positivity
  constructor
  · have hpow : (ℓ : ℝ) ^ 24 ≤ ((ℓ : ℝ) + 1) ^ 24 := pow_le_pow_left₀ hℓ0 (by linarith) 24
    have hw23 : (0 : ℝ) ≤ (w : ℝ) ^ 23 := by positivity
    calc 2 ^ 159 * 3 ^ 8 * (w : ℝ) ^ 23 * (ℓ : ℝ) ^ 24 ≤
        2 ^ 159 * 3 ^ 8 * (w : ℝ) ^ 23 * ((ℓ : ℝ) + 1) ^ 24 := by gcongr
      _ = 2 ^ 20 * (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 4 * closingR2 w ℓ := by rw [hr, hLc]; ring
      _ ≤ _ := hl2.trans hl1
  · have hpow : (closingL ℓ : ℝ) ^ 24 ≤ (2 * (ℓ : ℝ)) ^ 24 :=
      pow_le_pow_left₀ (by positivity) hL2 24
    have hw23 : (0 : ℝ) ≤ (w : ℝ) ^ 23 := by positivity
    calc closingEll2 w ℓ ≤ 2 ^ 162 * 3 ^ 8 * (w : ℝ) ^ 23 * (closingL ℓ : ℝ) ^ 24 := hue ▸ hu
      _ ≤ 2 ^ 162 * 3 ^ 8 * (w : ℝ) ^ 23 * (2 * (ℓ : ℝ)) ^ 24 := by gcongr
      _ = 2 ^ 186 * 3 ^ 8 * (w : ℝ) ^ 23 * (ℓ : ℝ) ^ 24 := by ring

/-- `rem:closing-size` (lines 8019-8038). -/
theorem rem_closing_size (hrw : Paper.Statements.rem_closing_size.step_r2_w2)
    (hth : Paper.Statements.rem_closing_size.step_ell2_theta) :
    Paper.Statements.rem_closing_size := by
  refine ⟨fun w ℓ hw hℓ => ⟨(hrw w ℓ hw hℓ).1, (hrw w ℓ hw hℓ).2.1⟩, ?_, ?_, hth⟩
  · refine ⟨2 ^ 139 * 3 ^ 8, 2 ^ 159 * 3 ^ 8, by positivity, by positivity, fun w ℓ hw hℓ => ?_⟩
    obtain ⟨hr, -, -, hLc, hL2⟩ := hrw w ℓ hw hℓ
    have hℓ0 : (0 : ℝ) ≤ ℓ := by positivity
    have hw0 : (0 : ℝ) ≤ (w : ℝ) ^ 20 := by positivity
    have hp1 : (ℓ : ℝ) ^ 20 ≤ ((ℓ : ℝ) + 1) ^ 20 := pow_le_pow_left₀ hℓ0 (by linarith) 20
    have hp2 : ((ℓ : ℝ) + 1) ^ 20 ≤ (2 * (ℓ : ℝ)) ^ 20 :=
      pow_le_pow_left₀ (by positivity) (by rw [← hLc]; exact hL2) 20
    rw [hr]
    constructor
    · gcongr
    · calc 2 ^ 139 * 3 ^ 8 * (w : ℝ) ^ 20 * ((ℓ : ℝ) + 1) ^ 20 ≤
          2 ^ 139 * 3 ^ 8 * (w : ℝ) ^ 20 * (2 * (ℓ : ℝ)) ^ 20 := by gcongr
        _ = 2 ^ 159 * 3 ^ 8 * (w : ℝ) ^ 20 * (ℓ : ℝ) ^ 20 := by ring
  · refine ⟨2 ^ 211 * 3 ^ 11, 2 ^ 241 * 3 ^ 11, by positivity, by positivity, fun w ℓ hw hℓ => ?_⟩
    obtain ⟨-, hw2, -, hLc, hL2⟩ := hrw w ℓ hw hℓ
    have hℓ0 : (0 : ℝ) ≤ ℓ := by positivity
    have hw0 : (0 : ℝ) ≤ (w : ℝ) ^ 29 := by positivity
    have hp1 : (ℓ : ℝ) ^ 30 ≤ ((ℓ : ℝ) + 1) ^ 30 := pow_le_pow_left₀ hℓ0 (by linarith) 30
    have hp2 : ((ℓ : ℝ) + 1) ^ 30 ≤ (2 * (ℓ : ℝ)) ^ 30 :=
      pow_le_pow_left₀ (by positivity) (by rw [← hLc]; exact hL2) 30
    rw [hw2]
    constructor
    · gcongr
    · calc 2 ^ 211 * 3 ^ 11 * (w : ℝ) ^ 29 * ((ℓ : ℝ) + 1) ^ 30 ≤
          2 ^ 211 * 3 ^ 11 * (w : ℝ) ^ 29 * (2 * (ℓ : ℝ)) ^ 30 := by gcongr
        _ = 2 ^ 241 * 3 ^ 11 * (w : ℝ) ^ 29 * (ℓ : ℝ) ^ 30 := by ring

/-! ## The inequalities of `eq:stage2-reserves` and `eq:stage2-more` (lines 8040-8047) -/

/-- Line 8042. -/
theorem sec_stage2_check.r_h (hcl : Paper.Statements.eq_stage2_closed)
    (hr2w2 : Paper.Statements.sec_stage2_check.r2_le_w2) :
    Paper.Statements.sec_stage2_check.r_h := by
  intro w ℓ hw hℓ
  obtain ⟨hr, -, -⟩ := hcl w ℓ hw hℓ
  obtain ⟨hw2, hγ, -⟩ := hr2w2 w ℓ hw hℓ
  have hW : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hL := L_ge ℓ hℓ
  have hL1 : (1 : ℝ) ≤ closingL ℓ := by linarith
  have h3 : 3 * (w : ℝ) ≤ closingR2 w ℓ := by
    rw [hr]
    have := mono_monomial (c := 3) (d := 2 ^ 139 * 3 ^ 8) (a := 1) (a' := 20) (b := 0) (b' := 20)
      hW hL1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa using this
  have hr0 : 0 < closingR2 w ℓ := by linarith
  refine ⟨hr, h3, hw2, ?_⟩
  have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * closingGamma w ℓ - 1 by linarith) hr0.le
  rw [hw2]; linarith

/-- Line 8043. -/
theorem sec_stage2_check.nstar_reserve
    (hng : Paper.Statements.sec_stage2_check.nstar_gamma_closed)
    (hpg : Paper.Statements.sec_stage2_check.P_g_closed) :
    Paper.Statements.sec_stage2_check.nstar_reserve := by
  intro w ℓ hw hℓ
  obtain ⟨-, hns, -, -⟩ := hng w ℓ hw hℓ
  obtain ⟨hP, -⟩ := hpg w ℓ hw hℓ
  have hW : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hL := L_ge ℓ hℓ
  have hL1 : (1 : ℝ) ≤ closingL ℓ := by linarith
  have h3 : closingNStar w ℓ / 3 = 2 ^ 138 * 3 ^ 7 * (w : ℝ) ^ 20 * (closingL ℓ : ℝ) ^ 20 := by
    rw [hns]; ring
  have hP2 : closingP w ℓ + 2 ≤ 2 ^ 9 * w * closingL ℓ := by
    rw [hP]
    have : 1 ≤ w * closingL ℓ := Nat.one_le_iff_ne_zero.mpr (by unfold closingL; positivity)
    have e1 : 2 ^ 8 * w * closingL ℓ = 2 ^ 8 * (w * closingL ℓ) := by ring
    have e2 : 2 ^ 9 * w * closingL ℓ = 2 ^ 9 * (w * closingL ℓ) := by ring
    rw [e1, e2]; omega
  have hP2r : (closingP w ℓ : ℝ) + 2 ≤ 2 ^ 9 * (w : ℝ) * closingL ℓ := by exact_mod_cast hP2
  have hn0 : (0 : ℝ) < closingN1 w ℓ := by
    have : 0 < closingN1 w ℓ := by unfold closingN1 closingL; positivity
    exact_mod_cast this
  have a1 : (closingN1 w ℓ : ℝ) < closingNStar w ℓ / 3 := by
    have : 2 * (closingN1 w ℓ : ℝ) ≤ closingNStar w ℓ / 3 := by
      rw [h3, castN1]
      have := mono_monomial (c := 2 * 3 * 2 ^ 12) (d := 2 ^ 138 * 3 ^ 7) (a := 3) (a' := 20) (b := 2)
        (b' := 20) hW hL1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    linarith
  have a2 : 3 * (w : ℝ) * ((closingP w ℓ : ℝ) + 2) ≤ 3 * 2 ^ 9 * (w : ℝ) ^ 2 * closingL ℓ := by
    have hw0 : (0 : ℝ) ≤ 3 * w := by positivity
    calc 3 * (w : ℝ) * ((closingP w ℓ : ℝ) + 2) ≤ 3 * (w : ℝ) * (2 ^ 9 * (w : ℝ) * closingL ℓ) :=
          mul_le_mul_of_nonneg_left hP2r hw0
      _ = 3 * 2 ^ 9 * (w : ℝ) ^ 2 * closingL ℓ := by ring
  have a3 : 3 * 2 ^ 9 * (w : ℝ) ^ 2 * closingL ℓ < closingNStar w ℓ / 3 := by
    have h0 : 0 < 3 * 2 ^ 9 * (w : ℝ) ^ 2 * closingL ℓ := by positivity
    have : 2 * (3 * 2 ^ 9 * (w : ℝ) ^ 2 * closingL ℓ) ≤ closingNStar w ℓ / 3 := by
      rw [h3]
      have := mono_monomial (c := 2 * 3 * 2 ^ 9) (d := 2 ^ 138 * 3 ^ 7) (a := 2) (a' := 20) (b := 1)
        (b' := 20) hW hL1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      simp only [pow_one] at this
      linarith
    linarith
  have a4 : 36 * (w : ℝ) ^ 2 < closingNStar w ℓ / 3 := by
    have h0 : 0 < 36 * (w : ℝ) ^ 2 := by positivity
    have : 2 * (36 * (w : ℝ) ^ 2) ≤ closingNStar w ℓ / 3 := by
      rw [h3]
      have := mono_monomial (c := 2 * 36) (d := 2 ^ 138 * 3 ^ 7) (a := 2) (a' := 20) (b := 0)
        (b' := 20) hW hL1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      simp only [pow_zero, mul_one] at this
      linarith
    linarith
  refine ⟨h3, castN1 w ℓ, a1, a2, a3, a4, ?_⟩
  linarith

/-- Line 8044. -/
theorem sec_stage2_check.gamma_reserve
    (hng : Paper.Statements.sec_stage2_check.nstar_gamma_closed)
    (hcl : Paper.Statements.eq_stage2_closed) :
    Paper.Statements.sec_stage2_check.gamma_reserve := by
  intro w ℓ hw hℓ
  obtain ⟨-, -, -, hg⟩ := hng w ℓ hw hℓ
  obtain ⟨hr, hw2, -⟩ := hcl w ℓ hw hℓ
  have hW : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hL := L_ge ℓ hℓ
  have hL1 : (1 : ℝ) ≤ closingL ℓ := by linarith
  have a1 : 3 * 2 ^ 13 * (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 2 ≤ closingGamma w ℓ := by
    rw [hg]; exact mono_monomial hW hL1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a2 : 3 * 2 ^ 13 * (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 2 = 2 * (closingN1 w ℓ : ℝ) := by
    rw [castN1]; ring
  have a3 : 4 ≤ 2 * (closingN1 w ℓ : ℝ) := by
    rw [← a2]
    have := mono_monomial (c := 4) (d := 3 * 2 ^ 13) (a := 0) (a' := 3) (b := 0) (b' := 2)
      hW hL1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa using this
  have a4 : closingW2 w ℓ - 4 * closingR2 w ℓ = (2 * closingGamma w ℓ - 4) * closingR2 w ℓ := by
    rw [hw2]; ring
  have hr0 : 0 ≤ closingR2 w ℓ := by rw [hr]; positivity
  refine ⟨hg, a1, a2, a3, a4, ?_⟩
  have h4 : 0 ≤ (closingGamma w ℓ - 4) * closingR2 w ℓ := mul_nonneg (by linarith) hr0
  have e : (2 * closingGamma w ℓ - 4) * closingR2 w ℓ =
      closingGamma w ℓ * closingR2 w ℓ + (closingGamma w ℓ - 4) * closingR2 w ℓ := by ring
  rw [a4, e]; linarith

/-- Line 8045. -/
theorem sec_stage2_check.more_small (hpg : Paper.Statements.sec_stage2_check.P_g_closed)
    (hb : Paper.Statements.rem_closing_size.step_b) :
    Paper.Statements.sec_stage2_check.more_small := by
  intro w ℓ hw hℓ
  obtain ⟨hP, hG⟩ := hpg w ℓ hw hℓ
  obtain ⟨-, -, h4b, -, h58⟩ := hb w ℓ hw hℓ
  have hr0 : 0 ≤ closingR2 w ℓ := by linarith
  have hb0 : 0 ≤ closingB w ℓ := by linarith
  have hG1 : 1 ≤ closingG w ℓ := by
    rw [hG]; exact Nat.one_le_iff_ne_zero.mpr (by unfold closingL; positivity)
  have hG1r : (1 : ℝ) ≤ closingG w ℓ := by exact_mod_cast hG1
  refine ⟨hP, ?_, rfl, ?_, ?_, h4b, by linarith⟩
  · rw [hP]; exact Nat.one_le_iff_ne_zero.mpr (by unfold closingL; positivity)
  · unfold closingH0
    have h1 : 1 ≤ w * closingL ℓ ^ 2 := Nat.one_le_iff_ne_zero.mpr (by unfold closingL; positivity)
    calc 6 * w ≤ 2 ^ 10 * w * (w * closingL ℓ ^ 2) := by nlinarith
      _ = 2 ^ 10 * w ^ 2 * closingL ℓ ^ 2 := by ring
  · nlinarith

/-- Line 8046. The paper's "`s > 0`" follows from the closed form of `r₂` (`r₂ ≥ 0`). -/
theorem sec_stage2_check.ell2_strict (hcl : Paper.Statements.eq_stage2_closed) :
    Paper.Statements.sec_stage2_check.ell2_strict := by
  intro w ℓ hw hℓ
  obtain ⟨hr, -, -⟩ := hcl w ℓ hw hℓ
  have hr0 : 0 ≤ closingR2 w ℓ := by rw [hr]; positivity
  have hs : 0 < closingS w ℓ := by unfold closingS; positivity
  have heq : closingEll2 w ℓ = ((closingP w ℓ : ℝ) + 2) * closingB w ℓ * closingG w ℓ +
      ((closingP w ℓ : ℝ) + 1) * closingS w ℓ + closingS w ℓ := by unfold closingEll2; ring
  refine ⟨heq, hs, ?_⟩
  rw [heq]; linarith

/-- Line 8047. -/
theorem sec_stage2_check.ell_gt_2r (hes : Paper.Statements.sec_stage2_check.ell2_strict)
    (hms : Paper.Statements.sec_stage2_check.more_small) :
    Paper.Statements.sec_stage2_check.ell_gt_2r := by
  intro w ℓ ℓ' hw hℓ hle
  obtain ⟨-, hs, hlt⟩ := hes w ℓ hw hℓ
  obtain ⟨-, -, -, -, hbbg, h4b, h24⟩ := hms w ℓ hw hℓ
  have hP0 : (0 : ℝ) ≤ closingP w ℓ := by positivity
  have hr0 : 0 ≤ closingR2 w ℓ := by linarith
  have hbg0 : 0 ≤ closingB w ℓ * closingG w ℓ := by linarith
  constructor
  · have : 0 ≤ ((closingP w ℓ : ℝ) + 1) * closingS w ℓ := by positivity
    linarith
  · have e : ((closingP w ℓ : ℝ) + 2) * closingB w ℓ * closingG w ℓ =
        ((closingP w ℓ : ℝ) + 2) * (closingB w ℓ * closingG w ℓ) := by ring
    rw [e]; nlinarith

/-! ## `eq:stage2-hole-reserves` (lines 8049-8056) and the step of `thm:hole` that uses it -/

/-- Lines 8049-8056. -/
theorem sec_stage2_check.hole_reserves : Paper.Statements.sec_stage2_check.hole_reserves := by
  intro w ℓ hw hℓ
  have hW : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hL := L_ge ℓ hℓ
  have hL1 : (1 : ℝ) ≤ closingL ℓ := by linarith
  have hW0 : (w : ℝ) ≠ 0 := by positivity
  have hL0 : (closingL ℓ : ℝ) ≠ 0 := by positivity
  refine ⟨by unfold closingN1 closingW0 closingH0; ring, ?_, by norm_num, ?_, by norm_num, ?_,
    by norm_num⟩
  · rw [castW0, castN1, castM1, castH0]
    have e : (3 * (w : ℝ) - 1) * (3 * 2 ^ 12 * (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 2) ^ 2 /
        (2 ^ 20 * (w : ℝ) ^ 5 * (closingL ℓ : ℝ) ^ 2 * (2 ^ 10 * (w : ℝ) ^ 2 * (closingL ℓ : ℝ) ^ 2)) =
        9 * (3 * (w : ℝ) - 1) / (64 * w) := by
      field_simp; ring
    rw [e, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [castW0, castK2]; field_simp; ring
  · rw [castW0, castH0]; field_simp; ring

/-- Proof of `thm:hole` (lines 7834-7837). -/
theorem thm_hole.step_reserve_ineqs (hn1 : Paper.Statements.eq_stage2_hole_reserves.n1_eq)
    (hK2 : Paper.Statements.eq_stage2_hole_reserves.K2_gt)
    (hh0 : Paper.Statements.eq_stage2_hole_reserves.h0_gt) :
    Paper.Statements.thm_hole.step_reserve_ineqs := by
  intro w ℓ hw hℓ
  have er : (closingN1 w ℓ : ℝ) = 4 * (closingW0 w : ℝ) * closingH0 w ℓ := by
    exact_mod_cast hn1 w ℓ hw hℓ
  have kr : 16 * (closingW0 w : ℝ) * closingL ℓ < closingK2 w ℓ := by
    exact_mod_cast hK2 w ℓ hw hℓ
  have hr : 32 * (closingW0 w : ℝ) ^ 2 * (closingL ℓ : ℝ) ^ 2 < closingH0 w ℓ := by
    exact_mod_cast hh0 w ℓ hw hℓ
  have hH0 : (0 : ℝ) < closingH0 w ℓ := by
    have : (0 : ℝ) ≤ 32 * (closingW0 w : ℝ) ^ 2 * (closingL ℓ : ℝ) ^ 2 := by positivity
    linarith
  have hK0 : (0 : ℝ) < closingK2 w ℓ := by
    have : (0 : ℝ) ≤ 16 * (closingW0 w : ℝ) * closingL ℓ := by positivity
    linarith
  rw [er]
  constructor
  · have := mul_lt_mul_of_pos_right kr hH0
    nlinarith
  · have hpos : (0 : ℝ) < closingH0 w ℓ * (closingK2 w ℓ : ℝ) ^ 2 / 4 := by positivity
    have := mul_lt_mul_of_pos_right hr hpos
    nlinarith

/-! ## The configuration of `fig:stage2-hole-web` (caption, lines 7811-7823)

Each of the four claims is a finite computation on the drawn configuration, checked by evaluation. -/

/-- Caption of `fig:stage2-hole-web`, lines 7814-7815. -/
theorem fig_stage2_hole_web.sweeps : Paper.Statements.fig_stage2_hole_web.sweeps := by
  unfold Paper.Statements.fig_stage2_hole_web.sweeps
  decide

/-- Caption of `fig:stage2-hole-web`, line 7816. -/
theorem fig_stage2_hole_web.order : Paper.Statements.fig_stage2_hole_web.order := by
  unfold Paper.Statements.fig_stage2_hole_web.order
  have h : ∀ x ∈ figHoleWeb.lines, ∀ k ∈ Finset.Icc (1 : ℕ) 3, ∀ k' ∈ Finset.Icc (1 : ℕ) 3, k < k' →
      ∀ u ∈ x, u ∈ linkVerts (figHoleWeb.Q k) → ∀ v ∈ x, v ∈ linkVerts (figHoleWeb.Q k') →
        u ≠ v ∧ x.idxOf u < x.idxOf v := by decide
  intro x hx k hk k' hk' hkk u hu hu' v hv hv'
  obtain ⟨h1, h2⟩ := h x hx k hk k' hk' hkk u hu hu' v hv hv'
  exact precedes_of_idxOf x u v h1 hv h2

/-- Caption of `fig:stage2-hole-web`, line 7817. -/
theorem fig_stage2_hole_web.pieces : Paper.Statements.fig_stage2_hole_web.pieces := by
  unfold Paper.Statements.fig_stage2_hole_web.pieces
  decide

/-- Caption of `fig:stage2-hole-web`, lines 7818-7822. -/
theorem fig_stage2_hole_web.misses : Paper.Statements.fig_stage2_hole_web.misses := by
  unfold Paper.Statements.fig_stage2_hole_web.misses
  decide

end Paper.Proofs
