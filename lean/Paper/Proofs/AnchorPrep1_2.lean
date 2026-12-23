import Paper.Statements.Prep
import Paper.Statements.Density
import Paper.Lib.AnchorPrep1

/-!
# Proofs of Section 8 (`sec:prep`): the parameters of `tab:prep-params` (`lem:prep-size`)

The parameter facts are proved symbolically: the huge numbers of `tab:prep-params` are never evaluated.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Statements

/-- `eq:prep-density-identity` (lines 5499-5502): by the closed forms of `eq:dense-params` and `eq:gamma`,
`n_*(4w,δ) = 2^{42}(4w)²L⁸a⁶ = w²(2^{23}L⁴a³)² = w²γ(4w,δ)²`. -/
theorem eq_prep_density_identity (h_cf : Paper.Statements.eq_dense_params.closed_forms) :
    Paper.Statements.eq_prep_density_identity := by
  intro w ℓ δ hw hℓ hδ
  obtain ⟨-, -, -, -, hn, -, hγ⟩ := h_cf (4 * w) (ℓ + 4) δ (by omega) (by omega) hδ
  rw [hn, hγ]
  push_cast
  ring

/-- Proof of `lem:prep-size`, lines 5874-5876: `1/δ₀ = 2n` and `1/δ₁ = 2r` are positive integers, so
`γ₀ = γ(4w,δ₀)` and `γ₁ = γ(4w,δ₁)` are positive integers (`sec_density.params_at_facts`), and so are the
other numbers of the table, as products and maxima of positive integers. -/
theorem lem_prep_size.step_1 (h_facts : Paper.Statements.sec_density.params_at_facts) :
    Paper.Statements.lem_prep_size.step_1 := by
  intro n g w ℓ hn hg hw hℓ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hδ0 : IsDensDelta (prepDelta0 n) := by
    refine ⟨by unfold prepDelta0; positivity, ⟨2 * n, ?_⟩⟩
    unfold prepDelta0; push_cast; field_simp
  have hinv0 : 1 / prepDelta0 n = ((2 * n : ℕ) : ℝ) := by
    unfold prepDelta0; push_cast; field_simp
  obtain ⟨-, -, -, -, ⟨N0, hN0, hγ0⟩, -⟩ :=
    h_facts (4 * w) (ℓ + 4) (prepDelta0 n) (by omega) (by omega) hδ0
  have hg0 : prepGamma0 n w ℓ = N0 := by
    unfold prepGamma0; rw [hγ0]; exact Nat.floor_natCast N0
  have hm : 0 < prepM n g w ℓ := by unfold prepM; omega
  have hNI : 0 < prepNI n g w ℓ := by
    unfold prepNI; rw [hg0]; positivity
  have hq : 0 < prepQ0 n g := by unfold prepQ0; omega
  have hr : 0 < prepR n g w ℓ := by unfold prepR; positivity
  have hrpos : (0 : ℝ) < prepR n g w ℓ := by exact_mod_cast hr
  have hδ1 : IsDensDelta (prepDelta1 n g w ℓ) := by
    refine ⟨by unfold prepDelta1; positivity, ⟨2 * prepR n g w ℓ, ?_⟩⟩
    unfold prepDelta1; push_cast; field_simp
  have hinv1 : 1 / prepDelta1 n g w ℓ = ((2 * prepR n g w ℓ : ℕ) : ℝ) := by
    unfold prepDelta1; push_cast; field_simp
  obtain ⟨-, -, -, -, ⟨N1, hN1, hγ1⟩, -⟩ :=
    h_facts (4 * w) (ℓ + 4) (prepDelta1 n g w ℓ) (by omega) (by omega) hδ1
  have hg1 : prepGamma1 n g w ℓ = N1 := by
    unfold prepGamma1; rw [hγ1]; exact Nat.floor_natCast N1
  have hF : 0 < prepF n g w ℓ := by unfold prepF; rw [hg1]; positivity
  have hK : 0 < prepK1 n g w ℓ := by unfold prepK1; rw [hg1]; positivity
  have hng : 0 < prepNg n g w ℓ := by unfold prepNg; positivity
  have hS : 0 < prepSigma n g w ℓ := by unfold prepSigma; positivity
  have hNp : 0 < prepNp n g w ℓ := by unfold prepNp; positivity
  refine ⟨hδ0, hinv0, ?_, by rw [hg0]; exact hN0, hm, hNI, hq, hr, hδ1, hinv1, ?_, by rw [hg1]; exact hN1,
    hF, hK, hng, hS, hNp⟩
  · rw [hγ0, hg0]
  · rw [hγ1, hg1]

/-- Proof of `lem:prep-size`, line 5877: `K₁ = 2γ₁F ≥ 2`, and `N_p = n_gΣ ≥ 2F(K₁ + 2) ≥ 4`. -/
theorem lem_prep_size.step_2 (h1 : Paper.Statements.lem_prep_size.step_1) :
    Paper.Statements.lem_prep_size.step_2 := by
  intro n g w ℓ hn hg hw hℓ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hγ1, hF, -, hng, -, -⟩ := h1 n g w ℓ hn hg hw hℓ
  have hK : 2 ≤ prepK1 n g w ℓ := by
    unfold prepK1
    have : 1 ≤ prepGamma1 n g w ℓ * prepF n g w ℓ := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  refine ⟨hK, ?_⟩
  unfold prepNp prepSigma
  have h8 : 8 ≤ 2 * prepF n g w ℓ * (prepK1 n g w ℓ + 2) := by nlinarith
  nlinarith

/-- Proof of `lem:prep-size`, line 5880: `r ≥ γ₀ ≥ a(4w,δ₀) ≥ 2^{13}wL`, by rows (R2), (R3) and the closed
form `γ = 2^{23}L⁴a³` (`eq:gamma`). -/
theorem lem_prep_size.step_3 (h_cf : Paper.Statements.eq_dense_params.closed_forms)
    (h1 : Paper.Statements.lem_prep_size.step_1) : Paper.Statements.lem_prep_size.step_3 := by
  intro n g w ℓ hn hg hw hℓ
  obtain ⟨hδ0, -, hγ0, hγ0p, hm, -, -, -⟩ := h1 n g w ℓ hn hg hw hℓ
  obtain ⟨-, -, -, -, -, -, hγ⟩ := h_cf (4 * w) (ℓ + 4) (prepDelta0 n) (by omega) (by omega) hδ0
  have ha : 2 ^ 13 * (w : ℝ) * (ℓ + 4 : ℕ) ≤ densA (4 * w) (ℓ + 4) (prepDelta0 n) := by
    unfold densA
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    push_cast; ring
  refine ⟨?_, ?_, ha⟩
  · unfold prepR prepNI prepQ0
    have h1' : 1 ≤ 8 * (n + g) * 128 * n * prepM n g w ℓ := by
      have : 0 < 8 * (n + g) * 128 * n * prepM n g w ℓ := by
        have : 0 < n := by omega
        positivity
      omega
    calc prepGamma0 n w ℓ = 1 * prepGamma0 n w ℓ := (one_mul _).symm
      _ ≤ (8 * (n + g) * 128 * n * prepM n g w ℓ) * prepGamma0 n w ℓ := Nat.mul_le_mul_right _ h1'
      _ = 8 * (n + g) * (128 * n * prepGamma0 n w ℓ * prepM n g w ℓ) := by ring
  · rw [← hγ0, hγ]
    have hL : (1 : ℝ) ≤ ((ℓ + 4 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ ℓ + 4 by omega)
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
    have ha1 : 1 ≤ densA (4 * w) (ℓ + 4) (prepDelta0 n) := by
      refine le_trans ?_ ha
      have : (1 : ℝ) ≤ 2 ^ 13 * (w : ℝ) := by nlinarith
      nlinarith
    set a := densA (4 * w) (ℓ + 4) (prepDelta0 n)
    set L : ℝ := ((ℓ + 4 : ℕ) : ℝ)
    have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
    have h2 : 1 ≤ a * a := by nlinarith
    have ha3 : a ≤ a ^ 3 := by
      calc a = a * 1 := (mul_one a).symm
        _ ≤ a * (a * a) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = a ^ 3 := by ring
    have : a ^ 3 ≤ 2 ^ 23 * L ^ 4 * a ^ 3 := by
      have : (0 : ℝ) ≤ a ^ 3 := by positivity
      nlinarith
    linarith

/-- Proof of `lem:prep-size`, lines 5881-5884: since `4/δ₁ = 8r ≥ 2^{13}wL`, `a(4w,δ₁) = 8r` and
`γ₁ = 2^{23}L⁴(8r)³ = 2^{32}L⁴r³`. -/
theorem lem_prep_size.step_4 (h3 : Paper.Statements.lem_prep_size.step_3)
    (h_cf : Paper.Statements.eq_dense_params.closed_forms)
    (h1 : Paper.Statements.lem_prep_size.step_1) : Paper.Statements.lem_prep_size.step_4 := by
  intro n g w ℓ hn hg hw hℓ
  obtain ⟨-, -, -, -, -, -, -, -, hδ1, hinv1, hγ1, -⟩ := h1 n g w ℓ hn hg hw hℓ
  obtain ⟨hr0, ha0, h13⟩ := h3 n g w ℓ hn hg hw hℓ
  obtain ⟨-, -, -, -, -, -, hγ⟩ := h_cf (4 * w) (ℓ + 4) (prepDelta1 n g w ℓ) (by omega) (by omega) hδ1
  have hr0' : ((prepGamma0 n w ℓ : ℕ) : ℝ) ≤ prepR n g w ℓ := by exact_mod_cast hr0
  have ha : densA (4 * w) (ℓ + 4) (prepDelta1 n g w ℓ) = 8 * (prepR n g w ℓ : ℝ) := by
    unfold densA
    have h4 : 4 / prepDelta1 n g w ℓ = 8 * (prepR n g w ℓ : ℝ) := by
      rw [div_eq_mul_one_div, hinv1]; push_cast; ring
    rw [h4]
    apply max_eq_left
    have hr1 : (0 : ℝ) ≤ prepR n g w ℓ := by positivity
    have : 2 ^ 11 * ((4 * w : ℕ) : ℝ) * ((ℓ + 4 : ℕ) : ℝ) = 2 ^ 13 * (w : ℝ) * ((ℓ + 4 : ℕ) : ℝ) := by
      push_cast; ring
    rw [this]
    linarith
  refine ⟨ha, ?_⟩
  have : ((prepGamma1 n g w ℓ : ℕ) : ℝ) =
      ((2 ^ 32 * (ℓ + 4) ^ 4 * prepR n g w ℓ ^ 3 : ℕ) : ℝ) := by
    rw [← hγ1, hγ, ha]; push_cast; ring
  exact_mod_cast this

/-- Proof of `lem:prep-size`, line 5885: `F = w²γ₁² ≥ γ₁ ≥ r`, as `γ₁ = 2^{32}L⁴r³`. -/
theorem lem_prep_size.step_5 (h4 : Paper.Statements.lem_prep_size.step_4)
    (h1 : Paper.Statements.lem_prep_size.step_1) : Paper.Statements.lem_prep_size.step_5 := by
  intro n g w ℓ hn hg hw hℓ
  obtain ⟨-, -, -, -, -, -, -, hr, -, -, -, hγ1p, -⟩ := h1 n g w ℓ hn hg hw hℓ
  obtain ⟨-, hγ1⟩ := h4 n g w ℓ hn hg hw hℓ
  refine ⟨?_, ?_⟩
  · unfold prepF
    have : 1 ≤ w ^ 2 * prepGamma1 n g w ℓ := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  · rw [hγ1]
    have hr3 : prepR n g w ℓ ≤ prepR n g w ℓ ^ 3 := by
      calc prepR n g w ℓ = prepR n g w ℓ ^ 1 := (pow_one _).symm
        _ ≤ prepR n g w ℓ ^ 3 := Nat.pow_le_pow_right hr (by norm_num)
    have : 1 ≤ 2 ^ 32 * (ℓ + 4) ^ 4 := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith

/-- Proof of `lem:prep-size`, line 5886: `m = max(2g, w²γ₀²) ≥ max(2g, n_*(4w,δ₀))` and `F = w²γ₁² =
n_*(4w,δ₁)`, by `eq:prep-density-identity`. -/
theorem lem_prep_size.step_6 (h_id : Paper.Statements.eq_prep_density_identity)
    (h1 : Paper.Statements.lem_prep_size.step_1) : Paper.Statements.lem_prep_size.step_6 := by
  intro n g w ℓ hn hg hw hℓ
  obtain ⟨hδ0, -, hγ0, -, -, -, -, -, hδ1, -, hγ1, -⟩ := h1 n g w ℓ hn hg hw hℓ
  refine ⟨?_, ?_⟩
  · rw [h_id w ℓ (prepDelta0 n) hw hℓ hδ0, hγ0]
    unfold prepM
    push_cast
    exact max_le_max le_rfl le_rfl
  · rw [h_id w ℓ (prepDelta1 n g w ℓ) hw hℓ hδ1, hγ1]
    unfold prepF
    push_cast; ring

/-- Proof of `lem:prep-size`, lines 5887-5888: `r = 8q₀N_I ≥ 8gN_I ≥ N_I ≥ m`, by rows (R2) and (R3). -/
theorem lem_prep_size.step_7 (h1 : Paper.Statements.lem_prep_size.step_1) :
    Paper.Statements.lem_prep_size.step_7 := by
  intro n g w ℓ hn hg hw hℓ
  obtain ⟨-, -, -, hγ0p, -⟩ := h1 n g w ℓ hn hg hw hℓ
  refine ⟨?_, ?_, ?_⟩
  · unfold prepR prepQ0
    have : g ≤ n + g := by omega
    calc 8 * g * prepNI n g w ℓ ≤ 8 * (n + g) * prepNI n g w ℓ := by gcongr
      _ = 8 * (n + g) * prepNI n g w ℓ := rfl
  · have : 1 ≤ 8 * g := by omega
    calc prepNI n g w ℓ = 1 * prepNI n g w ℓ := (one_mul _).symm
      _ ≤ 8 * g * prepNI n g w ℓ := Nat.mul_le_mul_right _ this
  · unfold prepNI
    have : 1 ≤ 128 * n * prepGamma0 n w ℓ := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc prepM n g w ℓ = 1 * prepM n g w ℓ := (one_mul _).symm
      _ ≤ 128 * n * prepGamma0 n w ℓ * prepM n g w ℓ := Nat.mul_le_mul_right _ this

/-- Proof of `lem:prep-size`, lines 5891-5896: `N_p = n_gΣ ≤ 32rFK₁² = 2⁷rw⁶γ₁⁸ = 2^{263}w⁶L^{32}r^{25}`,
using `K₁ + 2 ≤ 2K₁`, `K₁ = 2γ₁F`, `F = w²γ₁²` and `γ₁ = 2^{32}L⁴r³`. -/
theorem lem_prep_size.step_8 (h2 : Paper.Statements.lem_prep_size.step_2)
    (h4 : Paper.Statements.lem_prep_size.step_4) : Paper.Statements.lem_prep_size.step_8 := by
  intro n g w ℓ hn hg hw hℓ
  obtain ⟨hK, -⟩ := h2 n g w ℓ hn hg hw hℓ
  obtain ⟨-, hγ1⟩ := h4 n g w ℓ hn hg hw hℓ
  have hK2 : prepK1 n g w ℓ + 2 ≤ 2 * prepK1 n g w ℓ := by omega
  refine ⟨hK2, ?_, ?_, ?_⟩
  · unfold prepNp prepNg prepSigma
    calc 8 * prepR n g w ℓ * prepK1 n g w ℓ * (2 * prepF n g w ℓ * (prepK1 n g w ℓ + 2))
        ≤ 8 * prepR n g w ℓ * prepK1 n g w ℓ * (2 * prepF n g w ℓ * (2 * prepK1 n g w ℓ)) := by
          gcongr
      _ = 32 * prepR n g w ℓ * prepF n g w ℓ * prepK1 n g w ℓ ^ 2 := by ring
  · unfold prepK1 prepF; ring
  · rw [hγ1]
    generalize ℓ + 4 = L
    generalize prepR n g w ℓ = r
    rw [show (2 : ℕ) ^ 263 = 2 ^ 7 * (2 ^ 32) ^ 8 by rw [← pow_mul, ← pow_add]]
    ring

/-- Proof of `lem:prep-size`, lines 5897-5898: `r = 8(n+g)·128nγ₀m` with
`γ₀ = 2^{23}L⁴a³`, `a = max(8n, 2^{13}wL) ≤ 8n + 2^{13}wL` and `m = max(2g, w²γ₀²) ≤ 2g + w²γ₀²`, so `r` is
at most a polynomial in `n, g, w, ℓ`. -/
theorem lem_prep_size.step_9 (h_cf : Paper.Statements.eq_dense_params.closed_forms)
    (h1 : Paper.Statements.lem_prep_size.step_1) : Paper.Statements.lem_prep_size.step_9 := by
  classical
  let G : MvPolynomial (Fin 4) ℕ := MvPolynomial.C (2 ^ 23) * (MvPolynomial.X 3 + MvPolynomial.C 4) ^ 4 *
    (MvPolynomial.C 8 * MvPolynomial.X 0 +
      MvPolynomial.C (2 ^ 13) * MvPolynomial.X 2 * (MvPolynomial.X 3 + MvPolynomial.C 4)) ^ 3
  refine ⟨MvPolynomial.C 1024 * (MvPolynomial.X 0 + MvPolynomial.X 1) * MvPolynomial.X 0 * G *
    (MvPolynomial.C 2 * MvPolynomial.X 1 + MvPolynomial.X 2 ^ 2 * G ^ 2), ?_⟩
  intro n g w ℓ hn hg hw hℓ
  obtain ⟨hδ0, hinv0, hγ0, -⟩ := h1 n g w ℓ hn hg hw hℓ
  obtain ⟨-, -, -, -, -, -, hγ⟩ := h_cf (4 * w) (ℓ + 4) (prepDelta0 n) (by omega) (by omega) hδ0
  have hGv : MvPolynomial.eval ![n, g, w, ℓ] G =
      2 ^ 23 * (ℓ + 4) ^ 4 * (8 * n + 2 ^ 13 * w * (ℓ + 4)) ^ 3 := by
    simp [G]
  have hev : MvPolynomial.eval ![n, g, w, ℓ] (MvPolynomial.C 1024 * (MvPolynomial.X 0 + MvPolynomial.X 1) *
      MvPolynomial.X 0 * G * (MvPolynomial.C 2 * MvPolynomial.X 1 + MvPolynomial.X 2 ^ 2 * G ^ 2)) =
      1024 * (n + g) * n * MvPolynomial.eval ![n, g, w, ℓ] G *
        (2 * g + w ^ 2 * (MvPolynomial.eval ![n, g, w, ℓ] G) ^ 2) := by
    simp
  rw [hev]
  set Gv := MvPolynomial.eval ![n, g, w, ℓ] G
  -- `γ₀ ≤ Gv`
  have hg0 : prepGamma0 n w ℓ ≤ Gv := by
    have hreal : ((prepGamma0 n w ℓ : ℕ) : ℝ) ≤ ((Gv : ℕ) : ℝ) := by
      rw [← hγ0, hγ, hGv]
      push_cast
      have ha : densA (4 * w) (ℓ + 4) (prepDelta0 n) ≤ 8 * (n : ℝ) + 2 ^ 13 * w * (ℓ + 4) := by
        unfold densA
        have h4 : 4 / prepDelta0 n = 8 * (n : ℝ) := by
          rw [div_eq_mul_one_div, hinv0]; push_cast; ring
        rw [h4]
        apply max_le
        · have : (0 : ℝ) ≤ 2 ^ 13 * w * (ℓ + 4) := by positivity
          linarith
        · have : (0 : ℝ) ≤ 8 * (n : ℝ) := by positivity
          push_cast; nlinarith
      have ha0 : 0 ≤ densA (4 * w) (ℓ + 4) (prepDelta0 n) := by
        unfold densA; exact le_trans (by positivity) (le_max_right _ _)
      have : densA (4 * w) (ℓ + 4) (prepDelta0 n) ^ 3 ≤ (8 * (n : ℝ) + 2 ^ 13 * w * (ℓ + 4)) ^ 3 :=
        pow_le_pow_left₀ ha0 ha 3
      have hL : (0 : ℝ) ≤ 2 ^ 23 * ((ℓ : ℝ) + 4) ^ 4 := by positivity
      linarith [mul_le_mul_of_nonneg_left this hL]
    exact_mod_cast hreal
  have hm : prepM n g w ℓ ≤ 2 * g + w ^ 2 * Gv ^ 2 := by
    unfold prepM
    apply max_le
    · omega
    · have : w ^ 2 * prepGamma0 n w ℓ ^ 2 ≤ w ^ 2 * Gv ^ 2 := by gcongr
      omega
  unfold prepR prepNI prepQ0
  calc 8 * (n + g) * (128 * n * prepGamma0 n w ℓ * prepM n g w ℓ)
      = 1024 * (n + g) * n * prepGamma0 n w ℓ * prepM n g w ℓ := by ring
    _ ≤ 1024 * (n + g) * n * Gv * (2 * g + w ^ 2 * Gv ^ 2) := by gcongr

/-- `eq:prep-thresholds` (lines 5531-5534), proved in lines 5879-5888 from steps 5-7 of the proof of
`lem:prep-size`: `m ≥ max(2g, n_*(4w,δ₀))`, `F = n_*(4w,δ₁) ≥ γ₁ ≥ r ≥ 8gN_I ≥ N_I ≥ m`. -/
theorem eq_prep_thresholds (h5 : Paper.Statements.lem_prep_size.step_5)
    (h6 : Paper.Statements.lem_prep_size.step_6) (h7 : Paper.Statements.lem_prep_size.step_7) :
    Paper.Statements.eq_prep_thresholds := by
  intro n g w ℓ hn hg hw hℓ
  obtain ⟨hF, hr⟩ := h5 n g w ℓ hn hg hw hℓ
  obtain ⟨hm, hFn⟩ := h6 n g w ℓ hn hg hw hℓ
  obtain ⟨h8, hNI, hmNI⟩ := h7 n g w ℓ hn hg hw hℓ
  exact ⟨hm, hFn, by omega, by omega⟩

/-- `eq:prep-size` (lines 5536-5538), proved in lines 5891-5896 (step 8 of the proof of `lem:prep-size`). -/
theorem eq_prep_size (h8 : Paper.Statements.lem_prep_size.step_8) : Paper.Statements.eq_prep_size := by
  intro n g w ℓ hn hg hw hℓ
  obtain ⟨-, h1, h2, h3⟩ := h8 n g w ℓ hn hg hw hℓ
  rw [← h3, ← h2]
  exact h1

/-- `lem:prep-size` (lines 5528-5540), assembled from its proof: step 1 (definedness, positivity), step 2
(`N_p ≥ 4`), `eq:prep-thresholds`, `eq:prep-size`, and step 9 with `eq:prep-size` for the polynomial bound
(`N_p ≤ 2^{263}w⁶L^{32}r^{25} ≤ 2^{263}w⁶(ℓ+4)^{32}p(n,g,w,ℓ)^{25}`). -/
theorem lem_prep_size (h1 : Paper.Statements.lem_prep_size.step_1)
    (h2 : Paper.Statements.lem_prep_size.step_2) (hth : Paper.Statements.eq_prep_thresholds)
    (hsz : Paper.Statements.eq_prep_size) (h9 : Paper.Statements.lem_prep_size.step_9) :
    Paper.Statements.lem_prep_size := by
  refine ⟨?_, ?_⟩
  · intro n g w ℓ hn hg hw hℓ
    obtain ⟨hδ0, hinv0, hγ0, hγ0p, hm, hNI, hq, hr, hδ1, hinv1, hγ1, hγ1p, hF, hK, hng, hS, hNp⟩ :=
      h1 n g w ℓ hn hg hw hℓ
    exact ⟨hδ0, hinv0, hδ1, hinv1, hγ0, hγ1, hγ0p, hm, hNI, hq, hr, hγ1p, hF, hK, hng, hS, hNp,
      (h2 n g w ℓ hn hg hw hℓ).2, hth n g w ℓ hn hg hw hℓ, hsz n g w ℓ hn hg hw hℓ⟩
  · obtain ⟨p, hp⟩ := h9
    refine ⟨MvPolynomial.C (2 ^ 263) * MvPolynomial.X 2 ^ 6 * (MvPolynomial.X 3 + MvPolynomial.C 4) ^ 32 *
      p ^ 25, ?_⟩
    intro n g w ℓ hn hg hw hℓ
    have hev : MvPolynomial.eval ![n, g, w, ℓ] (MvPolynomial.C (2 ^ 263) * MvPolynomial.X 2 ^ 6 *
        (MvPolynomial.X 3 + MvPolynomial.C 4) ^ 32 * p ^ 25) =
        2 ^ 263 * w ^ 6 * (ℓ + 4) ^ 32 * (MvPolynomial.eval ![n, g, w, ℓ] p) ^ 25 := by
      simp
    rw [hev]
    calc prepNp n g w ℓ ≤ 2 ^ 263 * w ^ 6 * (ℓ + 4) ^ 32 * prepR n g w ℓ ^ 25 := hsz n g w ℓ hn hg hw hℓ
      _ ≤ 2 ^ 263 * w ^ 6 * (ℓ + 4) ^ 32 * (MvPolynomial.eval ![n, g, w, ℓ] p) ^ 25 := by
        gcongr; exact hp n g w ℓ hn hg hw hℓ

/-- Line 5574: `γ₁ · 2F = K₁` (row (R6), with `γ(4w,δ₁) = γ₁`) and `δ₁ · 2F = 2F/(2r) = F/r` (row (R4)).
Hypothesis `lem_prep_size` (the standing assumption of line 5549: "by `lem:prep-size`, all rows of
`tab:prep-params` are well defined"): the proof uses its facts `γ(4w,δ₁) = γ₁` and `r > 0` (the latter
for the division by `r`). -/
theorem sec_prep_ears.few_heavy_params (hPS : Paper.Statements.lem_prep_size) :
    Paper.Statements.sec_prep_ears.few_heavy_params := by
  have h1 : Paper.Statements.lem_prep_size.step_1 := (by intro n g w ℓ hn hg hw hℓ; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -⟩ := hPS.1 n g w ℓ hn hg hw hℓ; exact ⟨a1, a2, a5, a7, a8, a9, a10, a11, a3, a4, a6, a12, a13, a14, a15, a16, a17⟩)
  intro n g w ℓ hn hg hw hℓ
  obtain ⟨-, -, -, -, -, -, -, hr, -, -, hγ1, -⟩ := h1 n g w ℓ hn hg hw hℓ
  have hrpos : (0 : ℝ) < prepR n g w ℓ := by exact_mod_cast hr
  refine ⟨?_, ?_⟩
  · rw [hγ1]; unfold prepK1; push_cast; ring
  · unfold prepDelta1; push_cast; field_simp

end Paper.Proofs
