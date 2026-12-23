import Paper.Statements.Stage3b
import Paper.Statements.Stage3a
import Paper.Statements.PrelimTextbook
import Paper.Lib.Stage3b2

/-!
# Proofs of Section 13, second part (1): the arithmetic of `thm:s3-extraction`, `lem:anchored-grid`,
`lem:close-grid` and of the proof of `thm:stage3`

One theorem `Paper.Proofs.X` for each claim `Paper.Statements.X`, whose hypotheses are the claims that
the paper's proof of `X` uses. All parameters are handled symbolically; no large power is evaluated.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib.Stage3b2 Polynomial

/-! ## `thm:s3-extraction`: arithmetic -/

theorem thm_s3_extraction.step_N : Paper.Statements.thm_s3_extraction.step_N := by
  intro w p hp hpw
  refine ⟨by omega, ?_, by omega, hpw⟩
  unfold bufferN
  have h1 : 1 ≤ 4 * p - 7 := by omega
  calc 4 * (w - 1) = 4 * 1 * (w - 1) := by ring
    _ ≤ 4 * (4 * p - 7) * (w - 1) := by gcongr

theorem thm_s3_extraction.step_layout : Paper.Statements.thm_s3_extraction.step_layout := by
  intro p hp g _
  refine ⟨by simp [extJEnd], ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by simp at hi; omega⟩
    simp only [extJEnd, Nat.add_sub_cancel, Nat.succ_mul]
    omega
  · simp only [extJEnd, bufferQ]; generalize bufferM p * (bufferT p + 1) = X; omega
  · simp only [bufferQ]; generalize bufferM p * (bufferT p + 1) = X; omega

theorem thm_s3_extraction.step_fibers : Paper.Statements.thm_s3_extraction.step_fibers := by
  intro p hp
  simp only [extJEnd, bufferQ]
  generalize bufferM p * (bufferT p + 1) = X
  simp only [true_and]
  omega

theorem thm_s3_extraction.step_binomial (hbin : Paper.Statements.sec_prelim_textbook.binomial) :
    Paper.Statements.thm_s3_extraction.step_binomial := by
  intro L hL
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set x : ℝ := 1 / (2 * (L : ℝ)) with hx
  have hx0 : 0 ≤ x := by positivity
  have hexp := hbin x 1 (2 * L)
  rw [add_comm (1 : ℝ) x, hexp]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (2 * L + 1) := by
    intro c hc; simp at hc; simp; omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun k => ((2 * L).choose k : ℝ) * x ^ k * 1 ^ (2 * L - k))
    (fun c _ _ => by positivity)
  refine le_trans ?_ hle
  rw [Finset.sum_pair (by norm_num)]
  simp only [Nat.choose_zero_right, pow_zero, one_pow, Nat.choose_one_right, pow_one, mul_one,
    Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  rw [hx]; field_simp; norm_num

theorem thm_s3_extraction.step_contradiction
    (hbin : Paper.Statements.thm_s3_extraction.step_binomial) :
    Paper.Statements.thm_s3_extraction.step_contradiction := by
  intro p L hp hL m hm0 hstep
  set c : ℝ := 1 + 1 / (2 * (L : ℝ)) with hc
  have hc1 : 1 ≤ c := by rw [hc]; have : (0:ℝ) ≤ 1 / (2 * (L : ℝ)) := by positivity
                         linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- induction along the chain
    have key : ∀ i ≤ 2 * L * p ^ 2, c ^ i ≤ m i := by
      intro i
      induction i with
      | zero => intro _; simpa using hm0
      | succ i ih =>
        intro hi
        have h1 := hstep (i + 1) (by simp; omega)
        simp only [Nat.add_sub_cancel] at h1
        calc c ^ (i + 1) = c * c ^ i := by ring
          _ ≤ c * m i := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
          _ ≤ m (i + 1) := h1
    exact key _ le_rfl
  · have h2 := hbin L hL
    calc (2 : ℝ) ^ (p ^ 2) ≤ (c ^ (2 * L)) ^ (p ^ 2) := by gcongr
      _ = c ^ (2 * L * p ^ 2) := by rw [← pow_mul]
  · have hp2 : (p : ℝ) < 2 ^ p := by exact_mod_cast Nat.lt_two_pow_self
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    calc (p : ℝ) ^ p < (2 ^ p) ^ p := by gcongr
      _ = 2 ^ (p ^ 2) := by rw [← pow_mul, sq]
  · exact_mod_cast Nat.factorial_le_pow p

/-- `fig:s3-extraction`: the drawn layout. -/
theorem fig_s3_extraction : Paper.Statements.fig_s3_extraction := by
  unfold Paper.Statements.fig_s3_extraction
  simp [extJEnd]

/-! ## `lem:anchored-grid`: the parameters -/

theorem lem_anchored_grid.step_param_bounds (hb : Paper.Statements.lem_s3_assembly.param_bounds) :
    Paper.Statements.lem_anchored_grid.step_param_bounds := by
  intro K hK
  obtain ⟨h1, h2⟩ := hb K hK
  have hw : 2 * K ≤ assemblyW K := le_trans h2 h1
  have hQ : 3 ≤ anchorQ K := by simp only [anchorQ, bufferQ]; omega
  have hN : (anchorN K : ℤ) = 4 * (4 * (K : ℤ) - 7) * ((assemblyW K : ℤ) - 1) := by
    simp only [anchorN, bufferN]
    have e1 : ((4 * K - 7 : ℕ) : ℤ) = 4 * (K : ℤ) - 7 := by omega
    have e2 : ((assemblyW K - 1 : ℕ) : ℤ) = (assemblyW K : ℤ) - 1 := by omega
    push_cast [e1, e2]; ring
  have hK' : (2 : ℤ) ≤ K := by exact_mod_cast hK
  have hw' : (2 * K : ℤ) ≤ assemblyW K := by exact_mod_cast hw
  refine ⟨hw', by omega, by exact_mod_cast hQ, by omega, hN, ?_, by omega⟩
  rw [hN]
  have : (0 : ℤ) ≤ (assemblyW K : ℤ) - 1 := by omega
  nlinarith

theorem lem_anchored_grid.step_params_positive
    (hpb : Paper.Statements.lem_anchored_grid.step_param_bounds) :
    Paper.Statements.lem_anchored_grid.step_params_positive := by
  intro K hK
  obtain ⟨hw, h4, hQ, -, -, hN, -⟩ := hpb K hK
  have hw' : 4 ≤ assemblyW K := by omega
  have hN' : 12 ≤ anchorN K := by omega
  have hq : 0 < assemblyQ K := by
    unfold assemblyQ; exact Nat.mul_pos (by omega) (by omega)
  have hQ' : 0 < anchorQ K := by omega
  refine ⟨by omega, hq, by omega, by unfold bufferT; omega, by unfold bufferL; positivity,
    by unfold bufferM bufferL; positivity, hQ', ?_, ?_, by unfold anchorW; omega, ?_⟩
  · unfold anchorLA; exact pow_pos (by omega) 4
  · unfold anchorLB
    have : 0 < 2 * anchorQ K * ((anchorN K - 1) ^ 4 + 1) := by positivity
    have : 2 ≤ 2 * anchorQ K * ((anchorN K - 1) ^ 4 + 1) := by
      calc 2 = 2 * 1 * 1 := by norm_num
        _ ≤ 2 * anchorQ K * ((anchorN K - 1) ^ 4 + 1) := by gcongr <;> omega
    omega
  · unfold anchorC; omega

theorem lem_anchored_grid.step_C_bound : Paper.Statements.lem_anchored_grid.step_C_bound := by
  intro K hK
  refine ⟨by unfold anchorC; omega, ?_⟩
  unfold assemblyQ
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 2 := ⟨K - 2, by omega⟩
  have : j + 2 - 1 = j + 1 := by omega
  rw [this]; nlinarith

theorem lem_anchored_grid.positive
    (hpos : Paper.Statements.lem_anchored_grid.step_params_positive) :
    Paper.Statements.lem_anchored_grid.positive := by
  intro K hK
  obtain ⟨-, -, -, -, -, -, -, -, -, hW, hC⟩ := hpos K hK
  exact ⟨hW, hC⟩

theorem lem_anchored_grid.C_ge_K (hC : Paper.Statements.lem_anchored_grid.step_C_bound) :
    Paper.Statements.lem_anchored_grid.C_ge_K := by
  intro K hK
  obtain ⟨h1, h2⟩ := hC K hK
  omega

theorem lem_anchored_grid.step_buffer_params
    (hb : Paper.Statements.lem_s3_assembly.param_bounds)
    (hpb : Paper.Statements.lem_anchored_grid.step_param_bounds) :
    Paper.Statements.lem_anchored_grid.step_buffer_params := by
  intro K hK
  obtain ⟨h1, h2⟩ := hb K hK
  obtain ⟨-, -, -, -, -, hN, hw⟩ := hpb K hK
  have hwN : assemblyW K ≤ anchorN K := by
    have : (assemblyW K : ℤ) ≤ anchorN K := le_trans hw hN
    exact_mod_cast this
  exact ⟨hwN, h1, by omega, rfl, rfl, by omega⟩

theorem lem_anchored_grid.step_active_params
    (hpb : Paper.Statements.lem_anchored_grid.step_param_bounds) :
    Paper.Statements.lem_anchored_grid.step_active_params := by
  intro K hK
  obtain ⟨hw2, h4, -, -, -, hN, hw⟩ := hpb K hK
  have hwN : assemblyW K ≤ anchorN K := by
    have : (assemblyW K : ℤ) ≤ anchorN K := le_trans hw hN
    exact_mod_cast this
  refine ⟨?_, by omega, rfl⟩
  unfold anchorW
  have : assemblyW K - 1 ≤ anchorN K - 1 := by omega
  have := Nat.pow_le_pow_left this 2
  omega

theorem fig_s3_scales : Paper.Statements.fig_s3_scales := by
  intro K _
  have hQ : 1 ≤ anchorQ K := by simp only [anchorQ, bufferQ]; omega
  set Q := anchorQ K
  set b := (anchorN K - 1) ^ 4
  have hLB : anchorLB K = 2 * Q * (b + 1) - 1 := rfl
  have e1 : 2 * Q * (b + 1) = 2 * Q * b + 2 * Q := by ring
  have e2 : (2 * Q - 1) * (b + 1) + (b + 1) = 2 * Q * (b + 1) := by
    obtain ⟨Q', hQ'⟩ : ∃ Q', 2 * Q = Q' + 1 := ⟨2 * Q - 1, by omega⟩
    rw [hQ', Nat.add_sub_cancel]; ring
  refine ⟨by rw [hLB]; omega, ?_⟩
  simp only [cleanBeta, cleanAlpha, lt_irrefl, ite_false]
  rw [hLB]
  have : 2 ≤ 2 * Q * (b + 1) := by
    calc 2 = 2 * 1 * 1 := by norm_num
      _ ≤ 2 * Q * (b + 1) := by gcongr; omega
  omega

/-! ## `lem:close-grid`: arithmetic -/

theorem lem_close_grid.step_es_count : Paper.Statements.lem_close_grid.step_es_count := by
  intro k hk
  refine ⟨?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [this]; nlinarith
  · intro K hK
    have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega

theorem lem_close_grid.step_params : Paper.Statements.lem_close_grid.step_params := by
  intro k hk K hK
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have e1 : cgC (4 * k ^ 2) k k = 4 * k ^ 2 + k ^ 2 + k := by unfold cgC; ring
  have e2 : cgY k (k - 1) + k = k ^ 2 + 3 * k := by
    unfold cgY
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  refine ⟨e1, by rw [e1]; omega, e2, by omega⟩

/-! ## The proof of `thm:stage3`: arithmetic -/

theorem thm_stage3.step_K_bound : Paper.Statements.thm_stage3.step_K_bound := by
  intro k; nlinarith

theorem thm_stage3.step_params (hC : Paper.Statements.lem_anchored_grid.C_ge_K) :
    Paper.Statements.thm_stage3.step_params := by
  intro k hk
  have h2 : 2 ≤ 11 * k ^ 2 := by nlinarith
  have := hC (11 * k ^ 2) h2
  exact ⟨h2, rfl, by unfold ℓ₃; omega, by omega⟩

/-! ## `lem:anchored-grid`: the degree table and the degrees -/

theorem lem_anchored_grid.step_degree_table
    (hdeg : Paper.Statements.lem_s3_assembly.param_degrees)
    (hpos : Paper.Statements.lem_anchored_grid.step_params_positive) :
    Paper.Statements.lem_anchored_grid.step_degree_table := by
  obtain ⟨Pw, Pq, hw4, hq2, hev⟩ := hdeg
  have hPw : PDP Pw 4 := ⟨hw4, leadingCoeff_pos_of_eval_nonneg (by omega)
    (fun K hK => by rw [(hev K hK).1]; positivity)⟩
  have hPq : PDP Pq 2 := ⟨hq2, leadingCoeff_pos_of_eval_nonneg (by omega)
    (fun K hK => by rw [(hev K hK).2]; positivity)⟩
  -- the polynomials
  set PN : Polynomial ℤ := C 4 * ((C 4 * X - C 7) * (Pw - C 1)) with hPNdef
  set PL : Polynomial ℤ := (C 12 * X + C 1) * X ^ 3 with hPLdef
  set PM : Polynomial ℤ := C 2 * (PL * X ^ 2) with hPMdef
  set PQ : Polynomial ℤ := PM * (C 4 * X - C 2) + C 3 with hPQdef
  set PLA : Polynomial ℤ := (Pw - C 1) ^ 4 with hPLAdef
  set PLB : Polynomial ℤ := C 2 * (PQ * ((PN - C 1) ^ 4 + C 1)) - C 1 with hPLBdef
  have h4X : ∀ c : ℤ, PDP (C 4 * X - C c) 1 := fun c => (PDP.X.C_mul (by norm_num)).sub_C one_pos c
  have hPN : PDP PN 5 := ((h4X 7).mul (hPw.sub_C (by norm_num) 1)).C_mul (by norm_num)
  have hPL : PDP PL 4 := ((PDP.X.C_mul (by norm_num)).add_C one_pos 1).mul (PDP.X.pow 3)
  have hPM : PDP PM 6 := (hPL.mul (PDP.X.pow 2)).C_mul (by norm_num)
  have hPQ : PDP PQ 7 := (hPM.mul (h4X 2)).add_C (by norm_num) 3
  have hPLA : PDP PLA 16 := (hPw.sub_C (by norm_num) 1).pow 4
  have hPLB : PDP PLB 27 :=
    ((hPQ.mul (((hPN.sub_C (by norm_num) 1).pow 4).add_C (by norm_num) 1)).C_mul
      (by norm_num)).sub_C (by norm_num) 1
  -- evaluations
  have ew : ∀ K : ℕ, 2 ≤ K → Pw.eval (K : ℤ) = (assemblyW K : ℤ) := fun K hK => (hev K hK).1
  have eN : ∀ K : ℕ, 2 ≤ K → PN.eval (K : ℤ) = (anchorN K : ℤ) := by
    intro K hK
    have e1 : ((4 * K - 7 : ℕ) : ℤ) = 4 * (K : ℤ) - 7 := by omega
    have hw1 : 1 ≤ assemblyW K := by unfold assemblyW; omega
    have e2 : ((assemblyW K - 1 : ℕ) : ℤ) = (assemblyW K : ℤ) - 1 := by omega
    simp only [hPNdef, eval_mul, eval_sub, eval_C, eval_X, ew K hK, anchorN, bufferN]
    push_cast [e1, e2]; ring
  have eL : ∀ K : ℕ, PL.eval (K : ℤ) = (bufferL K : ℤ) := by
    intro K; simp only [hPLdef, eval_mul, eval_add, eval_C, eval_X, eval_pow, bufferL]; push_cast; ring
  have eM : ∀ K : ℕ, PM.eval (K : ℤ) = (bufferM K : ℤ) := by
    intro K; simp only [hPMdef, eval_mul, eval_C, eval_X, eval_pow, eL, bufferM]; push_cast; ring
  have eQ : ∀ K : ℕ, 2 ≤ K → PQ.eval (K : ℤ) = (anchorQ K : ℤ) := by
    intro K hK
    have e1 : ((4 * K - 3 : ℕ) : ℤ) = 4 * (K : ℤ) - 3 := by omega
    simp only [hPQdef, eval_mul, eval_add, eval_sub, eval_C, eval_X, eM, anchorQ, bufferQ, bufferT]
    push_cast [e1]; ring
  have eLA : ∀ K : ℕ, 2 ≤ K → PLA.eval (K : ℤ) = (anchorLA K : ℤ) := by
    intro K hK
    have hw1 : 1 ≤ assemblyW K := by unfold assemblyW; omega
    have e2 : ((assemblyW K - 1 : ℕ) : ℤ) = (assemblyW K : ℤ) - 1 := by omega
    simp only [hPLAdef, eval_pow, eval_sub, eval_C, ew K hK, anchorLA]
    push_cast [e2]; ring
  have eLB : ∀ K : ℕ, 2 ≤ K → PLB.eval (K : ℤ) = (anchorLB K : ℤ) := by
    intro K hK
    obtain ⟨-, -, hN, -, -, -, hQ, -, -, -, -⟩ := hpos K hK
    have e2 : ((anchorN K - 1 : ℕ) : ℤ) = (anchorN K : ℤ) - 1 := by omega
    have hpos2 : 1 ≤ 2 * anchorQ K * ((anchorN K - 1) ^ 4 + 1) := by
      have : 0 < 2 * anchorQ K * ((anchorN K - 1) ^ 4 + 1) := by positivity
      omega
    have e3 : ((2 * anchorQ K * ((anchorN K - 1) ^ 4 + 1) - 1 : ℕ) : ℤ) =
        ((2 * anchorQ K * ((anchorN K - 1) ^ 4 + 1) : ℕ) : ℤ) - 1 := by omega
    simp only [hPLBdef, eval_mul, eval_add, eval_sub, eval_pow, eval_C, eN K hK, eQ K hK, anchorLB]
    rw [e3]; push_cast [e2]; ring
  refine ⟨⟨Pw, hPw.1, hPw.2, ew⟩, ⟨Pq, hPq.1, hPq.2, fun K hK => (hev K hK).2⟩,
    ⟨PN, hPN.1, hPN.2, eN⟩, ⟨PL, hPL.1, hPL.2, fun K _ => eL K⟩, ⟨PM, hPM.1, hPM.2, fun K _ => eM K⟩,
    ⟨PQ, hPQ.1, hPQ.2, eQ⟩, ⟨PLA, hPLA.1, hPLA.2, eLA⟩, ⟨PLB, hPLB.1, hPLB.2, eLB⟩⟩

theorem lem_anchored_grid.degrees
    (htab : Paper.Statements.lem_anchored_grid.step_degree_table)
    (hpos : Paper.Statements.lem_anchored_grid.step_params_positive) :
    Paper.Statements.lem_anchored_grid.degrees := by
  obtain ⟨-, ⟨Pq, hq1, hq2, eq⟩, ⟨PN, hN1, hN2, eN⟩, -, -, -, ⟨PLA, hA1, hA2, eA⟩,
    ⟨PLB, hB1, hB2, eB⟩⟩ := htab
  have hPq : PDP Pq 2 := ⟨hq1, hq2⟩
  have hPN : PDP PN 5 := ⟨hN1, hN2⟩
  have hPLA : PDP PLA 16 := ⟨hA1, hA2⟩
  have hPLB : PDP PLB 27 := ⟨hB1, hB2⟩
  refine ⟨⟨(PN - C 1) ^ 2 + C 1, ?_, ?_⟩, ⟨(Pq + C 1) * PLB + Pq * PLA + C 2 * Pq, ?_, ?_⟩⟩
  · exact (((hPN.sub_C (by norm_num) 1).pow 2).add_C (by norm_num) 1).1
  · intro K hK
    obtain ⟨-, -, hN, -⟩ := hpos K hK
    have e2 : ((anchorN K - 1 : ℕ) : ℤ) = (anchorN K : ℤ) - 1 := by omega
    simp only [eval_add, eval_pow, eval_sub, eval_C, eN K hK, anchorW]
    push_cast [e2]; ring
  · have h1 : PDP ((Pq + C 1) * PLB) 29 := (hPq.add_C (by norm_num) 1).mul hPLB
    have h2 : PDP (Pq * PLA) 18 := hPq.mul hPLA
    have h3 : PDP (C 2 * Pq) 2 := hPq.C_mul (by norm_num)
    exact ((h1.add h2).add h3).1
  · intro K hK
    simp only [eval_add, eval_mul, eval_C, eq K hK, eA K hK, eB K hK, anchorC]
    push_cast; ring

/-! ## `lem:anchored-grid`: the partition into blocks -/

theorem lem_anchored_grid.step_partition
    (hpos : Paper.Statements.lem_anchored_grid.step_params_positive) :
    Paper.Statements.lem_anchored_grid.step_partition := by
  intro K hK ℓ hℓ
  obtain ⟨-, -, -, -, -, -, -, hA, hB, -, -⟩ := hpos K hK
  set lA := anchorLA K
  set lB := anchorLB K
  set q := assemblyQ K
  have hC : anchorC K = q * (lA + lB + 2) + lB := by
    simp only [anchorC]; ring
  have hlast : agStart lA lB (2 * q + 1) = q * (lA + lB + 2) := agStart_odd _ _ _
  have hend : ∀ ν, ν ≠ 2 * q + 1 → agEnd lA lB q ℓ ν = agStart lA lB ν + agSize lA lB ν - 1 := by
    intro ν hν; simp [agEnd, hν]
  have hsz := fun ν => agSize_pos lA lB ν hA hB
  refine ⟨⟨by omega, ?_, agStart_one _ _, by simp [agEnd], ?_⟩, ?_, ?_, ?_⟩
  · intro ν hν
    by_cases h : ν = 2 * q + 1
    · subst h; simp only [agEnd, ite_true]; rw [hlast]; omega
    · rw [hend ν h]; have := hsz ν; omega
  · intro ν h1 h2
    rw [agStart_succ _ _ _ h1, hend ν (by omega)]; have := hsz ν; omega
  · intro ν hν hev
    simp at hν
    rw [hend ν (by omega)]
    have : agSize lA lB ν = lA := by simp only [agSize]; split_ifs <;> omega
    rw [this]; omega
  · intro ν hν hod
    simp at hν
    rw [hend ν (by omega)]
    have : agSize lA lB ν = lB := by simp only [agSize]; split_ifs; omega
    rw [this]; omega
  · simp only [agEnd, ite_true]; rw [hlast]; omega

end Paper.Proofs
