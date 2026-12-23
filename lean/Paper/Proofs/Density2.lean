import Paper.Statements.Density
import Paper.Statements.Time
import Paper.Statements.PrelimDigraphs
import Paper.Lib.Density2
import Mathlib.Tactic.FieldSimp

/-!
# Proofs of Section 6 (`sec:density`): second half of the density theorem and corollaries, part 1

Proofs, by the proof rule, of the steps of the second half of the proof of `thm:density` (counting
of the two coverings, `y ≥ h₁`, `Σ ≥ 5L`, `M` and `s`, the hypotheses of `lem:levels`), of
`cor:timed-dense` and the steps of its proof, of the general caption claims of `fig:residual-clock`,
of `obs:dens-rows`, and of `cor:acyclic` and the steps of its proof.
-/

open Paper.Defs Paper.Statements

namespace Paper.Proofs

open Paper.Lib.Density2


theorem thm_density.y_ge_h1 (hd : Paper.Statements.thm_density.d_bound)
    (hn : Paper.Statements.eq_nstar) : Paper.Statements.thm_density.y_ge_h1 := by
  intro V _ S hS
  have h1 := (hd S.w0 S.L S.δ S.ξ V S.D S.T S.C S.t hS.hyp).2.2.1
  have h2 := (hn S.w0 S.L S.δ hS.hyp.hw0 hS.hyp.hL hS.hyp.hδ).2.1
  have h3 : 0 ≤ densH1 S.w0 S.L S.δ := by unfold densH1; positivity
  show densH1 S.w0 S.L S.δ ≤ (S.T.card : ℝ)
  linarith

theorem cor_timed_dense.G2 (hp : Paper.Statements.sec_density.params_pos_int) :
    Paper.Statements.cor_timed_dense.G2 := by
  intro w0 L δ hw0 hL hδ V _ T C t c hT hC hPi
  obtain ⟨⟨K, hK0, hK⟩, -, -, ⟨n, hn0, hn⟩, -, -, hν0, hν1⟩ := hp w0 L δ hw0 hL hδ
  have hTn : (1 : ℝ) ≤ T.card := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    linarith
  have hw : (1 : ℝ) ≤ w0 := by exact_mod_cast hw0
  have hKp : (0 : ℝ) ≤ densK w0 L δ := by rw [hK]; positivity
  have key : 8 * ((w0 : ℝ) * T.card + c * (densK w0 L δ + 1)) ≤ densNu w0 L δ * C.card := by
    have := (div_le_iff₀ hν0).1 hC
    linarith
  have h8 : (8 : ℝ) ≤ 8 * ((w0 : ℝ) * T.card + c * (densK w0 L δ + 1)) := by
    have : (1 : ℝ) ≤ (w0 : ℝ) * T.card := by nlinarith
    have : (0 : ℝ) ≤ c * (densK w0 L δ + 1) := by positivity
    linarith
  have hνh : 1 ≤ densNu w0 L δ * C.card := by linarith
  refine ⟨hνh, fun i => ?_⟩
  have := hPi i
  have h' : ((hitPairs T C t {i}).card : ℝ) ≤ T.card := by exact_mod_cast this
  have hT0 : (0 : ℝ) ≤ T.card := by positivity
  calc ((hitPairs T C t {i}).card : ℝ) ≤ T.card := h'
    _ = 1 * T.card := by ring
    _ ≤ densNu w0 L δ * C.card * T.card := by gcongr
    _ = densNu w0 L δ * T.card * C.card := by ring

theorem cor_timed_dense.G4 (hn : Paper.Statements.eq_nstar)
    (hp : Paper.Statements.sec_density.params_pos_int) : Paper.Statements.cor_timed_dense.G4 := by
  intro w0 L δ hw0 hL hδ V _ R T C c hR hsub hγ
  obtain ⟨⟨K, hK0, hK⟩, -, -, -, -, -, hν0, -⟩ := hp w0 L δ hw0 hL hδ
  have hwK := (hn w0 L δ hw0 hL hδ).1
  obtain ⟨f, hf, hinj⟩ := hsub
  have hTR : T.card ≤ R.card := Finset.card_le_card_of_injOn f (fun P hP => (hf P hP).1) hinj
  have hTc : (T.card : ℝ) ≤ c := by rw [← hR]; exact_mod_cast hTR
  have hK1 : (1 : ℝ) ≤ densK w0 L δ := by rw [hK]; exact_mod_cast hK0
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have hT0 : (0 : ℝ) ≤ T.card := by positivity
  have hw0' : (0 : ℝ) ≤ w0 := by positivity
  refine ⟨hTc, ?_, ?_, hγ⟩
  · apply div_le_div_of_nonneg_right _ hν0.le
    have h1 : (w0 : ℝ) * T.card ≤ densK w0 L δ * c := mul_le_mul hwK hTc hT0 (by linarith)
    have h2 : (c : ℝ) ≤ densK w0 L δ * c := by nlinarith
    nlinarith
  · unfold densGamma
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hν0.le
    nlinarith

theorem cor_acyclic.G4 (hp : Paper.Statements.sec_density.params_pos_int) :
    Paper.Statements.cor_acyclic.G4 := by
  intro w0 L δ hw0 hL hδ r h hr hh
  obtain ⟨-, -, -, ⟨n, hn0, hn⟩, -, -, hν0, -⟩ := hp w0 L δ hw0 hL hδ
  have hHM : densHM w0 L δ = 8 * w0 * r / densNu w0 L δ := by rw [hr]; rfl
  refine ⟨hHM, ⟨hr.ge, ?_⟩, ?_⟩
  · rw [hHM] at hh; simpa [mul_assoc] using hh
  · rw [hHM] at hh
    have h1 : 8 * (w0 : ℝ) * r ≤ densNu w0 L δ * h := by
      have := (div_le_iff₀ hν0).1 hh; linarith
    have hr1 : (1 : ℝ) ≤ r := by rw [hr, hn]; exact_mod_cast hn0
    have hw : (1 : ℝ) ≤ w0 := by exact_mod_cast hw0
    have h8 : (8 : ℝ) ≤ 8 * (w0 : ℝ) * r := by nlinarith
    nlinarith

theorem thm_density.second_uncovered (hc : Paper.Statements.eq_dens_cover)
    (hd : Paper.Statements.thm_density.d_bound) (hp : Paper.Statements.sec_density.params_pos_int) :
    Paper.Statements.thm_density.second_uncovered := by
  intro V _ S hS chosen hch hcard ord2 hord2 i hi
  obtain ⟨-, -, ⟨n1, hn10, hn1⟩, -, -, -, hν0, -⟩ := hp S.w0 S.L S.δ hS.hyp.hw0 hS.hyp.hL hS.hyp.hδ
  have hh1 : 0 < S.h1 := by
    show 0 < densH1 S.w0 S.L S.δ
    rw [hn1]; exact_mod_cast hn10
  have hν : 0 < S.ν := hν0
  have hsub : S.chosenPieces chosen ⊆ (S.webOf false true).A := chosenPieces_subset S hch
  have hcd : ((S.chosenPieces chosen).card : ℝ) ≤ S.h1 := by
    rw [← hcard]; exact_mod_cast card_chosenPieces_le S chosen
  have hcov := hc V S hS false true (S.chosenPieces chosen) S.h1 ord2 i hsub hcd hh1 hord2 hi
  have hnr := (hd S.w0 S.L S.δ S.ξ V S.D S.T S.C S.t hS.hyp).2.2.1
  have hkey : 16 * (S.w0 : ℝ) * S.h1 ≤ S.ν * S.r := by
    have : densNStar S.w0 S.L S.δ = 16 * S.w0 * S.h1 / S.ν := rfl
    rw [this, div_le_iff₀ hν] at hnr
    show 16 * (S.w0 : ℝ) * S.h1 ≤ S.ν * (S.T.card : ℝ)
    linarith
  have harith : S.ν * S.h1 * S.r / 16 + S.w0 * S.h1 ^ 2 ≤ S.ν * S.r * S.h1 / 8 := by
    nlinarith [mul_le_mul_of_nonneg_left hkey hh1.le]
  refine ⟨?_, harith⟩
  rw [rB_false] at hcov
  calc _ ≤ S.ν * S.h1 * S.r / 16 + S.w0 * S.h1 ^ 2 := hcov
    _ ≤ _ := harith

theorem thm_density.levels_hyp (hM : Paper.Statements.thm_density.M_s)
    (hy : Paper.Statements.thm_density.y_ge_h1) (hp : Paper.Statements.sec_density.params_pos_int) :
    Paper.Statements.thm_density.levels_hyp := by
  intro V _ S hS fwd Ycal y ord hcov hSig
  obtain ⟨hM1, hs1, hs2, hs3⟩ := hM V S hS fwd Ycal y ord hcov hSig
  obtain ⟨-, -, ⟨n1, hn10, hn1⟩, -, -, -, hν0, -⟩ := hp S.w0 S.L S.δ hS.hyp.hw0 hS.hyp.hL hS.hyp.hδ
  have hh1 : 0 < S.h1 := by
    show 0 < densH1 S.w0 S.L S.δ
    rw [hn1]; exact_mod_cast hn10
  have hyh : S.h1 ≤ y := by
    rcases hcov with ⟨-, -, rfl, -⟩ | ⟨-, rfl, -, -⟩
    · exact hy V S hS
    · exact le_rfl
  have hy0 : 0 < y := lt_of_lt_of_le hh1 hyh
  set SS := S.covSum fwd Ycal y ord with hSigdef
  set s := (WindowedWeb.chainSizeSum (S.covChains fwd Ycal y ord) : ℝ)
  set M := ((S.covChains fwd Ycal y ord).card : ℝ)
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast hS.hyp.hL
  have hw : (1 : ℝ) ≤ S.w0 := by exact_mod_cast hS.hyp.hw0
  have hM0 : 0 ≤ M := by positivity
  have hSig0 : 0 ≤ SS := by linarith
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_⟩
  · have hMsq : M ^ 2 ≤ (16 * SS / S.ν) ^ 2 := pow_le_pow_left₀ hM0 hM1 2
    have e : (16 * SS / S.ν) ^ 2 = 256 * SS ^ 2 / S.ν ^ 2 := by ring
    rw [e] at hMsq
    have hc : 0 ≤ 4 * (S.w0 : ℝ) * (S.L : ℝ) ^ 2 * y := by positivity
    calc 2 * (S.w0 : ℝ) * (S.L : ℝ) ^ 2 * (2 * y) * M ^ 2
        = 4 * (S.w0 : ℝ) * (S.L : ℝ) ^ 2 * y * M ^ 2 := by ring
      _ ≤ 4 * (S.w0 : ℝ) * (S.L : ℝ) ^ 2 * y * (256 * SS ^ 2 / S.ν ^ 2) := by gcongr
      _ = _ := by ring
  · show 1024 * (S.w0 : ℝ) * (S.L : ℝ) ^ 2 / densNu S.w0 S.L S.δ ^ 2 * y * SS ^ 2 =
      1 / 2 * densH1 S.w0 S.L S.δ * y * SS ^ 2
    unfold densH1; ring
  · have : 0 ≤ y * SS ^ 2 := by positivity
    nlinarith
  · have hsy : 9 / 10 * SS * y ≤ s := le_trans hs2 hs1
    have hpos : 0 < SS * y := by
      have : 0 < SS := by linarith
      positivity
    have : (9 / 10 * SS * y) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hsy 2
    nlinarith

theorem thm_density.sigma_ge (hss : Paper.Statements.thm_density.second_sum) :
    Paper.Statements.thm_density.sigma_ge := by
  intro V _ S hS ord hord
  refine ⟨fun h5 => ?_, fun hlt chosen hch ord2 hord2 => ?_⟩
  · have e : S.covSum true S.T S.r ord = ∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i := rfl
    exact ⟨e, e ▸ h5⟩
  · have e : S.covSum false (S.chosenPieces chosen) S.h1 ord2 =
        ∑ i ∈ Finset.Icc 1 S.Kn, ((S.C2 chosen ord2 i).card : ℝ) / S.h1 := rfl
    obtain ⟨h1, h2, h3⟩ := hss V S hS ord hord hlt chosen hch ord2 hord2
    refine ⟨e, ?_⟩
    rw [e]; linarith

theorem thm_density.second_sum (hsa : Paper.Statements.thm_density.slot_alpha_bound)
    (hcm : Paper.Statements.thm_density.chosen_mean)
    (hcs : Paper.Statements.thm_density.cauchy_schwarz) :
    Paper.Statements.thm_density.second_sum := by
  intro V _ S hS ord hord hlt chosen hch ord2 hord2
  obtain ⟨hcs1, hcs2, hcs3⟩ := hcs V S hS ord hord hlt
  obtain ⟨hcm1, hcm2⟩ := hcm V S hS ord hord hlt chosen hch
  set Φ := S.Φ (S.Rfwd ord) with hΦ
  have hνΦ : 1 < S.ν * Φ := by linarith
  -- the sum of the scores of the chosen ranges is the double sum over slots and ranges
  have hswap : ∑ i ∈ Finset.Icc 1 S.Kn,
      ∑ xΛ ∈ chosen.filter (fun xΛ => i ∈ Finset.Icc xΛ.2.1 xΛ.2.2), S.alpha (S.Rfwd ord) i xΛ.1 =
      ∑ xΛ ∈ chosen, S.score (S.Rfwd ord) xΛ := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xΛ hxΛ => ?_
    obtain ⟨-, -, h1, -, h2⟩ := mem_allRanges (hch.1 hxΛ)
    unfold thm_density.Setup.score
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hsum : ∑ xΛ ∈ chosen, S.score (S.Rfwd ord) xΛ ≤
      ∑ i ∈ Finset.Icc 1 S.Kn, ((S.C2 chosen ord2 i).card : ℝ) + S.ν * S.h1 / 8 * Φ := by
    rw [← hswap, hΦ, thm_density.Setup.Φ, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have := hsa V S hS ord hord chosen hch ord2 hord2 i hi
    calc _ ≤ _ := this
      _ = _ := by ring
  have hh0 : 0 ≤ S.h1 := by rw [← hch.2.1]; positivity
  refine ⟨?_, by linarith, by linarith⟩
  rw [← Finset.sum_div]
  rcases hh0.eq_or_lt with h0 | h0
  · rw [← h0]; simp only [div_zero, zero_mul, zero_sub]
    have : 0 ≤ S.ν * Φ := by linarith
    linarith
  · have e2 : (∑ i ∈ Finset.Icc 1 S.Kn, ((S.C2 chosen ord2 i).card : ℝ)) / S.h1 =
        1 / S.h1 * ∑ i ∈ Finset.Icc 1 S.Kn, ((S.C2 chosen ord2 i).card : ℝ) := by ring
    rw [e2]
    have h1h : 0 < 1 / S.h1 := by positivity
    have := mul_le_mul_of_nonneg_left hsum h1h.le
    have e : 1 / S.h1 * (S.ν * S.h1 / 8 * Φ) = S.ν / 8 * Φ := by field_simp
    rw [mul_add, e] at this
    linarith

/-- Proof of `thm:density`, line 5070: a top part of a finite set has at least its mean (the general fact
`card_mul_sum_le_of_dominates`); there is at least one range since `h₁ > 0` ranges are chosen
(`sec_density.params_pos_int`, tacit). -/
theorem thm_density.chosen_top_mean (hp : Paper.Statements.sec_density.params_pos_int) :
    Paper.Statements.thm_density.chosen_top_mean := by
  intro V _ S hS ord hord _ chosen hch
  obtain ⟨-, -, ⟨n1, hn10, hn1⟩, -, -, -, -, -⟩ := hp S.w0 S.L S.δ hS.hyp.hw0 hS.hyp.hL hS.hyp.hδ
  have hh1 : 0 < S.h1 := by
    show 0 < densH1 S.w0 S.L S.δ
    rw [hn1]; exact_mod_cast hn10
  set A := S.allRanges false
  have htop := card_mul_sum_le_of_dominates A chosen (S.score (S.Rfwd ord)) hch.1 hch.2.2
  rw [hch.2.1] at htop
  rcases (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card).eq_or_lt with h0 | hN
  · have : (chosen.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card hch.1
    rw [hch.2.1, ← h0] at this
    linarith
  · rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hN hh1]
    calc (∑ xΛ ∈ A, S.score (S.Rfwd ord) xΛ) * S.h1
        = S.h1 * ∑ xΛ ∈ A, S.score (S.Rfwd ord) xΛ := mul_comm _ _
      _ ≤ (A.card : ℝ) * ∑ xΛ ∈ chosen, S.score (S.Rfwd ord) xΛ := htop
      _ = (∑ xΛ ∈ chosen, S.score (S.Rfwd ord) xΛ) * A.card := mul_comm _ _

/-- Proof of `thm:density`, lines 5069-5075: the mean score of the chosen ranges is at least the mean
over all ranges (`thm_density.chosen_top_mean`), there are at most `81h/80` ranges
(`thm_density.range_count`), the scores sum to at least `(3/4)νhΦ − h/80` (`thm_density.score_sum`,
`thm_density.alpha`, `thm_density.cauchy_schwarz`), and `νΦ > 1`. Tacit: `h₁ > 0`
(`sec_density.params_pos_int`). -/
theorem thm_density.chosen_mean (hrc : Paper.Statements.thm_density.range_count)
    (hss : Paper.Statements.thm_density.score_sum) (hal : Paper.Statements.thm_density.alpha)
    (hcs : Paper.Statements.thm_density.cauchy_schwarz)
    (hp : Paper.Statements.sec_density.params_pos_int)
    (hctm : Paper.Statements.thm_density.chosen_top_mean) :
    Paper.Statements.thm_density.chosen_mean := by
  intro V _ S hS ord hord hlt chosen hch
  obtain ⟨hrc1, hrc2, hrc3, hrc4, hrc5⟩ := hrc V S hS
  have hss1 := hss V S hS ord hord
  obtain ⟨hal1, hal2⟩ := hal V S hS ord hord
  obtain ⟨hcs1, hcs2, hcs3⟩ := hcs V S hS ord hord hlt
  obtain ⟨-, -, ⟨n1, hn10, hn1⟩, -, -, -, -, -⟩ := hp S.w0 S.L S.δ hS.hyp.hw0 hS.hyp.hL hS.hyp.hδ
  have hh1 : 0 < S.h1 := by
    show 0 < densH1 S.w0 S.L S.δ
    rw [hn1]; exact_mod_cast hn10
  set Φ := S.Φ (S.Rfwd ord) with hΦ
  have hνΦ : 1 < S.ν * Φ := by linarith
  set A := S.allRanges false
  set X := ∑ xΛ ∈ chosen, S.score (S.Rfwd ord) xΛ
  set Y := ∑ xΛ ∈ A, S.score (S.Rfwd ord) xΛ
  have hh : 0 < S.h := by linarith
  have hN : 0 < (A.card : ℝ) := by linarith
  have htop : S.h1 * Y ≤ (A.card : ℝ) * X := by
    have htm := hctm V S hS ord hord hlt chosen hch
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hN hh1] at htm
    calc S.h1 * Y = Y * S.h1 := mul_comm _ _
      _ ≤ X * A.card := htm
      _ = (A.card : ℝ) * X := mul_comm _ _
  have hX0 : 0 ≤ X := by
    refine Finset.sum_nonneg fun xΛ hxΛ => Finset.sum_nonneg fun i hi => ?_
    obtain ⟨-, -, h1, -, h2⟩ := mem_allRanges (hch.1 hxΛ)
    simp only [Finset.mem_Icc] at hi
    exact (hal1 i (Finset.mem_Icc.2 ⟨by omega, by omega⟩) xΛ.1).1
  set q := 3 / 4 * S.ν * Φ - 1 / 80 with hq
  have hq0 : 0 < q := by linarith
  have hY : q * S.h ≤ Y := by
    have : q * S.h = 3 / 4 * S.ν * S.h * Φ - S.h / 80 := by rw [hq]; ring
    linarith
  -- `h₁ q h ≤ h₁ Y ≤ |A| X ≤ (81h/80) X`
  have key : S.h1 * (q * S.h) ≤ 81 * S.h / 80 * X := by
    calc S.h1 * (q * S.h) ≤ S.h1 * Y := by gcongr
      _ ≤ (A.card : ℝ) * X := htop
      _ ≤ 81 * S.h / 80 * X := by gcongr; linarith
  have key2 : q * S.h1 ≤ 81 / 80 * X := by
    have : S.h * (q * S.h1) ≤ S.h * (81 / 80 * X) := by nlinarith
    exact le_of_mul_le_mul_left this hh
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 81 / 80)]
    have : 1 / S.h1 * X * (81 / 80) = (81 / 80 * X) / S.h1 := by ring
    rw [this, le_div_iff₀ hh1]
    linarith
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 81 / 80)]
    linarith

/-- Proof of `thm:density`, lines 5067-5068: at most one more range than breaks per line
(`thm_density.ranges`), at most `h/80` line-break pairs (`thm_density.breaks`), and every line without a
break has one range (`thm_density.range_nobreak`). -/
theorem thm_density.range_count (hra : Paper.Statements.thm_density.ranges)
    (hbr : Paper.Statements.thm_density.breaks) (hre : Paper.Statements.thm_density.retained)
    (hd : Paper.Statements.thm_density.d_bound) (hn : Paper.Statements.eq_nstar)
    (hnb : Paper.Statements.thm_density.range_nobreak) :
    Paper.Statements.thm_density.range_count := by
  intro V _ S hS
  obtain ⟨-, -, hlow, hup⟩ := hre V S hS
  obtain ⟨hb1, hb2, hb3⟩ := hbr V S hS false
  obtain ⟨-, -, hnr, hrh⟩ := hd S.w0 S.L S.δ S.ξ V S.D S.T S.C S.t hS.hyp
  obtain ⟨hwK, h4h1, -⟩ := hn S.w0 S.L S.δ hS.hyp.hw0 hS.hyp.hL hS.hyp.hδ
  have hw1 : (1 : ℝ) ≤ S.w0 := by exact_mod_cast hS.hyp.hw0
  have hL1 : (1 : ℝ) ≤ S.L := by
    have := hS.hyp.hL
    exact_mod_cast (show 1 ≤ S.L by omega)
  have hρ : 0 < S.ρ := by
    show 0 < densRho S.w0 S.L
    unfold densRho; positivity
  have hm : ∀ x, ∀ i ∈ Finset.Icc 1 S.Kn, 0 ≤ S.weight false x i := fun x i _ =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  simp only [lines_false, rA_false] at hb1 hb2 hb3
  have hbrk : ((∑ x ∈ S.Vr, (S.brk false x).card : ℕ) : ℝ) ≤ S.h / 80 := by linarith
  have hKn1 : 1 ≤ S.Kn := by
    have h1 : (1 : ℝ) ≤ S.Kn := by rw [hS.hK]; linarith
    exact_mod_cast h1
  have hN : (S.allRanges false).card ≤ ∑ x ∈ S.Vr, ((S.brk false x).card + 1) := by
    unfold thm_density.Setup.allRanges
    rw [lines_false]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => Finset.card_image_le.trans ?_)
    exact (hra S.ρ (S.weight false x) S.Kn hρ (hm x)).1
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hN
  have hN' : ((S.allRanges false).card : ℝ) ≤ S.Vr.card + S.h / 80 := by
    have : ((S.allRanges false).card : ℝ) ≤ ((∑ x ∈ S.Vr, (S.brk false x).card : ℕ) : ℝ) + S.Vr.card := by
      exact_mod_cast hN
    linarith
  -- the lines without a break each have the range `[1, K]`
  set Z := S.Vr.filter (fun x => S.brk false x = ∅) with hZ
  have hZN : Z.card ≤ (S.allRanges false).card := by
    refine Finset.card_le_card_of_injOn (fun x => (x, (1, S.Kn))) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, hZ, Finset.mem_filter] at hx
      unfold thm_density.Setup.allRanges
      rw [lines_false]
      refine Finset.mem_biUnion.2 ⟨x, hx.1, Finset.mem_image.2 ⟨(1, S.Kn), ?_, rfl⟩⟩
      unfold thm_density.Setup.rangesOf
      rw [hx.2, hnb S.Kn hKn1]
      exact Finset.mem_singleton_self _
    · intro x _ y _ hxy
      exact (Prod.mk.inj hxy).1
  have hVZ : S.Vr.card ≤ Z.card + ∑ x ∈ S.Vr, (S.brk false x).card := by
    have e : Z.card + (S.Vr.filter (fun x => ¬ S.brk false x = ∅)).card = S.Vr.card :=
      Finset.card_filter_add_card_filter_not (s := S.Vr) (fun x => S.brk false x = ∅)
    have h2 : (S.Vr.filter (fun x => ¬ S.brk false x = ∅)).card ≤ ∑ x ∈ S.Vr, (S.brk false x).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases h : S.brk false x = ∅
      · simp [h]
      · simp only [h, not_false_eq_true, ite_true]
        exact Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h)
    omega
  have hlow' : (S.Vr.card : ℝ) - S.h / 80 ≤ (S.allRanges false).card := by
    have : (S.Vr.card : ℝ) ≤ Z.card + ((∑ x ∈ S.Vr, (S.brk false x).card : ℕ) : ℝ) := by
      exact_mod_cast hVZ
    have h3 : (Z.card : ℝ) ≤ (S.allRanges false).card := by exact_mod_cast hZN
    linarith
  have hh0 : 0 ≤ S.h := Nat.cast_nonneg _
  refine ⟨hN', by linarith, hlow', by linarith, ?_⟩
  show densH1 S.w0 S.L S.δ ≤ S.h / 4
  have : (S.T.card : ℝ) ≤ S.h := hrh
  linarith

theorem thm_density.M_s (hcc : Paper.Statements.thm_density.cover_chains)
    (hrep : Paper.Statements.thm_density.replace) (hO2 : Paper.Statements.thm_density.O2)
    (hpw : Paper.Statements.thm_density.pieces_web) (hy : Paper.Statements.thm_density.y_ge_h1)
    (hp : Paper.Statements.sec_density.params_pos_int) :
    Paper.Statements.thm_density.M_s := by
  intro V _ S hS fwd Ycal y ord hcov hSig
  obtain ⟨-, -, -, hPM, hs⟩ := (hrep V S hS fwd Ycal y ord hcov).2
  obtain ⟨-, -, ⟨n1, hn10, hn1⟩, -, -, -, hν0, -⟩ := hp S.w0 S.L S.δ hS.hyp.hw0 hS.hyp.hL hS.hyp.hδ
  have hh1 : 0 < S.h1 := by
    show 0 < densH1 S.w0 S.L S.δ
    rw [hn1]; exact_mod_cast hn10
  have hν : 0 < S.ν := hν0
  -- the covering of every slot is a run of the process of `cover_chains` in a windowed web
  have hslot : ∀ i ∈ Finset.Icc 1 S.Kn, ((S.cover fwd (!fwd) Ycal y i (ord i)).2.length : ℝ) ≤
      16 * (S.cover fwd (!fwd) Ycal y i (ord i)).1.card / (S.ν * y) := by
    intro i hi
    have hyh : S.h1 ≤ y := by
      rcases hcov with ⟨-, -, rfl, -⟩ | ⟨-, rfl, -, -⟩
      · exact hy V S hS
      · exact le_rfl
    have hy0 : 0 < y := lt_of_lt_of_le hh1 hyh
    have hk : S.order fwd i ∈ (S.webOf fwd (!fwd)).windows := by
      rw [webOf_windows]; exact order_mem S fwd hi
    rcases hcov with ⟨rfl, rfl, rfl, he⟩ | ⟨rfl, rfl, ⟨chosen, hch, hcard, rfl⟩, he⟩
    · have hW : IsWindowedWeb S.D (S.webOf true (!true)) := hO2 V S hS true
      have := hcc V S.D (S.webOf true (!true)) S.w0 (S.order true i) S.T S.r S.ν (ord i)
        hS.hyp.hw0 hW hk (fun x hx => hx) le_rfl hy0 hν (he i hi).1 (he i hi).2
      exact this.2.2.2.2.1
    · have hW : IsWindowedWeb S.D (S.webOf false (!false)) := (hpw V S hS false).1
      have hcd : ((S.chosenPieces chosen).card : ℝ) ≤ S.h1 := by
        rw [← hcard]; exact_mod_cast card_chosenPieces_le S chosen
      have := hcc V S.D (S.webOf false (!false)) S.w0 (S.order false i) (S.chosenPieces chosen)
        S.h1 S.ν (ord i) hS.hyp.hw0 hW hk (chosenPieces_subset S hch) hcd hy0 hν (he i hi).1
        (he i hi).2
      exact this.2.2.2.2.1
  have hyh : S.h1 ≤ y := by
    rcases hcov with ⟨-, -, rfl, -⟩ | ⟨-, rfl, -, -⟩
    · exact hy V S hS
    · exact le_rfl
  have hy0 : 0 < y := lt_of_lt_of_le hh1 hyh
  set SS := S.covSum fwd Ycal y ord with hSS
  have hSSe : SS = ∑ i ∈ Finset.Icc 1 S.Kn, ((S.cover fwd (!fwd) Ycal y i (ord i)).1.card : ℝ) / y := rfl
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast hS.hyp.hL
  refine ⟨?_, ?_, by nlinarith, by nlinarith⟩
  · refine hPM.trans ?_
    calc ∑ i ∈ Finset.Icc 1 S.Kn, ((S.cover fwd (!fwd) Ycal y i (ord i)).2.length : ℝ)
        ≤ ∑ i ∈ Finset.Icc 1 S.Kn, 16 * ((S.cover fwd (!fwd) Ycal y i (ord i)).1.card : ℝ) / (S.ν * y) :=
          Finset.sum_le_sum hslot
      _ = ∑ i ∈ Finset.Icc 1 S.Kn, 16 / S.ν * (((S.cover fwd (!fwd) Ycal y i (ord i)).1.card : ℝ) / y) :=
          Finset.sum_congr rfl fun i _ => by field_simp
      _ = 16 * SS / S.ν := by rw [← Finset.mul_sum, hSSe]; ring
  · have e : SS * y = ∑ i ∈ Finset.Icc 1 S.Kn, ((S.cover fwd (!fwd) Ycal y i (ord i)).1.card : ℝ) := by
      rw [hSSe, ← Finset.sum_div, div_mul_cancel₀ _ hy0.ne']
    calc (SS - 1 / 80) * y = SS * y - y / 80 := by ring
      _ ≤ _ := by rw [e]; exact hs



/-- `obs:dens-rows`, line 5289: the kept rows are a top part of `𝓣` for the number of columns met, and
a top part has at least the mean (the general fact `card_mul_sum_le_of_dominates`). -/
theorem obs_dens_rows.mean : Paper.Statements.obs_dens_rows.mean := by
  intro V _ D T C T' n _ _ hn1 hnT ⟨hsub, hcard, hdom⟩
  have htop := card_mul_sum_le_of_dominates T T' (fun P => (colDeg C P : ℝ)) hsub
    (fun b hb a ha => by exact_mod_cast hdom b hb a ha)
  rw [hcard] at htop
  have hT0 : (0 : ℝ) < T.card := by
    have : 1 ≤ T.card := le_trans hn1 hnT
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hT0 hn0]
  linarith

/-- `obs:dens-rows`, lines 5286-5290: the number of meeting pairs of a set of rows is the sum over the
rows of the number of columns they meet (double counting, from the definitions), and the mean over the
kept rows is at least the mean over all rows (`obs_dens_rows.mean`). -/
theorem obs_dens_rows (hmean : Paper.Statements.obs_dens_rows.mean) :
    Paper.Statements.obs_dens_rows := by
  intro V _ D T C T' n hT hC hn1 hnT hTop
  have hm := hmean V D T C T' n hT hC hn1 hnT hTop
  have e1 : ((meetPairs T C).card : ℝ) = ∑ P ∈ T, (colDeg C P : ℝ) := by
    rw [card_meetPairs, Nat.cast_sum]
  have e2 : ((meetPairs T' C).card : ℝ) = ∑ P ∈ T', (colDeg C P : ℝ) := by
    rw [card_meetPairs, Nat.cast_sum]
  rw [e1, e2]
  have hT0 : (0 : ℝ) < T.card := by
    have : 1 ≤ T.card := le_trans hn1 hnT
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 : (n : ℝ) / T.card * ∑ P ∈ T, (colDeg C P : ℝ) =
      n * (1 / (T.card : ℝ) * ∑ P ∈ T, (colDeg C P : ℝ)) := by ring
  have h2 : ∑ P ∈ T', (colDeg C P : ℝ) = n * (1 / (n : ℝ) * ∑ P ∈ T', (colDeg C P : ℝ)) := by
    field_simp
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left hm hn0.le

theorem cor_acyclic.rows (hob : Paper.Statements.obs_dens_rows)
    (hp : Paper.Statements.sec_density.params_pos_int) : Paper.Statements.cor_acyclic.rows := by
  intro w0 L δ hw0 hL hδ V _ D T C T' n hT hC hTn hmeet hn htop
  obtain ⟨-, -, -, ⟨m, hm0, hm⟩, -, -, -, -⟩ := hp w0 L δ hw0 hL hδ
  have hnm : n = m := by
    have : (n : ℝ) = m := by rw [hn, hm]
    exact_mod_cast this
  have hn1 : 1 ≤ n := by omega
  have hnT : n ≤ T.card := by
    have : (n : ℝ) ≤ T.card := by rw [hn]; exact hTn
    exact_mod_cast this
  have hob' := hob V D T C T' n hT hC hn1 hnT htop
  have hT'c : T'.card = n := htop.2.1
  have hT0 : (0 : ℝ) < T.card := by
    have : 1 ≤ T.card := le_trans hn1 hnT
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hkey : δ * n * C.card ≤ ((meetPairs T' C).card : ℝ) := by
    calc δ * n * C.card = (n : ℝ) / T.card * (δ * T.card * C.card) := by
          rw [div_mul_eq_mul_div, eq_div_iff hT0.ne']; ring
      _ ≤ (n : ℝ) / T.card * (meetPairs T C).card :=
          mul_le_mul_of_nonneg_left hmeet (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ ≤ _ := hob'
  rw [hT'c]
  refine ⟨?_, hkey⟩
  rw [le_div_iff₀ hn0]
  linarith

theorem cor_acyclic.G1_G3 : Paper.Statements.cor_acyclic.G1_G3 := by
  intro V _ D T' C t hT' hC htop
  have key : ∀ P ∈ T' ∪ C, ∀ x y, Precedes P x y → t x < t y := by
    intro P hP x y hxy
    have hPD : IsPath D P := by
      rcases Finset.mem_union.1 hP with h | h
      · exact hT'.1 P h
      · exact hC.1 P h
    have hPL : IsPath (linkGraph (T' ∪ C)) P := Paper.Lib.isPath_linkGraph hP hPD
    exact lt_of_precedes_of_isChain (hPL.1.2.2.imp fun a b hab => htop.2 (a, b) hab) hxy
  refine ⟨key, fun P hP x y hxy => ?_, fun P hP x y hxy => ?_⟩
  · show (t x : ℤ) ≤ (t y : ℤ)
    exact_mod_cast (key P (Finset.mem_union_left _ hP) x y hxy).le
  · show (t x : ℤ) ≤ (t y : ℤ)
    exact_mod_cast (key P (Finset.mem_union_right _ hP) x y hxy).le

theorem cor_acyclic.G2 : Paper.Statements.cor_acyclic.G2 := by
  intro V _ D T' C t ν hT' hC htop hν i
  have h1 : (hitPairs T' C (fun v => (t v : ℤ)) {i}).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨ha1, ha2, v, hv1, hv2, hvi⟩ := mem_hitPairs.1 ha
    obtain ⟨hb1, hb2, v', hv1', hv2', hvi'⟩ := mem_hitPairs.1 hb
    have hvv : v = v' := by
      refine htop.1 (mem_linkGraph_verts (Finset.mem_union_left _ ha1) hv1)
        (mem_linkGraph_verts (Finset.mem_union_left _ hb1) hv1') ?_
      simp only [Set.mem_singleton_iff] at hvi hvi'
      exact_mod_cast hvi.trans hvi'.symm
    subst hvv
    exact Prod.ext (Paper.Lib.IsLinkage.eq_of_mem hT' ha1 hb1 hv1 hv1')
      (Paper.Lib.IsLinkage.eq_of_mem hC ha2 hb2 hv2 hv2')
  refine ⟨h1, ?_⟩
  have : ((hitPairs T' C (fun v => (t v : ℤ)) {i}).card : ℝ) ≤ 1 := by exact_mod_cast h1
  linarith

/-- Proof of `cor:timed-dense` (`𝓣` and `𝓥` are linkages). Tacit use of `sec_prelim_digraphs.subpath_wd` (a subpath of a path is a path). -/
theorem cor_timed_dense.linkages (h_swd : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.cor_timed_dense.linkages := by
  intro V _ D Q R T C hmin hT hC
  obtain ⟨hR, hQ, -⟩ := hmin
  -- subpaths of distinct members of a linkage form a linkage
  have gen : ∀ (X Y : Finset (List V)), IsLinkage D X → SubpathsOfDistinct Y X → IsLinkage D Y := by
    intro X Y hX ⟨f, hf, hinj⟩
    refine ⟨fun P hP => ?_, fun P hP P' hP' hne => ?_⟩
    · obtain ⟨hfX, u, v, hu, huv, hPe⟩ := hf P hP
      rw [hPe]
      exact Paper.Lib.IsPath.subpath h_swd (hX.1 _ hfX) hu huv
    · have hne' : f P ≠ f P' := fun h => hne (hinj hP hP' h)
      have hd := hX.2 (hf P hP).1 (hf P' hP').1 hne'
      have hsub : ∀ Z ∈ Y, Z.toFinset ⊆ (f Z).toFinset := by
        intro Z hZ
        obtain ⟨-, u, v, -, -, hZe⟩ := hf Z hZ
        intro x hx
        rw [List.mem_toFinset] at hx ⊢
        rw [hZe] at hx
        exact Paper.Lib.mem_of_mem_subpath hx
      exact hd.mono (hsub P hP) (hsub P' hP')
  exact ⟨gen R T hR hT, gen Q C hQ hC⟩

theorem cor_acyclic (hrows : Paper.Statements.cor_acyclic.rows)
    (htime : Paper.Statements.cor_acyclic.time) (hG13 : Paper.Statements.cor_acyclic.G1_G3)
    (hG4 : Paper.Statements.cor_acyclic.G4) (hG2 : Paper.Statements.cor_acyclic.G2)
    (hthm : Paper.Statements.thm_density) (hsub : Paper.Statements.item_dense_superset.sub)
    (hp : Paper.Statements.sec_density.params_pos_int) : Paper.Statements.cor_acyclic := by
  intro w0 L δ hw0 hL hδ V _ D T C hT hC hac hTn hCh hmeet
  obtain ⟨-, -, -, ⟨n, hn0, hn⟩, -, -, -, -⟩ := hp w0 L δ hw0 hL hδ
  have hnT : n ≤ T.card := by
    have : (n : ℝ) ≤ T.card := by rw [← hn]; exact hTn
    exact_mod_cast this
  obtain ⟨T', hT'T, hT'c, htopc⟩ := exists_top T (fun P => (colDeg C P : ℝ)) n hnT
  have htop : IsTopRows T C T' n :=
    ⟨hT'T, hT'c, fun P hP P' hP' => by exact_mod_cast htopc P hP P' hP'⟩
  obtain ⟨-, hG5⟩ := hrows w0 L δ hw0 hL hδ V D T C T' n hT hC hTn hmeet hn.symm htop
  obtain ⟨t, ht⟩ := htime V T C T' hT'T hac
  have hT' : IsLinkage D T' := Paper.Lib.IsLinkage.subset hT hT'T
  obtain ⟨-, hG1, hG3⟩ := hG13 V D T' C t hT' hC ht
  have hr : (T'.card : ℝ) = densNStar w0 L δ := by rw [hT'c, hn]
  obtain ⟨-, hG4', hνrh⟩ := hG4 w0 L δ hw0 hL hδ T'.card C.card hr hCh
  have hG2' := fun i => (hG2 V D T' C t (densNu w0 L δ) hT' hC ht hνrh i).2
  obtain ⟨p, hp1, hp2⟩ := hthm w0 L δ 0 hw0 hL hδ le_rfl V D T' C (fun v => (t v : ℤ)) hT' hC hG1
    hG2' (Or.inl hG3) hG4' hG5
  obtain ⟨hp1', hp2'⟩ := hsub V D T T' C p w0 1 (L - 2 + 1) hT hC hT'T hp1 hp2
  exact ⟨p, hp1', hp2'⟩

/-- Proof of `cor:timed-dense`, lines 5253-5281. Tacit use of `sec_prelim_digraphs.path_subgraph` (the paths of `𝓠` are subgraphs of `D`, so `D(𝓠) ⊆ D`), to apply
`lem:chain-of-cuts` with `G = D(𝓠)`. -/
theorem cor_timed_dense (h_psub : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (hcc : Paper.Statements.lem_chain_of_cuts)
    (hlk : Paper.Statements.cor_timed_dense.linkages)
    (hG13 : Paper.Statements.cor_timed_dense.G1_G3) (hPi : Paper.Statements.cor_timed_dense.Pi_le_r)
    (hG4 : Paper.Statements.cor_timed_dense.G4) (hG2 : Paper.Statements.cor_timed_dense.G2)
    (hthm : Paper.Statements.thm_density) : Paper.Statements.cor_timed_dense := by
  intro w0 L δ hw0 hL hδ V _ D Q R T C c hmin hRc hTR hCQ hTn hCγ hmeet
  obtain ⟨hR, hQ, hminw⟩ := hmin
  obtain ⟨M, Ω, hchain, hsep⟩ :=
    hcc V D (linkGraph Q) R (Paper.Lib.IsLinkage.linkGraph_isSubgraph h_psub hQ) hR hminw
  obtain ⟨hT, hC⟩ := hlk V D Q R T C ⟨hR, hQ, hminw⟩ hTR hCQ
  obtain ⟨hG1, hG3⟩ := hG13 V D Q R T C c M Ω ⟨hR, hQ, hminw⟩ hRc hTR hCQ hchain
  have hPi' := hPi V D Q R T C M Ω ⟨hR, hQ, hminw⟩ hTR hCQ hchain hsep
  obtain ⟨-, h1, h2, h3⟩ := hG4 w0 L δ hw0 hL hδ V R T C c hRc hTR hCγ
  have hdisp := h1.trans (h2.trans h3)
  obtain ⟨-, hG2'⟩ := hG2 w0 L δ hw0 hL hδ V T C (cor_timed_dense.tm R Q M Ω) c hTn hdisp hPi'
  exact hthm w0 L δ c hw0 hL hδ (Nat.cast_nonneg c) V D T C (cor_timed_dense.tm R Q M Ω) hT hC hG1
    hG2' (Or.inr fun i => ⟨xSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω i), (hG3 i).1, (hG3 i).2⟩)
    ⟨hTn, hdisp⟩ hmeet



theorem cor_timed_dense.time_def : Paper.Statements.cor_timed_dense.time_def := by
  intro V _ D Q R M Ω hmin hchain
  obtain ⟨h0, hM, hstep, hcut⟩ := hchain
  set top := (residual R (linkGraph Q)).verts with htop
  have hsubtop : ∀ n ≤ M, Ω n ⊆ top := fun n hn => (hcut n hn).1
  -- the extended chain consists of cuts
  have hcuts : ∀ i : ℤ, IsCut R (linkGraph Q) (cor_timed_dense.Om R Q M Ω i) := by
    intro i
    unfold cor_timed_dense.Om cor_timed_dense.extCut
    split_ifs with h1 h2
    · exact ⟨Finset.empty_subset _, fun a _ h => Finset.notMem_empty _ h.1⟩
    · exact ⟨subset_rfl, fun a ha h => h.2 ((residual R (linkGraph Q)).arcs_sub a ha).2⟩
    · exact hcut _ (by omega)
  -- the extended chain is nested
  have hnest : ∀ i j : ℤ, i ≤ j → cor_timed_dense.Om R Q M Ω i ⊆ cor_timed_dense.Om R Q M Ω j := by
    intro i j hij
    unfold cor_timed_dense.Om cor_timed_dense.extCut
    split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> first
      | exact Finset.empty_subset _
      | exact subset_rfl
      | omega
      | exact hsubtop _ (by omega)
      | exact subset_of_succ_subset hstep (by omega) (by omega)
  refine ⟨hcuts, hnest, fun i => ?_⟩
  ext v
  simp only [Finset.mem_filter, befSet]
  refine and_congr_right fun hv => ?_
  have hvtop : auxPos v ∈ top := by
    rw [htop]; exact Finset.mem_product.2 ⟨hv, Finset.mem_univ _⟩
  set S := {n : ℕ | auxPos v ∈ cor_timed_dense.extCut M Ω top (n : ℤ)} with hS
  have hne : S.Nonempty := by
    refine ⟨M + 1, ?_⟩
    show auxPos v ∈ cor_timed_dense.extCut M Ω top ((M + 1 : ℕ) : ℤ)
    unfold cor_timed_dense.extCut
    split_ifs <;> omega
  have hmem := Nat.sInf_mem hne
  constructor
  · intro hle
    have := hnest _ _ hle hmem
    exact this
  · intro hi
    have hi0 : 0 ≤ i := by
      by_contra hneg
      unfold cor_timed_dense.Om cor_timed_dense.extCut at hi
      split_ifs at hi <;> first | omega | exact Finset.notMem_empty _ hi
    have hiS : i.toNat ∈ S := by
      show auxPos v ∈ cor_timed_dense.extCut M Ω top (i.toNat : ℤ)
      rw [Int.toNat_of_nonneg hi0]; exact hi
    have := Nat.sInf_le hiS
    show ((sInf S : ℕ) : ℤ) ≤ i
    omega

/-- Proof of `cor:timed-dense`, lines 5259-5260 (`lem:order-at-cut` applied to the sets `Bef(Ω_i)`).
Tacit uses of `sec_prelim_digraphs.path_subgraph` (the paths of `𝓠` are subgraphs of `D`, so `D(𝓠) ⊆ D`) and of `sec_prelim_digraphs.subpath_wd` (a subpath of a path is a path). -/
theorem cor_timed_dense.prefix_suffix
    (h_psub : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (h_swd : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hi : Paper.Statements.lem_order_at_cut.i)
    (hii : Paper.Statements.lem_order_at_cut.ii) (hiii : Paper.Statements.lem_order_at_cut.iii)
    (hcc : Paper.Statements.sec_time_cuts.cut_closed)
    (htd : Paper.Statements.cor_timed_dense.time_def) :
    Paper.Statements.cor_timed_dense.prefix_suffix := by
  intro V _ D Q R c M Ω hmin hRc hchain i
  have hcut := (htd V D Q R M Ω hmin hchain).1 i
  obtain ⟨hR, hQ, -⟩ := hmin
  have hGD : (linkGraph Q).IsSubgraph D := Paper.Lib.IsLinkage.linkGraph_isSubgraph h_psub hQ
  obtain ⟨hsimple, -, hXc⟩ := hiii V D (linkGraph Q) R _ hGD hR hcut.1 hcut
  refine ⟨fun P hP => (hii V D (linkGraph Q) R _ hGD hR hcut.1 P hP (hsimple P hP)).1,
    fun P hP P' hsub hdisj => ?_, hRc ▸ hXc⟩
  have hclosed := hcc V D (linkGraph Q) R _ hGD hR hcut
  have hPG : IsPath (linkGraph Q) P := Paper.Lib.isPath_linkGraph hP (hQ.1 P hP)
  exact hi V D (linkGraph Q) R _ hGD hR hcut.1 hclosed P' (isPath_of_isSubpath h_swd hPG hsub)
    (Finset.disjoint_iff_inter_eq_empty.1 hdisj)

/-- Proof of `cor:timed-dense`, line 5261. Tacit use of `sec_prelim_digraphs.subpath_wd` (a subpath of a path is a path). -/
theorem cor_timed_dense.subpaths (h_swd : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hps : Paper.Statements.cor_timed_dense.prefix_suffix)
    (hop : Paper.Statements.obs_prefix.i) : Paper.Statements.cor_timed_dense.subpaths := by
  intro V _ D Q R T C c M Ω hmin hRc hTR hCQ hchain i
  obtain ⟨hpre, hsuf, -⟩ := hps V D Q R c M Ω hmin hRc hchain i
  refine ⟨fun P hP => ?_, fun P hP hdisj => ?_⟩
  · obtain ⟨f, hf, -⟩ := hTR
    obtain ⟨hfR, hsubP⟩ := hf P hP
    have hfP : IsPath D (f P) := hmin.1.1 _ hfR
    have hPp : IsPath D P := isPath_of_isSubpath h_swd hfP hsubP
    have h1 := ((hop V D (f P) hfP _).1.1 (hpre _ hfR)).2
    refine (hop V D P hPp _).1.2 ⟨Finset.inter_subset_left, fun x hx y hyx => ?_⟩
    have hyx' : Precedes (f P) y x := Paper.Lib.Precedes.of_infix (infix_of_isSubpath hsubP) hyx
    have hx' : x ∈ (f P).toFinset ∩ befSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω i) := by
      rw [Finset.mem_inter] at hx ⊢
      exact ⟨List.mem_toFinset.2 ((infix_of_isSubpath hsubP).subset (List.mem_toFinset.1 hx.1)), hx.2⟩
    have := h1 x hx' y hyx'
    rw [Finset.mem_inter] at this ⊢
    exact ⟨List.mem_toFinset.2 (Paper.Lib.Precedes.mem_left hyx), this.2⟩
  · obtain ⟨f, hf, -⟩ := hCQ
    obtain ⟨hfQ, hsubP⟩ := hf P hP
    exact hsuf (f P) hfQ P hsubP hdisj

/-- Proof of `cor:timed-dense`, line 5262. Tacit use of `sec_prelim_digraphs.subpath_wd` (a subpath of a path is a path). -/
theorem cor_timed_dense.G1_G3 (h_swd : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hsp : Paper.Statements.cor_timed_dense.subpaths)
    (htd : Paper.Statements.cor_timed_dense.time_def)
    (hps : Paper.Statements.cor_timed_dense.prefix_suffix)
    (hop : Paper.Statements.obs_prefix.i) : Paper.Statements.cor_timed_dense.G1_G3 := by
  intro V _ D Q R T C c M Ω hmin hRc hTR hCQ hchain
  have hlev := (htd V D Q R M Ω hmin hchain).2.2
  -- membership in `Bef(Ω_i)` for vertices of `Γ`
  have hbef : ∀ (i : ℤ) (v : V), v ∈ (linkUnion R (linkGraph Q)).verts →
      (v ∈ befSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω i) ↔
        cor_timed_dense.tm R Q M Ω v ≤ i) := by
    intro i v hv
    rw [← hlev i, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
  obtain ⟨fT, hfT, -⟩ := id hTR
  obtain ⟨fC, hfC, -⟩ := id hCQ
  have hTΓ : ∀ P ∈ T, ∀ v ∈ P, v ∈ (linkUnion R (linkGraph Q)).verts := fun P hP v hv =>
    mem_linkUnion_left (mem_linkGraph_verts (hfT P hP).1
      ((infix_of_isSubpath (hfT P hP).2).subset hv))
  have hCΓ : ∀ P ∈ C, ∀ v ∈ P, v ∈ (linkUnion R (linkGraph Q)).verts := fun P hP v hv =>
    mem_linkUnion_right (mem_linkGraph_verts (hfC P hP).1
      ((infix_of_isSubpath (hfC P hP).2).subset hv))
  refine ⟨fun P hP x y hxy => ?_, fun i => ⟨?_, fun P hP hdisj => ?_⟩⟩
  · -- (G1): the sublevel sets are prefixes at every threshold (converse of `obs:prefix` (iii))
    have hPp : IsPath D P := isPath_of_isSubpath h_swd (hmin.1.1 _ (hfT P hP).1) (hfT P hP).2
    have hpre := ((hop V D P hPp _).1.1
      ((hsp V D Q R T C c M Ω hmin hRc hTR hCQ hchain (cor_timed_dense.tm R Q M Ω y)).1 P hP)).2
    have hy : y ∈ P.toFinset ∩
        befSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω (cor_timed_dense.tm R Q M Ω y)) := by
      have hyP := Paper.Lib.Precedes.mem_right hxy
      exact Finset.mem_inter.2 ⟨List.mem_toFinset.2 hyP, (hbef _ y (hTΓ P hP y hyP)).2 le_rfl⟩
    have hx := (Finset.mem_inter.1 (hpre y hy x hxy)).2
    exact (hbef _ x (hTΓ P hP x (Paper.Lib.Precedes.mem_left hxy))).1 hx
  · exact_mod_cast (hps V D Q R c M Ω hmin hRc hchain i).2.2
  · have hsuf := (hsp V D Q R T C c M Ω hmin hRc hTR hCQ hchain i).2 P hP hdisj
    unfold SublevelIsSuffix
    convert hsuf using 2
    ext v
    simp only [Finset.mem_filter, Finset.mem_inter, List.mem_toFinset]
    constructor
    · rintro ⟨hv, hle⟩; exact ⟨hv, (hbef i v (hCΓ P hP v hv)).2 hle⟩
    · rintro ⟨hv, hb⟩; exact ⟨hv, (hbef i v (hCΓ P hP v hv)).1 hb⟩

/-- Proof of `cor:timed-dense`, lines 5264-5267. Tacit use of `sec_prelim_digraphs.subpath_wd`: a row
is a subpath `Q[u,v]` of a path of `𝓡`, so its arcs are arcs of that path (the subgraph clause of the
claim). -/
theorem cor_timed_dense.row_arc_raises (htd : Paper.Statements.cor_timed_dense.time_def)
    (h_sw : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.cor_timed_dense.row_arc_raises := by
  intro V _ D Q R T M Ω hmin hTR hchain hsep P hP e he heQ
  have hlev := (htd V D Q R M Ω hmin hchain).2.2
  obtain ⟨f, hf, -⟩ := hTR
  obtain ⟨hfR, hsubP⟩ := hf P hP
  have heP : e ∈ (listGraph (f P)).arcs := by
    obtain ⟨u, w, hu, huw, hPe⟩ := hsubP
    rw [hPe] at he
    exact (h_sw V D (f P) u w (hmin.1.1 (f P) hfR) hu huw).2.2.2.2 he
  have heR : e ∈ (linkGraph R).arcs := (Paper.Lib.listGraph_isSubgraph_linkGraph hfR).2 heP
  obtain ⟨j, hj, hu, hv⟩ := hsep e heR heQ
  rw [Finset.mem_Icc] at hj
  have hcutj := hchain.2.2.2 j hj.2
  -- the arc `(v⁺, v⁻)` of type (N1) does not leave the cut `Ω_j`
  have hv2R : e.2 ∈ linkVerts R :=
    Paper.Lib.mem_linkVerts_of_mem hfR (List.mem_toFinset.1 ((listGraph (f P)).arcs_sub e heP).2)
  have hN1 : (auxPos e.2, auxNeg e.2) ∈ (residual R (linkGraph Q)).arcs := by
    show (auxPos e.2, auxNeg e.2) ∈ resN1 R ∪ resN2 R ∪ resN3 R (linkGraph Q) ∪ resN4 (linkGraph Q)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨e.2, hv2R, rfl⟩)))
  have hv' : auxPos e.2 ∉ Ω j := fun h => hcutj.2 _ hN1 ⟨h, hv⟩
  have hΓ1 : e.1 ∈ (linkUnion R (linkGraph Q)).verts :=
    mem_linkUnion_left ((linkGraph R).arcs_sub e heR).1
  have hΓ2 : e.2 ∈ (linkUnion R (linkGraph Q)).verts :=
    mem_linkUnion_left ((linkGraph R).arcs_sub e heR).2
  have hOm : cor_timed_dense.Om R Q M Ω (j : ℤ) = Ω j := extCut_of_le hj.2
  have h1 : e.1 ∈ befSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω (j : ℤ)) := by
    rw [hOm]; exact Finset.mem_filter.2 ⟨hΓ1, hu⟩
  have h2 : e.2 ∉ befSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω (j : ℤ)) := by
    rw [hOm]; exact fun h => hv' (Finset.mem_filter.1 h).2
  rw [← hlev, Finset.mem_filter] at h1 h2
  have := h1.2
  have : ¬ cor_timed_dense.tm R Q M Ω e.2 ≤ j := fun h => h2 ⟨hΓ2, h⟩
  omega

/-- Proof of `cor:timed-dense`, lines 5268-5269. Tacit use of `sec_prelim_digraphs.subpath_wd` (a subpath of a path is a path). -/
theorem cor_timed_dense.constant_segment (h_swd : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hrar : Paper.Statements.cor_timed_dense.row_arc_raises) :
    Paper.Statements.cor_timed_dense.constant_segment := by
  intro V _ D Q R T C M Ω hmin hTR hCQ hchain hsep P hP σ hσ hconst
  obtain ⟨fT, hfT, -⟩ := id hTR
  have hPp : IsPath D P := isPath_of_isSubpath h_swd (hmin.1.1 _ (hfT P hP).1) (hfT P hP).2
  have hσp : IsPath D σ := isPath_of_isSubpath h_swd hPp hσ
  have harcs : ∀ e ∈ (listGraph σ).arcs, e ∈ (linkGraph Q).arcs := by
    intro e he
    by_contra hne
    have heP : e ∈ (listGraph P).arcs :=
      (Paper.Lib.listGraph_isSubgraph_of_infix (infix_of_isSubpath hσ)).2 he
    have hlt := hrar V D Q R T M Ω hmin hTR hchain hsep P hP e heP hne
    have h1 : e.1 ∈ σ := List.mem_toFinset.1 ((listGraph σ).arcs_sub e he).1
    have h2 : e.2 ∈ σ := List.mem_toFinset.1 ((listGraph σ).arcs_sub e he).2
    rw [hconst e.1 h1 e.2 h2] at hlt
    exact lt_irrefl _ hlt
  -- all vertices of the segment lie on one path of `𝓠`
  have hchainσ : σ.IsChain (fun a b => ∃ A ∈ Q, a ∈ A ∧ b ∈ A) := by
    refine (Paper.Lib.IsWalk.isWalk_listGraph hσp.1).2.2.imp fun a b hab => ?_
    obtain ⟨A, hA, heA⟩ := Paper.Lib.mem_linkGraph_arcs.1 (harcs (a, b) hab)
    exact ⟨A, hA, List.mem_toFinset.1 ((listGraph A).arcs_sub _ heA).1,
      List.mem_toFinset.1 ((listGraph A).arcs_sub _ heA).2⟩
  have hQdisj : ∀ A ∈ Q, ∀ B ∈ Q, ∀ x, x ∈ A → x ∈ B → A = B := fun A hA B hB x hxA hxB =>
    Paper.Lib.IsLinkage.eq_of_mem hmin.2.1 hA hB hxA hxB
  have hone := eq_of_isChain_common hQdisj σ hchainσ
  have hQ1 : (Q.filter (fun P' => ∃ v ∈ σ, v ∈ P')).card ≤ 1 := by
    refine Finset.card_le_one.2 fun A hA B hB => ?_
    obtain ⟨hA, x, hx, hxA⟩ := Finset.mem_filter.1 hA
    obtain ⟨hB, y, hy, hyB⟩ := Finset.mem_filter.1 hB
    exact hone x hx y hy A hA B hB hxA hyB
  refine ⟨harcs, hQ1, Finset.card_le_one.2 fun A hA B hB => ?_⟩
  obtain ⟨fC, hfC, hinjC⟩ := hCQ
  obtain ⟨hA, x, hx, hxA⟩ := Finset.mem_filter.1 hA
  obtain ⟨hB, y, hy, hyB⟩ := Finset.mem_filter.1 hB
  have hfA : fC A ∈ Q.filter (fun P' => ∃ v ∈ σ, v ∈ P') :=
    Finset.mem_filter.2 ⟨(hfC A hA).1, x, hx, (infix_of_isSubpath (hfC A hA).2).subset hxA⟩
  have hfB : fC B ∈ Q.filter (fun P' => ∃ v ∈ σ, v ∈ P') :=
    Finset.mem_filter.2 ⟨(hfC B hB).1, y, hy, (infix_of_isSubpath (hfC B hB).2).subset hyB⟩
  exact hinjC hA hB (Finset.card_le_one.1 hQ1 _ hfA _ hfB)

/-- Proof of `cor:timed-dense`, line 5270. Tacit use of `sec_prelim_digraphs.subpath_wd` (a subpath of a path is a path). -/
theorem cor_timed_dense.Pi_le_r (h_swd : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hG13 : Paper.Statements.cor_timed_dense.G1_G3)
    (hlv : Paper.Statements.obs_prefix.iii_levels)
    (hcs : Paper.Statements.cor_timed_dense.constant_segment) :
    Paper.Statements.cor_timed_dense.Pi_le_r := by
  intro V _ D Q R T C M Ω hmin hTR hCQ hchain hsep i
  have hG1 := (hG13 V D Q R T C R.card M Ω hmin rfl hTR hCQ hchain).1
  obtain ⟨fT, hfT, -⟩ := id hTR
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := T)
    (fun pq hpq => (mem_hitPairs.1 hpq).1)]
  calc ∑ P ∈ T, ((hitPairs T C (cor_timed_dense.tm R Q M Ω) {i}).filter (fun pq => pq.1 = P)).card
      ≤ ∑ _P ∈ T, 1 := Finset.sum_le_sum fun P hP => ?_
    _ = T.card := by simp
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  obtain ⟨ha', hPa⟩ := Finset.mem_filter.1 ha
  obtain ⟨hb', hba⟩ := Finset.mem_filter.1 hb
  subst hPa
  obtain ⟨-, ha2, v, hv1, hv2, hvi⟩ := mem_hitPairs.1 ha'
  obtain ⟨-, hb2, v', hv1', hv2', hvi'⟩ := mem_hitPairs.1 hb'
  rw [hba] at hv1'
  have hPp : IsPath D a.1 := isPath_of_isSubpath h_swd (hmin.1.1 _ (hfT a.1 hP).1) (hfT a.1 hP).2
  -- the vertices of time `i` on the row form a segment
  rcases (hlv V D a.1 ℤ (cor_timed_dense.tm R Q M Ω) i i hPp (Or.inl (hG1 a.1 hP))).1 with h0 | ⟨σ, hσ, hσe⟩
  · exfalso
    have : v ∈ a.1.toFinset.filter (fun x => cor_timed_dense.tm R Q M Ω x = i) :=
      Finset.mem_filter.2 ⟨List.mem_toFinset.2 hv1, by simpa using hvi⟩
    rw [h0] at this
    exact Finset.notMem_empty _ this
  · have hmem : ∀ x, x ∈ a.1 → cor_timed_dense.tm R Q M Ω x = i → x ∈ σ := by
      intro x hx hxi
      have : x ∈ a.1.toFinset.filter (fun x => cor_timed_dense.tm R Q M Ω x = i) :=
        Finset.mem_filter.2 ⟨List.mem_toFinset.2 hx, hxi⟩
      rw [hσe] at this
      exact List.mem_toFinset.1 this
    have hconst : ∀ u ∈ σ, ∀ w ∈ σ, cor_timed_dense.tm R Q M Ω u = cor_timed_dense.tm R Q M Ω w := by
      intro u hu w hw
      have hu' : u ∈ a.1.toFinset.filter (fun x => cor_timed_dense.tm R Q M Ω x = i) := by
        rw [hσe]; exact List.mem_toFinset.2 hu
      have hw' : w ∈ a.1.toFinset.filter (fun x => cor_timed_dense.tm R Q M Ω x = i) := by
        rw [hσe]; exact List.mem_toFinset.2 hw
      rw [(Finset.mem_filter.1 hu').2, (Finset.mem_filter.1 hw').2]
    have hC1 := (hcs V D Q R T C M Ω hmin hTR hCQ hchain hsep a.1 hP σ hσ hconst).2.2
    have hA : a.2 ∈ C.filter (fun P' => ∃ x ∈ σ, x ∈ P') :=
      Finset.mem_filter.2 ⟨ha2, v, hmem v hv1 (by simpa using hvi), hv2⟩
    have hB : b.2 ∈ C.filter (fun P' => ∃ x ∈ σ, x ∈ P') :=
      Finset.mem_filter.2 ⟨hb2, v', hmem v' hv1' (by simpa using hvi'), hv2'⟩
    exact Prod.ext hba.symm (Finset.card_le_one.1 hC1 _ hA _ hB)

/-- Caption of `fig:residual-clock`, line 5245. Tacit use of `sec_prelim_digraphs.path_subgraph` (the paths of `𝓠` are subgraphs of `D`, so `D(𝓠) ⊆ D`). -/
theorem fig_residual_clock.raise_only_if_X
    (h_psub : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (htd : Paper.Statements.cor_timed_dense.time_def)
    (hcc : Paper.Statements.sec_time_cuts.cut_closed) :
    Paper.Statements.fig_residual_clock.raise_only_if_X := by
  intro V _ D Q R M Ω hmin hchain hsep e he hlt
  obtain ⟨hcuts, -, hlev⟩ := htd V D Q R M Ω hmin hchain
  set j := cor_timed_dense.tm R Q M Ω e.1
  have hcut := hcuts j
  have hGD : (linkGraph Q).IsSubgraph D := Paper.Lib.IsLinkage.linkGraph_isSubgraph h_psub hmin.2.1
  have hclosed := hcc V D (linkGraph Q) R _ hGD hmin.1 hcut
  have hΓ1 : e.1 ∈ (linkUnion R (linkGraph Q)).verts :=
    mem_linkUnion_right ((linkGraph Q).arcs_sub e he).1
  have hΓ2 : e.2 ∈ (linkUnion R (linkGraph Q)).verts :=
    mem_linkUnion_right ((linkGraph Q).arcs_sub e he).2
  have h1 : e.1 ∈ befSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω j) := by
    rw [← hlev j]; exact Finset.mem_filter.2 ⟨hΓ1, le_rfl⟩
  have h2 : e.2 ∉ befSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω j) := by
    rw [← hlev j]; intro h; exact absurd (Finset.mem_filter.1 h).2 (not_le.2 hlt)
  have hpos : auxPos e.1 ∈ cor_timed_dense.Om R Q M Ω j := (Finset.mem_filter.1 h1).2
  have hneg : auxNeg e.2 ∈ cor_timed_dense.Om R Q M Ω j := by
    by_contra hn
    exact hclosed.2 (auxPos e.1, auxNeg e.2) (Finset.mem_image.2 ⟨e, he, rfl⟩) ⟨hpos, hn⟩
  exact Finset.mem_filter.2 ⟨hΓ2, hneg, fun h => h2 (Finset.mem_filter.2 ⟨hΓ2, h⟩)⟩

/-- Caption of `fig:residual-clock`, line 5246. Tacit use of `sec_prelim_digraphs.path_subgraph` (the paths of `𝓠` are subgraphs of `D`, so `D(𝓠) ⊆ D`). -/
theorem fig_residual_clock.raised_head_hit (h_psub : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (hrx : Paper.Statements.fig_residual_clock.raise_only_if_X)
    (hiii : Paper.Statements.lem_order_at_cut.iii)
    (htd : Paper.Statements.cor_timed_dense.time_def) :
    Paper.Statements.fig_residual_clock.raised_head_hit := by
  intro V _ D Q R M Ω hmin hchain hsep e he hlt
  have hX := hrx V D Q R M Ω hmin hchain hsep e he hlt
  have hcut := (htd V D Q R M Ω hmin hchain).1 (cor_timed_dense.tm R Q M Ω e.1)
  have hGD : (linkGraph Q).IsSubgraph D := Paper.Lib.IsLinkage.linkGraph_isSubgraph h_psub hmin.2.1
  refine ⟨(hiii V D (linkGraph Q) R _ hGD hmin.1 hcut.1 hcut).2.1 hX, ?_⟩
  obtain ⟨A, hA, heA⟩ := Paper.Lib.mem_linkGraph_arcs.1 he
  exact Paper.Lib.mem_linkVerts_of_mem hA (List.mem_toFinset.1 ((listGraph A).arcs_sub e heA).2)

end Paper.Proofs
