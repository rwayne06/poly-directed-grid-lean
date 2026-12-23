import Paper.Checks.DensitySteps

/-!
# Checks for Section 6 (`sec:density`): an instance of the first case of the proof of `thm:density`

The grid of `Paper.Checks.DensityGrid` with the transposed time `t(i,j) = j` (the column index): the
time increases along the rows and is constant on the columns, `Π({j})` consists of the `r` pairs of
the column `j`, and the slots are `J_k = ((k-1)N, kN]` with `N = νh` columns each. In the forward
covering every slot covers all rows (each column meets every row), so `f_i = 1` and
`∑_i f_i = K ≥ 5L`: the first case of the proof occurs (`sum_f_ge`), and this witnesses the
hypotheses of the first branch of `thm_density.sigma_ge`. Together with `Paper.Checks.DensitySteps`
(where `∑_i f_i < 5L`), both cases of the proof occur.
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib Paper.Checks.DensityAux Paper.Checks.DensityGrid
  Paper.Checks.DensitySteps

namespace DensityForward

/-- The transposed time: the column index. -/
def tmC (v : ℕ × ℕ) : ℤ := v.2

/-- The data of the proof of `thm:density` on the `r × h` grid with the time `tmC` and `K` slots of
`N` columns. -/
def SgC (r h N K : ℕ) : thm_density.Setup (ℕ × ℕ) where
  w0 := 1
  L := 3
  δ := 1
  ξ := 0
  D := gridD r h
  T := rows r h
  C := cols r h
  t := tmC
  Kn := K
  τ := τg N
  X := fun _ => ∅

variable {r h N K : ℕ}

theorem nondec_rowsC : ∀ R ∈ rows r h, NondecAlong tmC R := by
  intro R hR x y hxy
  obtain ⟨i, -, rfl⟩ := mem_rows.1 hR
  have := precedes_row hxy
  simp only [tmC]; omega

theorem nondec_colsC : ∀ Q ∈ cols r h, NondecAlong tmC Q := by
  intro Q hQ x y hxy
  obtain ⟨j, -, rfl⟩ := mem_cols.1 hQ
  have hx := (mem_col.1 (Precedes.mem_left hxy)).2
  have hy := (mem_col.1 (Precedes.mem_right hxy)).2
  simp [tmC, hx, hy]

open Classical in
theorem hitPairs_eqC (J : Set ℤ) :
    hitPairs (rows r h) (cols r h) tmC J =
      rows r h ×ˢ ((Finset.range h).filter (fun j : ℕ => (j : ℤ) ∈ J)).image (col r) := by
  ext ⟨R, Q⟩
  simp only [hitPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hR, hQ⟩, v, hvR, hvQ, hvJ⟩
    obtain ⟨i, hi, rfl⟩ := mem_rows.1 hR
    obtain ⟨j, hj, rfl⟩ := mem_cols.1 hQ
    have hv := (mem_row_col hi hj).1 ⟨hvR, hvQ⟩
    subst hv
    exact ⟨hR, ⟨j, ⟨hj, hvJ⟩, rfl⟩⟩
  · rintro ⟨hR, ⟨j, ⟨hj, hjJ⟩, rfl⟩⟩
    obtain ⟨i, hi, rfl⟩ := mem_rows.1 hR
    exact ⟨⟨hR, mem_cols.2 ⟨j, hj, rfl⟩⟩, (i, j), ((mem_row_col hi hj).2 rfl).1,
      ((mem_row_col hi hj).2 rfl).2, hjJ⟩

theorem card_hitPairsC (hr : 1 ≤ r) (hh : 1 ≤ h) (J : Set ℤ) :
    (hitPairs (rows r h) (cols r h) tmC J).card = r * cnt h J := by
  classical
  rw [hitPairs_eqC, Finset.card_product, Finset.card_image_of_injective _ (col_injective hr),
    card_rows hh, cnt]

theorem e_eqC (hr : 1 ≤ r) (hh : 1 ≤ h) (J : Set ℤ) :
    thm_density.e (rows r h) (cols r h) tmC J = (cnt h J : ℝ) / h := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  rw [thm_density.e, card_hitPairsC hr hh, card_rows hh, card_cols hr]
  push_cast
  rw [mul_div_mul_left _ _ hr']

/-- Size hypotheses: `νh = N`, `KN ≤ h`. -/
structure SizesC (r h N K : ℕ) : Prop where
  hr : 1 ≤ r
  hh : 1 ≤ h
  hN : 1 ≤ N
  hK : 1 ≤ K
  hKN : K * N ≤ h
  hνh : densNu 1 3 1 * h = N

theorem nu_le_e_iffC (hs : SizesC r h N K) (J : Set ℤ) :
    densNu 1 3 1 ≤ thm_density.e (rows r h) (cols r h) tmC J ↔ N ≤ cnt h J := by
  have hh : (0 : ℝ) < h := by exact_mod_cast hs.hh
  rw [e_eqC hs.hr hs.hh, le_div_iff₀ hh, hs.hνh]
  exact_mod_cast Iff.rfl

theorem isSlotSeqC (hs : SizesC r h N K) :
    thm_density.IsSlotSeq (rows r h) (cols r h) tmC (densNu 1 3 1) K (τg N) := by
  refine ⟨fun v _ => ?_, fun i hi hiK => ⟨?_, fun τ' hτ' => ?_⟩⟩
  · simp only [τg, tmC]; omega
  · rw [nu_le_e_iffC hs]
    unfold τg
    rw [cnt_slot hi (le_trans (Nat.mul_le_mul_right _ hiK) hs.hKN)]
  · rw [nu_le_e_iffC hs] at hτ'
    by_contra hlt
    push Not at hlt
    unfold τg at hτ' hlt
    exact absurd hτ' (not_le.2 (cnt_slot_lt hi hs.hN hlt))

theorem validC (hs : SizesC r h N K) (hD : DensityHyp 1 3 1 0 (gridD r h) (rows r h) (cols r h) tm)
    (hKK : (K : ℝ) = densK 1 3 1) : (SgC r h N K).Valid where
  hyp :=
    { hw0 := le_rfl, hL := le_rfl, hδ := isDensDelta_one, hξ := le_rfl, hT := hD.hT, hC := hD.hC
      G1 := nondec_rowsC
      G2 := by
        intro i
        show ((hitPairs (rows r h) (cols r h) tmC {i}).card : ℝ) ≤
          densNu 1 3 1 * ((rows r h).card : ℝ) * ((cols r h).card : ℝ)
        rw [card_hitPairsC hs.hr hs.hh, card_rows hs.hh, card_cols hs.hr]
        have h1 : r * cnt h {i} ≤ r * N :=
          Nat.mul_le_mul_left _ (le_trans (cnt_singleton_le i) hs.hN)
        have h2 : densNu 1 3 1 * (r : ℝ) * h = r * N := by rw [← hs.hνh]; ring
        rw [h2]
        exact_mod_cast h1
      G3 := Or.inl nondec_colsC
      G4 := hD.G4
      G5 := hD.G5 }
  hK := hKK
  slots := isSlotSeqC hs
  hX := Or.inl nondec_colsC

/-! ### The forward covering covers all rows in every slot -/

theorem firstC : (SgC r h N K).first := nondec_colsC

theorem orderC (fwd : Bool) (k : ℕ) : (SgC r h N K).order fwd k = k := by
  unfold thm_density.Setup.order
  rw [ite_eq_right (by simp [firstC])]

theorem VrC : (SgC r h N K).Vr = cols r h := by
  unfold thm_density.Setup.Vr; rw [ite_eq_left firstC]; rfl

theorem cross_trueC : (SgC r h N K).cross true = cols r h :=
  (ite_eq_left rfl : (SgC r h N K).cross true = (SgC r h N K).Vr).trans VrC

/-- The crossers of the window `k` in the forward orientation: the columns of the slot `J_k`. -/
theorem mem_Q_trueC (hr : 1 ≤ r) {k : ℕ} {q : List (ℕ × ℕ)} :
    q ∈ (SgC r h N K).Q true k ↔
      ∃ j < h, (j : ℤ) ∈ Set.Ioc (τg N (k - 1)) (τg N k) ∧ q = col r j := by
  unfold thm_density.Setup.Q
  rw [Finset.mem_filter, Finset.mem_image, cross_trueC]
  have hpart : ∀ j, (SgC r h N K).part (col r j) k =
      if (j : ℤ) ∈ Set.Ioc (τg N (k - 1)) (τg N k) then col r j else [] := by
    intro j
    unfold thm_density.Setup.part
    split_ifs with hjJ
    · rw [List.filter_eq_self]
      intro v hv
      rw [mem_col] at hv
      simp only [decide_eq_true_eq]
      show τg N (k - 1) < tmC v ∧ tmC v ≤ τg N k
      simpa [tmC, hv.2] using hjJ
    · rw [List.filter_eq_nil_iff]
      intro v hv
      rw [mem_col] at hv
      simp only [decide_eq_true_eq]
      show ¬ (τg N (k - 1) < tmC v ∧ tmC v ≤ τg N k)
      simpa [tmC, hv.2] using hjJ
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, hne⟩
    obtain ⟨j, hj, rfl⟩ := mem_cols.1 hb
    rw [hpart] at hne ⊢
    split_ifs at hne ⊢ with hjJ
    · exact ⟨j, hj, hjJ, rfl⟩
    · exact absurd rfl hne
  · rintro ⟨j, hj, hjJ, rfl⟩
    exact ⟨⟨col r j, mem_cols.2 ⟨j, hj, rfl⟩, by rw [hpart, ite_eq_left hjJ]⟩, col_ne_nil hr j⟩

/-- The first column of the slot `J_k`. -/
theorem firstCol_mem_Q (hs : SizesC r h N K) {k : ℕ} (hk : k ∈ Finset.Icc 1 K) :
    col r ((k - 1) * N) ∈ (SgC r h N K).Q true k := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
  have hkh : k * N ≤ h := le_trans (Nat.mul_le_mul_right _ hk2) hs.hKN
  refine (mem_Q_trueC hs.hr).2 ⟨(k - 1) * N, ?_, ?_, rfl⟩
  · have : (k - 1) * N < k * N := Nat.mul_lt_mul_of_pos_right (by omega) hs.hN
    omega
  · unfold τg
    have h1 : (((k - 1) * N : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) * N := by push_cast; ring
    have h2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [h1, h2]
    constructor
    · omega
    · have : (1 : ℤ) ≤ N := by exact_mod_cast hs.hN
      nlinarith

theorem metLines_rows {j : ℕ} (hj : j < h) :
    WindowedWeb.metLines (rows r h) (col r j) = rows r h := by
  unfold WindowedWeb.metLines
  rw [Finset.filter_true_of_mem]
  intro R hR
  obtain ⟨i, hi, rfl⟩ := mem_rows.1 hR
  exact ⟨(i, j), mem_col.2 ⟨hi, rfl⟩, mem_row.2 ⟨rfl, hj⟩⟩

theorem rows_sub_Rfwd (hs : SizesC r h N K) (ord : ℕ → List (List (ℕ × ℕ)))
    (hord : (SgC r h N K).IsEnum true false ord) (i : ℕ) (hi : i ∈ Finset.Icc 1 K) :
    rows r h ⊆ (SgC r h N K).Rfwd ord i := by
  have hQ : (ord i).toFinset = (SgC r h N K).Q true i := by
    rw [(hord i hi).2]
    show (SgC r h N K).Q true ((SgC r h N K).order true ((SgC r h N K).order true i)) = _
    rw [orderC, orderC]
  obtain ⟨q, rest, hqr⟩ : ∃ q rest, ord i = q :: rest := by
    cases hc : ord i with
    | nil =>
      have := firstCol_mem_Q hs hi
      rw [← hQ, hc] at this; simp at this
    | cons q rest => exact ⟨q, rest, rfl⟩
  have hqQ : q ∈ (SgC r h N K).Q true i := by rw [← hQ, hqr]; simp
  obtain ⟨j, hj, -, rfl⟩ := (mem_Q_trueC hs.hr).1 hqQ
  unfold thm_density.Setup.Rfwd thm_density.Setup.cover
  rw [hqr]
  have hw : ((SgC r h N K).webOf true false) = (SgC r h N K).web true := rfl
  rw [hw, orderC]
  have hQw : col r j ∈ ((SgC r h N K).web true).Q i := by
    show col r j ∈ (SgC r h N K).Q true ((SgC r h N K).order true i)
    rw [orderC]; exact hqQ
  have hpr : ((SgC r h N K).web true).pruned 1 i (SgC r h N K).T (col r j) = rows r h := by
    rw [pruned_one _ _ _ _ hQw]; exact metLines_rows hj
  have := greedyCover_first ((SgC r h N K).ν * (SgC r h N K).r / 16)
    (((SgC r h N K).web true).pruned 1 i (SgC r h N K).T) (col r j) rest (by
      rw [hpr]
      have hν : (SgC r h N K).ν = densNu 1 3 1 := rfl
      have hrr : (SgC r h N K).r = r := by
        show ((rows r h).card : ℝ) = r; rw [card_rows hs.hh]
      rw [hν, hrr, densNu_v, card_rows hs.hh]
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith)
  rw [hpr] at this
  exact this

/-- In the transposed instance, `∑_i f_i ≥ K ≥ 5L`: the first case of the proof occurs. -/
theorem sum_f_ge (hs : SizesC r h N K) (hK15 : 15 ≤ K) (ord : ℕ → List (List (ℕ × ℕ)))
    (hord : (SgC r h N K).IsEnum true false ord) :
    5 * ((SgC r h N K).L : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 (SgC r h N K).Kn, (SgC r h N K).f ((SgC r h N K).Rfwd ord) i := by
  have hrr : (SgC r h N K).r = r := by
    show ((rows r h).card : ℝ) = r; rw [card_rows hs.hh]
  have hpos : (0 : ℝ) < r := by exact_mod_cast hs.hr
  have hterm : ∀ i ∈ Finset.Icc 1 (SgC r h N K).Kn,
      (1 : ℝ) ≤ (SgC r h N K).f ((SgC r h N K).Rfwd ord) i := by
    intro i hi
    unfold thm_density.Setup.f
    rw [hrr, le_div_iff₀ hpos, one_mul]
    have := Finset.card_le_card (rows_sub_Rfwd hs ord hord i hi)
    rw [card_rows hs.hh] at this
    exact_mod_cast this
  calc 5 * ((SgC r h N K).L : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (SgC r h N K).Kn, (1 : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc]
        show 5 * ((3 : ℕ) : ℝ) ≤ (K + 1 - 1) • (1 : ℝ)
        rw [Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        have : (15 : ℝ) ≤ K := by exact_mod_cast hK15
        norm_num; linarith
    _ ≤ _ := Finset.sum_le_sum hterm

/-- In the forward covering, `Σ = ∑_i f_i` (definitional). -/
theorem covSum_forward_eq {V : Type} [DecidableEq V] (S : thm_density.Setup V)
    (ord : ℕ → List (List V)) :
    S.covSum true S.T S.r ord = ∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i := rfl

/-- `N = νh = 2^111·3^14` columns per slot for `h = h_M`. -/
def NC0 : ℕ := 2 ^ 111 * 3 ^ 14

attribute [irreducible] NC0

theorem sizesC0 : SizesC r0 h0 NC0 K0 :=
  ⟨r0_pos, h0_pos, Nat.one_le_iff_ne_zero.2 (by unfold NC0; positivity), K0_pos,
    by unfold K0 NC0 h0; norm_num, by rw [densNu_v]; unfold h0 NC0; push_cast; norm_num⟩

end DensityForward

open DensityForward

/-- Hypotheses of the first branch of `thm_density.sigma_ge` (the forward covering is large,
`∑_i f_i ≥ 5L`): the grid with `r = n_*`, `h = h_M` and the transposed time. -/
theorem thm_density_sigma_ge_forward_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (ord : ℕ → List (List (ℕ × ℕ))),
      S.Valid ∧ S.IsEnum true false ord ∧
      5 * (S.L : ℝ) ≤ ∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i := by
  obtain ⟨ord, hord⟩ := exists_isEnum (SgC r0 h0 NC0 K0) true false
  exact ⟨SgC r0 h0 NC0 K0, ord, validC sizesC0 densityHyp0 valid0.hK, hord,
    sum_f_ge sizesC0 K0_ge ord hord⟩

/-- The forward covering of the transposed instance also satisfies the hypotheses of
`thm_density.M_s`, `thm_density.levels_hyp`, `thm_density.path` (the covering of the first case). -/
theorem covering_forward_ge_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (Ycal : Finset (List (ℕ × ℕ))) (y : ℝ)
      (ord : ℕ → List (List (ℕ × ℕ))),
      S.Valid ∧ S.IsCovering fwd Ycal y ord ∧ 5 * (S.L : ℝ) ≤ S.covSum fwd Ycal y ord := by
  obtain ⟨ord, hord⟩ := exists_isEnum (SgC r0 h0 NC0 K0) true false
  refine ⟨SgC r0 h0 NC0 K0, true, (SgC r0 h0 NC0 K0).T, (SgC r0 h0 NC0 K0).r, ord,
    validC sizesC0 densityHyp0 valid0.hK, Or.inl ⟨rfl, rfl, rfl, hord⟩, ?_⟩
  rw [covSum_forward_eq]
  exact sum_f_ge sizesC0 K0_ge ord hord

end Paper.Checks
