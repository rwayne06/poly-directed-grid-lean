import Paper.Checks.DensityGrid
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Checks for Section 6 (`sec:density`): the steps of the proof of `thm:density` with further
hypotheses, on the grid

All lemmas are stated for the data `Sg r h N K` of the `r × h` grid with `K` slots of `N` rows
(`DensityGrid.Sg`), under explicit hypotheses on `r, h, N, K`; they are applied to the instance
`S0 = Sg r0 h0 N0 K0` (`r = n_*`, `h = h_M`, `N = νr`, `K` the parameter `K`) at the end.
* In the second orientation (lines = columns, crossers = rows) every slot has weight at most
  `N/r = ν` on every column, and `KN/r = ε < ρ`, so no column has a break and every column has the
  single range `[1, K]` (`mem_allRanges_false`).
* In the forward covering, the covered set `R_i` of every slot consists of rows of the slot, so
  `f_i ≤ N/r` and `∑_i f_i ≤ KN/r = ε < 5L` (`sum_f_lt`): the second case of the proof occurs.
* Chosen ranges (`IsChosen`) exist (`exists_isChosen`).
* The second covering, with the pieces of `h₁` columns, covers all of them in every slot, so
  `Σ = K ≥ 5L` (`covSum_second`).
* A sequence of states as in the construction before `lem:seqpath` exists in the web of pieces of the
  second orientation (`seqSetting_g`).
* A path of well-linked sets of width `1` with two clusters on the row `0`, entered along the rows and
  missed by the columns, gives the hypotheses of the step (O3).
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib Paper.Checks.DensityAux Paper.Checks.DensityGrid

namespace DensitySteps

/-! ### Generic facts -/

theorem greedyScan_of_sum_lt (ρ : ℝ) (m : ℕ → ℝ) (K : ℕ) (hm : ∀ i ∈ Finset.Icc 1 K, 0 ≤ m i)
    (hsum : ∑ i ∈ Finset.Icc 1 K, m i < ρ) :
    ∀ k ≤ K, thm_density.greedyScan ρ m k = (∑ i ∈ Finset.Icc 1 k, m i, ∅) := by
  intro k
  induction k with
  | zero => intro _; simp [thm_density.greedyScan]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hle : ∑ i ∈ Finset.Icc 1 (k + 1), m i ≤ ∑ i ∈ Finset.Icc 1 K, m i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hk)
        (fun i hi _ => hm i hi)
    have hs : ∑ i ∈ Finset.Icc 1 (k + 1), m i = ∑ i ∈ Finset.Icc 1 k, m i + m (k + 1) :=
      Finset.sum_Icc_succ_top (by omega) _
    rw [thm_density.greedyScan, ih']
    simp only
    rw [ite_eq_right (by rw [← hs]; linarith), hs]

theorem greedyBreaks_eq_empty (ρ : ℝ) (m : ℕ → ℝ) (K : ℕ) (hm : ∀ i ∈ Finset.Icc 1 K, 0 ≤ m i)
    (hsum : ∑ i ∈ Finset.Icc 1 K, m i < ρ) : thm_density.greedyBreaks ρ m K = ∅ := by
  rw [thm_density.greedyBreaks, greedyScan_of_sum_lt ρ m K hm hsum K le_rfl]

theorem runRanges_empty (K : ℕ) (hK : 1 ≤ K) : thm_density.runRanges K ∅ = {(1, K)} := by
  ext ⟨lo, hi⟩
  simp only [thm_density.runRanges, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.notMem_empty, not_false_eq_true, implies_true, or_false,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨-, -, -, h⟩; exact h
  · rintro ⟨rfl, rfl⟩; exact ⟨⟨⟨le_rfl, hK⟩, hK, le_rfl⟩, hK, trivial, rfl, rfl⟩

/-- The covered set of the covering process lies in the union of the sets `Y⁻(q)`. -/
theorem foldl_cover_subset {α β : Type} [DecidableEq α] (θ : ℝ) (Ym : β → Finset α) :
    ∀ (ord : List β) (st : Finset α × List (β × Finset α)) (a : α),
      a ∈ (ord.foldl (thm_density.coverStep θ Ym) st).1 → a ∈ st.1 ∨ ∃ q ∈ ord, a ∈ Ym q
  | [], st, a, h => Or.inl h
  | q :: rest, st, a, h => by
    rw [List.foldl_cons] at h
    rcases foldl_cover_subset θ Ym rest _ a h with h' | ⟨q', hq', ha⟩
    · unfold thm_density.coverStep at h'
      split_ifs at h' with hθ
      · rcases Finset.mem_union.1 h' with h'' | h''
        · exact Or.inl h''
        · exact Or.inr ⟨q, List.mem_cons_self .., (Finset.mem_sdiff.1 h'').1⟩
      · exact Or.inl h'
    · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', ha⟩

theorem greedyCover_subset {α β : Type} [DecidableEq α] (θ : ℝ) (Ym : β → Finset α)
    (ord : List β) (a : α) (h : a ∈ (thm_density.greedyCover θ Ym ord).1) : ∃ q ∈ ord, a ∈ Ym q := by
  rcases foldl_cover_subset θ Ym ord (∅, []) a h with h' | h'
  · simp at h'
  · exact h'

/-- The covered set only grows. -/
theorem foldl_cover_mono {α β : Type} [DecidableEq α] (θ : ℝ) (Ym : β → Finset α) :
    ∀ (ord : List β) (st : Finset α × List (β × Finset α)),
      st.1 ⊆ (ord.foldl (thm_density.coverStep θ Ym) st).1
  | [], st => subset_rfl
  | q :: rest, st => by
    rw [List.foldl_cons]
    refine subset_trans ?_ (foldl_cover_mono θ Ym rest _)
    unfold thm_density.coverStep
    split_ifs
    · exact Finset.subset_union_left
    · exact subset_rfl

/-- If the first crosser examined has at least `θ` elements, they are all covered. -/
theorem greedyCover_first {α β : Type} [DecidableEq α] (θ : ℝ) (Ym : β → Finset α) (q : β)
    (rest : List β) (hθ : θ ≤ ((Ym q).card : ℝ)) :
    Ym q ⊆ (thm_density.greedyCover θ Ym (q :: rest)).1 := by
  unfold thm_density.greedyCover
  rw [List.foldl_cons]
  refine subset_trans ?_ (foldl_cover_mono θ Ym rest _)
  unfold thm_density.coverStep
  rw [ite_eq_left (by simpa using hθ)]
  intro a ha; simp [ha]

/-- A set of `k` elements of largest value exists. -/
theorem exists_top {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    ∀ k ≤ s.card, ∃ t ⊆ s, t.card = k ∧ ∀ x ∈ t, ∀ y ∈ s \ t, f y ≤ f x := by
  intro k
  induction k with
  | zero => intro _; exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨t, hts, htc, htop⟩ := ih (by omega)
    have hne : (s \ t).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hts]; omega
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (s \ t) f hne
    refine ⟨insert m t, Finset.insert_subset (Finset.mem_sdiff.1 hm).1 hts, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hm).2, htc]
    · intro x hx y hy
      have hy' : y ∈ s \ t := Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hy).1,
        fun h => (Finset.mem_sdiff.1 hy).2 (Finset.mem_insert_of_mem h)⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hmax y hy'
      · exact htop x hx y hy'


/-! ### The grid data `Sg r h N K`: unfolding lemmas -/

variable {r h N K : ℕ}

theorem first_g : (Sg r h N K).first := nondec_cols

theorem Vr_g : (Sg r h N K).Vr = cols r h := by
  unfold thm_density.Setup.Vr; rw [ite_eq_left first_g]; rfl

theorem order_g (fwd : Bool) (k : ℕ) : (Sg r h N K).order fwd k = k := by
  unfold thm_density.Setup.order
  rw [ite_eq_right (by simp [first_g])]

theorem lines_false_g : (Sg r h N K).lines false = cols r h := Vr_g
theorem cross_false_g : (Sg r h N K).cross false = rows r h := rfl
theorem lines_true_g : (Sg r h N K).lines true = rows r h := rfl
theorem cross_true_g : (Sg r h N K).cross true = cols r h :=
  (ite_eq_left rfl : (Sg r h N K).cross true = (Sg r h N K).Vr).trans Vr_g
theorem r_g (hh : 1 ≤ h) : (Sg r h N K).r = r := by
  show ((rows r h).card : ℝ) = r; rw [card_rows hh]

/-- The slot `J_k` contains `N` rows. -/
theorem cnt_J_g (hKN : K * N ≤ r) (k : ℕ) (hk : k ∈ Finset.Icc 1 K) :
    cnt r (Set.Ioc (τg N (k - 1)) (τg N k)) = N := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
  exact cnt_slot hk1 (le_trans (Nat.mul_le_mul_right _ hk2) hKN)

/-- A set of rows all of whose members have a vertex with time in `J` has at most `cnt J`
elements. -/
theorem card_rows_le_cnt (Z : Finset (List (ℕ × ℕ))) (J : Set ℤ) (hZ : Z ⊆ rows r h)
    (hJ : ∀ R ∈ Z, ∃ v ∈ R, tm v ∈ J) : Z.card ≤ cnt r J := by
  classical
  unfold cnt
  have : Z ⊆ ((Finset.range r).filter (fun i : ℕ => (i : ℤ) ∈ J)).image (row h) := by
    intro R hR
    obtain ⟨i, hi, rfl⟩ := mem_rows.1 (hZ hR)
    obtain ⟨v, hv, hvJ⟩ := hJ _ hR
    rw [mem_row] at hv
    rw [Finset.mem_image]
    refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, ?_⟩, rfl⟩
    simpa [tm, hv.1] using hvJ
  calc Z.card ≤ _ := Finset.card_le_card this
    _ ≤ _ := Finset.card_image_le
    _ = _ := by congr 1

/-! ### (a) The second orientation: no breaks, one range per column -/

theorem weight_false_le (hh : 1 ≤ h) (hKN : K * N ≤ r) (x : List (ℕ × ℕ)) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 K) : (Sg r h N K).weight false x k ≤ (N : ℝ) / r := by
  unfold thm_density.Setup.weight
  have hrB : (Sg r h N K).rB false = (r : ℝ) := r_g hh
  rw [hrB, cross_false_g]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (b := ((cnt r (Set.Ioc (τg N (k - 1)) (τg N k)) : ℕ) : ℝ)) ?_
    (by rw [cnt_J_g hKN k hk])
  exact_mod_cast card_rows_le_cnt (h := h) _ (Set.Ioc (τg N (k - 1)) (τg N k))
    (Finset.filter_subset _ _) (by
      intro R hR
      obtain ⟨-, v, -, hvR, h1, h2⟩ := Finset.mem_filter.1 hR
      exact ⟨v, hvR, h1, h2⟩)

theorem weight_false_nonneg (hh : 1 ≤ h) (x : List (ℕ × ℕ)) (k : ℕ) :
    0 ≤ (Sg r h N K).weight false x k := by
  unfold thm_density.Setup.weight
  have hrB : (Sg r h N K).rB false = (r : ℝ) := r_g hh
  rw [hrB]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Hypothesis on the sizes: the total weight `KN/r` of a column is below `ρ`. -/
def NoBreaks (r N K : ℕ) : Prop := (K : ℝ) * ((N : ℝ) / r) < densRho 1 3

theorem brk_false_g (hh : 1 ≤ h) (hKN : K * N ≤ r) (hρ : NoBreaks r N K) (x : List (ℕ × ℕ)) :
    (Sg r h N K).brk false x = ∅ := by
  refine greedyBreaks_eq_empty _ _ _ (fun k _ => weight_false_nonneg hh x k) ?_
  calc ∑ k ∈ Finset.Icc 1 K, (Sg r h N K).weight false x k
      ≤ ∑ k ∈ Finset.Icc 1 K, (N : ℝ) / r :=
        Finset.sum_le_sum fun k hk => weight_false_le hh hKN x k hk
    _ = K * ((N : ℝ) / r) := by rw [Finset.sum_const, Nat.card_Icc]; simp
    _ < densRho 1 3 := hρ

theorem rangesOf_false_g (hh : 1 ≤ h) (hK : 1 ≤ K) (hKN : K * N ≤ r) (hρ : NoBreaks r N K)
    (x : List (ℕ × ℕ)) : (Sg r h N K).rangesOf false x = {(1, K)} := by
  unfold thm_density.Setup.rangesOf
  rw [brk_false_g hh hKN hρ]
  exact runRanges_empty K hK

theorem mem_allRanges_false (hh : 1 ≤ h) (hK : 1 ≤ K) (hKN : K * N ≤ r) (hρ : NoBreaks r N K)
    {xΛ : List (ℕ × ℕ) × (ℕ × ℕ)} :
    xΛ ∈ (Sg r h N K).allRanges false ↔ xΛ.1 ∈ cols r h ∧ xΛ.2 = (1, K) := by
  unfold thm_density.Setup.allRanges
  rw [lines_false_g]
  simp only [Finset.mem_biUnion, rangesOf_false_g hh hK hKN hρ, Finset.image_singleton,
    Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨hx, rfl⟩
  · rintro ⟨hx, h2⟩; exact ⟨xΛ.1, hx, by rw [← h2]⟩

/-! ### (b) The forward covering: `∑_i f_i < 5L` -/

theorem Rfwd_subset_slot (ord : ℕ → List (List (ℕ × ℕ))) (hord : (Sg r h N K).IsEnum true false ord)
    (i : ℕ) (hi : i ∈ Finset.Icc 1 K) (R : List (ℕ × ℕ)) (hR : R ∈ (Sg r h N K).Rfwd ord i) :
    R ∈ rows r h ∧ ∃ v ∈ R, tm v ∈ Set.Ioc (τg N (i - 1)) (τg N i) := by
  unfold thm_density.Setup.Rfwd thm_density.Setup.cover at hR
  obtain ⟨q, hq, hRq⟩ := greedyCover_subset _ _ _ _ hR
  have hqQ : q ∈ ((Sg r h N K).webOf true false).Q ((Sg r h N K).order true i) := by
    rw [← (hord i hi).2]; exact List.mem_toFinset.2 hq
  have hRm := Finset.filter_subset _ _ hRq
  rw [WindowedWeb.metLines, Finset.mem_filter] at hRm
  obtain ⟨hRT, v, hvq, hvR⟩ := hRm
  refine ⟨hRT, v, hvR, ?_⟩
  have hQ' : ((Sg r h N K).webOf true false).Q ((Sg r h N K).order true i) =
      (Sg r h N K).Q true i := by
    rw [order_g]; rfl
  rw [hQ', thm_density.Setup.Q, Finset.mem_filter, Finset.mem_image] at hqQ
  obtain ⟨⟨b, -, rfl⟩, -⟩ := hqQ
  simp only [thm_density.Setup.part, List.mem_filter, decide_eq_true_eq] at hvq
  exact hvq.2

theorem f_le (hh : 1 ≤ h) (hKN : K * N ≤ r) (ord : ℕ → List (List (ℕ × ℕ)))
    (hord : (Sg r h N K).IsEnum true false ord) (i : ℕ) (hi : i ∈ Finset.Icc 1 K) :
    (Sg r h N K).f ((Sg r h N K).Rfwd ord) i ≤ (N : ℝ) / r := by
  unfold thm_density.Setup.f
  rw [r_g hh]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have := card_rows_le_cnt (h := h) _ _ (fun R hR => (Rfwd_subset_slot ord hord i hi R hR).1)
    (fun R hR => (Rfwd_subset_slot ord hord i hi R hR).2)
  rw [cnt_J_g hKN i hi] at this
  exact_mod_cast this

/-- Hypothesis on the sizes: `KN/r < 5L = 15`. -/
def SmallF (r N K : ℕ) : Prop := (K : ℝ) * ((N : ℝ) / r) < 15

theorem sum_f_lt (hh : 1 ≤ h) (hKN : K * N ≤ r) (hf : SmallF r N K)
    (ord : ℕ → List (List (ℕ × ℕ))) (hord : (Sg r h N K).IsEnum true false ord) :
    ∑ i ∈ Finset.Icc 1 (Sg r h N K).Kn, (Sg r h N K).f ((Sg r h N K).Rfwd ord) i <
      5 * (Sg r h N K).L := by
  calc ∑ i ∈ Finset.Icc 1 (Sg r h N K).Kn, (Sg r h N K).f ((Sg r h N K).Rfwd ord) i
      ≤ ∑ i ∈ Finset.Icc 1 K, (N : ℝ) / r :=
        Finset.sum_le_sum fun i hi => f_le hh hKN ord hord i hi
    _ = K * ((N : ℝ) / r) := by rw [Finset.sum_const, Nat.card_Icc]; simp
    _ < 5 * (Sg r h N K).L := by show _ < 5 * ((3 : ℕ) : ℝ); norm_num; exact hf

/-! ### (c) Chosen ranges -/

theorem card_allRanges_false (hh : 1 ≤ h) (hr : 1 ≤ r) (hK : 1 ≤ K) (hKN : K * N ≤ r)
    (hρ : NoBreaks r N K) : h ≤ ((Sg r h N K).allRanges false).card := by
  have hsub : (cols r h).image (fun x => (x, (1, K))) ⊆ (Sg r h N K).allRanges false := by
    intro xΛ hxΛ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hxΛ
    exact (mem_allRanges_false hh hK hKN hρ).2 ⟨hx, rfl⟩
  calc h = (cols r h).card := (card_cols hr).symm
    _ = ((cols r h).image (fun x => (x, (1, K)))).card :=
        (Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)).symm
    _ ≤ _ := Finset.card_le_card hsub

theorem exists_isChosen (hh : 1 ≤ h) (hr : 1 ≤ r) (hK : 1 ≤ K) (hKN : K * N ≤ r)
    (hρ : NoBreaks r N K) (H : ℕ) (hH : (H : ℝ) = densH1 1 3 1) (hHh : H ≤ h)
    (R : ℕ → Finset (List (ℕ × ℕ))) : ∃ chosen, (Sg r h N K).IsChosen R chosen := by
  obtain ⟨t, hts, htc, htop⟩ := exists_top ((Sg r h N K).allRanges false) ((Sg r h N K).score R) H
    (le_trans hHh (card_allRanges_false hh hr hK hKN hρ))
  exact ⟨t, hts, by rw [htc, hH]; rfl, fun Λ hΛ Λ' hΛ' => htop Λ hΛ Λ' hΛ'⟩

/-! ### The pieces of the columns in the second orientation -/

/-- A natural number is the time of a slot iff it is below `KN`. -/
theorem mem_slots_iff (hN : 1 ≤ N) (n : ℕ) :
    (∃ i ∈ Finset.Icc 1 K, τg N (i - 1) < (n : ℤ) ∧ (n : ℤ) ≤ τg N i) ↔ n < K * N := by
  constructor
  · rintro ⟨i, hi, -, h2⟩
    obtain ⟨-, hi2⟩ := Finset.mem_Icc.1 hi
    unfold τg at h2
    have : (i : ℤ) * N ≤ K * N := by
      exact_mod_cast Nat.mul_le_mul_right _ hi2
    have : (n : ℤ) < (K : ℤ) * N := by omega
    exact_mod_cast this
  · intro hn
    refine ⟨n / N + 1, Finset.mem_Icc.2 ⟨Nat.le_add_left 1 _, ?_⟩, ?_, ?_⟩
    · have : n / N < K := (Nat.div_lt_iff_lt_mul (by omega)).2 hn
      omega
    · unfold τg
      have h1 : (n / N) * N ≤ n := Nat.div_mul_le_self n N
      have h2 : (((n / N + 1 - 1 : ℕ)) : ℤ) * N = (((n / N) * N : ℕ) : ℤ) := by
        rw [Nat.add_sub_cancel]; push_cast; ring
      rw [h2]
      have : (((n / N) * N : ℕ) : ℤ) ≤ n := by exact_mod_cast h1
      omega
    · unfold τg
      have h3 := Nat.div_add_mod n N
      have h4 := Nat.mod_lt n (show N > 0 by omega)
      have h5 : n < (n / N + 1) * N := by nlinarith
      have : (n : ℤ) < (((n / N + 1) * N : ℕ) : ℤ) := by exact_mod_cast h5
      push_cast at this
      omega

/-- The piece of the single range `[1, K]` of the column `j`: the vertices `(i, j)`, `i < KN`. -/
def cpg (r h N K j : ℕ) : List (ℕ × ℕ) := (Sg r h N K).piece (col r j) (1, K)

theorem mem_cp (hN : 1 ≤ N) (hKN : K * N ≤ r) {j : ℕ} {v : ℕ × ℕ} :
    v ∈ cpg r h N K j ↔ v.1 < K * N ∧ v.2 = j := by
  unfold cpg thm_density.Setup.piece
  rw [List.mem_filter, mem_col, decide_eq_true_eq]
  show (v.1 < r ∧ v.2 = j) ∧ (∃ i ∈ Finset.Icc 1 K, τg N (i - 1) < tm v ∧ tm v ≤ τg N i) ↔ _
  simp only [tm]
  rw [mem_slots_iff hN]
  constructor
  · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
  · rintro ⟨h3, h2⟩; exact ⟨⟨by omega, h2⟩, h3⟩

theorem cp_ne_nil (hN : 1 ≤ N) (hK : 1 ≤ K) (hKN : K * N ≤ r) (j : ℕ) : cpg r h N K j ≠ [] := by
  intro hc
  have : ((0, j) : ℕ × ℕ) ∈ cpg r h N K j := (mem_cp hN hKN).2 ⟨Nat.mul_pos hK hN, rfl⟩
  rw [hc] at this; simp at this

theorem cp_injective (hN : 1 ≤ N) (hK : 1 ≤ K) (hKN : K * N ≤ r) :
    Function.Injective (cpg r h N K) := by
  intro j j' hc
  have : ((0, j) : ℕ × ℕ) ∈ cpg r h N K j' :=
    hc ▸ (mem_cp hN hKN).2 ⟨Nat.mul_pos hK hN, rfl⟩
  exact ((mem_cp hN hKN).1 this).2

theorem cp_mem_pieces (hh : 1 ≤ h) (hN : 1 ≤ N) (hK : 1 ≤ K) (hKN : K * N ≤ r)
    (hρ : NoBreaks r N K) (j : ℕ) (hj : j < h) : cpg r h N K j ∈ (Sg r h N K).pieces false := by
  unfold thm_density.Setup.pieces
  rw [Finset.mem_filter, Finset.mem_image]
  exact ⟨⟨(col r j, (1, K)), (mem_allRanges_false hh hK hKN hρ).2 ⟨mem_cols.2 ⟨j, hj, rfl⟩, rfl⟩,
    rfl⟩, cp_ne_nil hN hK hKN j⟩

/-- On a row, the earlier vertex has the smaller column index. -/
theorem precedes_row {h i : ℕ} {x y : ℕ × ℕ} (hxy : Precedes (row h i) x y) : x.2 < y.2 := by
  obtain ⟨-, a, b, hab, ha, hb⟩ := hxy
  simp only [row, List.getElem?_map] at ha hb
  obtain ⟨a', ha1, rfl⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨b', hb1, rfl⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨_, ha2⟩ := List.getElem?_eq_some_iff.1 ha1
  obtain ⟨_, hb2⟩ := List.getElem?_eq_some_iff.1 hb1
  rw [List.getElem_range] at ha2
  rw [List.getElem_range] at hb2
  subst ha2; subst hb2
  exact hab

theorem getElem_row {h i k : ℕ} (hk : k < (row h i).length) : (row h i)[k] = (i, k) := by
  simp [row]

theorem length_row (h i : ℕ) : (row h i).length = h := by simp [row]

theorem getElem?_row {h i k : ℕ} (hk : k < h) : (row h i)[k]? = some (i, k) := by
  simp [row, hk]

theorem precedes_row_of_lt {h i a b : ℕ} (hab : a < b) (hb : b < h) :
    Precedes (row h i) (i, a) (i, b) :=
  ⟨by simp; omega, a, b, hab, getElem?_row (by omega), getElem?_row hb⟩

/-- The first vertex of the row `i` on the piece of the column `j` is `(i, j)`. -/
theorem firstOn_row_cp (hN : 1 ≤ N) (hKN : K * N ≤ r) {i j : ℕ} (hi : i < K * N) (hj : j < h) :
    WindowedWeb.firstOn (row h i) (cpg r h N K j) = some (i, j) := by
  unfold WindowedWeb.firstOn
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simpa using (mem_cp hN hKN).2 ⟨hi, rfl⟩, j, by rw [length_row]; exact hj,
    getElem_row _, ?_⟩
  intro k hk
  rw [getElem_row]
  have : ¬ ((i, k) ∈ cpg r h N K j) := by
    rw [mem_cp hN hKN]; simp only [not_and]; intro _; omega
  simpa using this

theorem sees_row_cp (hN : 1 ≤ N) (hKN : K * N ≤ r) {i a b : ℕ} (hi : i < K * N) (ha : a < h)
    (hb : b < h) : WindowedWeb.Sees (row h i) (cpg r h N K a) (cpg r h N K b) ↔ a < b := by
  unfold WindowedWeb.Sees
  rw [firstOn_row_cp hN hKN hi ha, firstOn_row_cp hN hKN hi hb]
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
  constructor
  · intro hp; exact precedes_row hp
  · intro hp; exact precedes_row_of_lt hp hb

theorem meets_row_cp (hN : 1 ≤ N) (hKN : K * N ≤ r) {i j : ℕ} (hi : i < K * N) (hj : j < h) :
    WindowedWeb.Meets (row h i) (cpg r h N K j) :=
  ⟨(i, j), mem_row.2 ⟨rfl, hj⟩, (mem_cp hN hKN).2 ⟨hi, rfl⟩⟩

/-- The crossers of the window `k` in the second orientation: the rows of the slot `J_k`. -/
theorem mem_Q_false (hh : 1 ≤ h) {k : ℕ} {q : List (ℕ × ℕ)} :
    q ∈ (Sg r h N K).Q false k ↔
      ∃ i < r, (i : ℤ) ∈ Set.Ioc (τg N (k - 1)) (τg N k) ∧ q = row h i := by
  unfold thm_density.Setup.Q
  rw [Finset.mem_filter, Finset.mem_image, cross_false_g]
  have hpart : ∀ i, (Sg r h N K).part (row h i) k =
      if (i : ℤ) ∈ Set.Ioc (τg N (k - 1)) (τg N k) then row h i else [] := by
    intro i
    unfold thm_density.Setup.part
    split_ifs with hiJ
    · rw [List.filter_eq_self]
      intro v hv
      rw [mem_row] at hv
      simp only [decide_eq_true_eq]
      show τg N (k - 1) < tm v ∧ tm v ≤ τg N k
      simpa [tm, hv.1] using hiJ
    · rw [List.filter_eq_nil_iff]
      intro v hv
      rw [mem_row] at hv
      simp only [decide_eq_true_eq]
      show ¬ (τg N (k - 1) < tm v ∧ tm v ≤ τg N k)
      simpa [tm, hv.1] using hiJ
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, hne⟩
    obtain ⟨i, hi, rfl⟩ := mem_rows.1 hb
    rw [hpart] at hne ⊢
    split_ifs at hne ⊢ with hiJ
    · exact ⟨i, hi, hiJ, rfl⟩
    · exact absurd rfl hne
  · rintro ⟨i, hi, hiJ, rfl⟩
    exact ⟨⟨row h i, mem_rows.2 ⟨i, hi, rfl⟩, by rw [hpart, ite_eq_left hiJ]⟩, row_ne_nil hh i⟩

/-- The first row of the slot `J_k`. -/
theorem firstRow_mem_Q (hh : 1 ≤ h) (hN : 1 ≤ N) (hKN : K * N ≤ r) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 K) : row h ((k - 1) * N) ∈ (Sg r h N K).Q false k := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
  have hkr : k * N ≤ r := le_trans (Nat.mul_le_mul_right _ hk2) hKN
  refine (mem_Q_false hh).2 ⟨(k - 1) * N, ?_, ?_, rfl⟩
  · have : (k - 1) * N < k * N := Nat.mul_lt_mul_of_pos_right (by omega) hN
    omega
  · unfold τg
    have h1 : (((k - 1) * N : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) * N := by push_cast; ring
    have h2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [h1, h2]
    constructor
    · omega
    · have : (1 : ℤ) ≤ N := by exact_mod_cast hN
      nlinarith

/-- A crosser of a slot `J_k` (`k ≤ K`) is a row below `KN`. -/
theorem Q_false_row (hh : 1 ≤ h) (hN : 1 ≤ N) {k : ℕ} (hk : k ∈ Finset.Icc 1 K)
    {q : List (ℕ × ℕ)} (hq : q ∈ (Sg r h N K).Q false k) : ∃ i < K * N, q = row h i := by
  obtain ⟨i, -, hiJ, rfl⟩ := (mem_Q_false hh).1 hq
  exact ⟨i, (mem_slots_iff hN i).1 ⟨k, hk, hiJ.1, hiJ.2⟩, rfl⟩

/-- For `w₀ = 1`, pruning removes nothing from the lines met by a crosser of the window. -/
theorem pruned_one {V : Type} [DecidableEq V] (W : WindowedWeb V) (k : ℕ) (Ycal : Finset (List V))
    (q : List V) (hq : q ∈ W.Q k) : W.pruned 1 k Ycal q = WindowedWeb.metLines Ycal q := by
  unfold WindowedWeb.pruned
  rw [Finset.filter_true_of_mem]
  rintro a - ⟨π, hπ, -, hsees⟩
  rw [WindowedWeb.rarePairs, Finset.mem_filter] at hπ
  have : 1 ≤ W.seenBy k π.1 π.2 :=
    Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨hq, hsees⟩⟩
  omega

/-! ### (d) The second covering covers all chosen pieces in every slot -/

/-- The ranges `[1, K]` of the first `H` columns. -/
def chosenG (r K H : ℕ) : Finset (List (ℕ × ℕ) × (ℕ × ℕ)) :=
  (Finset.range H).image (fun j => (col r j, (1, K)))

theorem chosenG_sub (hh : 1 ≤ h) (hK : 1 ≤ K) (hKN : K * N ≤ r) (hρ : NoBreaks r N K) {H : ℕ}
    (hH : H ≤ h) : chosenG r K H ⊆ (Sg r h N K).allRanges false := by
  intro xΛ hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
  exact (mem_allRanges_false hh hK hKN hρ).2
    ⟨mem_cols.2 ⟨j, lt_of_lt_of_le (Finset.mem_range.1 hj) hH, rfl⟩, rfl⟩

theorem card_chosenG (hr : 1 ≤ r) (H : ℕ) : (chosenG r K H).card = H := by
  rw [chosenG, Finset.card_image_of_injective _ (fun a b hab => col_injective hr
    (by simpa using hab)), Finset.card_range]

theorem chosenPieces_G (hN : 1 ≤ N) (hK : 1 ≤ K) (hKN : K * N ≤ r) (H : ℕ) :
    (Sg r h N K).chosenPieces (chosenG r K H) = (Finset.range H).image (cpg r h N K) := by
  unfold thm_density.Setup.chosenPieces chosenG
  rw [Finset.image_image, Finset.filter_true_of_mem]
  · rfl
  · intro z hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
    exact cp_ne_nil hN hK hKN j

theorem card_chosenPieces_G (hN : 1 ≤ N) (hK : 1 ≤ K) (hKN : K * N ≤ r) (H : ℕ) :
    ((Sg r h N K).chosenPieces (chosenG r K H)).card = H := by
  rw [chosenPieces_G hN hK hKN, Finset.card_image_of_injective _ (cp_injective hN hK hKN),
    Finset.card_range]

theorem metLines_chosen (hN : 1 ≤ N) (hK : 1 ≤ K) (hKN : K * N ≤ r) {H : ℕ} (hH : H ≤ h)
    {i : ℕ} (hi : i < K * N) :
    WindowedWeb.metLines ((Sg r h N K).chosenPieces (chosenG r K H)) (row h i) =
      (Sg r h N K).chosenPieces (chosenG r K H) := by
  unfold WindowedWeb.metLines
  rw [Finset.filter_true_of_mem]
  intro z hz
  rw [chosenPieces_G hN hK hKN, Finset.mem_image] at hz
  obtain ⟨j, hj, rfl⟩ := hz
  exact meets_row_cp hN hKN hi (lt_of_lt_of_le (Finset.mem_range.1 hj) hH)

theorem pieceWeb_Q_false (k : ℕ) : ((Sg r h N K).pieceWeb false).Q k = (Sg r h N K).Q false k := by
  show (Sg r h N K).Q false ((Sg r h N K).order false k) = _
  rw [order_g]

theorem cover_second (hh : 1 ≤ h) (hN : 1 ≤ N) (hK : 1 ≤ K) (hKN : K * N ≤ r) {H : ℕ}
    (hH : H ≤ h) (hθ : densNu 1 3 1 * densH1 1 3 1 / 16 ≤ H)
    (ord : ℕ → List (List (ℕ × ℕ))) (hord : (Sg r h N K).IsEnum false true ord)
    (i : ℕ) (hi : i ∈ Finset.Icc 1 K) :
    (Sg r h N K).chosenPieces (chosenG r K H) ⊆
      ((Sg r h N K).cover false true ((Sg r h N K).chosenPieces (chosenG r K H))
        (Sg r h N K).h1 i (ord i)).1 := by
  have hQ : (ord i).toFinset = (Sg r h N K).Q false i := by
    rw [(hord i hi).2]
    show ((Sg r h N K).pieceWeb false).Q ((Sg r h N K).order false i) = _
    rw [order_g, pieceWeb_Q_false]
  obtain ⟨q, rest, hqr⟩ : ∃ q rest, ord i = q :: rest := by
    cases hc : ord i with
    | nil =>
      have := firstRow_mem_Q hh hN hKN hi
      rw [← hQ, hc] at this; simp at this
    | cons q rest => exact ⟨q, rest, rfl⟩
  have hqQ : q ∈ (Sg r h N K).Q false i := by rw [← hQ, hqr]; simp
  obtain ⟨i', hi', rfl⟩ := Q_false_row hh hN hi hqQ
  unfold thm_density.Setup.cover
  rw [hqr]
  have hw : (Sg r h N K).webOf false true = (Sg r h N K).pieceWeb false := rfl
  have ho : (Sg r h N K).order false i = i := order_g false i
  rw [hw, ho]
  have hpr : ((Sg r h N K).pieceWeb false).pruned 1 i ((Sg r h N K).chosenPieces (chosenG r K H))
      (row h i') = (Sg r h N K).chosenPieces (chosenG r K H) := by
    rw [pruned_one _ _ _ _ (by rw [pieceWeb_Q_false]; exact hqQ),
      metLines_chosen hN hK hKN hH hi']
  have := greedyCover_first ((Sg r h N K).ν * (Sg r h N K).h1 / 16)
    (((Sg r h N K).pieceWeb false).pruned 1 i ((Sg r h N K).chosenPieces (chosenG r K H)))
    (row h i') rest (by rw [hpr, card_chosenPieces_G hN hK hKN]; exact hθ)
  rw [hpr] at this
  exact this

theorem covSum_second (hh : 1 ≤ h) (hN : 1 ≤ N) (hK : 1 ≤ K) (hKN : K * N ≤ r) {H : ℕ}
    (hH : H ≤ h) (hθ : densNu 1 3 1 * densH1 1 3 1 / 16 ≤ H) (hHh1 : (H : ℝ) = densH1 1 3 1)
    (hK15 : 15 ≤ K) (ord : ℕ → List (List (ℕ × ℕ))) (hord : (Sg r h N K).IsEnum false true ord) :
    5 * ((Sg r h N K).L : ℝ) ≤
      (Sg r h N K).covSum false ((Sg r h N K).chosenPieces (chosenG r K H)) (Sg r h N K).h1 ord := by
  unfold thm_density.Setup.covSum
  have hpos : (0 : ℝ) < (Sg r h N K).h1 := by
    show (0 : ℝ) < densH1 1 3 1; rw [densH1_v]; positivity
  have hterm : ∀ i ∈ Finset.Icc 1 (Sg r h N K).Kn,
      (1 : ℝ) ≤ (((Sg r h N K).cover false (!false) ((Sg r h N K).chosenPieces (chosenG r K H))
        (Sg r h N K).h1 i (ord i)).1.card : ℝ) / (Sg r h N K).h1 := by
    intro i hi
    rw [le_div_iff₀ hpos, one_mul]
    have := Finset.card_le_card (cover_second hh hN hK hKN hH hθ ord hord i hi)
    rw [card_chosenPieces_G hN hK hKN] at this
    show densH1 1 3 1 ≤ _
    rw [← hHh1]
    exact_mod_cast this
  calc 5 * ((Sg r h N K).L : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (Sg r h N K).Kn, (1 : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc]
        show 5 * ((3 : ℕ) : ℝ) ≤ (K + 1 - 1) • (1 : ℝ)
        rw [Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        have : (15 : ℝ) ≤ K := by exact_mod_cast hK15
        norm_num; linarith
    _ ≤ _ := Finset.sum_le_sum hterm

theorem isCovering_second (hr : 1 ≤ r) (hh : 1 ≤ h) (hK : 1 ≤ K) (hKN : K * N ≤ r)
    (hρ : NoBreaks r N K) {H : ℕ} (hH : H ≤ h) (hHh1 : (H : ℝ) = densH1 1 3 1)
    (ord : ℕ → List (List (ℕ × ℕ))) (hord : (Sg r h N K).IsEnum false true ord) :
    (Sg r h N K).IsCovering false ((Sg r h N K).chosenPieces (chosenG r K H)) (Sg r h N K).h1 ord :=
  Or.inr ⟨rfl, rfl, ⟨chosenG r K H, chosenG_sub hh hK hKN hρ hH,
    by rw [card_chosenG hr, hHh1]; rfl, rfl⟩, hord⟩

/-! ### (e) A sequence of states in the web of pieces of the second orientation -/

/-- The pieces of the columns `0, 1, 2`. -/
def Y3 (r h N K : ℕ) : Finset (List (ℕ × ℕ)) := (Finset.range 3).image (cpg r h N K)

/-- The chain of the window `m + 1`: the first row of the slot, and the pieces of the columns
`0, 1, 2`. -/
def chainG (r h N K m : ℕ) : WebChain (ℕ × ℕ) := ⟨m + 1, row h (m * N), Y3 r h N K⟩

/-- The states `(c_m, m)`, `0 ≤ m ≤ 3`. -/
def stG (r h N K m : ℕ) : WebState (ℕ × ℕ) := ⟨chainG r h N K m, m⟩

/-- The sets `U_i = {piece of column i-1}`. -/
def UG (r h N K i : ℕ) : Finset (List (ℕ × ℕ)) := {cpg r h N K (i - 1)}

/-- The chains of the sequence. -/
def ChG (r h N K : ℕ) : Finset (WebChain (ℕ × ℕ)) :=
  (Finset.range 4).image (chainG r h N K)

/-- Size hypotheses for the sequence: at least `3` columns, at least `4` slots. -/
structure SeqSizes (r h N K : ℕ) : Prop where
  hr : 1 ≤ r
  h3 : 3 ≤ h
  hN : 1 ≤ N
  K4 : 4 ≤ K
  hKN : K * N ≤ r
  hρ : NoBreaks r N K

theorem rank_chainG (hs : SeqSizes r h N K) {m j : ℕ} (hm : m < K) (hj : j < 3) :
    (chainG r h N K m).rank (cpg r h N K j) = j := by
  have hmN : m * N < K * N := Nat.mul_lt_mul_of_pos_right hm hs.hN
  have h3 := hs.h3
  have hinj := cp_injective (h := h) hs.hN (by have := hs.K4; omega) hs.hKN
  unfold WebChain.rank
  have : (chainG r h N K m).Y.filter (fun b => WindowedWeb.Sees (chainG r h N K m).q b
      (cpg r h N K j)) = (Finset.range j).image (cpg r h N K) := by
    ext b
    show b ∈ (Y3 r h N K).filter (fun b => WindowedWeb.Sees (row h (m * N)) b (cpg r h N K j)) ↔
      b ∈ (Finset.range j).image (cpg r h N K)
    rw [Finset.mem_filter, Y3, Finset.mem_image, Finset.mem_image]
    simp only [Finset.mem_range]
    constructor
    · rintro ⟨⟨b', hb', rfl⟩, hs'⟩
      exact ⟨b', (sees_row_cp hs.hN hs.hKN hmN (by omega) (by omega)).1 hs', rfl⟩
    · rintro ⟨b', hb', rfl⟩
      exact ⟨⟨b', by omega, rfl⟩, (sees_row_cp hs.hN hs.hKN hmN (by omega) (by omega)).2 hb'⟩
  rw [this, Finset.card_image_of_injective _ hinj, Finset.card_range]

theorem low_chainG (hs : SeqSizes r h N K) {m x : ℕ} (hm : m < K) (hx : x ≤ 3) :
    (chainG r h N K m).low x = (Finset.range x).image (cpg r h N K) := by
  unfold WebChain.low
  have hY : (chainG r h N K m).Y = (Finset.range 3).image (cpg r h N K) := rfl
  rw [hY, Finset.filter_image]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, hr⟩; rwa [rank_chainG hs hm hj] at hr
  · intro hj; exact ⟨by omega, by rw [rank_chainG hs hm (by omega)]; exact hj⟩

theorem up_chainG (hs : SeqSizes r h N K) {m x : ℕ} (hm : m < K) (hx : x ≤ 3) :
    (chainG r h N K m).up x = (Finset.Ico x 3).image (cpg r h N K) := by
  unfold WebChain.up
  rw [low_chainG hs hm hx]
  have hY : (chainG r h N K m).Y = (Finset.range 3).image (cpg r h N K) := rfl
  rw [hY, ← Finset.image_sdiff _ _ (cp_injective hs.hN (by have := hs.K4; omega) hs.hKN)]
  congr 1
  ext j; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]; omega

theorem isChain_chainG (hs : SeqSizes r h N K) {m : ℕ} (hm : m < 4) :
    ((Sg r h N K).pieceWeb false).IsChain 1 (chainG r h N K m) := by
  have hK := hs.K4
  have h3 := hs.h3
  have hh : 1 ≤ h := by omega
  have hmK : m + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hq : row h (m * N) ∈ ((Sg r h N K).pieceWeb false).Q (m + 1) := by
    rw [pieceWeb_Q_false]
    have := firstRow_mem_Q hh hs.hN hs.hKN hmK
    simpa using this
  have hmN : m * N < K * N := Nat.mul_lt_mul_of_pos_right (by omega) hs.hN
  refine ⟨hmK, hq, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
    exact cp_mem_pieces hh hs.hN (by omega) hs.hKN hs.hρ j
      (by have := Finset.mem_range.1 hj; omega)
  · intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
    exact meets_row_cp hs.hN hs.hKN hmN (by have := Finset.mem_range.1 hj; omega)
  · intro a _ b _ hab
    exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hq, hab⟩⟩

theorem legal_stG (hs : SeqSizes r h N K) {m : ℕ} (hm : m < 3) :
    WebState.Legal 1 (stG r h N K m) (stG r h N K (m + 1)) := by
  have hK := hs.K4
  refine ⟨by simp [stG, chainG], ?_⟩
  show 1 ≤ ((chainG r h N K m).up m ∩ (chainG r h N K (m + 1)).low (m + 1)).card
  rw [up_chainG hs (by omega) (by omega), low_chainG hs (by omega) (by omega)]
  apply Finset.card_pos.2
  refine ⟨cpg r h N K m, Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨m, ?_, rfl⟩,
    Finset.mem_image.2 ⟨m, ?_, rfl⟩⟩⟩
  · simp only [Finset.mem_Ico]; omega
  · simp only [Finset.mem_range]; omega

theorem seqSetting_g (hs : SeqSizes r h N K) :
    (Sg r h N K).SeqSetting false (ChG r h N K) (stG r h N K) (UG r h N K) := by
  have hK := hs.K4
  have h3 := hs.h3
  have hL : (Sg r h N K).L = 3 := rfl
  have hh : 1 ≤ h := by have := hs.h3; omega
  have hY : ∀ m, (chainG r h N K m).Y = (Finset.range 3).image (cpg r h N K) := fun _ => rfl
  refine ⟨?_, ⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hc
    exact isChain_chainG hs (Finset.mem_range.1 hm)
  · intro c hc z hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hc
    rw [hY] at hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
    have hj' := Finset.mem_range.1 hj
    have hm' := Finset.mem_range.1 hm
    refine ⟨(col r j, (1, K)), (mem_allRanges_false hh (by omega) hs.hKN hs.hρ).2
      ⟨mem_cols.2 ⟨j, by omega, rfl⟩, rfl⟩, rfl, ?_⟩
    rw [order_g]
    simp only [chainG, Finset.mem_Icc]; omega
  · intro c _ c' _ _ xΛ hxΛ xΛ' hxΛ' h1 _ _
    have h2 := ((mem_allRanges_false hh (by omega) hs.hKN hs.hρ).1 hxΛ).2
    have h3 := ((mem_allRanges_false hh (by omega) hs.hKN hs.hρ).1 hxΛ').2
    rw [h1, h2, h3]
  · intro st hst
    rw [hL] at hst
    simp only [List.mem_map, List.mem_range] at hst
    obtain ⟨m, hm, rfl⟩ := hst
    refine ⟨isChain_chainG hs hm, ?_⟩
    show m ≤ (chainG r h N K m).Y.card
    rw [hY, Finset.card_image_of_injective _ (cp_injective hs.hN (by omega) hs.hKN),
      Finset.card_range]
    omega
  · rw [hL]
    show [stG r h N K 0, stG r h N K 1, stG r h N K 2, stG r h N K 3].IsChain (WebState.Legal 1)
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨legal_stG hs (by norm_num), legal_stG hs (by norm_num), legal_stG hs (by norm_num)⟩
  · intro i hi
    obtain ⟨hi1, hi3⟩ := Finset.mem_Icc.1 hi
    rw [hL] at hi3
    refine ⟨?_, by simp [UG]; rfl⟩
    intro z hz
    simp only [UG, Finset.mem_singleton] at hz
    subst hz
    have e1 : (stG r h N K (i - 1)).up = (chainG r h N K (i - 1)).up (i - 1) := rfl
    have e2 : (stG r h N K i).low = (chainG r h N K i).low i := rfl
    rw [e1, e2, up_chainG hs (by omega) (by omega), low_chainG hs (by omega) (by omega)]
    refine Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨i - 1, ?_, rfl⟩,
      Finset.mem_image.2 ⟨i - 1, ?_, rfl⟩⟩
    · simp only [Finset.mem_Ico]; omega
    · simp only [Finset.mem_range]; omega
  · intro i hi
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩

/-! ### (f) A path of well-linked sets on the row `0` (hypotheses of (O3)) -/

theorem wellLinked_pair {V : Type} [DecidableEq V] (a b : V) (hab : a ≠ b) :
    WellLinkedTo (listGraph [a, b]) {a} {b} := by
  intro X' hX' Y' hY' hc
  rcases Finset.subset_singleton_iff.1 hX' with rfl | rfl <;>
    rcases Finset.subset_singleton_iff.1 hY' with rfl | rfl
  · exact ⟨∅, isXYLinkage_empty, rfl⟩
  · simp at hc
  · simp at hc
  · refine ⟨{[a, b]}, ⟨isLinkage_singleton (isPath_listGraph_self (by simp) (by simpa using hab)),
      ?_⟩, rfl⟩
    intro Q hQ
    rw [Finset.mem_singleton] at hQ; subst hQ
    exact ⟨⟨a, by simp, rfl⟩, ⟨b, by simp, rfl⟩⟩

/-- Two clusters on the row `0`: `S₁ = ((0,0),(0,1))`, `S₂ = ((0,2),(0,3))`, joined by the arc
`((0,1),(0,2))`. -/
def wlO3 : WLData (ℕ × ℕ) where
  S := fun i => if i = 1 then listGraph [(0, 0), (0, 1)] else listGraph [(0, 2), (0, 3)]
  A := fun i => if i = 1 then {(0, 0)} else {(0, 2)}
  B := fun i => if i = 1 then {(0, 1)} else {(0, 3)}
  P := fun _ => {[(0, 1), (0, 2)]}

theorem part_wlO3 : (wlO3.part 1 2).verts = {(0, 0), (0, 1), (0, 2), (0, 3)} := by decide

theorem prefix_row0 (h4 : 4 ≤ h) : [(0, 0), (0, 1), (0, 2), (0, 3)] <:+: row h 0 := by
  have : row h 0 = row 4 0 ++ (List.range (h - 4)).map (fun j => (0, 4 + j)) := by
    unfold row
    conv_lhs => rw [show h = 4 + (h - 4) by omega, List.range_add]
    simp [List.map_append, List.map_map, Function.comp_def]
  rw [this]
  exact (List.prefix_append _ _).isInfix

theorem sub_row0 (h4 : 4 ≤ h) {l : List (ℕ × ℕ)} (hl : l <:+: [(0, 0), (0, 1), (0, 2), (0, 3)]) :
    (listGraph l).IsSubgraph (listGraph (row h 0)) :=
  listGraph_isSubgraph_of_infix (hl.trans (prefix_row0 h4))

theorem row0_sub_grid (hr : 1 ≤ r) : (listGraph (row h 0)).IsSubgraph (gridD r h) :=
  listGraph_isSubgraph_linkGraph (Finset.mem_union_left _ (mem_rows.2 ⟨0, hr, rfl⟩))

theorem isWLPath_wlO3 (hr : 1 ≤ r) (h4 : 4 ≤ h) : IsWLPath (gridD r h) wlO3 1 1 2 := by
  have hS1 : (listGraph [(0, 0), (0, 1)]).IsSubgraph (gridD r h) :=
    IsSubgraph.trans (sub_row0 h4 (by decide)) (row0_sub_grid hr)
  have hS2 : (listGraph [(0, 2), (0, 3)]).IsSubgraph (gridD r h) :=
    IsSubgraph.trans (sub_row0 h4 (by decide)) (row0_sub_grid hr)
  have hP : (listGraph [(0, 1), (0, 2)]).IsSubgraph (gridD r h) :=
    IsSubgraph.trans (sub_row0 h4 (by decide)) (row0_sub_grid hr)
  refine ⟨le_rfl, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi1 hi2
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · exact hS1
    · exact hS2
  · intro i j hi1 hi2 hj1 hj2 hij
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;>
      rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    all_goals first | exact absurd rfl hij | (unfold VDisjoint; decide)
  · intro i hi1 hi2
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · exact ⟨by decide, by decide, by decide, rfl, rfl, wellLinked_pair _ _ (by decide)⟩
    · exact ⟨by decide, by decide, by decide, rfl, rfl, wellLinked_pair _ _ (by decide)⟩
  · intro i j hi1 hi2 hj1 hj2 hij; omega
  · intro i hi1 hi2
    obtain rfl : i = 1 := by omega
    refine ⟨⟨isLinkage_singleton (IsPath.mono hP (isPath_listGraph_self (by simp) (by decide))),
      ?_⟩, rfl, ?_⟩
    · intro Q hQ
      simp only [wlO3, Finset.mem_singleton] at hQ; subst hQ
      exact ⟨⟨(0, 1), by decide, rfl⟩, ⟨(0, 2), by decide, rfl⟩⟩
    · intro Q hQ
      simp only [wlO3, Finset.mem_singleton] at hQ; subst hQ
      refine ⟨by unfold InternallyDisjoint; decide, by unfold InternallyDisjoint; decide,
        fun h' h1 h2 h3 h4 => by omega⟩

theorem isEnteredMissed_wlO3 (hr : 1 ≤ r) (h6 : 6 ≤ h) :
    IsEnteredMissed wlO3 1 1 2 (rows r h) (cols r h) := by
  have hm00 : ((0, 0) : ℕ × ℕ) ∈ row h 0 := mem_row.2 ⟨rfl, by omega⟩
  have hm03 : ((0, 3) : ℕ × ℕ) ∈ row h 0 := mem_row.2 ⟨rfl, by omega⟩
  have hrow0 : row h 0 ∈ rows r h := mem_rows.2 ⟨0, hr, rfl⟩
  refine ⟨⟨⟨{row h 0}, Finset.singleton_subset_iff.2 hrow0, rfl, ?_⟩,
    ⟨{row h 0}, Finset.singleton_subset_iff.2 hrow0, rfl, ?_⟩⟩, ⟨?_, ?_⟩, ?_⟩
  · intro P hP; rw [Finset.mem_singleton] at hP; subst hP
    show ((row h 0).toFinset ∩ {(0, 0)}).card = 1
    rw [Finset.inter_singleton_of_mem (List.mem_toFinset.2 hm00)]; rfl
  · intro P hP; rw [Finset.mem_singleton] at hP; subst hP
    show ((row h 0).toFinset ∩ {(0, 3)}).card = 1
    rw [Finset.inter_singleton_of_mem (List.mem_toFinset.2 hm03)]; rfl
  · intro P hP c hc u hu
    obtain ⟨i, -, rfl⟩ := mem_rows.1 hP
    simp only [wlO3, ite_eq_left, Finset.mem_singleton] at hc
    subst hc
    have := precedes_row hu
    simp at this
  · intro P hP c hc u hu
    obtain ⟨i, -, rfl⟩ := mem_rows.1 hP
    simp only [wlO3, show (2 : ℕ) ≠ 1 by norm_num, ite_false, Finset.mem_singleton] at hc
    subst hc
    have h1 := precedes_row hu
    rw [part_wlO3]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl) <;> simp at h1
  · show 1 ≤ ((cols r h).filter (fun Q => Disjoint Q.toFinset (wlO3.part 1 2).verts)).card
    apply Finset.card_pos.2
    refine ⟨col r 5, Finset.mem_filter.2 ⟨mem_cols.2 ⟨5, by omega, rfl⟩, ?_⟩⟩
    rw [part_wlO3, Finset.disjoint_left]
    intro v hv
    rw [List.mem_toFinset, mem_col] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl) <;> simp at hv

theorem O3_g (hr : 1 ≤ r) (h6 : 6 ≤ h) :
    (gridD r h).IsSubgraph (linkGraph ((Sg r h N K).lines true ∪ (Sg r h N K).cross true)) ∧
    IsWLPath (gridD r h) wlO3 (Sg r h N K).w0 1 ((Sg r h N K).L - 1) ∧
    IsEnteredMissed wlO3 (Sg r h N K).w0 1 ((Sg r h N K).L - 1) ((Sg r h N K).lines true)
      ((Sg r h N K).cross true) := by
  rw [lines_true_g, cross_true_g]
  exact ⟨isSubgraph_refl _, isWLPath_wlO3 hr (by omega), isEnteredMissed_wlO3 hr h6⟩

end DensitySteps


namespace DensitySteps

/-! ### The numeric hypotheses at the instance `S0 = Sg r0 h0 N0 K0` -/

/-- `h₁ = 2^73·3^10` as a natural number. -/
def H1 : ℕ := 2 ^ 73 * 3 ^ 10

attribute [irreducible] H1

theorem K0_pos : 1 ≤ K0 := Nat.one_le_iff_ne_zero.2 (by unfold K0; positivity)
theorem K0_ge : 15 ≤ K0 := by unfold K0; norm_num
theorem h0_ge : 6 ≤ h0 := by unfold h0; norm_num
theorem H1_le : H1 ≤ h0 := by unfold H1 h0; norm_num
theorem H1_eq : (H1 : ℝ) = densH1 1 3 1 := by rw [densH1_v]; unfold H1; push_cast; ring
theorem θ_le : densNu 1 3 1 * densH1 1 3 1 / 16 ≤ H1 := by
  rw [densNu_v, densH1_v]; unfold H1; push_cast; norm_num
theorem noBreaks0 : NoBreaks r0 N0 K0 := by
  unfold NoBreaks; rw [densRho_v]; unfold r0 N0 K0; push_cast; norm_num
theorem smallF0 : SmallF r0 N0 K0 := by
  unfold SmallF; unfold r0 N0 K0; push_cast; norm_num
theorem seqSizes0 : SeqSizes r0 h0 N0 K0 :=
  ⟨r0_pos, by have := h0_ge; omega, N0_pos, by have := K0_ge; omega, K0N0_le, noBreaks0⟩

end DensitySteps

open DensityGrid DensitySteps

/-! ### Witnesses for the steps of the proof of `thm:density` with further hypotheses -/

/-- Hypotheses of `thm_density.cauchy_schwarz`: on the grid, `∑_i f_i ≤ Kν = ε < 5L`. -/
theorem thm_density_cauchy_schwarz_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (ord : ℕ → List (List (ℕ × ℕ))),
      S.Valid ∧ S.IsEnum true false ord ∧
      ∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i < 5 * S.L := by
  obtain ⟨ord, hord⟩ := exists_isEnum S0 true false
  exact ⟨S0, ord, valid0, hord, sum_f_lt h0_pos K0N0_le smallF0 ord hord⟩

/-- Hypotheses of `thm_density.chosen_mean`. -/
theorem thm_density_chosen_mean_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (ord : ℕ → List (List (ℕ × ℕ)))
      (chosen : Finset (List (ℕ × ℕ) × (ℕ × ℕ))),
      S.Valid ∧ S.IsEnum true false ord ∧
      ∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i < 5 * S.L ∧ S.IsChosen (S.Rfwd ord) chosen := by
  obtain ⟨ord, hord⟩ := exists_isEnum S0 true false
  obtain ⟨chosen, hch⟩ := exists_isChosen h0_pos r0_pos K0_pos K0N0_le noBreaks0 H1 H1_eq H1_le
    (S0.Rfwd ord)
  exact ⟨S0, ord, chosen, valid0, hord, sum_f_lt h0_pos K0N0_le smallF0 ord hord, hch⟩

/-- Hypotheses of `thm_density.second_sum`. -/
theorem thm_density_second_sum_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (ord : ℕ → List (List (ℕ × ℕ)))
      (chosen : Finset (List (ℕ × ℕ) × (ℕ × ℕ))) (ord2 : ℕ → List (List (ℕ × ℕ))),
      S.Valid ∧ S.IsEnum true false ord ∧
      ∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i < 5 * S.L ∧ S.IsChosen (S.Rfwd ord) chosen ∧
      S.IsEnum false true ord2 := by
  obtain ⟨ord, hord⟩ := exists_isEnum S0 true false
  obtain ⟨ord2, hord2⟩ := exists_isEnum S0 false true
  obtain ⟨chosen, hch⟩ := exists_isChosen h0_pos r0_pos K0_pos K0N0_le noBreaks0 H1 H1_eq H1_le
    (S0.Rfwd ord)
  exact ⟨S0, ord, chosen, ord2, valid0, hord, sum_f_lt h0_pos K0N0_le smallF0 ord hord,
    hch, hord2⟩

/-- Hypotheses of `thm_density.slot_alpha_bound` (the first slot). -/
theorem thm_density_slot_alpha_bound_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (ord : ℕ → List (List (ℕ × ℕ)))
      (chosen : Finset (List (ℕ × ℕ) × (ℕ × ℕ))) (ord2 : ℕ → List (List (ℕ × ℕ))) (i : ℕ),
      S.Valid ∧ S.IsEnum true false ord ∧ S.IsChosen (S.Rfwd ord) chosen ∧
      S.IsEnum false true ord2 ∧ i ∈ Finset.Icc 1 S.Kn := by
  obtain ⟨ord, hord⟩ := exists_isEnum S0 true false
  obtain ⟨ord2, hord2⟩ := exists_isEnum S0 false true
  obtain ⟨chosen, hch⟩ := exists_isChosen h0_pos r0_pos K0_pos K0N0_le noBreaks0 H1 H1_eq H1_le
    (S0.Rfwd ord)
  exact ⟨S0, ord, chosen, ord2, 1, valid0, hord, hch, hord2, Finset.mem_Icc.2 ⟨le_rfl, K0_pos⟩⟩

/-- Hypotheses of `thm_density.second_uncovered` (the ranges `[1, K]` of the first `h₁` columns). -/
theorem thm_density_second_uncovered_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (chosen : Finset (List (ℕ × ℕ) × (ℕ × ℕ)))
      (ord2 : ℕ → List (List (ℕ × ℕ))) (i : ℕ),
      S.Valid ∧ chosen ⊆ S.allRanges false ∧ (chosen.card : ℝ) = S.h1 ∧
      S.IsEnum false true ord2 ∧ i ∈ Finset.Icc 1 S.Kn := by
  obtain ⟨ord2, hord2⟩ := exists_isEnum S0 false true
  exact ⟨S0, chosenG r0 K0 H1, ord2, 1, valid0, chosenG_sub h0_pos K0_pos K0N0_le noBreaks0 H1_le,
    by rw [card_chosenG r0_pos, H1_eq]; rfl, hord2, Finset.mem_Icc.2 ⟨le_rfl, K0_pos⟩⟩

/-- Hypotheses of `thm_density.piece_subpath`, including those of its conclusion (a range of the
second orientation: the range `[1, K]` of the column `0`). -/
theorem thm_density_piece_subpath_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (xΛ : List (ℕ × ℕ) × (ℕ × ℕ)),
      S.Valid ∧ xΛ ∈ S.allRanges fwd :=
  ⟨S0, false, (col r0 0, (1, K0)), valid0, (mem_allRanges_false h0_pos K0_pos K0N0_le noBreaks0).2
    ⟨mem_cols.2 ⟨0, h0_pos, rfl⟩, rfl⟩⟩

/-- Hypotheses of `eq_dens_piece` (the same range). -/
theorem eq_dens_piece_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (xΛ : List (ℕ × ℕ) × (ℕ × ℕ)),
      S.Valid ∧ xΛ ∈ S.allRanges fwd := thm_density_piece_subpath_hyps

/-- The second covering on the grid satisfies the hypotheses of `thm_density.M_s`,
`thm_density.levels_hyp` and `thm_density.path`: it is a covering (`IsCovering`) and `Σ ≥ 5L`. -/
theorem covering_ge_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (Ycal : Finset (List (ℕ × ℕ))) (y : ℝ)
      (ord : ℕ → List (List (ℕ × ℕ))),
      S.Valid ∧ S.IsCovering fwd Ycal y ord ∧ 5 * (S.L : ℝ) ≤ S.covSum fwd Ycal y ord := by
  obtain ⟨ord2, hord2⟩ := exists_isEnum S0 false true
  exact ⟨S0, false, S0.chosenPieces (chosenG r0 K0 H1), S0.h1, ord2, valid0,
    isCovering_second r0_pos h0_pos K0_pos K0N0_le noBreaks0 H1_le H1_eq ord2 hord2,
    covSum_second h0_pos N0_pos K0_pos K0N0_le H1_le θ_le H1_eq K0_ge ord2 hord2⟩

/-- Hypotheses of `thm_density.M_s`. -/
theorem thm_density_M_s_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (Ycal : Finset (List (ℕ × ℕ))) (y : ℝ)
      (ord : ℕ → List (List (ℕ × ℕ))),
      S.Valid ∧ S.IsCovering fwd Ycal y ord ∧ 5 * (S.L : ℝ) ≤ S.covSum fwd Ycal y ord :=
  covering_ge_hyps
/-- Hypotheses of `thm_density.levels_hyp`. -/
theorem thm_density_levels_hyp_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (Ycal : Finset (List (ℕ × ℕ))) (y : ℝ)
      (ord : ℕ → List (List (ℕ × ℕ))),
      S.Valid ∧ S.IsCovering fwd Ycal y ord ∧ 5 * (S.L : ℝ) ≤ S.covSum fwd Ycal y ord :=
  covering_ge_hyps
/-- Hypotheses of `thm_density.path`. -/
theorem thm_density_path_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (Ycal : Finset (List (ℕ × ℕ))) (y : ℝ)
      (ord : ℕ → List (List (ℕ × ℕ))),
      S.Valid ∧ S.IsCovering fwd Ycal y ord ∧ 5 * (S.L : ℝ) ≤ S.covSum fwd Ycal y ord :=
  covering_ge_hyps

/-- A sequence of states as in the construction before `lem:seqpath` in the web of pieces of the
second orientation: hypotheses of `thm_density.windows_span`, `thm_density.D1`, `thm_density.D2`,
`thm_density.D3`. -/
theorem seqSetting_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (Ch : Finset (WebChain (ℕ × ℕ)))
      (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))),
      S.Valid ∧ S.SeqSetting fwd Ch s U :=
  ⟨S0, false, ChG r0 h0 N0 K0, stG r0 h0 N0 K0, UG r0 h0 N0 K0, valid0, seqSetting_g seqSizes0⟩

/-- Hypotheses of `thm_density.windows_span`. -/
theorem thm_density_windows_span_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (Ch : Finset (WebChain (ℕ × ℕ)))
      (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))),
      S.Valid ∧ S.SeqSetting fwd Ch s U := seqSetting_hyps
/-- Hypotheses of `thm_density.D1`. -/
theorem thm_density_D1_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (Ch : Finset (WebChain (ℕ × ℕ)))
      (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))),
      S.Valid ∧ S.SeqSetting fwd Ch s U := seqSetting_hyps
/-- Hypotheses of `thm_density.D2`. -/
theorem thm_density_D2_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (Ch : Finset (WebChain (ℕ × ℕ)))
      (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))),
      S.Valid ∧ S.SeqSetting fwd Ch s U := seqSetting_hyps
/-- Hypotheses of `thm_density.D3`. -/
theorem thm_density_D3_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (Ch : Finset (WebChain (ℕ × ℕ)))
      (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))),
      S.Valid ∧ S.SeqSetting fwd Ch s U := seqSetting_hyps

/-- Hypotheses of `thm_density.O3`: in the forward orientation, `F = D(𝓐 ∪ 𝓑)` (the whole grid)
and the path of well-linked sets `wlO3` (two clusters of width `1` on the row `0`), entered along
the rows and missed by the columns. -/
theorem thm_density_O3_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (F : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)),
      S.Valid ∧ F.IsSubgraph (linkGraph (S.lines fwd ∪ S.cross fwd)) ∧
      IsWLPath F p S.w0 1 (S.L - 1) ∧ IsEnteredMissed p S.w0 1 (S.L - 1) (S.lines fwd) (S.cross fwd) :=
  ⟨S0, true, gridD r0 h0, wlO3, valid0, O3_g r0_pos h0_ge⟩

/-! ### Witnesses for the statements added after the review (grid instance) -/

/-- Hypotheses of `thm_density.sublevel_nested` (`i = 0`, `j = K`, the row `0`). -/
theorem thm_density_sublevel_nested_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (i j : ℕ) (x : List (ℕ × ℕ)),
      S.Valid ∧ i ≤ j ∧ j ≤ S.Kn ∧ x ∈ S.T ∪ S.Vr := by
  obtain ⟨S, i, j, x, h1, h2, h3, h4⟩ := thm_density_O1_hyps
  exact ⟨S, i, j, x, h1, h2.le, h3, h4⟩

/-- Hypotheses of `thm_density.windows_disjoint` (the slots `1` and `2`). -/
theorem thm_density_windows_disjoint_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (i i' : ℕ),
      S.Valid ∧ i ∈ Finset.Icc 1 S.Kn ∧ i' ∈ Finset.Icc 1 S.Kn ∧ i ≠ i' :=
  ⟨S0, 1, 2, valid0, Finset.mem_Icc.2 ⟨le_rfl, K0_pos⟩,
    Finset.mem_Icc.2 ⟨by norm_num, by show 2 ≤ K0; have := K0_ge; omega⟩, by decide⟩

/-- Hypotheses of `thm_density.O3_union`. -/
theorem thm_density_O3_union_hyps : ∃ S : thm_density.Setup (ℕ × ℕ), S.Valid := setup_valid_hyps

/-- Hypotheses of `thm_density.D3_count`. -/
theorem thm_density_D3_count_hyps : ∃ S : thm_density.Setup (ℕ × ℕ), S.Valid := setup_valid_hyps

/-- Hypotheses of `thm_density.slot_alpha_contrib`, including the chosen range of its conclusion: any
chosen range (the chosen set has `h₁ > 0` elements), whose run is `[1, K]` (the second orientation has no
breaks), and the slot `1`. -/
theorem thm_density_slot_alpha_contrib_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (ord : ℕ → List (List (ℕ × ℕ)))
      (chosen : Finset (List (ℕ × ℕ) × (ℕ × ℕ))) (i : ℕ) (xΛ : List (ℕ × ℕ) × (ℕ × ℕ)),
      S.Valid ∧ S.IsEnum true false ord ∧ S.IsChosen (S.Rfwd ord) chosen ∧ i ∈ Finset.Icc 1 S.Kn ∧
      xΛ ∈ chosen ∧ i ∈ Finset.Icc xΛ.2.1 xΛ.2.2 := by
  obtain ⟨ord, hord⟩ := exists_isEnum S0 true false
  obtain ⟨chosen, hch⟩ := exists_isChosen h0_pos r0_pos K0_pos K0N0_le noBreaks0 H1 H1_eq H1_le
    (S0.Rfwd ord)
  have hcard : (chosen.card : ℝ) = H1 := by
    rw [H1_eq]; exact hch.2.1
  have hH1 : 0 < H1 := by unfold H1; positivity
  have hne : chosen.Nonempty := by
    rw [← Finset.card_pos]
    have : chosen.card = H1 := by exact_mod_cast hcard
    omega
  obtain ⟨xΛ, hxΛ⟩ := hne
  have h2 := ((mem_allRanges_false h0_pos K0_pos K0N0_le noBreaks0).1 (hch.1 hxΛ)).2
  refine ⟨S0, ord, chosen, 1, xΛ, valid0, hord, hch, Finset.mem_Icc.2 ⟨le_rfl, K0_pos⟩, hxΛ, ?_⟩
  rw [h2]
  exact Finset.mem_Icc.2 ⟨le_rfl, K0_pos⟩

/-- Hypotheses of `thm_density.slot_alpha_covered` (as for `thm_density.slot_alpha_bound`). -/
theorem thm_density_slot_alpha_covered_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (ord : ℕ → List (List (ℕ × ℕ)))
      (chosen : Finset (List (ℕ × ℕ) × (ℕ × ℕ))) (ord2 : ℕ → List (List (ℕ × ℕ))) (i : ℕ),
      S.Valid ∧ S.IsEnum true false ord ∧ S.IsChosen (S.Rfwd ord) chosen ∧
      S.IsEnum false true ord2 ∧ i ∈ Finset.Icc 1 S.Kn := thm_density_slot_alpha_bound_hyps

/-- Hypotheses of `thm_density.slot_alpha_uncovered` (as for `thm_density.slot_alpha_bound`). -/
theorem thm_density_slot_alpha_uncovered_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (ord : ℕ → List (List (ℕ × ℕ)))
      (chosen : Finset (List (ℕ × ℕ) × (ℕ × ℕ))) (ord2 : ℕ → List (List (ℕ × ℕ))) (i : ℕ),
      S.Valid ∧ S.IsEnum true false ord ∧ S.IsChosen (S.Rfwd ord) chosen ∧
      S.IsEnum false true ord2 ∧ i ∈ Finset.Icc 1 S.Kn := thm_density_slot_alpha_bound_hyps

/-- Hypotheses of `thm_density.gap_windows`: the sequence of `seqSetting_hyps` (`L = 3`) and `i = 1`. -/
theorem thm_density_gap_windows_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (Ch : Finset (WebChain (ℕ × ℕ)))
      (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))) (i : ℕ),
      S.Valid ∧ S.SeqSetting fwd Ch s U ∧ i ∈ Finset.Ico 1 (S.L - 1) :=
  ⟨S0, false, ChG r0 h0 N0 K0, stG r0 h0 N0 K0, UG r0 h0 N0 K0, 1, valid0, seqSetting_g seqSizes0,
    Finset.mem_Ico.2 ⟨le_rfl, by show 1 < 3 - 1; norm_num⟩⟩

/-- Hypotheses of `thm_density.D1_inputs`. -/
theorem thm_density_D1_inputs_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (Ch : Finset (WebChain (ℕ × ℕ)))
      (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))),
      S.Valid ∧ S.SeqSetting fwd Ch s U := seqSetting_hyps
/-- Hypotheses of `thm_density.D3_pieces`. -/
theorem thm_density_D3_pieces_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (Ch : Finset (WebChain (ℕ × ℕ)))
      (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))),
      S.Valid ∧ S.SeqSetting fwd Ch s U := seqSetting_hyps
/-- Hypotheses of `thm_density.D3_meet`. -/
theorem thm_density_D3_meet_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (Ch : Finset (WebChain (ℕ × ℕ)))
      (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))),
      S.Valid ∧ S.SeqSetting fwd Ch s U := seqSetting_hyps
/-- Hypotheses of `thm_density.D3_others_miss`. -/
theorem thm_density_D3_others_miss_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (Ch : Finset (WebChain (ℕ × ℕ)))
      (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))),
      S.Valid ∧ S.SeqSetting fwd Ch s U := seqSetting_hyps

/-- Hypotheses of `thm_density.chosen_top_mean` (as for `thm_density.chosen_mean`). -/
theorem thm_density_chosen_top_mean_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (ord : ℕ → List (List (ℕ × ℕ)))
      (chosen : Finset (List (ℕ × ℕ) × (ℕ × ℕ))),
      S.Valid ∧ S.IsEnum true false ord ∧
      ∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i < 5 * S.L ∧ S.IsChosen (S.Rfwd ord) chosen :=
  thm_density_chosen_mean_hyps

end Paper.Checks
