import Paper.Statements.Stage2b
import Paper.Statements.Stage2a
import Paper.Statements.Time
import Paper.Statements.PrelimDigraphs
import Paper.Statements.PrelimTextbook
import Paper.Lib.Stage2b1
import Paper.Lib.Stage2a1
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort

/-!
# Proofs of Section 12, second half, part 1 (`sec:stage2-slab`, `lem:ordered-middle`, `thm:hole`)

One theorem `Paper.Proofs.X` for each claim `Paper.Statements.X` of this part, whose hypotheses are
the claims that the paper's proof of `X` uses (see the report of the proof structure).
-/

namespace Paper.Proofs

open Paper.Defs

/-! ## The layout -/

/-- Line 7386: a vertex of `D₀` lies in `I` iff it is a vertex of `D₀[I]`. -/
theorem sec_stage2_slab.lies_in_iff
    (hpv : Paper.Statements.sec_stage2_base.part_vertices)
    (hfw : Paper.Statements.sec_stage2_base.f_well_defined) :
    Paper.Statements.sec_stage2_slab.lies_in_iff := by
  intro V _ τ v I h12 h2 hv
  have hparts := hpv V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal I.1 I.2 h12 h2
  have hf := hfw V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal v hv
  unfold Stage2Normal.LiesIn Stage2Normal.partV Stage2Normal.D0On
  rw [hparts]
  simp only [ivSet, Finset.mem_Icc, Finset.mem_biUnion]
  constructor
  · rintro ⟨-, hfv⟩
    obtain ⟨i, ⟨hi, hvi⟩, -⟩ := hf.1
    have hfi : τ.f v = i := hf.2 i hi hvi
    exact ⟨i, by rw [← hfi]; exact hfv, hvi⟩
  · rintro ⟨i, hi, hvi⟩
    have hfi : τ.f v = i := hf.2 i (le_trans hi.2 h2) hvi
    exact ⟨hv, by rw [hfi]; exact hi⟩

/-- Line 7402: the stretches and spacers cover `[1,(P+2)bg+(P+1)s]`. -/
theorem sec_stage2_slab.layout_cover : Paper.Statements.sec_stage2_slab.layout_cover := by
  intro V _ σ
  have key : ∀ ly : LayoutParams,
      (Finset.range (ly.P + 2)).biUnion (fun t => ivSet (ly.stretch t)) ∪
          (Finset.range (ly.P + 1)).biUnion (fun t => ivSet (ly.spacer t)) =
        Finset.Icc 1 ((ly.P + 2) * ly.b * ly.g + (ly.P + 1) * ly.s) := by
    intro ly
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, ivSet, Finset.mem_Icc,
      LayoutParams.stretch, LayoutParams.spacer]
    have hper : ly.period = ly.b * ly.g + ly.s := rfl
    rw [mul_assoc (ly.P + 2)]
    generalize ly.period = per at *
    generalize ly.b * ly.g = B at *
    generalize ly.s = S at *
    generalize ly.P = P
    have e1 : (P + 1) * per = (P + 1) * B + (P + 1) * S := by rw [hper]; ring
    have e2 : (P + 2) * B = (P + 1) * B + B := by ring
    have e3 : (P + 2) * per = (P + 1) * per + per := by ring
    constructor
    · rintro (⟨a, ha, h1, h2⟩ | ⟨a, ha, h1, h2⟩)
      · have : a * per ≤ (P + 1) * per := Nat.mul_le_mul_right _ (by omega)
        omega
      · have : (a + 1) * per ≤ (P + 1) * per := Nat.mul_le_mul_right _ (by omega)
        omega
    · rintro ⟨h1, h2⟩
      rcases Nat.eq_zero_or_pos per with h0 | hpos
      · have hB : B = 0 := by omega
        have hS : S = 0 := by omega
        subst hB hS
        simp at h2
        omega
      · have hdiv : (x - 1) / per * per + (x - 1) % per = x - 1 := Nat.div_add_mod' (x - 1) per
        have hr : (x - 1) % per < per := Nat.mod_lt _ hpos
        generalize (x - 1) / per = q at hdiv
        generalize (x - 1) % per = r at hdiv hr
        by_cases hrB : r < B
        · left
          refine ⟨q, ?_, by omega, by omega⟩
          by_contra hq
          have : (P + 2) * per ≤ q * per := Nat.mul_le_mul_right _ (by omega)
          omega
        · right
          have e4 : (q + 1) * per = q * per + per := by ring
          refine ⟨q, ?_, by omega, by omega⟩
          by_contra hq
          have : (P + 1) * per ≤ q * per := Nat.mul_le_mul_right _ (by omega)
          omega
  exact key σ.layout

/-- Line 7403: the windows of the layout are pairwise disjoint. -/
theorem sec_stage2_slab.windows_disjoint : Paper.Statements.sec_stage2_slab.windows_disjoint := by
  intro V _ σ t k t' k' _ hk _ hk' hne
  have key : ∀ t k t' k' : ℕ, k < σ.layout.b → k' < σ.layout.b → (t < t' ∨ (t = t' ∧ k < k')) →
      Disjoint (ivSet (σ.layout.window t k)) (ivSet (σ.layout.window t' k')) := by
    intro t k t' k' hk hk' h
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [ivSet, Finset.mem_Icc, LayoutParams.window] at hx hx'
    have hper : σ.layout.period = σ.layout.b * σ.layout.g + σ.layout.s := rfl
    have h1 : (k + 1) * σ.layout.g ≤ σ.layout.b * σ.layout.g := Nat.mul_le_mul_right _ hk
    rcases h with h | ⟨rfl, h⟩
    · have h2 : (t + 1) * σ.layout.period ≤ t' * σ.layout.period := Nat.mul_le_mul_right _ h
      have h3 : (t + 1) * σ.layout.period = t * σ.layout.period + σ.layout.period := by ring
      omega
    · have h2 : (k + 1) * σ.layout.g ≤ k' * σ.layout.g := Nat.mul_le_mul_right _ h
      omega
  rcases lt_trichotomy t t' with h | rfl | h
  · exact key t k t' k' hk hk' (Or.inl h)
  · rcases lt_trichotomy k k' with h | rfl | h
    · exact key t k t k' hk hk' (Or.inr ⟨rfl, h⟩)
    · exact absurd rfl hne
    · exact (key t k' t k hk' hk (Or.inr ⟨rfl, h⟩)).symm
  · exact (key t' k' t k hk' hk (Or.inl h)).symm

/-- Line 7404: windows of `T_{t'}` lie below `J_t` for `t' ≤ t` and above it for `t' ≥ t+1`. -/
theorem sec_stage2_slab.window_vs_spacer : Paper.Statements.sec_stage2_slab.window_vs_spacer := by
  intro V _ σ t' k t _ hk _
  have h1 : (k + 1) * σ.layout.g ≤ σ.layout.b * σ.layout.g := Nat.mul_le_mul_right _ hk
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 : t' * σ.layout.period ≤ t * σ.layout.period := Nat.mul_le_mul_right _ h
    simp only [IvBelow, LayoutParams.window, LayoutParams.spacer]
    omega
  · have h2 : (t + 1) * σ.layout.period ≤ t' * σ.layout.period := Nat.mul_le_mul_right _ h
    simp only [IvAbove, LayoutParams.window, LayoutParams.spacer]
    omega

/-- Line 7405: the layout bounds. -/
theorem sec_stage2_slab.layout_bounds
    (hell2 : Paper.Statements.eq_stage2_more.ell2_gt)
    (hell : Paper.Statements.eq_stage2_more.ell_ge)
    (hbg : Paper.Statements.eq_stage2_more.bg_ge)
    (hval : Paper.Statements.sec_stage2_params.setting_values) :
    Paper.Statements.sec_stage2_slab.layout_bounds := by
  intro V _ σ
  obtain ⟨hr, hs, hb⟩ := hval V σ
  have hG : ((σ.cG : ℕ) : ℝ) = (closingG σ.w σ.ℓ : ℝ) := rfl
  refine ⟨?_, hell V σ, ?_, ?_⟩
  · rw [hs, hb, hG]
    exact hell2 σ.w σ.ℓ σ.hw σ.hℓ
  · have h := hbg σ.w σ.ℓ σ.hw σ.hℓ
    rw [← hr, ← hb, ← hG] at h
    have h' : 2 * σ.r ≤ σ.b * σ.cG := by exact_mod_cast h
    omega
  · intro t _
    simp only [LayoutParams.spacer]
    have : σ.layout.b * σ.layout.g = σ.b * σ.cG := rfl
    omega

/-- `eq:stage2-layout` (lines 7406-7412). -/
theorem eq_stage2_layout
    (hcov : Paper.Statements.sec_stage2_slab.layout_cover)
    (hlb : Paper.Statements.sec_stage2_slab.layout_bounds) :
    Paper.Statements.eq_stage2_layout := by
  intro V _ σ
  have hc := hcov V σ
  obtain ⟨h1, h2, h3, h4⟩ := hlb V σ
  have hN : (σ.cP + 2) * σ.b * σ.cG + (σ.cP + 1) * σ.s < σ.ℓ' := by
    have := lt_of_lt_of_le h1 h2
    exact_mod_cast this
  have hper : σ.layout.period = σ.layout.b * σ.layout.g + σ.layout.s := rfl
  refine ⟨fun t ht k hk p hp => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩⟩
  · simp only [ivSet, LayoutParams.band, Nat.card_Icc]
    show _ = σ.layout.ℓ
    omega
  · intro x hx
    have hxw := Paper.Lib.Stage2b1.band_sub_window σ.layout t k p (Finset.mem_Icc.1 hp).1
      (Finset.mem_Icc.1 hp).2 hx
    have hxs := Paper.Lib.Stage2b1.window_sub_stretch σ.layout t k hk hxw
    have hxc : x ∈ Finset.Icc 1 ((σ.cP + 2) * σ.b * σ.cG + (σ.cP + 1) * σ.s) :=
      hc ▸ Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨t, Finset.mem_range.2 (by omega), hxs⟩)
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hxc ⊢
    omega
  · simp only [ivSet, LayoutParams.spacer, Nat.card_Icc]
    have : (t + 1) * σ.layout.period = t * σ.layout.period + σ.layout.period := by ring
    show _ = σ.layout.s
    omega
  · intro x hx
    have hxc : x ∈ Finset.Icc 1 ((σ.cP + 2) * σ.b * σ.cG + (σ.cP + 1) * σ.s) :=
      hc ▸ Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t, Finset.mem_range.2 (by omega), hx⟩)
    have h4t := h4 t ht
    simp only [ivSet, Finset.mem_Icc, Finset.mem_Ico] at hxc hx ⊢
    omega

/-- `eq:stage2-bands` (lines 7413-7417). -/
theorem eq_stage2_bands : Paper.Statements.eq_stage2_bands := by
  intro V _ τ t k p p' u v _ _ hp _ hpp hu hv
  obtain ⟨-, hu⟩ := hu
  obtain ⟨-, hv⟩ := hv
  simp only [ivSet, Finset.mem_Icc, LayoutParams.band] at hu hv
  have hp1 := (Finset.mem_Icc.1 hp).1
  have h : (p - 1) * (τ.layout.ℓ + 1) + (τ.layout.ℓ + 1) ≤ (p' - 1) * (τ.layout.ℓ + 1) := by
    have e : (p - 1) * (τ.layout.ℓ + 1) + (τ.layout.ℓ + 1) = p * (τ.layout.ℓ + 1) := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    rw [e]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- Line 7418: vertices in pairwise distinct bands of one window form a spaced set. -/
theorem sec_stage2_slab.bands_spaced (hb : Paper.Statements.eq_stage2_bands) :
    Paper.Statements.sec_stage2_slab.bands_spaced := by
  intro V _ τ t k X β ht hk hX hinj
  refine ⟨fun x hx => (hX x hx).2.1, fun x hx x' hx' hne => ?_⟩
  have hne' : β x ≠ β x' := fun h => hne (hinj hx hx' h)
  show 2 ≤ |((τ.f x : ℕ) : ℤ) - ((τ.f x' : ℕ) : ℤ)|
  rcases lt_or_gt_of_ne hne' with h | h
  · have := hb V τ t k (β x) (β x') x x' ht hk (hX x hx).1 (hX x' hx').1 h
      (hX x hx).2 (hX x' hx').2
    rw [abs_sub_comm, abs_of_nonneg (by omega)]
    omega
  · have := hb V τ t k (β x') (β x) x' x ht hk (hX x' hx').1 (hX x hx).1 h
      (hX x' hx').2 (hX x hx).2
    rw [abs_of_nonneg (by omega)]
    omega

/-- Caption of `fig:stage2-layout`: a window consists of its bands and their unused indices. -/
theorem fig_stage2_layout.window_bands : Paper.Statements.fig_stage2_layout.window_bands := by
  intro V _ σ t k _ _
  have hblk : ∀ p, 1 ≤ p → (p - 1) * (σ.layout.ℓ + 1) + (σ.layout.ℓ + 1) = p * (σ.layout.ℓ + 1) := by
    intro p hp
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  refine ⟨?_, fun p hp => ⟨?_, ?_⟩⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_singleton, ivSet, Finset.mem_Icc,
      LayoutParams.window, LayoutParams.band, LayoutParams.unused, LayoutParams.g]
    show _ ↔ ∃ a, (1 ≤ a ∧ a ≤ σ.layout.h0) ∧ _
    generalize t * σ.layout.period = base
    generalize hL : σ.layout.ℓ + 1 = L
    generalize σ.layout.h0 = h0
    have hL1 : 1 ≤ L := by omega
    have e1 : (k + 1) * (h0 * L) = k * (h0 * L) + h0 * L := by ring
    constructor
    · rintro ⟨hx1, hx2⟩
      have hdiv : (x - (base + k * (h0 * L)) - 1) / L * L + (x - (base + k * (h0 * L)) - 1) % L =
          x - (base + k * (h0 * L)) - 1 := Nat.div_add_mod' _ L
      have hr : (x - (base + k * (h0 * L)) - 1) % L < L := Nat.mod_lt _ (by omega)
      generalize (x - (base + k * (h0 * L)) - 1) / L = q at hdiv
      generalize (x - (base + k * (h0 * L)) - 1) % L = r at hdiv hr
      have hq : q < h0 := by
        by_contra hq
        have : h0 * L ≤ q * L := Nat.mul_le_mul_right _ (by omega)
        omega
      refine ⟨q + 1, ⟨by omega, by omega⟩, ?_⟩
      simp only [Nat.add_sub_cancel]
      have e2 : (q + 1) * L = q * L + L := by ring
      by_cases hrl : r + 1 < L
      · left; omega
      · right; omega
    · rintro ⟨p, ⟨hp1, hp2⟩, h⟩
      have e3 := hblk p hp1
      rw [hL] at e3
      have : p * L ≤ h0 * L := Nat.mul_le_mul_right _ hp2
      omega
  · simp only [ivSet, LayoutParams.band, Nat.card_Icc]
    show _ = σ.layout.ℓ
    omega
  · simp only [LayoutParams.unused, LayoutParams.band]
    have := hblk p (Finset.mem_Icc.1 hp).1
    omega

/-! ## The slices -/

/-- Line 7471: the spacers satisfy the hypotheses of `lem:slice-or-cycle`. -/
theorem eq_stage2_nested.spacers (hlay : Paper.Statements.eq_stage2_layout) :
    Paper.Statements.eq_stage2_nested.spacers := by
  intro V _ σ
  have hl := (hlay V σ).2
  have hper : σ.layout.period = σ.layout.b * σ.layout.g + σ.layout.s := rfl
  have hs : 1 ≤ σ.s := by unfold Stage2Setting.s stage2SOf; omega
  have hss : σ.layout.s = σ.s := rfl
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have hsub := (hl t ht).2
    have e : (t + 1) * σ.layout.period = t * σ.layout.period + σ.layout.period := by ring
    have hfst : (σ.layout.spacer t).1 ∈ ivSet (σ.layout.spacer t) := by
      simp only [ivSet, Finset.mem_Icc, LayoutParams.spacer]
      exact ⟨le_rfl, by show _ ≤ _; omega⟩
    have hsnd : (σ.layout.spacer t).2 ∈ ivSet (σ.layout.spacer t) := by
      simp only [ivSet, Finset.mem_Icc, LayoutParams.spacer]
      exact ⟨by show _ ≤ _; omega, le_rfl⟩
    have h1 := Finset.mem_Ico.1 (hsub hfst)
    have h2 := Finset.mem_Ico.1 (hsub hsnd)
    simp only [LayoutParams.spacer] at h1 h2 ⊢
    show 2 * σ.r ≤ _ ∧ _ + σ.layout.s ≤ σ.ℓ' ∧ _ = _ + σ.layout.s
    omega
  · simp only [LayoutParams.spacer]
    have e : (t + 1) * σ.layout.period = t * σ.layout.period + σ.layout.period := by ring
    show _ + σ.layout.s ≤ _
    omega

/-- `eq:stage2-nested` (lines 7470-7478): a cycle, or nested slices in the spacers. -/
theorem eq_stage2_nested
    (hsoc : Paper.Statements.lem_slice_or_cycle)
    (hsp : Paper.Statements.eq_stage2_nested.spacers) :
    Paper.Statements.eq_stage2_nested := by
  intro V _ τ
  obtain ⟨h1, h2⟩ := hsp V τ.toStage2Setting
  rcases hsoc V τ τ.cP (fun t => (τ.layout.spacer t).1) (fun t ht => ⟨(h1 t ht).1, (h1 t ht).2.1⟩)
      h2 with h | ⟨Ωs, m, hm, hnest⟩
  · exact Or.inl h
  · refine Or.inr ⟨Ωs, m, fun t ht => (hm t ht).1, hnest, fun t ht => ?_, fun t ht => (hm t ht).2.2.2⟩
    obtain ⟨-, hq, hm3, -⟩ := hm t ht
    have := (h1 t ht).2.2
    simp only [ivSet, Finset.mem_Icc]
    refine ⟨⟨hq, by omega⟩, by omega⟩

/-- Line 7479: the sets `Bef(Ω^{(t)})` are nested. -/
theorem sec_stage2_slab.bef_nested : Paper.Statements.sec_stage2_slab.bef_nested := by
  intro V _ τ t t' htt ht'
  exact Paper.Lib.Stage2b1.befSet_mono _ _
    (Paper.Lib.Stage2b1.subset_of_succ_subset τ.sl τ.cP τ.hsl.2.1 htt ht')

/-! ## Good windows -/

/-- Line 7493: a good window lies on the expected side of every slice. -/
theorem sec_stage2_slab.good_window_sides
    (hbn : Paper.Statements.sec_stage2_slab.bef_nested)
    (hwv : Paper.Statements.sec_stage2_slab.window_vs_spacer) :
    Paper.Statements.sec_stage2_slab.good_window_sides := by
  intro V _ τ j k hg t ht
  obtain ⟨hj, hk, hg1, hg2⟩ := hg
  have hwvt := hwv V τ.toStage2Setting j k t hj hk ht
  have hs : 1 ≤ τ.s := by unfold Stage2Setting.s stage2SOf; omega
  have hsp : (τ.layout.spacer t).1 ≤ (τ.layout.spacer t).2 := by
    simp only [LayoutParams.spacer]
    have e : (t + 1) * τ.layout.period = t * τ.layout.period + τ.layout.period := by ring
    have hper : τ.layout.period = τ.layout.b * τ.layout.g + τ.layout.s := rfl
    show _ ≤ _
    have : τ.layout.s = τ.s := rfl
    omega
  have hw : (τ.layout.window j k).1 ≤ (τ.layout.window j k).2 + 1 := by
    simp only [LayoutParams.window]
    have : (k + 1) * τ.layout.g = k * τ.layout.g + τ.layout.g := by ring
    omega
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have htj : t + 1 ≤ j := by
      by_contra h
      have := hwvt.1 (by omega)
      simp only [IvBelow] at hb this
      omega
    exact (hg1 (by omega)).trans (hbn V τ t (j - 1) (by omega) (by omega))
  · have htj : j ≤ t := by
      by_contra h
      have := hwvt.2 (by omega)
      simp only [IvBelow, IvAbove] at hb this
      omega
    exact Disjoint.mono_right (hbn V τ j t htj ht) (hg2 (by omega))

/-- `lem:good-windows` (lines 7496-7498). -/
theorem lem_good_windows
    (hex : Paper.Statements.lem_good_windows.step_excluded)
    (hcnt : Paper.Statements.lem_good_windows.step_count) :
    Paper.Statements.lem_good_windows := by
  intro V _ τ j hj
  have h1 := hex V τ j hj
  have h2 := hcnt V τ j hj h1.1 h1.2
  omega

/-- Proof of `lem:good-windows` (lines 7501-7502): windows lie on one side of each adjacent slice. -/
theorem lem_good_windows.step_sides (hwv : Paper.Statements.sec_stage2_slab.window_vs_spacer) :
    Paper.Statements.lem_good_windows.step_sides := by
  intro V _ τ j k t hj hk ht htj
  have hm := τ.hsl.2.2.1 t ht
  simp only [ivSet, Finset.mem_Icc] at hm
  rcases htj with rfl | rfl
  · have := (hwv V τ.toStage2Setting (t + 1) k t hj hk ht).2 le_rfl
    simp only [IvAbove] at this
    right; omega
  · have := (hwv V τ.toStage2Setting t k t hj hk ht).1 le_rfl
    simp only [IvBelow] at this
    left; omega

/-- Proof of `lem:good-windows` (lines 7503-7504): each adjacent slice excludes at most `2r` windows. -/
theorem lem_good_windows.step_excluded
    (hsd : Paper.Statements.lem_good_windows.step_sides)
    (hwd : Paper.Statements.sec_stage2_slab.windows_disjoint)
    (hpv : Paper.Statements.sec_stage2_base.part_vertices)
    (hlay : Paper.Statements.eq_stage2_layout)
    (hwv : Paper.Statements.sec_stage2_slab.window_vs_spacer) :
    Paper.Statements.lem_good_windows.step_excluded := by
  intro V _ τ j hj
  have hh0 : 1 ≤ τ.layout.h0 := by
    show 1 ≤ closingH0 τ.w τ.ℓ
    unfold closingH0 closingL
    exact Nat.one_le_iff_ne_zero.2
      (Nat.pos_iff_ne_zero.1 (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos τ.hw 2))
        (pow_pos (Nat.succ_pos _) 2)))
  -- the windows of `T_j` are non-empty intervals of indices in `[0, ℓ']`
  have hwin : ∀ k < τ.b,
      (τ.layout.window j k).1 ≤ (τ.layout.window j k).2 ∧ (τ.layout.window j k).2 ≤ τ.ℓ' := by
    intro k hk
    have hb := (hlay V τ.toStage2Setting).1 j hj k hk τ.cH0 (Finset.mem_Icc.2 ⟨hh0, le_rfl⟩)
    have hℓ := τ.hℓ
    have hmem : (τ.layout.band j k τ.cH0).2 ∈ ivSet (τ.layout.band j k τ.cH0) := by
      simp only [ivSet, Finset.mem_Icc, LayoutParams.band]
      exact ⟨by show _ ≤ _ + τ.ℓ; omega, le_rfl⟩
    have h1 := Finset.mem_Ico.1 (hb.2 hmem)
    have h2 := Paper.Lib.Stage2b1.window_snd_eq_band_snd τ.layout j k hh0
    have h3 : (τ.layout.window j k).1 ≤ (τ.layout.band j k τ.layout.h0).2 + 1 := by
      simp only [LayoutParams.window, LayoutParams.band]
      omega
    exact ⟨by omega, by rw [h2]; exact h1.2⟩
  -- every vertex of `D₀[W]` lies in a cluster `S_i` with `i ∈ W`
  have hcl : ∀ k < τ.b, ∀ v ∈ τ.partV (τ.layout.window j k),
      ∃ i ∈ ivSet (τ.layout.window j k), v ∈ (τ.nf.S i).verts := by
    intro k hk v hv
    obtain ⟨h1, h2⟩ := hwin k hk
    have e := hpv V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal _ _ h1 h2
    unfold Stage2Normal.partV Stage2Normal.D0On at hv
    rw [e] at hv
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.1 hv
    exact ⟨i, hi, hvi⟩
  have hdis : ∀ k < τ.b, ∀ k' < τ.b, ∀ i, i ∈ ivSet (τ.layout.window j k) →
      i ∈ ivSet (τ.layout.window j k') → k = k' := by
    intro k hk k' hk' i hi hi'
    by_contra hne
    exact Finset.disjoint_left.1
      (hwd V τ.toStage2Setting j k j k' hj hk hj hk' (by simp [hne])) hi hi'
  refine ⟨fun h1j => ?_, fun hjP => ?_⟩
  · obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hslice := τ.hsl.1 t (by omega)
    have hS2 := hslice.2.2.2
    have hm := τ.hsl.2.2.1 t (by omega)
    simp only [ivSet, Finset.mem_Icc] at hm
    refine le_trans (Finset.card_le_card_of_forall_subsingleton
      (r := fun k i => i ∈ ivSet (τ.layout.window (t + 1) k)) ?_ ?_) hS2
    · intro k hk
      obtain ⟨hkb, hns⟩ := Finset.mem_filter.1 hk
      have hkb := Finset.mem_range.1 hkb
      obtain ⟨v, hv, hvB⟩ := Finset.not_subset.1 hns
      obtain ⟨i, hi, hvi⟩ := hcl k hkb v hv
      have hi' := Finset.mem_Icc.1 hi
      have hw := hwin k hkb
      have hsp := (hwv V τ.toStage2Setting (t + 1) k t hj hkb (by omega)).2 le_rfl
      simp only [IvAbove] at hsp
      have hside := hsd V τ (t + 1) k t hj hkb (by omega) (Or.inl rfl)
      refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_, v, hvi, hvB⟩, hi⟩
      rcases hside with h | h
      · omega
      · omega
    · intro i _ k₁ hk₁ k₂ hk₂
      exact hdis k₁ (Finset.mem_range.1 (Finset.mem_filter.1 hk₁.1).1) k₂
        (Finset.mem_range.1 (Finset.mem_filter.1 hk₂.1).1) i hk₁.2 hk₂.2
  · have hslice := τ.hsl.1 j hjP
    have hS1 := hslice.2.2.1
    have hm := τ.hsl.2.2.1 j hjP
    simp only [ivSet, Finset.mem_Icc] at hm
    refine le_trans (Finset.card_le_card_of_forall_subsingleton
      (r := fun k i => i ∈ ivSet (τ.layout.window j k)) ?_ ?_) hS1
    · intro k hk
      obtain ⟨hkb, hns⟩ := Finset.mem_filter.1 hk
      have hkb := Finset.mem_range.1 hkb
      obtain ⟨v, hv, hvB⟩ := Finset.not_disjoint_iff.1 hns
      obtain ⟨i, hi, hvi⟩ := hcl k hkb v hv
      have hi' := Finset.mem_Icc.1 hi
      have hw := hwin k hkb
      have hsp := (hwv V τ.toStage2Setting j k j hj hkb hjP).1 le_rfl
      simp only [IvBelow] at hsp
      have hside := hsd V τ j k j hj hkb hjP (Or.inr rfl)
      refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_, v, hvi, hvB⟩, hi⟩
      rcases hside with h | h
      · omega
      · omega
    · intro i _ k₁ hk₁ k₂ hk₂
      exact hdis k₁ (Finset.mem_range.1 (Finset.mem_filter.1 hk₁.1).1) k₂
        (Finset.mem_range.1 (Finset.mem_filter.1 hk₂.1).1) i hk₁.2 hk₂.2

/-- Proof of `lem:good-windows` (line 7505): at least `b - 4r = 4m₁` windows are good. -/
theorem lem_good_windows.step_count : Paper.Statements.lem_good_windows.step_count := by
  classical
  intro V _ τ j hj h1 h2
  refine ⟨?_, rfl⟩
  set B1 := (Finset.range τ.b).filter
    (fun k => 1 ≤ j ∧ ¬ τ.partV (τ.layout.window j k) ⊆ τ.Bef (τ.sl (j - 1))) with hB1
  set B2 := (Finset.range τ.b).filter
    (fun k => j ≤ τ.cP ∧ ¬ Disjoint (τ.partV (τ.layout.window j k)) (τ.Bef (τ.sl j))) with hB2
  have hc1 : B1.card ≤ 2 * τ.r := by
    by_cases hj1 : 1 ≤ j
    · refine le_trans (Finset.card_le_card ?_) (h1 hj1)
      intro k hk
      simp only [hB1, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.2⟩
    · have : B1 = ∅ := by
        rw [hB1, Finset.filter_eq_empty_iff]
        intro k _ h; exact hj1 h.1
      rw [this]; simp
  have hc2 : B2.card ≤ 2 * τ.r := by
    by_cases hjP : j ≤ τ.cP
    · refine le_trans (Finset.card_le_card ?_) (h2 hjP)
      intro k hk
      simp only [hB2, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.2⟩
    · have : B2 = ∅ := by
        rw [hB2, Finset.filter_eq_empty_iff]
        intro k _ h; exact hjP h.1
      rw [this]; simp
  have hsub : Finset.range τ.b ⊆
      (Finset.range τ.b).filter (fun k => τ.IsGoodWindow j k) ∪ B1 ∪ B2 := by
    intro k hk
    by_cases hg : τ.IsGoodWindow j k
    · simp [hg, hk]
    · have hkb := Finset.mem_range.1 hk
      unfold Stage2Slices.IsGoodWindow at hg
      simp only [not_and, not_imp] at hg
      have hg' := hg hj hkb
      by_cases hc : (1 ≤ j → τ.partV (τ.layout.window j k) ⊆ τ.Bef (τ.sl (j - 1)))
      · obtain ⟨hjP, hnd⟩ := hg' hc
        simp only [hB2, Finset.mem_union, Finset.mem_filter]
        exact Or.inr ⟨hk, hjP, hnd⟩
      · simp only [not_imp] at hc
        simp only [hB1, Finset.mem_union, Finset.mem_filter]
        exact Or.inl (Or.inr ⟨hk, hc.1, hc.2⟩)
  have := Finset.card_le_card hsub
  have h3 := Finset.card_union_le ((Finset.range τ.b).filter (fun k => τ.IsGoodWindow j k) ∪ B1) B2
  have h4 := Finset.card_union_le ((Finset.range τ.b).filter (fun k => τ.IsGoodWindow j k)) B1
  rw [Finset.card_range] at this
  unfold Stage2Slices.numGood
  convert (show τ.b ≤ ((Finset.range τ.b).filter (fun k => τ.IsGoodWindow j k)).card + 4 * τ.r by
    omega) using 3

/-- Lines 7508-7509: good windows `W₀ ⊆ T₀` and `W^∘ ⊆ T_{P+1}` exist. -/
theorem sec_stage2_slab.fix_end_windows (hgw : Paper.Statements.lem_good_windows) :
    Paper.Statements.sec_stage2_slab.fix_end_windows := by
  classical
  intro V _ τ
  have hm1 : 1 ≤ 4 * τ.cM1 := by
    show 1 ≤ 4 * closingM1 τ.w τ.ℓ
    unfold closingM1 closingL
    have : 0 < 2 ^ 20 * τ.w ^ 5 * (τ.ℓ + 1) ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos τ.hw 5)) (pow_pos (Nat.succ_pos _) 2)
    omega
  refine ⟨hm1, ?_⟩
  have hex : ∀ j, j ≤ τ.cP + 1 → ∃ k, τ.IsGoodWindow j k := by
    intro j hj
    have h := hgw V τ j hj
    unfold Stage2Slices.numGood at h
    obtain ⟨k, hk⟩ := Finset.card_pos.1
      (show 0 < ((Finset.range τ.b).filter (fun k => τ.IsGoodWindow j k)).card by omega)
    exact ⟨k, (Finset.mem_filter.1 hk).2⟩
  obtain ⟨k0, hk0⟩ := hex 0 (by omega)
  obtain ⟨kc, hkc⟩ := hex (τ.cP + 1) le_rfl
  exact ⟨⟨τ, k0, kc, hk0, hkc⟩, rfl⟩

/-- Line 7510: `h₀ ≥ 6w`, so the first `6w` bands exist. -/
theorem sec_stage2_slab.bands_exist (hh0 : Paper.Statements.eq_stage2_more.h0_ge) :
    Paper.Statements.sec_stage2_slab.bands_exist := by
  intro V _ σ
  have h := hh0 σ.w σ.ℓ σ.hw σ.hℓ
  exact ⟨h, Finset.Icc_subset_Icc le_rfl h⟩

/-! ## The slab -/

/-- `def:slab` (i): `Slab ⊆ V(Γ)`. -/
theorem def_slab.subset_Gamma : Paper.Statements.def_slab.subset_Gamma := by
  intro V _ τ v hv
  exact (Finset.mem_filter.1 (Finset.mem_sdiff.1 hv).1).1

/-- `def:slab` (iv): the retained forward paths form a linkage. -/
theorem def_slab.Fret_linkage : Paper.Statements.def_slab.Fret_linkage := by
  classical
  intro V _ τ
  exact Paper.Lib.IsLinkage.subset (Paper.Lib.IsXYLinkage.isLinkage τ.hF) (Finset.filter_subset _ _)

/-- Line 7535: `Ω^∘ ⊆ Ω^*` and `Bef(Ω^∘) ⊆ Bef(Ω^*)`. -/
theorem sec_stage2_slab.slab_nested (hbn : Paper.Statements.sec_stage2_slab.bef_nested) :
    Paper.Statements.sec_stage2_slab.slab_nested := by
  intro V _ τ
  exact ⟨Paper.Lib.Stage2b1.subset_of_succ_subset τ.sl τ.cP τ.hsl.2.1 (Nat.zero_le _) le_rfl,
    hbn V τ.toStage2Slices 0 τ.cP (Nat.zero_le _) le_rfl⟩

/-! ## `lem:ordered-middle` -/

/-- `lem:ordered-middle` (i). -/
theorem lem_ordered_middle.om_rows
    (hbands : Paper.Statements.lem_ordered_middle.om_rows.step_bands)
    (hslab : Paper.Statements.lem_ordered_middle.om_rows.step_slab)
    (hunion : Paper.Statements.lem_ordered_middle.om_rows.step_union)
    (harith : Paper.Statements.lem_ordered_middle.om_rows.step_union_arith)
    (hbe : Paper.Statements.sec_stage2_slab.bands_exist) :
    Paper.Statements.lem_ordered_middle.om_rows := by
  intro V _ τ
  by_cases hc : τ.HasCycle
  · exact Or.inl hc
  · right
    have hb := hbands V τ hc
    have hsub := (hbe V τ.toStage2Setting).2
    have h := hunion V τ (fun t ht => τ.hsl.2.2.2 t ht)
      (fun p hp => ⟨hb 0 (Nat.zero_le _) τ.k0 τ.hk0.2.1 p (hsub hp),
        hb (τ.cP + 1) le_rfl τ.kc τ.hkc.2.1 p (hsub hp)⟩) (hslab V τ hc)
    exact lt_of_le_of_lt h (harith τ.w τ.ℓ τ.hw τ.hℓ)

/-- Proof of `lem:ordered-middle` (i) (lines 7595-7598): "By the union bound over the `P+1` slices, the
`12w` bands ... and the slab". The union bound is the claim `sec_prelim_textbook.union_bound_card` (the
form for the counting measure, whose docstring names this use), a hypothesis; every count of a union
below is derived from it (for the union of two sets, with an index set of two elements). -/
theorem lem_ordered_middle.om_rows.step_union
    (hub : Paper.Statements.sec_prelim_textbook.union_bound_card) :
    Paper.Statements.lem_ordered_middle.om_rows.step_union := by
  classical
  intro V _ τ hns hbd hsl
  have hu2 : ∀ X Y : Finset (List V), (X ∪ Y).card ≤ X.card + Y.card := by
    intro X Y
    have h := hub (List V) Bool Finset.univ (fun b => if b then X else Y)
    have e : (Finset.univ : Finset Bool).biUnion (fun b => if b then X else Y) = X ∪ Y := by
      ext a; simp
    rw [e] at h
    simpa [add_comm] using h
  set A := (Finset.range (τ.cP + 1)).biUnion (fun t => τ.nonSimple (τ.sl t)) with hA
  set B := (Finset.Icc 1 (6 * τ.w)).biUnion (fun p =>
    τ.R.filter (fun a => ¬ τ.MeetsIv a (τ.B0 p)) ∪ τ.R.filter (fun a => ¬ τ.MeetsIv a (τ.Bc p)))
    with hB
  set C := τ.R.filter (fun a => ∀ v ∈ a, v ∉ τ.slab) with hC
  have hAc : A.card ≤ (τ.cP + 1) * (τ.w0 - 1) := by
    refine (hub (List V) ℕ _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => τ.w0 - 1) (fun t ht => ?_)).trans (by simp)
    have := hns t (by simp at ht; omega)
    omega
  have hBc : B.card ≤ 6 * τ.w * (2 * (τ.w0 - 1)) := by
    refine (hub (List V) ℕ _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 2 * (τ.w0 - 1)) (fun p hp => ?_)).trans (by simp)
    have := hbd p hp
    exact (hu2 _ _).trans (by omega)
  have hCc : C.card ≤ τ.w0 - 1 := by omega
  have hsub : τ.R.filter (fun a => ¬ τ.IsGoodRow a) ⊆ A ∪ B ∪ C := by
    intro a ha
    obtain ⟨haR, hng⟩ := Finset.mem_filter.1 ha
    unfold Stage2Slab.IsGoodRow at hng
    by_cases h1 : ∀ t ≤ τ.cP, IsSimpleAt a (τ.sl t)
    · by_cases h2 : ∀ p ∈ Finset.Icc 1 (6 * τ.w), τ.MeetsIv a (τ.B0 p) ∧ τ.MeetsIv a (τ.Bc p)
      · have h3 : ¬ ∃ v ∈ a, v ∈ τ.slab := fun h3 => hng ⟨h1, h2, h3⟩
        push Not at h3
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨haR, h3⟩)
      · push Not at h2
        obtain ⟨p, hp, hp'⟩ := h2
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        refine Finset.mem_biUnion.2 ⟨p, hp, ?_⟩
        by_cases hm : τ.MeetsIv a (τ.B0 p)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨haR, hp' hm⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨haR, hm⟩)
    · push Not at h1
      obtain ⟨t, ht, hts⟩ := h1
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_biUnion.2 ⟨t, Finset.mem_range.2 (by omega),
        Finset.mem_filter.2 ⟨haR, hts⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := hu2 (A ∪ B) C
  have h3 := hu2 A B
  have e : (τ.cP + 12 * τ.w + 2) * (τ.w0 - 1) =
      (τ.cP + 1) * (τ.w0 - 1) + 6 * τ.w * (2 * (τ.w0 - 1)) + (τ.w0 - 1) := by ring
  omega

/-- Proof of `lem:ordered-middle` (i) (lines 7597-7599): `(P+12w+2)(w₀-1) < 3w(P+2)+36w²`. -/
theorem lem_ordered_middle.om_rows.step_union_arith :
    Paper.Statements.lem_ordered_middle.om_rows.step_union_arith := by
  intro w ℓ hw _
  unfold closingW0
  generalize closingP w ℓ = P
  obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
  have e : 3 * (u + 1) - 1 = 3 * u + 2 := by omega
  rw [e]
  nlinarith

/-- `lem:ordered-middle` (ii). -/
theorem lem_ordered_middle.om_order
    (hss : Paper.Statements.lem_ordered_middle.om_order.step_sides)
    (hpre : Paper.Statements.lem_ordered_middle.om_order.step_prefix)
    (hli : Paper.Statements.sec_stage2_slab.lies_in_iff)
    (hcov : Paper.Statements.sec_stage2_slab.layout_cover)
    (hlb : Paper.Statements.sec_stage2_slab.layout_bounds) :
    Paper.Statements.lem_ordered_middle.om_order := by
  classical
  intro V _ τ a ha t t' htt ht' k k' hg' hg u hu v hv hlu hlv
  have hN : (τ.cP + 2) * τ.b * τ.cG + (τ.cP + 1) * τ.s < τ.ℓ' := by
    obtain ⟨h1, h2, -⟩ := hlb V τ.toStage2Setting
    exact_mod_cast lt_of_lt_of_le h1 h2
  have hU := hcov V τ.toStage2Setting
  have hpart : ∀ j kk x, j ≤ τ.cP + 1 → kk < τ.b → τ.LiesIn x (τ.layout.window j kk) →
      x ∈ τ.partV (τ.layout.window j kk) := by
    intro j kk x hj hkk hx
    have hne : (τ.layout.window j kk).1 ≤ (τ.layout.window j kk).2 := by
      have := Finset.mem_Icc.1 hx.2
      omega
    have hmem : (τ.layout.window j kk).2 ∈ ivSet (τ.layout.stretch j) :=
      Paper.Lib.Stage2b1.window_sub_stretch τ.layout j kk hkk (Finset.mem_Icc.2 ⟨hne, le_rfl⟩)
    have hc : (τ.layout.window j kk).2 ∈
        Finset.Icc 1 ((τ.cP + 2) * τ.b * τ.cG + (τ.cP + 1) * τ.s) := by
      rw [← hU]
      exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by omega), hmem⟩)
    have := (Finset.mem_Icc.1 hc).2
    exact (hli V τ.toStage2Normal x _ hne (by omega) hx.1).1 hx
  have hsd := hss V τ.toStage2Slices t t' htt ht'
  have hu' : u ∈ τ.Bef (τ.sl t) := hsd.1 k' hg' (hpart t' k' u ht' hg'.2.1 hlu)
  have hv' : v ∉ τ.Bef (τ.sl t) :=
    Finset.disjoint_left.1 (hsd.2 k hg) (hpart t k v (by omega) hg.2.1 hlv)
  obtain ⟨i, -, he⟩ := hpre V τ a ha t (by omega)
  have hui : u ∈ a.take i := by
    have : u ∈ a.toFinset ∩ τ.Bef (τ.sl t) := Finset.mem_inter.2 ⟨List.mem_toFinset.2 hu, hu'⟩
    rw [he] at this
    exact List.mem_toFinset.1 this
  have hvi : v ∉ a.take i := by
    intro h
    have : v ∈ (a.take i).toFinset := List.mem_toFinset.2 h
    rw [← he] at this
    exact hv' (Finset.mem_inter.1 this).2
  exact Paper.Lib.Stage2b1.precedes_of_mem_take hui hv hvi

/-- Proof of `lem:ordered-middle` (ii) (line 7603). -/
theorem lem_ordered_middle.om_order.step_sides (hbn : Paper.Statements.sec_stage2_slab.bef_nested) :
    Paper.Statements.lem_ordered_middle.om_order.step_sides := by
  intro V _ τ t t' htt ht'
  refine ⟨fun k' hg' => ?_, fun k hg => hg.2.2.2 (by omega)⟩
  exact (hg'.2.2.1 (by omega)).trans (hbn V τ t (t' - 1) (by omega) (by omega))

/-- Proof of `lem:ordered-middle` (ii) (line 7604). -/
theorem lem_ordered_middle.om_order.step_prefix (hoc : Paper.Statements.lem_order_at_cut.ii) :
    Paper.Statements.lem_ordered_middle.om_order.step_prefix := by
  classical
  intro V _ τ a ha t ht
  obtain ⟨haR, hgood⟩ := Finset.mem_filter.1 ha
  exact (hoc V (linkUnion τ.R0 τ.D0) τ.D0 τ.R (τ.sl t) (Paper.Lib.isSubgraph_union_right _ _)
    τ.hR.1 (τ.hsl.1 t ht).1.1 a haR (hgood.1 t ht)).1

/-- `lem:ordered-middle` (iii). -/
theorem lem_ordered_middle.om_slab
    (hgs : Paper.Statements.sec_stage2_slab.good_window_sides)
    (hwv : Paper.Statements.sec_stage2_slab.window_vs_spacer) :
    Paper.Statements.lem_ordered_middle.om_slab := by
  intro V _ τ
  have hW0 : Disjoint (τ.partV τ.W0) (τ.Bef τ.Ωs) :=
    (hgs V τ.toStage2Slices 0 τ.k0 τ.hk0 0 (Nat.zero_le _)).2
      ((hwv V τ.toStage2Setting 0 τ.k0 0 (Nat.zero_le _) τ.hk0.2.1 (Nat.zero_le _)).1 le_rfl)
  have hWc : τ.partV τ.Wc ⊆ τ.Bef τ.Ωc :=
    (hgs V τ.toStage2Slices (τ.cP + 1) τ.kc τ.hkc τ.cP le_rfl).1
      ((hwv V τ.toStage2Setting (τ.cP + 1) τ.kc τ.cP le_rfl τ.hkc.2.1 le_rfl).2 le_rfl)
  refine ⟨fun j k h1 hP hg => ?_, hW0, hWc, Disjoint.mono_right Finset.sdiff_subset hW0,
    Disjoint.mono_left hWc Finset.disjoint_sdiff⟩
  intro x hx
  have hin := (hgs V τ.toStage2Slices j k hg 0 (Nat.zero_le _)).1
    ((hwv V τ.toStage2Setting j k 0 (by omega) hg.2.1 (Nat.zero_le _)).2 (by omega)) hx
  have hout := (hgs V τ.toStage2Slices j k hg τ.cP le_rfl).2
    ((hwv V τ.toStage2Setting j k τ.cP (by omega) hg.2.1 le_rfl).1 hP)
  exact Finset.mem_sdiff.2 ⟨hin, Finset.disjoint_left.1 hout hx⟩

/-- Proof of `lem:ordered-middle` (iv), (v) (lines 7613-7615): two nested prefixes (suffixes). -/
theorem lem_ordered_middle.om_row_forward.step_prefixes
    (hii : Paper.Statements.lem_order_at_cut.ii)
    (hi : Paper.Statements.lem_order_at_cut.i)
    (hsn : Paper.Statements.sec_stage2_slab.slab_nested) :
    Paper.Statements.lem_ordered_middle.om_row_forward.step_prefixes := by
  classical
  intro V _ τ
  have hBef := (hsn V τ).2
  have hBef' : ∀ Q : List V, Q.toFinset ∩ τ.Bef τ.Ωc ⊆ Q.toFinset ∩ τ.Bef τ.Ωs := fun Q x hx =>
    Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).1, hBef (Finset.mem_inter.1 hx).2⟩
  have hG : τ.D0.IsSubgraph (linkUnion τ.R0 τ.D0) := Paper.Lib.isSubgraph_union_right _ _
  have hsl0 := τ.hsl.1 0 (Nat.zero_le _)
  have hslP := τ.hsl.1 τ.cP le_rfl
  refine ⟨fun a ha => ?_, fun F hF => ?_⟩
  · obtain ⟨haR, hgood⟩ := Finset.mem_filter.1 ha
    exact ⟨(hii V _ τ.D0 τ.R _ hG τ.hR.1 hsl0.1.1 a haR (hgood.1 0 (Nat.zero_le _))).1,
      (hii V _ τ.D0 τ.R _ hG τ.hR.1 hslP.1.1 a haR (hgood.1 τ.cP le_rfl)).1, hBef' a⟩
  · obtain ⟨hFF, hret⟩ := Finset.mem_filter.1 hF
    have hFp : IsPath τ.D0 F := Paper.Lib.IsXYLinkage.isPath τ.hF hFF
    have hX0 : F.toFinset ∩ xSet τ.R τ.D0 τ.Ωs = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.1 (Disjoint.mono_right Finset.subset_union_left hret)
    have hXP : F.toFinset ∩ xSet τ.R τ.D0 τ.Ωc = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.1 (Disjoint.mono_right Finset.subset_union_right hret)
    exact ⟨hi V _ τ.D0 τ.R _ hG τ.hR.1 hsl0.1.1 hsl0.1 F hFp hX0,
      hi V _ τ.D0 τ.R _ hG τ.hR.1 hslP.1.1 hslP.1 F hFp hXP, hBef' F⟩

/-- Proof of `lem:ordered-middle` (iv), (v) (lines 7616-7618): the paths meet the slab. -/
theorem lem_ordered_middle.om_row_forward.step_meets_slab
    (hfw : Paper.Statements.eq_stage2_forward)
    (hos : Paper.Statements.lem_ordered_middle.om_slab)
    (hgw : Paper.Statements.lem_good_windows)
    (hP : Paper.Statements.eq_stage2_more.P_pos)
    (hlay : Paper.Statements.eq_stage2_layout) :
    Paper.Statements.lem_ordered_middle.om_row_forward.step_meets_slab := by
  classical
  intro V _ τ
  refine ⟨fun a ha => ?_, fun F hF => ?_⟩
  · obtain ⟨v, hva, hv⟩ := (Finset.mem_filter.1 ha).2.2.2
    exact ⟨v, hva, (Finset.mem_sdiff.1 hv).1, (Finset.mem_sdiff.1 hv).2⟩
  · have hP1 := hP τ.w τ.ℓ τ.hw τ.hℓ
    have hm1 : 1 ≤ 4 * τ.cM1 := by
      show 1 ≤ 4 * closingM1 τ.w τ.ℓ
      unfold closingM1 closingL
      have : 0 < 2 ^ 20 * τ.w ^ 5 * (τ.ℓ + 1) ^ 2 :=
        Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos τ.hw 5)) (pow_pos (Nat.succ_pos _) 2)
      omega
    have hh0 : 1 ≤ τ.cH0 := by
      show 1 ≤ closingH0 τ.w τ.ℓ
      unfold closingH0 closingL
      have : 0 < 2 ^ 10 * τ.w ^ 2 * (τ.ℓ + 1) ^ 2 :=
        Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos τ.hw 2)) (pow_pos (Nat.succ_pos _) 2)
      omega
    have h := hgw V τ.toStage2Slices 1 (by omega)
    unfold Stage2Slices.numGood at h
    obtain ⟨k, hk⟩ := Finset.card_pos.1
      (show 0 < ((Finset.range τ.b).filter (fun k => τ.IsGoodWindow 1 k)).card by omega)
    have hg := (Finset.mem_filter.1 hk).2
    have hband := ((hlay V τ.toStage2Setting).1 1 (by omega) k hg.2.1 1
      (Finset.mem_Icc.2 ⟨le_rfl, hh0⟩)).2
    have hℓ := τ.hℓ
    have hib : (τ.layout.window 1 k).1 ∈ ivSet (τ.layout.band 1 k 1) := by
      simp only [ivSet, Finset.mem_Icc, LayoutParams.band, LayoutParams.window]
      show _ ∧ _ ≤ _ + τ.ℓ
      omega
    have hiw := Paper.Lib.Stage2b1.band_sub_window τ.layout 1 k 1 le_rfl hh0 hib
    have hiℓ : (τ.layout.window 1 k).1 ≤ τ.ℓ' := (Finset.mem_Ico.1 (hband hib)).2.le
    obtain ⟨v, hvF, hvS⟩ := hfw V τ.toStage2Forward F (Finset.mem_filter.1 hF).1 _ hiℓ
    have hvW : v ∈ τ.partV (τ.layout.window 1 k) := Paper.Lib.Stage2b1.mem_part_of_mem_S τ.nf hiw hvS
    have hvs := (hos V τ).1 1 k le_rfl hP1 hg hvW
    exact ⟨v, hvF, (Finset.mem_sdiff.1 hvs).1, (Finset.mem_sdiff.1 hvs).2⟩

/-- Proof of `lem:ordered-middle` (iv), (v) (lines 7619-7620): the slab subpaths. "This difference
induces `a^-`" uses tacitly that the difference, a subpath `Q[u,w]`, is a path and a subgraph of `Q`
(`sec_prelim_digraphs.subpath_wd`), and that an arc of the path between two vertices of the subpath is an
arc of the subpath (`obs_subpath.i_arcs`). -/
theorem lem_ordered_middle.om_row_forward.step_interval
    (hpre : Paper.Statements.lem_ordered_middle.om_row_forward.step_prefixes)
    (hms : Paper.Statements.lem_ordered_middle.om_row_forward.step_meets_slab)
    (hop : Paper.Statements.obs_prefix.ii)
    (hsa : Paper.Statements.obs_subpath.i_arcs)
    (hswd : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_ordered_middle.om_row_forward.step_interval := by
  classical
  intro V _ τ
  have key : ∀ (Q : List V) (D : Digraph V), IsPath D Q →
      IsEmptyOrSubpath Q ((Q.toFinset ∩ τ.Bef τ.Ωs) \ (Q.toFinset ∩ τ.Bef τ.Ωc)) →
      (∃ v ∈ Q, v ∈ τ.Bef τ.Ωs ∧ v ∉ τ.Bef τ.Ωc) →
      τ.slabSub Q ≠ [] ∧ IsSubpath Q (τ.slabSub Q) ∧
        listGraph (τ.slabSub Q) = (listGraph Q).induce τ.slab ∧
        (τ.slabSub Q).toFinset = Q.toFinset ∩ τ.slab := by
    intro Q D hQ hsub hmeet
    have hset : (Q.toFinset ∩ τ.Bef τ.Ωs) \ (Q.toFinset ∩ τ.Bef τ.Ωc) = Q.toFinset ∩ τ.slab := by
      ext x
      simp only [Stage2Slab.slab, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [hset] at hsub
    obtain ⟨v, hvQ, hv1, hv2⟩ := hmeet
    rcases hsub with h | ⟨Y, hY, hYset⟩
    · exfalso
      have : v ∈ Q.toFinset ∩ τ.slab :=
        Finset.mem_inter.2 ⟨List.mem_toFinset.2 hvQ, Finset.mem_sdiff.2 ⟨hv1, hv2⟩⟩
      rw [h] at this
      simp at this
    · obtain ⟨u, w, hu, huw, rfl⟩ := hY
      have hinf := Paper.Lib.subpath_infix Q u w
      have hnd := hQ.2
      have hS : ∀ x ∈ Q, x ∈ τ.slab ↔ x ∈ subpath Q u w := by
        intro x hx
        have h1 : x ∈ Q.toFinset ∩ τ.slab ↔ x ∈ (subpath Q u w).toFinset := by rw [hYset]
        simpa [hx] using h1
      have hfilt : τ.slabSub Q = subpath Q u w :=
        Paper.Lib.Stage2b1.filter_eq_of_infix hnd hinf _ (fun x hx => by simpa using hS x hx)
      have hne : subpath Q u w ≠ [] :=
        Paper.Lib.subpath_ne_nil hu (Paper.Lib.idxOf_le_of_eq_or_precedes hnd huw)
      refine ⟨hfilt ▸ hne, ⟨u, w, hu, huw, hfilt⟩, ?_, ?_⟩
      · rw [hfilt]
        exact Paper.Lib.Stage2b1.listGraph_eq_induce_of_infix hsa hswd hnd hu huw _ hS
      · rw [hfilt, ← hYset]
  refine ⟨fun a ha => ?_, fun F hF => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (hpre V τ).1 a ha
    have hp : IsPath (linkUnion τ.R0 τ.D0) a := τ.hR.1.1 a (Finset.mem_filter.1 ha).1
    exact key a _ hp ((hop V _ a hp).2.2.1 _ _ h2 h1 h3) ((hms V τ).1 a ha)
  · obtain ⟨h1, h2, h3⟩ := (hpre V τ).2 F hF
    have hp : IsPath τ.D0 F := Paper.Lib.IsXYLinkage.isPath τ.hF (Finset.mem_filter.1 hF).1
    exact key F _ hp ((hop V _ F hp).2.2.2 _ _ h2 h1 h3) ((hms V τ).2 F hF)

/-- Proof of `lem:ordered-middle` (iv), (v) (lines 7621-7623): the order statements. The paper's
sentence "The smaller prefix precedes this interval" refers to the interval of `step_interval`, which is
therefore a hypothesis (`_hint`); the Lean proof does not need it, since the order statements follow from
the two prefixes alone (a slab vertex lies in the larger and not in the smaller prefix). -/
theorem lem_ordered_middle.om_row_forward.step_order
    (_hint : Paper.Statements.lem_ordered_middle.om_row_forward.step_interval)
    (hpre : Paper.Statements.lem_ordered_middle.om_row_forward.step_prefixes)
    (hos : Paper.Statements.lem_ordered_middle.om_slab)
    (hli : Paper.Statements.sec_stage2_slab.lies_in_iff)
    (hcov : Paper.Statements.sec_stage2_slab.layout_cover)
    (hlb : Paper.Statements.sec_stage2_slab.layout_bounds) :
    Paper.Statements.lem_ordered_middle.om_row_forward.step_order := by
  intro V _ τ
  have hN : (τ.cP + 2) * τ.b * τ.cG + (τ.cP + 1) * τ.s < τ.ℓ' := by
    obtain ⟨h1, h2, -⟩ := hlb V τ.toStage2Setting
    exact_mod_cast lt_of_lt_of_le h1 h2
  have hU := hcov V τ.toStage2Setting
  have hpart : ∀ j kk x, j ≤ τ.cP + 1 → kk < τ.b → τ.LiesIn x (τ.layout.window j kk) →
      x ∈ τ.partV (τ.layout.window j kk) := by
    intro j kk x hj hkk hx
    have hne : (τ.layout.window j kk).1 ≤ (τ.layout.window j kk).2 := by
      have := Finset.mem_Icc.1 hx.2
      omega
    have hmem : (τ.layout.window j kk).2 ∈ ivSet (τ.layout.stretch j) :=
      Paper.Lib.Stage2b1.window_sub_stretch τ.layout j kk hkk (Finset.mem_Icc.2 ⟨hne, le_rfl⟩)
    have hc : (τ.layout.window j kk).2 ∈
        Finset.Icc 1 ((τ.cP + 2) * τ.b * τ.cG + (τ.cP + 1) * τ.s) := by
      rw [← hU]
      exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by omega), hmem⟩)
    have := (Finset.mem_Icc.1 hc).2
    exact (hli V τ.toStage2Normal x _ hne (by omega) hx.1).1 hx
  obtain ⟨-, hW0, hWc, -, -⟩ := hos V τ
  have hWc' : ∀ u, τ.LiesIn u τ.Wc → u ∈ τ.Bef τ.Ωc := fun u hu =>
    hWc (hpart _ _ u le_rfl τ.hkc.2.1 hu)
  have hW0' : ∀ u, τ.LiesIn u τ.W0 → u ∉ τ.Bef τ.Ωs := fun u hu =>
    Finset.disjoint_left.1 hW0 (hpart _ _ u (Nat.zero_le _) τ.hk0.2.1 hu)
  have hslab : ∀ Q : List V, ∀ v ∈ τ.slabSub Q, v ∈ Q ∧ v ∈ τ.Bef τ.Ωs ∧ v ∉ τ.Bef τ.Ωc := by
    intro Q v hv
    obtain ⟨hvQ, hvs⟩ := List.mem_filter.1 hv
    have := Finset.mem_sdiff.1 (of_decide_eq_true hvs)
    exact ⟨hvQ, this⟩
  have memset : ∀ (Q L : List V) (X : Finset V), Q.toFinset ∩ X = L.toFinset → ∀ x ∈ Q,
      (x ∈ X ↔ x ∈ L) := by
    intro Q L X h x hx
    constructor
    · intro hxX
      have : x ∈ Q.toFinset ∩ X := Finset.mem_inter.2 ⟨List.mem_toFinset.2 hx, hxX⟩
      rw [h] at this
      exact List.mem_toFinset.1 this
    · intro hxL
      have : x ∈ L.toFinset := List.mem_toFinset.2 hxL
      rw [← h] at this
      exact (Finset.mem_inter.1 this).2
  refine ⟨fun a ha => ?_, fun F hF => ?_⟩
  · obtain ⟨⟨i, -, hi⟩, ⟨i', -, hi'⟩, -⟩ := (hpre V τ).1 a ha
    have h1 : ∀ u ∈ a, u ∈ τ.Bef τ.Ωc → ∀ v ∈ τ.slabSub a, Precedes a u v := by
      intro u hu huB v hv
      obtain ⟨hva, -, hv2⟩ := hslab a v hv
      exact Paper.Lib.Stage2b1.precedes_of_mem_take ((memset a _ _ hi' u hu).1 huB) hva
        (fun h => hv2 ((memset a _ _ hi' v hva).2 h))
    have h2 : ∀ u ∈ a, u ∉ τ.Bef τ.Ωs → ∀ v ∈ τ.slabSub a, Precedes a v u := by
      intro u hu huB v hv
      obtain ⟨hva, hv1, -⟩ := hslab a v hv
      exact Paper.Lib.Stage2b1.precedes_of_mem_take ((memset a _ _ hi v hva).1 hv1) hu
        (fun h => huB ((memset a _ _ hi u hu).2 h))
    exact ⟨h1, h2, fun u hu hl => h1 u hu (hWc' u hl), fun u hu hl => h2 u hu (hW0' u hl)⟩
  · obtain ⟨⟨i, -, hi⟩, ⟨i', -, hi'⟩, -⟩ := (hpre V τ).2 F hF
    have h1 : ∀ u ∈ F, u ∉ τ.Bef τ.Ωs → ∀ v ∈ τ.slabSub F, Precedes F u v := by
      intro u hu huB v hv
      obtain ⟨hvF, hv1, -⟩ := hslab F v hv
      exact Paper.Lib.Stage2b1.precedes_of_not_mem_drop hu
        (fun h => huB ((memset F _ _ hi u hu).2 h)) ((memset F _ _ hi v hvF).1 hv1)
    have h2 : ∀ u ∈ F, u ∈ τ.Bef τ.Ωc → ∀ v ∈ τ.slabSub F, Precedes F v u := by
      intro u hu huB v hv
      obtain ⟨hvF, -, hv2⟩ := hslab F v hv
      exact Paper.Lib.Stage2b1.precedes_of_not_mem_drop hvF
        (fun h => hv2 ((memset F _ _ hi' v hvF).2 h)) ((memset F _ _ hi' u hu).1 huB)
    exact ⟨h1, h2, fun u hu hl => h1 u hu (hW0' u hl), fun u hu hl => h2 u hu (hWc' u hl)⟩

/-- `lem:ordered-middle` (iv). -/
theorem lem_ordered_middle.om_row
    (hint : Paper.Statements.lem_ordered_middle.om_row_forward.step_interval)
    (hord : Paper.Statements.lem_ordered_middle.om_row_forward.step_order) :
    Paper.Statements.lem_ordered_middle.om_row := by
  intro V _ τ a ha
  exact ⟨(hint V τ).1 a ha, (hord V τ).1 a ha⟩

/-- `lem:ordered-middle` (v). -/
theorem lem_ordered_middle.om_forward
    (hint : Paper.Statements.lem_ordered_middle.om_row_forward.step_interval)
    (hord : Paper.Statements.lem_ordered_middle.om_row_forward.step_order) :
    Paper.Statements.lem_ordered_middle.om_forward := by
  intro V _ τ F hF
  exact ⟨(hint V τ).2 F hF, (hord V τ).2 F hF⟩

/-- `lem:ordered-middle` (vi). -/
theorem lem_ordered_middle.om_linkages
    (hsl : Paper.Statements.lem_ordered_middle.om_linkages.step_linkages)
    (hsr : Paper.Statements.lem_ordered_middle.om_linkages.step_retained)
    (hhs : Paper.Statements.eq_stage2_more.h_sub)
    (hval : Paper.Statements.sec_stage2_params.setting_values) :
    Paper.Statements.lem_ordered_middle.om_linkages := by
  intro V _ τ
  obtain ⟨hC, hCi, hV, hVi⟩ := hsl V τ
  obtain ⟨-, hret⟩ := hsr V τ
  have hr := (hval V τ.toStage2Setting).1
  have hcardV : τ.Vcal.card = τ.Fret.card := Finset.card_image_of_injOn hVi
  refine ⟨hC, Finset.card_image_of_injOn hCi, hCi, hV, by rw [hcardV]; exact hret, ?_, hVi⟩
  have := hhs τ.w τ.ℓ τ.hw τ.hℓ
  rw [← hr] at this
  exact this

/-- Proof of `lem:ordered-middle` (vi) (lines 7626-7627). Tacit uses: the slab subpaths are paths
(`sec_prelim_digraphs.subpath_wd`), and the linkages of `D̄` and of `D₀` are linkages of `D` because the
paths of `𝓡₀ ⊆ 𝓚` and of the linkages of the base path are subgraphs of `D`
(`sec_prelim_digraphs.path_subgraph`). -/
theorem lem_ordered_middle.om_linkages.step_linkages
    (hrow : Paper.Statements.lem_ordered_middle.om_row)
    (hfwd : Paper.Statements.lem_ordered_middle.om_forward)
    (hro : Paper.Statements.sec_stage2_linkages.rows_order)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (hswd : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_ordered_middle.om_linkages.step_linkages := by
  classical
  intro V _ τ
  obtain ⟨-, -, -, hRl, hsubD⟩ := hro V τ.toStage2Rows
  have hDbar : τ.Dbar.IsSubgraph τ.D :=
    Paper.Lib.union_isSubgraph
      (Paper.Lib.IsLinkage.linkGraph_isSubgraph hps
        (Paper.Lib.IsLinkage.subset (Paper.Lib.IsXYLinkage.isLinkage τ.hK) τ.hR0))
      (Paper.Lib.Stage2b1.part_isSubgraph hps τ.hbase)
  have hRD : IsLinkage τ.D τ.R := Paper.Lib.IsLinkage.mono (Paper.Lib.IsSubgraph.trans hsubD hDbar) hRl
  have hFD : IsLinkage τ.D τ.Fret :=
    Paper.Lib.IsLinkage.mono (Paper.Lib.Stage2b1.part_isSubgraph hps τ.hnf)
      (Paper.Lib.IsLinkage.subset (Paper.Lib.IsXYLinkage.isLinkage τ.hF) (Finset.filter_subset _ _))
  have hsubl : ∀ Q : List V, (τ.slabSub Q).toFinset ⊆ Q.toFinset := fun Q x hx =>
    List.mem_toFinset.2 (List.mem_of_mem_filter (List.mem_toFinset.1 hx))
  have gen : ∀ M : Finset (List V), IsLinkage τ.D M →
      (∀ Q ∈ M, τ.slabSub Q ≠ [] ∧ IsSubpath Q (τ.slabSub Q)) →
      IsLinkage τ.D (M.image τ.slabSub) ∧ Set.InjOn τ.slabSub (M : Set (List V)) := by
    intro M hM hsp
    have hinj : Set.InjOn τ.slabSub (M : Set (List V)) := by
      intro Q hQ Q' hQ' he
      by_contra hne
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hsp Q hQ).1
      have hx' : x ∈ τ.slabSub Q' := he ▸ hx
      exact Finset.disjoint_left.1 (Paper.Lib.IsLinkage.disjoint hM hQ hQ' hne)
        (List.mem_toFinset.2 (List.mem_of_mem_filter hx))
        (List.mem_toFinset.2 (List.mem_of_mem_filter hx'))
    refine ⟨⟨fun Y hY => ?_, fun Y hY Y' hY' hne => ?_⟩, hinj⟩
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hY
      obtain ⟨u, v, hu, huv, he⟩ := (hsp Q hQ).2
      rw [he]
      exact Paper.Lib.IsPath.subpath hswd (hM.1 Q hQ) hu huv
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hY)
      obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hY')
      have hQQ : Q ≠ Q' := fun h => hne (h ▸ rfl)
      exact Disjoint.mono (hsubl Q) (hsubl Q') (Paper.Lib.IsLinkage.disjoint hM hQ hQ' hQQ)
  obtain ⟨h1, h2⟩ := gen τ.goodRows (Paper.Lib.IsLinkage.subset hRD (Finset.filter_subset _ _))
    (fun a ha => ⟨(hrow V τ a ha).1.1, (hrow V τ a ha).1.2.1⟩)
  obtain ⟨h3, h4⟩ := gen τ.Fret hFD (fun F hF => ⟨(hfwd V τ F hF).1.1, (hfwd V τ F hF).1.2.1⟩)
  exact ⟨h1, h2, h3, h4⟩

/-- Proof of `lem:ordered-middle` (vi) (lines 7628-7629). -/
theorem lem_ordered_middle.om_linkages.step_retained :
    Paper.Statements.lem_ordered_middle.om_linkages.step_retained := by
  classical
  intro V _ τ
  have hX : (τ.Xs τ.Ωs ∪ τ.Xs τ.Ωc).card ≤ 4 * τ.r := by
    have h1 : (τ.Xs τ.Ωs).card ≤ 2 * τ.r := (τ.hsl.1 0 (Nat.zero_le _)).2.1
    have h2 : (τ.Xs τ.Ωc).card ≤ 2 * τ.r := (τ.hsl.1 τ.cP le_rfl).2.1
    have := Finset.card_union_le (τ.Xs τ.Ωs) (τ.Xs τ.Ωc)
    omega
  refine ⟨hX, ?_⟩
  have hFl := Paper.Lib.IsXYLinkage.isLinkage τ.hF
  have hnr : (τ.F.filter (fun F => ¬ τ.IsRetained F)).card ≤ (τ.Xs τ.Ωs ∪ τ.Xs τ.Ωc).card := by
    refine Finset.card_le_card_of_forall_subsingleton (r := fun F x => x ∈ F) ?_ ?_
    · intro F hF
      obtain ⟨-, hnr⟩ := Finset.mem_filter.1 hF
      unfold Stage2Slab.IsRetained at hnr
      obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.1 hnr
      exact ⟨x, hx2, List.mem_toFinset.1 hx1⟩
    · intro x _ F1 hF1 F2 hF2
      by_contra hne
      exact Finset.disjoint_left.1
        (Paper.Lib.IsLinkage.disjoint hFl (Finset.mem_filter.1 hF1.1).1 (Finset.mem_filter.1 hF2.1).1 hne)
        (List.mem_toFinset.2 hF1.2) (List.mem_toFinset.2 hF2.2)
  have hsum := Finset.card_filter_add_card_filter_not (s := τ.F) (fun F => τ.IsRetained F)
  have hFc := τ.hFcard
  have hFret : τ.Fret = τ.F.filter (fun F => τ.IsRetained F) := by
    unfold Stage2Slab.Fret
    congr
  have h' : τ.F.card ≤ τ.Fret.card + 4 * τ.r := by
    rw [hFret]
    omega
  have h'' : (τ.F.card : ℝ) ≤ τ.Fret.card + 4 * τ.r := by exact_mod_cast h'
  linarith

/-- Caption of `fig:stage2-return` (line 7904). -/
theorem fig_stage2_return.order
    (hrow : Paper.Statements.lem_ordered_middle.om_row)
    (hfwd : Paper.Statements.lem_ordered_middle.om_forward) :
    Paper.Statements.fig_stage2_return.order := by
  classical
  intro V _ τ
  refine ⟨fun a ha u hu v hv hlu hlv => ?_, fun F hF u hu v hv hlu hlv => ?_⟩
  · obtain ⟨⟨hne, -⟩, -, -, h3, h4⟩ := hrow V τ a ha
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    have hnd : a.Nodup := (τ.hR.1.1 a (Finset.mem_filter.1 ha).1).2
    exact Paper.Lib.Precedes.trans hnd (h3 u hu hlu x hx) (h4 v hv hlv x hx)
  · obtain ⟨⟨hne, -⟩, -, -, h3, h4⟩ := hfwd V τ F hF
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    have hnd : F.Nodup := (Paper.Lib.IsXYLinkage.isPath τ.hF (Finset.mem_filter.1 hF).1).2
    exact Paper.Lib.Precedes.trans hnd (h3 u hu hlu x hx) (h4 v hv hlv x hx)

/-! ## `thm:hole`: steps -/

/-- Proof of `thm:hole` (line 7651): the two families of a hole. -/
theorem thm_hole.step_families
    (hom : Paper.Statements.lem_ordered_middle.om_linkages)
    (hn1 : Paper.Statements.eq_stage2_hole_reserves.n1_eq) :
    Paper.Statements.thm_hole.step_families := by
  intro V _ τ Lc R2 hh
  obtain ⟨hL, hR, hLc, hRc, hdis⟩ := hh
  obtain ⟨hC, -, hCi, hV, -, -, -⟩ := hom V τ
  refine ⟨Paper.Lib.IsLinkage.subset hV hL,
    Paper.Lib.IsLinkage.subset hC (Finset.image_subset_image hR), hdis, hLc, ?_,
    hn1 τ.w τ.ℓ τ.hw τ.hℓ⟩
  unfold Stage2Slab.slabSubs
  rw [Finset.card_image_of_injOn (hCi.mono (Finset.coe_subset.2 hR))]
  exact hRc

/-- Proof of `thm:hole` (lines 7652-7654): the lines of `𝓛` meet every cluster of a good window. -/
theorem thm_hole.step_lines_meet_clusters
    (hos : Paper.Statements.lem_ordered_middle.om_slab)
    (hfw : Paper.Statements.eq_stage2_forward)
    (hlay : Paper.Statements.eq_stage2_layout) :
    Paper.Statements.thm_hole.step_lines_meet_clusters := by
  intro V _ τ Lc R2 hh j k hj hjP hg
  have hsl := (hos V τ).1 j k hj hjP hg
  refine ⟨hsl, fun x hx i hi => ?_⟩
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 (hh.1 hx)
  have hh0 := Paper.Lib.Stage2b1.closingH0_pos τ.ℓ τ.hw
  have hwb := Paper.Lib.Stage2b1.window_bounds_of_band τ.layout j k τ.ℓ' (by have := τ.hℓ; exact
    (show 1 ≤ τ.ℓ by omega)) hh0
    ((hlay V τ.toStage2Setting).1 j (by omega) k hg.2.1 τ.cH0 (Finset.mem_Icc.2 ⟨hh0, le_rfl⟩)).2
  have hiℓ : i ≤ τ.ℓ' := le_trans (Finset.mem_Icc.1 hi).2 hwb.2
  classical
  obtain ⟨v, hvF, hvS⟩ := hfw V τ.toStage2Forward F (Finset.mem_filter.1 hF).1 i hiℓ
  have hvW : v ∈ τ.partV (τ.layout.window j k) := Paper.Lib.Stage2b1.mem_part_of_mem_S τ.nf hi hvS
  exact ⟨v, List.mem_filter.2 ⟨hvF, decide_eq_true (hsl hvW)⟩, hvS⟩

/-- Proof of `thm:hole` (lines 7657-7659): the path `Q_W` of `lem:spaced-path`. -/
theorem thm_hole.step_choose
    (hlm : Paper.Statements.thm_hole.step_lines_meet_clusters)
    (hb : Paper.Statements.eq_stage2_bands)
    (hsp : Paper.Statements.lem_spaced_path)
    (hfw : Paper.Statements.sec_stage2_base.f_well_defined)
    (hlay : Paper.Statements.eq_stage2_layout) :
    Paper.Statements.thm_hole.step_choose := by
  intro V _ τ Lc R2 hh Fs hFs _ j k hj hjP hg
  have hlm' := (hlm V τ Lc R2 hh j k hj hjP hg).2
  have hℓ := τ.hℓ
  have hh0 := Paper.Lib.Stage2b1.closingH0_pos τ.ℓ τ.hw
  have hband : ∀ p ∈ Finset.Icc 1 τ.cH0,
      (τ.layout.band j k p).1 ∈ ivSet (τ.layout.band j k p) ∧ (τ.layout.band j k p).1 < τ.ℓ' ∧
        (τ.layout.band j k p).1 ∈ ivSet (τ.layout.window j k) := by
    intro p hp
    have hmem : (τ.layout.band j k p).1 ∈ ivSet (τ.layout.band j k p) := by
      simp only [ivSet, Finset.mem_Icc, LayoutParams.band]
      exact ⟨le_rfl, by show _ ≤ _ + τ.ℓ; omega⟩
    have := ((hlay V τ.toStage2Setting).1 j (by omega) k hg.2.1 p hp).2 hmem
    exact ⟨hmem, (Finset.mem_Ico.1 this).2, Paper.Lib.Stage2b1.band_sub_window τ.layout j k p
      (Finset.mem_Icc.1 hp).1 (Finset.mem_Icc.1 hp).2 hmem⟩
  have hex : ∀ p ∈ Finset.Icc 1 τ.cH0, ∃ v : V, v ∈ Fs p ∧ τ.LiesIn v (τ.layout.band j k p) := by
    intro p hp
    obtain ⟨hm, hlt, hw⟩ := hband p hp
    obtain ⟨v, hvF, hvS⟩ := hlm' (Fs p) (hFs p hp) _ hw
    have hvD : v ∈ τ.D0.verts :=
      Paper.Lib.Stage2b1.mem_part_of_mem_S τ.nf (Finset.mem_Icc.2 ⟨Nat.zero_le _, hlt.le⟩) hvS
    have hf := (hfw V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal v hvD).2 _ hlt.le hvS
    refine ⟨v, hvF, hvD, ?_⟩
    show τ.f v ∈ _
    rw [show τ.f v = _ from hf]
    exact hm
  obtain ⟨v₀, -⟩ := hex 1 (Finset.mem_Icc.2 ⟨le_rfl, hh0⟩)
  have hex' : ∀ p, ∃ v : V, p ∈ Finset.Icc 1 τ.cH0 → v ∈ Fs p ∧ τ.LiesIn v (τ.layout.band j k p) := by
    intro p
    by_cases hp : p ∈ Finset.Icc 1 τ.cH0
    · obtain ⟨v, hv⟩ := hex p hp
      exact ⟨v, fun _ => hv⟩
    · exact ⟨v₀, fun h => absurd h hp⟩
  choose u hu using hex'
  have hsp' : ∀ p, 1 ≤ p → p + 1 ≤ τ.cH0 → τ.f (u p) + 2 ≤ τ.f (u (p + 1)) := by
    intro p hp1 hp2
    have hp : p ∈ Finset.Icc 1 τ.cH0 := Finset.mem_Icc.2 ⟨hp1, by omega⟩
    have hp' : p + 1 ∈ Finset.Icc 1 τ.cH0 := Finset.mem_Icc.2 ⟨by omega, hp2⟩
    exact hb V τ.toStage2Normal j k p (p + 1) (u p) (u (p + 1)) (by omega) hg.2.1 hp hp'
      (Nat.lt_succ_self _) (hu p hp).2 (hu (p + 1) hp').2
  obtain ⟨Q, hQ, -, -, hmem, hprec⟩ := hsp V τ.toStage2Normal τ.cH0 u hh0
    (fun i h1 h2 => (hu i (Finset.mem_Icc.2 ⟨h1, h2⟩)).2.1) (fun i h1 h2 => hsp' i h1 h2)
  refine ⟨u, hu, hsp', Q, ?_, fun p hp => hmem p (Finset.mem_Icc.1 hp).1 (Finset.mem_Icc.1 hp).2, ?_⟩
  · have h1 := (hu 1 (Finset.mem_Icc.2 ⟨le_rfl, hh0⟩)).2.2
    have h2 := (hu τ.cH0 (Finset.mem_Icc.2 ⟨hh0, le_rfl⟩)).2.2
    have hw1 := Paper.Lib.Stage2b1.band_sub_window τ.layout j k 1 le_rfl hh0 h1
    have hw2 := Paper.Lib.Stage2b1.band_sub_window τ.layout j k τ.cH0 hh0 le_rfl h2
    exact Paper.Lib.IsPath.mono (Paper.Lib.Stage2b1.part_mono τ.nf (Finset.mem_Icc.1 hw1).1
      (Finset.mem_Icc.1 hw2).2) hQ
  · have hnd := hQ.2
    have key : ∀ d p, 1 ≤ p → p + d + 1 ≤ τ.cH0 → Precedes Q (u p) (u (p + d + 1)) := by
      intro d
      induction d with
      | zero => intro p h1 h2; exact hprec p h1 (by omega)
      | succ d ih =>
        intro p h1 h2
        exact Paper.Lib.Precedes.trans hnd (ih p h1 (by omega)) (hprec (p + d + 1) (by omega) (by omega))
    intro p hp p' hp' hpp
    have := key (p' - p - 1) p (Finset.mem_Icc.1 hp).1 (by have := (Finset.mem_Icc.1 hp').2; omega)
    rwa [show p + (p' - p - 1) + 1 = p' by omega] at this

/-- Proof of `thm:hole` (lines 7660-7663): the sweep and its type. -/
theorem thm_hole.step_sweep (hfam : Paper.Statements.thm_hole.step_families) :
    Paper.Statements.thm_hole.step_sweep := by
  intro V _ τ Lc R2 hh Q hQ
  obtain ⟨hL, hR, hdis, -, -, -⟩ := hfam V τ Lc R2 hh
  have hh0 : 1 ≤ τ.cH0 := Paper.Lib.Stage2b1.closingH0_pos τ.ℓ τ.hw
  have hnil : ∀ A : Finset (List V), numMet A ([] : List V) = 0 := by
    intro A; unfold numMet; simp
  set B := τ.slabSubs R2 with hBdef
  set h0 := τ.cH0 with hh0def
  set pr : ℕ → Bool := fun i => decide (h0 ≤ numMet Lc (Q.take i) ∨ h0 ≤ numMet B (Q.take i))
    with hpr
  have hpn : pr Q.length = true := by
    simp only [hpr, List.take_length, decide_eq_true_eq]
    exact Or.inl hQ
  obtain ⟨i0, hi0⟩ := Paper.Lib.Stage2b1.find?_range_isSome pr (Nat.lt_succ_self _) hpn
  obtain ⟨hp0, hlt, hmin⟩ := Paper.Lib.Stage2b1.find?_range_spec pr hi0
  have hsw : sweep Lc B h0 Q = Q.take i0 := by
    unfold sweep sweepLen
    rw [show (fun i => decide (h0 ≤ numMet Lc (Q.take i) ∨ h0 ≤ numMet B (Q.take i))) = pr from rfl,
      hi0]
    rfl
  rw [hsw]
  have hp0' : h0 ≤ numMet Lc (Q.take i0) ∨ h0 ≤ numMet B (Q.take i0) := by
    simpa [hpr] using hp0
  have hi1 : 1 ≤ i0 := by
    by_contra h
    obtain rfl : i0 = 0 := by omega
    simp only [List.take_zero] at hp0'
    rw [hnil, hnil] at hp0'
    omega
  refine ⟨List.take_prefix _ _, ?_, ?_⟩
  · intro h
    rw [List.take_eq_nil_iff] at h
    rcases h with h | h
    · omega
    · subst h
      rw [hnil] at hQ
      omega
  · have hb := hmin (i0 - 1) (by omega)
    have hb' : numMet Lc (Q.take (i0 - 1)) < h0 ∧ numMet B (Q.take (i0 - 1)) < h0 := by
      simp only [hpr, decide_eq_false_iff_not, not_or, not_le] at hb
      exact hb
    have hilt : i0 - 1 < Q.length := by omega
    have hx : Q.take i0 = Q.take (i0 - 1) ++ [Q[i0 - 1]] := by
      have e : i0 = (i0 - 1) + 1 := by omega
      conv_lhs => rw [e]
      rw [List.take_add_one, List.getElem?_eq_getElem hilt, Option.toList_some]
    have hA := Paper.Lib.Stage2b1.numMet_append_le Lc (Q.take (i0 - 1)) Q[i0 - 1]
    have hB := Paper.Lib.Stage2b1.numMet_append_le B (Q.take (i0 - 1)) Q[i0 - 1]
    have hmA := Paper.Lib.Stage2b1.numMet_mono Lc (L := Q.take (i0 - 1)) (L' := Q.take (i0 - 1) ++ [Q[i0 - 1]])
      (fun x hx => List.mem_append_left _ hx)
    have hmB := Paper.Lib.Stage2b1.numMet_mono B (L := Q.take (i0 - 1)) (L' := Q.take (i0 - 1) ++ [Q[i0 - 1]])
      (fun x hx => List.mem_append_left _ hx)
    have hone : (Lc.filter (fun x => Q[i0 - 1] ∈ x)).card + (B.filter (fun x => Q[i0 - 1] ∈ x)).card ≤ 1 := by
      by_cases hy : ∃ x ∈ Lc, Q[i0 - 1] ∈ x
      · obtain ⟨x, hxL, hyx⟩ := hy
        have h0B : B.filter (fun x => Q[i0 - 1] ∈ x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro z hz hyz
          exact Finset.disjoint_left.1 hdis (Paper.Lib.mem_linkVerts_of_mem hxL hyx)
            (Paper.Lib.mem_linkVerts_of_mem hz hyz)
        rw [h0B, Finset.card_empty]
        have := Paper.Lib.Stage2b1.card_filter_mem_le_one hL Q[i0 - 1]
        omega
      · have h0L : Lc.filter (fun x => Q[i0 - 1] ∈ x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro z hz hyz
          exact hy ⟨z, hz, hyz⟩
        rw [h0L, Finset.card_empty]
        have := Paper.Lib.Stage2b1.card_filter_mem_le_one hR Q[i0 - 1]
        omega
    rw [hx] at hp0' ⊢
    omega

/-- Proof of `thm:hole` (line 7661): `Q_W` meets the chosen `h₀` paths of `𝓛`, so the vertex at which
the sweep ends exists. -/
theorem thm_hole.step_sweep_exists : Paper.Statements.thm_hole.step_sweep_exists := by
  classical
  intro V _ τ Lc R2 _ Fs hFs hFsinj Q u hu
  have hsub : (Finset.Icc 1 τ.cH0).image Fs ⊆ Lc.filter (fun x => ∃ v ∈ Q, v ∈ x) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_filter.2 ⟨hFs p hp, u p, (hu p hp).2, (hu p hp).1⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hFsinj, Nat.card_Icc] at this
  unfold numMet
  omega

/-- Proof of `thm:hole` (line 7664): sweeps lie in the slab and sweeps of distinct windows are
disjoint. -/
theorem thm_hole.step_sweeps_slab_disjoint
    (hos : Paper.Statements.lem_ordered_middle.om_slab)
    (hwd : Paper.Statements.sec_stage2_slab.windows_disjoint)
    (hpd : Paper.Statements.sec_stage2_base.part_disjoint)
    (hlay : Paper.Statements.eq_stage2_layout) :
    Paper.Statements.thm_hole.step_sweeps_slab_disjoint := by
  intro V _ τ Lc R2 hh
  have hh0 := Paper.Lib.Stage2b1.closingH0_pos τ.ℓ τ.hw
  have hwin : ∀ j k, τ.IsGoodWindow j k →
      (τ.layout.window j k).1 ≤ (τ.layout.window j k).2 ∧ (τ.layout.window j k).2 ≤ τ.ℓ' := by
    intro j k hg
    exact Paper.Lib.Stage2b1.window_bounds_of_band τ.layout j k τ.ℓ'
      (by have := τ.hℓ; exact (show 1 ≤ τ.ℓ by omega)) hh0
      ((hlay V τ.toStage2Setting).1 j hg.1 k hg.2.1 τ.cH0 (Finset.mem_Icc.2 ⟨hh0, le_rfl⟩)).2
  have hsub : ∀ Q : List V, ∀ v ∈ sweep Lc (τ.slabSubs R2) τ.cH0 Q, v ∈ Q :=
    fun Q v hv => List.mem_of_mem_take hv
  refine ⟨fun j k hj hjP hg Q hQ v hv => ?_, fun j k j' k' hg hg' hne Q Q' hQ hQ' => ?_⟩
  · exact (hos V τ).1 j k hj hjP hg (hQ.1.2.1 v (hsub Q v hv))
  · have hd := hpd V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal _ _ _ _ (hwin j k hg).1 (hwin j k hg).2
      (hwin j' k' hg').1 (hwin j' k' hg').2
      (hwd V τ.toStage2Setting j k j' k' hg.1 hg.2.1 hg'.1 hg'.2.1 hne)
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact Finset.disjoint_left.1 hd (hQ.1.2.1 v (hsub Q v (List.mem_toFinset.1 hv)))
      (hQ'.1.2.1 v (hsub Q' v (List.mem_toFinset.1 hv')))

/-- Caption of `fig:stage2-sweep`, on the drawn configuration. -/
theorem fig_stage2_sweep.forward_type : Paper.Statements.fig_stage2_sweep.forward_type := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  unfold IsForwardType
  decide

/-- Proof of `thm:hole` (lines 7702-7704): the pigeonhole choice of types. -/
theorem thm_hole.step_types : Paper.Statements.thm_hole.step_types := by
  classical
  intro w ℓ hw _ typ
  set m1 := closingM1 w ℓ
  set K2 := closingK2 w ℓ
  have hP : closingP w ℓ = 4 * K2 := rfl
  let bt : ℕ → Bool := fun t =>
    decide (2 * m1 ≤ ((Finset.range (4 * m1)).filter (fun i => typ t i = true)).card)
  have hneg : ∀ (s : Finset ℕ) (g : ℕ → Bool),
      s.filter (fun i => ¬ g i = true) = s.filter (fun i => g i = false) := by
    intro s g
    apply Finset.filter_congr
    intro i _
    simp
  have hbt : ∀ t, 2 * m1 ≤ ((Finset.range (4 * m1)).filter (fun i => typ t i = bt t)).card := by
    intro t
    by_cases h : 2 * m1 ≤ ((Finset.range (4 * m1)).filter (fun i => typ t i = true)).card
    · have : bt t = true := decide_eq_true h
      rw [this]
      exact h
    · have : bt t = false := decide_eq_false h
      rw [this]
      have hs := Finset.card_filter_add_card_filter_not (s := Finset.range (4 * m1))
        (fun i => typ t i = true)
      rw [Finset.card_range, hneg] at hs
      omega
  obtain ⟨b0, hb0⟩ : ∃ b0 : Bool,
      2 * K2 ≤ ((Finset.Icc 1 (closingP w ℓ)).filter (fun t => bt t = b0)).card := by
    have hs := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (closingP w ℓ))
      (fun t => bt t = true)
    rw [Nat.card_Icc, hneg] at hs
    by_cases h : 2 * K2 ≤ ((Finset.Icc 1 (closingP w ℓ)).filter (fun t => bt t = true)).card
    · exact ⟨true, h⟩
    · exact ⟨false, by omega⟩
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hb0
  refine ⟨b0, T, hT.trans (Finset.filter_subset _ _), hTc, fun t ht => ?_⟩
  have hbt0 : bt t = b0 := (Finset.mem_filter.1 (hT ht)).2
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (hbt t)
  refine ⟨S, hS.trans (Finset.filter_subset _ _), hSc, fun i hi => ?_⟩
  rw [← hbt0]
  exact (Finset.mem_filter.1 (hS hi)).2

/-- Proof of `thm:hole` (lines 7705-7706): a sweep of the common type meets `h₀` paths of `𝓛'` and
fewer than `h₀` paths of `𝓩^*`, by the definition of the sweeps (`step_sweep`) and of their types. -/
theorem thm_hole.step_common_type (hsw : Paper.Statements.thm_hole.step_sweep) :
    Paper.Statements.thm_hole.step_common_type := by
  intro V _ τ Lc R2 hh Q fwd hmet htyp
  obtain ⟨-, -, hdich⟩ := hsw V τ Lc R2 hh Q hmet
  cases fwd with
  | true =>
    have hft : τ.cH0 ≤ numMet Lc (sweep Lc (τ.slabSubs R2) τ.cH0 Q) := htyp.2 rfl
    simp only [Stage2Slab.linesOf, Stage2Slab.missedOf, ite_true]
    rcases hdich with h | h
    · exact h
    · omega
  | false =>
    have hft : ¬ τ.cH0 ≤ numMet Lc (sweep Lc (τ.slabSubs R2) τ.cH0 Q) := fun h =>
      Bool.false_ne_true (htyp.1 h)
    simp only [Stage2Slab.linesOf, Stage2Slab.missedOf, Bool.false_eq_true, ite_false]
    rcases hdich with h | h
    · omega
    · exact h

/-- Proof of `thm:hole` (line 7707): partition of `𝓩^*` into `4h₀` groups of `w₀` paths. -/
theorem thm_hole.step_groups (hn1 : Paper.Statements.eq_stage2_hole_reserves.n1_eq) :
    Paper.Statements.thm_hole.step_groups := by
  intro w ℓ hw hℓ V _ Zs hZ
  classical
  set w0 := closingW0 w with hw0def
  set h0 := closingH0 w ℓ with hh0def
  have hw0 : 0 < w0 := by rw [hw0def]; unfold closingW0; omega
  have hN : Zs.card = 4 * h0 * w0 := by rw [hZ, hn1 w ℓ hw hℓ]; ring
  set l := Zs.toList with hldef
  have hl : l.Nodup := Finset.nodup_toList Zs
  have hll : l.length = Zs.card := Finset.length_toList Zs
  refine ⟨fun z => l.idxOf z / w0, fun z hz => ?_, fun i hi => ?_⟩
  · have h1 : l.idxOf z < l.length := List.idxOf_lt_length_iff.2 (Finset.mem_toList.2 hz)
    rw [hll, hN] at h1
    show l.idxOf z / w0 < 4 * h0
    rw [Nat.div_lt_iff_lt_mul hw0]
    exact h1
  · have himg : (Zs.filter (fun z => l.idxOf z / w0 = i)).image (fun z => l.idxOf z) =
        Finset.Ico (i * w0) (i * w0 + w0) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨z, ⟨_, hzi⟩, rfl⟩
        have := (Nat.div_eq_iff hw0).1 hzi
        omega
      · rintro ⟨h1, h2⟩
        have him : (i + 1) * w0 ≤ 4 * h0 * w0 := Nat.mul_le_mul_right _ (by omega)
        have hm : m < l.length := by
          rw [hll, hN]
          have : (i + 1) * w0 = i * w0 + w0 := by ring
          omega
        refine ⟨l[m], ⟨Finset.mem_toList.1 (List.getElem_mem _), ?_⟩, ?_⟩
        · rw [List.Nodup.idxOf_getElem hl]
          exact (Nat.div_eq_iff hw0).2 ⟨h1, by omega⟩
        · exact List.Nodup.idxOf_getElem hl _ _
    have hinj : Set.InjOn (fun z => l.idxOf z) (Zs.filter (fun z => l.idxOf z / w0 = i) : Set (List V)) := by
      intro a ha b _ hab
      exact (List.idxOf_inj (Finset.mem_toList.2 (Finset.mem_filter.1 ha).1)).1 hab
    rw [← Finset.card_image_of_injOn hinj, himg, Nat.card_Ico]
    omega

/-- Proof of `thm:hole` (lines 7708-7710): few groups meet many kept sweeps. -/
theorem thm_hole.step_few_groups_met : Paper.Statements.thm_hole.step_few_groups_met := by
  classical
  intro w ℓ hw _ V _ S Zs grp hS hmet
  set m1 := closingM1 w ℓ
  set h0 := closingH0 w ℓ
  have hh0 : 1 ≤ h0 := Paper.Lib.Stage2b1.closingH0_pos ℓ hw
  let M : ℕ → List V → Prop := fun i q => ∃ z ∈ Zs, grp z = i ∧ ∃ v ∈ q, v ∈ z
  set I := Finset.range (4 * h0)
  set G := I.filter (fun i => m1 < (S.filter (fun q => M i q)).card) with hGdef
  -- each sweep meets fewer than `h₀` groups
  have hq : ∀ q ∈ S, (I.filter (fun i => M i q)).card ≤ h0 - 1 := by
    intro q hq
    have h1 : (I.filter (fun i => M i q)).card ≤ numMet Zs q := by
      unfold numMet
      refine Finset.card_le_card_of_forall_subsingleton
        (r := fun i z => grp z = i ∧ ∃ v ∈ q, v ∈ z) ?_ ?_
      · intro i hi
        obtain ⟨z, hz, hzi, hzq⟩ := (Finset.mem_filter.1 hi).2
        exact ⟨z, Finset.mem_filter.2 ⟨hz, hzq⟩, hzi, hzq⟩
      · intro z _ i₁ hi₁ i₂ hi₂
        exact hi₁.2.1.symm.trans hi₂.2.1
    have := hmet q hq
    omega
  -- double counting
  have hdc : ∑ i ∈ I, (S.filter (fun q => M i q)).card = ∑ q ∈ S, (I.filter (fun i => M i q)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hup : ∑ q ∈ S, (I.filter (fun i => M i q)).card ≤ S.card * (h0 - 1) := by
    have := Finset.sum_le_sum (s := S) (g := fun _ => h0 - 1) hq
    simpa using this
  have hlow : G.card * (m1 + 1) ≤ ∑ i ∈ I, (S.filter (fun q => M i q)).card := by
    calc G.card * (m1 + 1) = ∑ i ∈ G, (m1 + 1) := by simp
      _ ≤ ∑ i ∈ G, (S.filter (fun q => M i q)).card :=
          Finset.sum_le_sum (fun i hi => (Finset.mem_filter.1 hi).2)
      _ ≤ ∑ i ∈ I, (S.filter (fun q => M i q)).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  by_contra hc
  push Not at hc
  have h1 : 2 * h0 * (m1 + 1) ≤ G.card * (m1 + 1) := Nat.mul_le_mul_right _ hc
  have h2 : 2 * m1 * (h0 - 1) + 2 * m1 + 2 * h0 ≤ 2 * h0 * (m1 + 1) := by
    obtain ⟨h, hh⟩ : ∃ h, h0 = h + 1 := ⟨h0 - 1, by omega⟩
    rw [hh, Nat.add_sub_cancel]
    ring_nf
    omega
  rw [hS] at hup
  omega

/-- Proof of `thm:hole` (line 7711): many groups are avoided by at least `m₁` kept sweeps. -/
theorem thm_hole.step_many_avoided : Paper.Statements.thm_hole.step_many_avoided := by
  classical
  intro w ℓ hw _ V _ S Zs grp hS hfew
  have hsub : (Finset.range (4 * closingH0 w ℓ)).filter (fun i => ¬ closingM1 w ℓ <
        (S.filter (fun q => ∃ z ∈ Zs, grp z = i ∧ ∃ v ∈ q, v ∈ z)).card) ⊆
      (Finset.range (4 * closingH0 w ℓ)).filter (fun i => closingM1 w ℓ ≤
        (S.filter (fun q => ¬ ∃ z ∈ Zs, grp z = i ∧ ∃ v ∈ q, v ∈ z)).card) := by
    intro i hi
    obtain ⟨hiI, hle⟩ := Finset.mem_filter.1 hi
    refine Finset.mem_filter.2 ⟨hiI, ?_⟩
    have hs := Finset.card_filter_add_card_filter_not (s := S)
      (fun q => ∃ z ∈ Zs, grp z = i ∧ ∃ v ∈ q, v ∈ z)
    omega
  have hs := Finset.card_filter_add_card_filter_not (s := Finset.range (4 * closingH0 w ℓ))
    (fun i => closingM1 w ℓ < (S.filter (fun q => ∃ z ∈ Zs, grp z = i ∧ ∃ v ∈ q, v ∈ z)).card)
  rw [Finset.card_range] at hs
  have := Finset.card_le_card hsub
  omega

/-- Proof of `thm:hole` (lines 7712-7713): one group is avoided in more than `K₂` kept stretches. -/
theorem thm_hole.step_group_Z : Paper.Statements.thm_hole.step_group_Z := by
  classical
  intro w ℓ hw _ T avoid hT hav
  set K2 := closingK2 w ℓ
  set h0 := closingH0 w ℓ
  have hK2 : 1 ≤ K2 := Paper.Lib.Stage2b1.closingK2_pos ℓ hw
  set I := Finset.range (4 * h0)
  have hdc : ∑ t ∈ T, (I.filter (fun i => avoid t i)).card =
      ∑ i ∈ I, (T.filter (fun t => avoid t i)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : T.card * (2 * h0 + 1) ≤ ∑ t ∈ T, (I.filter (fun i => avoid t i)).card := by
    calc T.card * (2 * h0 + 1) = ∑ t ∈ T, (2 * h0 + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun t ht => hav t ht)
  by_contra hc
  push Not at hc
  have hup : ∑ i ∈ I, (T.filter (fun t => avoid t i)).card ≤ I.card * K2 := by
    have := Finset.sum_le_sum (s := I) (g := fun _ => K2) (fun i hi => hc i (Finset.mem_range.1 hi))
    simpa using this
  rw [Finset.card_range] at hup
  rw [hT] at hlow
  have e1 : 2 * K2 * (2 * h0 + 1) = 4 * h0 * K2 + 2 * K2 := by ring
  omega

/-- Proof of `thm:hole` (lines 7716-7719): the common order of the meetings along every line. -/
theorem thm_hole.step_order
    (hmon : Paper.Statements.eq_stage2_monotone)
    (hoo : Paper.Statements.lem_ordered_middle.om_order)
    (hrow : Paper.Statements.lem_ordered_middle.om_row)
    (hfwd : Paper.Statements.lem_ordered_middle.om_forward)
    (hpv : Paper.Statements.sec_stage2_base.part_vertices)
    (hfw : Paper.Statements.sec_stage2_base.f_well_defined)
    (hlay : Paper.Statements.eq_stage2_layout) :
    Paper.Statements.thm_hole.step_order := by
  classical
  intro V _ τ Lc R2 fwd Z ts Qs hh hk x hx k hk1 k' hk1' hkk u hux huQ v hvx hvQ
  obtain ⟨hts, hord, hQs, -, -⟩ := hk
  have hh0 := Paper.Lib.Stage2b1.closingH0_pos τ.ℓ τ.hw
  have hidx : ∀ j kk y, τ.IsGoodWindow j kk → y ∈ τ.partV (τ.layout.window j kk) →
      τ.LiesIn y (τ.layout.window j kk) := by
    intro j kk y hg hy
    obtain ⟨h1, h2⟩ := Paper.Lib.Stage2b1.window_bounds_of_band τ.layout j kk τ.ℓ'
      (by have := τ.hℓ; exact (show 1 ≤ τ.ℓ by omega)) hh0
      ((hlay V τ.toStage2Setting).1 j hg.1 kk hg.2.1 τ.cH0 (Finset.mem_Icc.2 ⟨hh0, le_rfl⟩)).2
    have e := hpv V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal _ _ h1 h2
    unfold Stage2Normal.partV Stage2Normal.D0On at hy
    rw [e] at hy
    obtain ⟨i, hi, hyi⟩ := Finset.mem_biUnion.1 hy
    have hiℓ : i ≤ τ.ℓ' := le_trans (Finset.mem_Icc.1 hi).2 h2
    have hyD : y ∈ τ.D0.verts := Paper.Lib.Stage2b1.mem_part_of_mem_S τ.nf
      (Finset.mem_Icc.2 ⟨Nat.zero_le _, hiℓ⟩) hyi
    refine ⟨hyD, ?_⟩
    rw [show τ.f y = i from (hfw V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal y hyD).2 i hiℓ hyi]
    exact hi
  obtain ⟨q, hq, huq⟩ := Paper.Lib.mem_linkVerts.1 huQ
  obtain ⟨q', hq', hvq'⟩ := Paper.Lib.mem_linkVerts.1 hvQ
  obtain ⟨⟨kk, hgk, hqp⟩, -⟩ := (hQs k hk1).2.2 q hq
  obtain ⟨⟨kk', hgk', hqp'⟩, -⟩ := (hQs k' hk1').2.2 q' hq'
  have hlu := hidx _ _ u hgk (hqp.1.2.1 u huq)
  have hlv := hidx _ _ v hgk' (hqp'.1.2.1 v hvq')
  have hordk := hord k hk1 k' hk1' hkk
  cases fwd with
  | false =>
    simp only [Stage2Slab.linesOf, Bool.false_eq_true, ite_false] at hx hordk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    have hag : a ∈ τ.goodRows := hh.2.1 ha
    have hua : u ∈ a := List.mem_of_mem_filter hux
    have hva : v ∈ a := List.mem_of_mem_filter hvx
    have hpa := hoo V τ a hag (ts k') (ts k) hordk ((hts k hk1).2.trans (Nat.le_succ _)) kk' kk
      hgk hgk' u hua v hva hlu hlv
    obtain ⟨⟨-, ⟨u', v', -, -, he⟩, -, -⟩, -⟩ := hrow V τ a hag
    have hinf : τ.slabSub a <:+: a := he ▸ Paper.Lib.subpath_infix a u' v'
    have hnd : a.Nodup := (τ.hR.1.1 a (Finset.mem_filter.1 hag).1).2
    exact (Paper.Lib.precedes_iff_of_infix hnd hinf hux hvx).2 hpa
  | true =>
    simp only [Stage2Slab.linesOf, ite_true] at hx hordk
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 (hh.1 hx)
    have hFF := (Finset.mem_filter.1 hF).1
    have hFp : IsPath τ.D0 F := Paper.Lib.IsXYLinkage.isPath τ.hF hFF
    have huF : u ∈ F := List.mem_of_mem_filter hux
    have hvF : v ∈ F := List.mem_of_mem_filter hvx
    have hfu := Paper.Lib.Stage2b1.window_sub_stretch τ.layout _ _ hgk.2.1 hlu.2
    have hfv := Paper.Lib.Stage2b1.window_sub_stretch τ.layout _ _ hgk'.2.1 hlv.2
    have hst := Paper.Lib.Stage2b1.stretch_snd_lt_fst τ.layout hordk
    have hlt : τ.f u < τ.f v := by
      simp only [ivSet, Finset.mem_Icc] at hfu hfv
      omega
    have hmono := (hmon V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal F hFp).1
    have hne : u ≠ v := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hpF : Precedes F u v := by
      rcases Paper.Lib.precedes_or_precedes huF hvF hne with h | h
      · exact h
      · exact absurd (hmono v u h) (not_le.2 hlt)
    obtain ⟨⟨-, ⟨u', v', -, -, he⟩, -, -⟩, -⟩ := hfwd V τ F hF
    have hinf : τ.slabSub F <:+: F := he ▸ Paper.Lib.subpath_infix F u' v'
    exact (Paper.Lib.precedes_iff_of_infix hFp.2 hinf hux hvx).2 hpF

/-! ## Proof of `lem:ordered-middle` (i): the bands and the slab -/

/-- Proof of `lem:ordered-middle` (i) (lines 7589-7590): without a cycle, each band is missed by
fewer than `w₀` rows. -/
theorem lem_ordered_middle.om_rows.step_bands
    (hcr : Paper.Statements.lem_close_rows)
    (hlay : Paper.Statements.eq_stage2_layout)
    (hli : Paper.Statements.sec_stage2_slab.lies_in_iff) :
    Paper.Statements.lem_ordered_middle.om_rows.step_bands := by
  classical
  intro V _ τ hc t ht k hk p hp
  by_contra hge
  push Not at hge
  obtain ⟨hcard, hsub⟩ := (hlay V τ.toStage2Setting).1 t ht k hk p hp
  have hℓ := τ.hℓ
  set y1 := (τ.layout.band t k p).1 with hy1
  set y2 := (τ.layout.band t k p).2 with hy2
  have hy12 : y1 + τ.ℓ = y2 + 1 := by
    simp only [hy1, hy2, LayoutParams.band]
    show _ + τ.ℓ = _ + τ.ℓ + 1
    omega
  have hm1 : y1 ∈ ivSet (τ.layout.band t k p) := by
    simp only [ivSet, Finset.mem_Icc]; omega
  have hm2 : y2 ∈ ivSet (τ.layout.band t k p) := by
    simp only [ivSet, Finset.mem_Icc]; omega
  have h1 := Finset.mem_Ico.1 (hsub hm1)
  have h2 := Finset.mem_Ico.1 (hsub hm2)
  obtain ⟨R', hR', hR'c⟩ := Finset.exists_subset_card_eq hge
  refine hc (hcr V τ.toStage2Rows y1 y2 h1.1 (by omega) hy12 R'
    (hR'.trans (Finset.filter_subset _ _)) hR'c (Or.inl fun Q hQ v hv hvp => ?_))
  have hQ' := (Finset.mem_filter.1 (hR' hQ)).2
  have hvD : v ∈ τ.D0.verts :=
    (Paper.Lib.Stage2b1.part_mono τ.nf (Nat.zero_le _) h2.2.le).1 hvp
  exact hQ' ⟨v, hv, (hli V τ.toStage2Normal v _ (by omega) h2.2.le hvD).2 hvp⟩

/-- Proof of `lem:ordered-middle` (i) (lines 7592-7594): without a cycle, fewer than `w₀` rows
miss the slab. -/
theorem lem_ordered_middle.om_rows.step_slab
    (hP : Paper.Statements.eq_stage2_more.P_pos)
    (hgw : Paper.Statements.lem_good_windows)
    (hbn : Paper.Statements.sec_stage2_slab.bef_nested)
    (hsb : Paper.Statements.lem_ordered_middle.om_rows.step_bands)
    (hh0 : Paper.Statements.eq_stage2_more.h0_ge)
    (hli : Paper.Statements.sec_stage2_slab.lies_in_iff)
    (hlay : Paper.Statements.eq_stage2_layout) :
    Paper.Statements.lem_ordered_middle.om_rows.step_slab := by
  classical
  intro V _ τ hc
  have hP1 := hP τ.w τ.ℓ τ.hw τ.hℓ
  have hm1 := Paper.Lib.Stage2b1.closingM1_pos τ.ℓ τ.hw
  have hh01 : 1 ≤ τ.cH0 := by
    have := hh0 τ.w τ.ℓ τ.hw τ.hℓ
    have := τ.hw
    show 1 ≤ closingH0 τ.w τ.ℓ
    omega
  have h := hgw V τ.toStage2Slices 1 (by omega)
  unfold Stage2Slices.numGood at h
  obtain ⟨k, hk⟩ := Finset.card_pos.1
    (show 0 < ((Finset.range τ.b).filter (fun k => τ.IsGoodWindow 1 k)).card by
      show 0 < _
      have : 1 ≤ 4 * closingM1 τ.w τ.ℓ := by omega
      exact lt_of_lt_of_le (by omega) (le_trans this h))
  have hg := (Finset.mem_filter.1 hk).2
  -- the first band of this good window lies in the slab
  have hp1 : (1 : ℕ) ∈ Finset.Icc 1 τ.cH0 := Finset.mem_Icc.2 ⟨le_rfl, hh01⟩
  have hbslab : ∀ v, τ.LiesIn v (τ.layout.band 1 k 1) → v ∈ τ.slab := by
    intro v hv
    have hsub := ((hlay V τ.toStage2Setting).1 1 (by omega) k hg.2.1 1 hp1).2
    have hℓ := τ.hℓ
    have hm2 : (τ.layout.band 1 k 1).2 ∈ ivSet (τ.layout.band 1 k 1) := by
      simp only [ivSet, Finset.mem_Icc, LayoutParams.band]
      exact ⟨by show _ ≤ _ + τ.ℓ; omega, le_rfl⟩
    have h2 := Finset.mem_Ico.1 (hsub hm2)
    have hb12 : (τ.layout.band 1 k 1).1 ≤ (τ.layout.band 1 k 1).2 := by
      simp only [LayoutParams.band]; show _ ≤ _ + τ.ℓ; omega
    have hvb := (hli V τ.toStage2Normal v _ hb12 h2.2.le hv.1).1 hv
    have hbw := Paper.Lib.Stage2b1.band_sub_window τ.layout 1 k 1 le_rfl hh01
    have hb1 := hbw (Finset.mem_Icc.2 ⟨le_rfl, hb12⟩)
    have hb2 := hbw hm2
    have hvw : v ∈ τ.partV (τ.layout.window 1 k) :=
      (Paper.Lib.Stage2b1.part_mono τ.nf (Finset.mem_Icc.1 hb1).1 (Finset.mem_Icc.1 hb2).2).1 hvb
    have hin : v ∈ τ.Bef τ.Ωs := hg.2.2.1 le_rfl hvw
    have hout : v ∉ τ.Bef τ.Ωc := fun h' =>
      Finset.disjoint_left.1 (hg.2.2.2 hP1) hvw (hbn V τ.toStage2Slices 1 τ.cP hP1 le_rfl h')
    exact Finset.mem_sdiff.2 ⟨hin, hout⟩
  refine lt_of_le_of_lt (Finset.card_le_card fun a ha => ?_)
    (hsb V τ hc 1 (by omega) k hg.2.1 1 hp1)
  obtain ⟨haR, hmiss⟩ := Finset.mem_filter.1 ha
  refine Finset.mem_filter.2 ⟨haR, fun ⟨v, hva, hv⟩ => hmiss v hva (hbslab v hv)⟩

/-! ## `thm:hole` -/

/-- `thm:hole` (lines 7639-7646): a hole yields a path of well-linked sets in the slab, entered along
one of the two families and missed by the other. Tacit uses: the windows of the layout lie in `[0, ℓ']`
(`eq_stage2_layout`); a sweep, the initial subpath `C_W` of `Q_W` (`thm_hole.step_sweep` gives the
initial segment), is a path of `D₀[W]` (`sec_prelim_digraphs.subpath_wd`); and the paths of the linkages
of the base path are subgraphs of `D` (`sec_prelim_digraphs.path_subgraph`), so that a sweep is a path
of `D`, as required for `𝓠_k` to be a linkage of `D`. -/
theorem thm_hole
    (hfam : Paper.Statements.thm_hole.step_families)
    (hcho : Paper.Statements.thm_hole.step_choose)
    (hswe : Paper.Statements.thm_hole.step_sweep_exists)
    (hsw : Paper.Statements.thm_hole.step_sweep)
    (hct : Paper.Statements.thm_hole.step_common_type)
    (hssd : Paper.Statements.thm_hole.step_sweeps_slab_disjoint)
    (htyp : Paper.Statements.thm_hole.step_types)
    (hgrp : Paper.Statements.thm_hole.step_groups)
    (hfew : Paper.Statements.thm_hole.step_few_groups_met)
    (hmany : Paper.Statements.thm_hole.step_many_avoided)
    (hgz : Paper.Statements.thm_hole.step_group_Z)
    (hprune : Paper.Statements.thm_hole.step_pairs_prune)
    (hsum : Paper.Statements.thm_hole.step_sum)
    (hlev : Paper.Statements.thm_hole.step_levels)
    (hseq : Paper.Statements.thm_hole.step_seqpath)
    (hd12 : Paper.Statements.thm_hole.step_D1D2)
    (hd3 : Paper.Statements.thm_hole.step_D3)
    (hgw : Paper.Statements.lem_good_windows)
    (hlay : Paper.Statements.eq_stage2_layout)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (hswd : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.thm_hole := by
  classical
  intro V _ τ Lc R2 hh
  obtain ⟨hL, hR, hdis, hLc, hRc, hn1⟩ := hfam V τ Lc R2 hh
  set B := τ.slabSubs R2 with hBdef
  set h0 := τ.cH0 with hh0def
  set m1 := τ.cM1 with hm1def
  set K2 := τ.cK2 with hK2def
  set P := τ.cP with hPdef
  have hh0 : 1 ≤ h0 := Paper.Lib.Stage2b1.closingH0_pos τ.ℓ τ.hw
  have hm1 : 1 ≤ m1 := Paper.Lib.Stage2b1.closingM1_pos τ.ℓ τ.hw
  have hK2 : 1 ≤ K2 := Paper.Lib.Stage2b1.closingK2_pos τ.ℓ τ.hw
  have hw0 : 1 ≤ τ.w0 := by show 1 ≤ closingW0 τ.w; unfold closingW0; have := τ.hw; omega
  -- windows of the layout lie in `[0, ℓ']`; a path of `D₀[W]` is a path of `D`
  have hpathD : ∀ j kk q, τ.IsGoodWindow j kk → IsPath (τ.D0On (τ.layout.window j kk)) q →
      IsPath τ.D q := by
    intro j kk q hg hq
    obtain ⟨h1, h2⟩ := Paper.Lib.Stage2b1.window_bounds_of_band τ.layout j kk τ.ℓ'
      (by have := τ.hℓ; exact (show 1 ≤ τ.ℓ by omega)) hh0
      ((hlay V τ.toStage2Setting).1 j hg.1 kk hg.2.1 τ.cH0 (Finset.mem_Icc.2 ⟨hh0, le_rfl⟩)).2
    exact Paper.Lib.IsPath.mono (Paper.Lib.IsSubgraph.trans
      (Paper.Lib.Stage2b1.part_mono τ.nf (Nat.zero_le _) h2) (Paper.Lib.Stage2b1.part_isSubgraph hps τ.hnf)) hq
  /- Step 1: distinct paths `F₁^+, …, F_{h₀}^+ ∈ 𝓛`. -/
  obtain ⟨S0, hS0, hS0c⟩ := Finset.exists_subset_card_eq (s := Lc) (n := h0)
    (by rw [hLc, hn1]; have : 1 ≤ 4 * τ.w0 := by omega
        calc h0 = 1 * h0 := (one_mul _).symm
          _ ≤ 4 * τ.w0 * h0 := Nat.mul_le_mul_right _ this)
  set l0 := S0.toList with hl0def
  have hl0 : l0.Nodup := Finset.nodup_toList S0
  have hl0len : l0.length = h0 := by rw [Finset.length_toList, hS0c]
  let Fs : ℕ → List V := fun p => l0.getD (p - 1) []
  have hFs : ∀ p ∈ Finset.Icc 1 h0, Fs p ∈ Lc := by
    intro p hp
    have hp' := Finset.mem_Icc.1 hp
    have : Fs p = l0[p - 1]'(by omega) := by
      simp only [Fs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show p - 1 < l0.length by omega),
        Option.getD_some]
    rw [this]
    exact hS0 (Finset.mem_toList.1 (List.getElem_mem _))
  have hFsinj : Set.InjOn Fs (Finset.Icc 1 h0 : Set ℕ) := by
    intro p hp p' hp' he
    have hp1 := Finset.mem_Icc.1 (Finset.mem_coe.1 hp)
    have hp2 := Finset.mem_Icc.1 (Finset.mem_coe.1 hp')
    simp only [Fs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show p - 1 < l0.length by omega),
      List.getElem?_eq_getElem (show p' - 1 < l0.length by omega), Option.getD_some] at he
    have := (List.Nodup.getElem_inj_iff hl0).1 he
    omega
  /- Step 2: `4m₁` good windows in each middle stretch. -/
  have hWex : ∀ t, ∃ W : Finset ℕ, t ≤ P + 1 →
      W ⊆ (Finset.range τ.b).filter (fun k => τ.IsGoodWindow t k) ∧ W.card = 4 * m1 := by
    intro t
    by_cases ht : t ≤ P + 1
    · have h := hgw V τ.toStage2Slices t ht
      unfold Stage2Slices.numGood at h
      obtain ⟨W, hW, hWc⟩ := Finset.exists_subset_card_eq h
      exact ⟨W, fun _ => ⟨hW, hWc⟩⟩
    · exact ⟨∅, fun h => absurd h ht⟩
  choose Wt hWt using hWex
  let win : ℕ → ℕ → ℕ := fun t i => (Wt t).toList.getD i 0
  have hwin : ∀ t i, t ≤ P + 1 → i < 4 * m1 → τ.IsGoodWindow t (win t i) := by
    intro t i ht hi
    have hlen : (Wt t).toList.length = 4 * m1 := by rw [Finset.length_toList, (hWt t ht).2]
    have : win t i = (Wt t).toList[i]'(by omega) := by
      simp only [win, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (Wt t).toList.length by omega),
        Option.getD_some]
    rw [this]
    exact (Finset.mem_filter.1 ((hWt t ht).1 (Finset.mem_toList.1 (List.getElem_mem _)))).2
  have hwininj : ∀ t i i', t ≤ P + 1 → i < 4 * m1 → i' < 4 * m1 → win t i = win t i' → i = i' := by
    intro t i i' ht hi hi' he
    have hlen : (Wt t).toList.length = 4 * m1 := by rw [Finset.length_toList, (hWt t ht).2]
    simp only [win, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (Wt t).toList.length by omega),
      List.getElem?_eq_getElem (show i' < (Wt t).toList.length by omega), Option.getD_some] at he
    exact (List.Nodup.getElem_inj_iff (Finset.nodup_toList _)).1 he
  /- Step 3: the paths `Q_W` and the sweeps `C_W`. -/
  have hQex : ∀ t i, ∃ Q : List V, (1 ≤ t ∧ t ≤ P ∧ i < 4 * m1) →
      IsPath (τ.D0On (τ.layout.window t (win t i))) Q ∧ h0 ≤ numMet Lc Q := by
    intro t i
    by_cases hc : 1 ≤ t ∧ t ≤ P ∧ i < 4 * m1
    · obtain ⟨ht1, htP, hi⟩ := hc
      obtain ⟨u, hu, -, Q, hQ, hmem, -⟩ := hcho V τ Lc R2 hh Fs hFs hFsinj t (win t i) ht1 htP
        (hwin t i (by omega) hi)
      exact ⟨Q, fun _ => ⟨hQ, hswe V τ Lc R2 hh Fs hFs hFsinj Q u
        (fun p hp => ⟨(hu p hp).1, hmem p hp⟩)⟩⟩
    · exact ⟨[], fun h => absurd h hc⟩
  choose Qw hQw using hQex
  let C : ℕ → ℕ → List V := fun t i => sweep Lc B h0 (Qw t i)
  have hC : ∀ t i, 1 ≤ t → t ≤ P → i < 4 * m1 →
      IsPath (τ.D0On (τ.layout.window t (win t i))) (C t i) ∧ C t i ≠ [] ∧
      ((numMet Lc (C t i) = h0 ∧ numMet B (C t i) < h0) ∨
        (numMet B (C t i) = h0 ∧ numMet Lc (C t i) < h0)) := by
    intro t i ht1 htP hi
    obtain ⟨hQ, hmet⟩ := hQw t i ⟨ht1, htP, hi⟩
    obtain ⟨hpre, hne, hdich⟩ := hsw V τ Lc R2 hh (Qw t i) hmet
    have hlen0 : (C t i).length ≠ 0 := fun h => hne (List.length_eq_zero_iff.1 h)
    have htake : C t i = (Qw t i).take (C t i).length := List.prefix_iff_eq_take.1 hpre
    refine ⟨?_, hne, hdich⟩
    rw [htake]
    exact (Paper.Lib.Stage2a1.isPath_take_subpath hswd hQ hlen0).1
  /- Step 4: types. -/
  let typ : ℕ → ℕ → Bool := fun t i => decide (h0 ≤ numMet Lc (C t i))
  obtain ⟨b0, T, hT, hTc, hTS⟩ := htyp τ.w τ.ℓ τ.hw τ.hℓ typ
  have hSex : ∀ t, ∃ S : Finset ℕ, t ∈ T →
      S ⊆ Finset.range (4 * m1) ∧ S.card = 2 * m1 ∧ ∀ i ∈ S, typ t i = b0 := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨S, h1, h2, h3⟩ := hTS t ht
      exact ⟨S, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h => absurd h ht⟩
  choose St hSt using hSex
  have hTP : ∀ t ∈ T, 1 ≤ t ∧ t ≤ P := fun t ht => Finset.mem_Icc.1 (hT ht)
  set Lp := τ.linesOf b0 Lc R2 with hLpdef
  set Zst := τ.missedOf b0 Lc R2 with hZstdef
  have hkind : ∀ t ∈ T, ∀ i ∈ St t, numMet Lp (C t i) = h0 ∧ numMet Zst (C t i) < h0 := by
    intro t ht i hi
    obtain ⟨hS1, -, hS3⟩ := hSt t ht
    have hti := hS3 i hi
    have hi' := Finset.mem_range.1 (hS1 hi)
    have hmet := (hQw t i ⟨(hTP t ht).1, (hTP t ht).2, hi'⟩).2
    refine hct V τ Lc R2 hh (Qw t i) b0 hmet ?_
    rw [← hti]
    simp only [typ, decide_eq_true_iff]
    exact Iff.rfl
  have hZstc : Zst.card = closingN1 τ.w τ.ℓ := by
    cases b0
    · simp only [Zst, Stage2Slab.missedOf, Bool.false_eq_true, ite_false]; exact hLc
    · simp only [Zst, Stage2Slab.missedOf, ite_true]; exact hRc
  /- Step 5: groups. -/
  obtain ⟨grp, hgrp1, hgrp2⟩ := hgrp τ.w τ.ℓ τ.hw τ.hℓ V Zst hZstc
  -- the sweeps kept in a stretch
  let Sw : ℕ → Finset (List V) := fun t => (St t).image (C t)
  have hCinj : ∀ t ∈ T, Set.InjOn (C t) (St t : Set ℕ) := by
    intro t ht i hi i' hi' he
    have hi1 := Finset.mem_range.1 ((hSt t ht).1 (Finset.mem_coe.1 hi))
    have hi2 := Finset.mem_range.1 ((hSt t ht).1 (Finset.mem_coe.1 hi'))
    by_contra hne
    have hwne : win t i ≠ win t i' := fun h => hne (hwininj t i i' (by have := (hTP t ht).2; omega) hi1 hi2 h)
    obtain ⟨hp1, hne1, -⟩ := hC t i (hTP t ht).1 (hTP t ht).2 hi1
    obtain ⟨hp2, -, -⟩ := hC t i' (hTP t ht).1 (hTP t ht).2 hi2
    have hd := (hssd V τ Lc R2 hh).2 t (win t i) t (win t i') (hwin t i (by have := (hTP t ht).2; omega) hi1)
      (hwin t i' (by have := (hTP t ht).2; omega) hi2) (by simp [hwne]) (Qw t i) (Qw t i')
      (hQw t i ⟨(hTP t ht).1, (hTP t ht).2, hi1⟩).1 (hQw t i' ⟨(hTP t ht).1, (hTP t ht).2, hi2⟩).1
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne1
    have hx' : x ∈ C t i' := he ▸ hx
    exact Finset.disjoint_left.1 hd (List.mem_toFinset.2 hx) (List.mem_toFinset.2 hx')
  have hSwc : ∀ t ∈ T, (Sw t).card = 2 * m1 := by
    intro t ht
    rw [Finset.card_image_of_injOn (hCinj t ht)]
    exact (hSt t ht).2.1
  have hSwmet : ∀ t ∈ T, ∀ q ∈ Sw t, numMet Zst q < h0 := by
    intro t ht q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
    exact (hkind t ht i hi).2
  /- Step 6: the group `𝓩`. -/
  let avoid : ℕ → ℕ → Bool := fun t i =>
    decide (m1 ≤ ((Sw t).filter (fun q => ¬ ∃ z ∈ Zst, grp z = i ∧ ∃ v ∈ q, v ∈ z)).card)
  have havoid : ∀ t ∈ T, 2 * h0 < ((Finset.range (4 * h0)).filter (fun i => avoid t i)).card := by
    intro t ht
    have h := hmany τ.w τ.ℓ τ.hw τ.hℓ V (Sw t) Zst grp (hSwc t ht)
      (hfew τ.w τ.ℓ τ.hw τ.hℓ V (Sw t) Zst grp (hSwc t ht) (hSwmet t ht))
    have e : (Finset.range (4 * h0)).filter (fun i => avoid t i = true) =
        (Finset.range (4 * h0)).filter (fun i => m1 ≤
          ((Sw t).filter (fun q => ¬ ∃ z ∈ Zst, grp z = i ∧ ∃ v ∈ q, v ∈ z)).card) :=
      Finset.filter_congr (fun i _ => by simp only [avoid, decide_eq_true_iff])
    rw [e]
    exact h
  obtain ⟨g, hg, hgK⟩ := hgz τ.w τ.ℓ τ.hw τ.hℓ T avoid hTc havoid
  have hgK' : K2 < (T.filter (fun t => avoid t g)).card := hgK
  set Z := Zst.filter (fun z => grp z = g) with hZdef
  have hZc : Z.card = τ.w0 := hgrp2 g hg
  obtain ⟨T', hT', hT'c⟩ := Finset.exists_subset_card_eq (s := T.filter (fun t => avoid t g)) (n := K2)
    (by omega)
  have hT'T : ∀ t ∈ T', t ∈ T := fun t ht => (Finset.mem_filter.1 (hT' ht)).1
  have hQkex : ∀ t, ∃ Qk : Finset (List V), t ∈ T' →
      Qk ⊆ (Sw t).filter (fun q => ¬ ∃ z ∈ Zst, grp z = g ∧ ∃ v ∈ q, v ∈ z) ∧ Qk.card = m1 := by
    intro t
    by_cases ht : t ∈ T'
    · have hav : avoid t g = true := (Finset.mem_filter.1 (hT' ht)).2
      have hav' := of_decide_eq_true hav
      obtain ⟨Qk, h1, h2⟩ := Finset.exists_subset_card_eq hav'
      exact ⟨Qk, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h => absurd h ht⟩
  choose Qk hQk using hQkex
  /- Step 7: enumeration of the kept stretches. -/
  let e := T'.orderEmbOfFin hT'c
  let ts : ℕ → ℕ := fun k => if h : 1 ≤ k ∧ k ≤ K2 then
      (if b0 then e ⟨k - 1, by omega⟩ else e ⟨K2 - k, by omega⟩) else 0
  have hts_mem : ∀ k ∈ Finset.Icc 1 K2, ts k ∈ T' := by
    intro k hk
    have hk' := Finset.mem_Icc.1 hk
    simp only [ts, hk', and_self, dite_true]
    split
    · exact Finset.orderEmbOfFin_mem T' hT'c _
    · exact Finset.orderEmbOfFin_mem T' hT'c _
  let Qs : ℕ → Finset (List V) := fun k => Qk (ts k)
  have hkept : τ.IsKeptFamily Lc R2 b0 Z ts Qs := by
    refine ⟨fun k hk => hTP _ (hT'T _ (hts_mem k hk)), fun k hk k' hk' hkk => ?_,
      fun k hk => ?_, Finset.filter_subset _ _, hZc⟩
    · have h1 : 1 ≤ k ∧ k ≤ K2 := Finset.mem_Icc.1 hk
      have h2 : 1 ≤ k' ∧ k' ≤ K2 := Finset.mem_Icc.1 hk'
      simp only [ts, h1, h2, and_self, dite_true]
      cases b0
      · simp only [Bool.false_eq_true, ite_false]
        exact e.strictMono (show (⟨K2 - k', by omega⟩ : Fin K2) < ⟨K2 - k, by omega⟩ from
          Fin.mk_lt_mk.2 (by omega))
      · simp only [ite_true]
        exact e.strictMono (show (⟨k - 1, by omega⟩ : Fin K2) < ⟨k' - 1, by omega⟩ from
          Fin.mk_lt_mk.2 (by omega))
    · set t := ts k with htdef
      have htT' := hts_mem k hk
      have htT := hT'T t htT'
      obtain ⟨hQsub, hQc⟩ := hQk t htT'
      have hmemC : ∀ q ∈ Qs k, ∃ i ∈ St t, q = C t i ∧
          ¬ ∃ z ∈ Zst, grp z = g ∧ ∃ v ∈ q, v ∈ z := by
        intro q hq
        obtain ⟨hqS, hqn⟩ := Finset.mem_filter.1 (hQsub hq)
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hqS
        exact ⟨i, hi, rfl, hqn⟩
      refine ⟨hQc, ⟨fun q hq => ?_, fun q hq q' hq' hne => ?_⟩, fun q hq => ?_⟩
      · obtain ⟨i, hi, rfl, -⟩ := hmemC q hq
        have hi' := Finset.mem_range.1 ((hSt t htT).1 hi)
        exact hpathD _ _ _ (hwin t i (by have := (hTP t htT).2; omega) hi')
          (hC t i (hTP t htT).1 (hTP t htT).2 hi').1
      · obtain ⟨i, hi, rfl, -⟩ := hmemC q (Finset.mem_coe.1 hq)
        obtain ⟨i', hi'', rfl, -⟩ := hmemC q' (Finset.mem_coe.1 hq')
        have hi1 := Finset.mem_range.1 ((hSt t htT).1 hi)
        have hi2 := Finset.mem_range.1 ((hSt t htT).1 hi'')
        have hii : i ≠ i' := fun h => hne (h ▸ rfl)
        have hwne : win t i ≠ win t i' := fun h =>
          hii (hwininj t i i' (by have := (hTP t htT).2; omega) hi1 hi2 h)
        exact (hssd V τ Lc R2 hh).2 t (win t i) t (win t i')
          (hwin t i (by have := (hTP t htT).2; omega) hi1)
          (hwin t i' (by have := (hTP t htT).2; omega) hi2) (by simp [hwne]) (Qw t i) (Qw t i')
          (hQw t i ⟨(hTP t htT).1, (hTP t htT).2, hi1⟩).1 (hQw t i' ⟨(hTP t htT).1, (hTP t htT).2, hi2⟩).1
      · obtain ⟨i, hi, rfl, hnz⟩ := hmemC q hq
        have hi' := Finset.mem_range.1 ((hSt t htT).1 hi)
        refine ⟨⟨win t i, hwin t i (by have := (hTP t htT).2; omega) hi',
          (hC t i (hTP t htT).1 (hTP t htT).2 hi').1⟩, (hkind t htT i hi).1, (hkind t htT i hi).2,
          fun z hz => ?_⟩
        obtain ⟨hzZ, hzg⟩ := Finset.mem_filter.1 hz
        rw [Finset.disjoint_left]
        intro v hv hvz
        exact hnz ⟨z, hzZ, hzg, v, List.mem_toFinset.1 hv, List.mem_toFinset.1 hvz⟩
  /- Step 8: chains, levels, and the path of well-linked sets. -/
  have hchex := hprune V τ Lc R2 b0 Z ts Qs hh hkept
  obtain ⟨c1, -⟩ := hchex 1 (Finset.mem_Icc.2 ⟨le_rfl, hK2⟩)
  have hchex' : ∀ k, ∃ c : WebChain V, k ∈ Finset.Icc 1 K2 →
      (holeWeb Lp K2 Qs).IsChain τ.w0 c ∧ c.k = k ∧ h0 < 2 * c.Y.card := by
    intro k
    by_cases hk : k ∈ Finset.Icc 1 K2
    · obtain ⟨c, hc⟩ := hchex k hk
      exact ⟨c, fun _ => hc⟩
    · exact ⟨c1, fun h => absurd h hk⟩
  choose ch hch using hchex'
  obtain ⟨hlin, hCc, hCs⟩ := hsum V τ Lc R2 b0 Z ts Qs hh hkept ch hch
  obtain ⟨l, hll, hlseq, -⟩ := hlev V τ Lc R2 b0 Z ts Qs hh hkept _ hlin hCc hCs
  have hl0' : 0 < l.length := by omega
  let s : ℕ → WebState V := fun i => if h : i < l.length then l[i] else l[0]
  have hs : ∀ i (h : i < l.length), s i = l[i] := fun i h => by simp only [s, h, dite_true]
  have hUex : ∀ i, ∃ U : Finset (List V), i ∈ Finset.Icc 1 τ.cL →
      U ⊆ (s (i - 1)).up ∩ (s i).low ∧ U.card = τ.w0 := by
    intro i
    by_cases hi : i ∈ Finset.Icc 1 τ.cL
    · have hi' := Finset.mem_Icc.1 hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hch := (List.isChain_iff_getElem.1 hlseq.2) j (by omega)
      simp only [Nat.add_sub_cancel]
      rw [hs j (by omega), hs (j + 1) (by omega)]
      obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq hch.2
      exact ⟨U, fun _ => ⟨hU, hUc⟩⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose U hU using hUex
  have hmap : (List.range (τ.cL + 1)).map s = l := by
    apply List.ext_getElem
    · simp [hll]
    · intro n h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact hs n h2
  have hcons : (holeWeb Lp K2 Qs).IsSeqConstruction τ.w0 τ.cL s U := by
    refine ⟨by rw [hmap]; exact hlseq, fun i hi => hU i hi⟩
  obtain ⟨hpath, hslab⟩ := hseq V τ Lc R2 b0 Z ts Qs hh hkept s U hcons
  obtain ⟨hD1, hD2⟩ := hd12 V τ Lc R2 b0 Z ts Qs hh hkept s U hcons
  have hD3 := hd3 V τ Lc R2 b0 Z ts Qs hh hkept s U hcons
  refine ⟨_, hpath, hslab, ?_⟩
  cases b0
  · simp only [Stage2Slab.linesOf, Stage2Slab.missedOf, Bool.false_eq_true, ite_false]
      at hD1 hD2 hD3
    exact Or.inr ⟨hD1, hD2, hD3⟩
  · simp only [Stage2Slab.linesOf, Stage2Slab.missedOf, ite_true] at hD1 hD2 hD3
    exact Or.inl ⟨hD1, hD2, hD3⟩

end Paper.Proofs
