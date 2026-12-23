import Paper.Checks.Stage2bSetting

/-!
# Non-vacuity witnesses for the statements of Section 12, second half, in the setting of the section

The statements of `Paper.Statements` (file `Statements/Stage2b.lean`) that quantify over the setting
(`Stage2Setting`, `Stage2Normal`, `Stage2Cuts`, `Stage2Slices`, `Stage2Slab`) have their hypotheses
satisfied by the explicit instance of `Paper.Checks.Stage2bSetting` (`w = 1`, `ℓ = 2`): for each such
statement `X`, the theorem `X_hyps` (dots replaced by `_`) states the hypotheses of `X`, instantiated at
the vertex type `ℕ × ℕ × Bool`, with an explicit witness. When the only hypothesis is the structure
itself, the witness is `Nonempty` of the structure.

Statements whose hypotheses are not witnessed here:
* `lem_ordered_middle.om_rows.step_bands` and `lem_ordered_middle.om_rows.step_slab` assume that there
  is no cycle (`¬ τ.HasCycle`), the case assumption of the proof of `lem:ordered-middle` (i) ("We may
  assume that there is no cycle"). By `thm:closing` (whose proof concludes with a cycle in `D̄` for every
  setting) this assumption never holds; the two steps are true vacuously if the paper is right, which is
  the nature of a step under the assumption of a case that the proof eventually excludes. In particular,
  in the instance below `D̄` contains long directed cycles (a row followed by a forward path), and hence
  cycles of well-linked sets of width `1`.
* `clm_stage2_step1.step_dense_choose`, `.step_dense_hyp`, `.step_dense_apply` need `n_*` good rows whose
  slab subpaths each meet at least `δ|𝓥| = w₂'/442368` retained forward paths; the instance below has
  none (its rows meet no forward path). Their witnesses are in `Paper.Checks.Stage2bDense`, a second
  instance with the same base path, forward paths, layout, cuts and slices, whose rows wander through the
  forward paths inside a cluster of their own in `T₁`.
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib Paper.Checks.S2b

/-! ## Statements over `Stage2Setting` and `Stage2Normal` -/

theorem stage2b_setting_nonempty : Nonempty (Stage2Setting V3) := ⟨σN⟩

theorem stage2b_normal_nonempty : Nonempty (Stage2Normal V3) := ⟨τN⟩

theorem stage2b_cuts_nonempty : Nonempty (Stage2Cuts V3) := ⟨cutsN⟩

theorem stage2b_slices_nonempty : Nonempty (Stage2Slices V3) := ⟨slicesN⟩

theorem stage2b_slab_nonempty : Nonempty (Stage2Slab V3) := ⟨slabN⟩

/-- Hypotheses of `sec_stage2_slab.lies_in_iff`. -/
theorem sec_stage2_slab_lies_in_iff_hyps :
    ∃ (τ : Stage2Normal V3) (v : V3) (I : ℕ × ℕ), I.1 ≤ I.2 ∧ I.2 ≤ τ.ℓ' ∧ v ∈ τ.D0.verts :=
  ⟨τN, (0, 0, false), (0, 0), le_rfl, Nat.zero_le _, mem_D0N_verts.2 ⟨Nat.zero_le _, WN_pos⟩⟩

/-- Hypotheses of `sec_stage2_slab.layout_cover` (the setting only). -/
theorem sec_stage2_slab_layout_cover_hyps : Nonempty (Stage2Setting V3) := stage2b_setting_nonempty

/-- Hypotheses of `sec_stage2_slab.windows_disjoint`: two distinct windows of `T₀`. -/
theorem sec_stage2_slab_windows_disjoint_hyps :
    ∃ (σ : Stage2Setting V3) (t k t' k' : ℕ), t ≤ σ.cP + 1 ∧ k < σ.b ∧ t' ≤ σ.cP + 1 ∧ k' < σ.b ∧
      (t, k) ≠ (t', k') := by
  refine ⟨σN, 0, 0, 0, 1, Nat.zero_le _, ?_, Nat.zero_le _, ?_, by simp⟩ <;>
    · rw [σN_b]; have := bN_ge; omega

/-- Hypotheses of `sec_stage2_slab.window_vs_spacer`. -/
theorem sec_stage2_slab_window_vs_spacer_hyps :
    ∃ (σ : Stage2Setting V3) (t' k t : ℕ), t' ≤ σ.cP + 1 ∧ k < σ.b ∧ t ≤ σ.cP := by
  refine ⟨σN, 0, 0, 0, Nat.zero_le _, ?_, Nat.zero_le _⟩
  rw [σN_b]; exact bN_pos

/-- Hypotheses of `sec_stage2_slab.layout_bounds` (the setting only). -/
theorem sec_stage2_slab_layout_bounds_hyps : Nonempty (Stage2Setting V3) := stage2b_setting_nonempty

/-- Hypotheses of `eq_stage2_layout` (the setting only). -/
theorem eq_stage2_layout_hyps : Nonempty (Stage2Setting V3) := stage2b_setting_nonempty

/-- Hypotheses of `eq_stage2_bands`: `u = (1,0,A)` in the first band `[1,2]` and `v = (4,0,A)` in the
second band `[4,5]` of the first window of `T₀`. -/
theorem eq_stage2_bands_hyps :
    ∃ (τ : Stage2Normal V3) (t k p p' : ℕ) (u v : V3), t ≤ τ.cP + 1 ∧ k < τ.b ∧
      p ∈ Finset.Icc 1 τ.cH0 ∧ p' ∈ Finset.Icc 1 τ.cH0 ∧ p < p' ∧
      τ.LiesIn u (τ.layout.band t k p) ∧ τ.LiesIn v (τ.layout.band t k p') := by
  have hL := LpN_gt; have hW := WN_pos
  refine ⟨τN, 0, 0, 1, 2, (1, 0, false), (4, 0, false), Nat.zero_le _, ?_, ?_, ?_, by omega, ?_, ?_⟩
  · rw [show τN.b = bN from σN_b]; exact bN_pos
  · rw [show τN.cH0 = 9216 from σN_cH0]; simp
  · rw [show τN.cH0 = 9216 from σN_cH0]; simp
  · rw [show τN.layout = layN from σN_layout, layN_band, liesInN]; simp; omega
  · rw [show τN.layout = layN from σN_layout, layN_band, liesInN]; simp; omega

/-- Hypotheses of `sec_stage2_slab.bands_spaced`: the two vertices of `eq_stage2_bands_hyps`, in the
bands `1` and `2`. -/
theorem sec_stage2_slab_bands_spaced_hyps :
    ∃ (τ : Stage2Normal V3) (t k : ℕ) (X : Finset V3) (β : V3 → ℕ), t ≤ τ.cP + 1 ∧ k < τ.b ∧
      (∀ x ∈ X, β x ∈ Finset.Icc 1 τ.cH0 ∧ τ.LiesIn x (τ.layout.band t k (β x))) ∧
      Set.InjOn β (X : Set V3) := by
  have hL := LpN_gt; have hW := WN_pos
  refine ⟨τN, 0, 0, {(1, 0, false), (4, 0, false)}, fun x => if x.1 = 1 then 1 else 2,
    Nat.zero_le _, ?_, fun x hx => ?_, ?_⟩
  · rw [show τN.b = bN from σN_b]; exact bN_pos
  · rw [show τN.cH0 = 9216 from σN_cH0, show τN.layout = layN from σN_layout, layN_band, liesInN]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp <;> omega
  · intro x hx y hy h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

/-- Hypotheses of `fig_stage2_layout.window_bands`. -/
theorem fig_stage2_layout_window_bands_hyps :
    ∃ (σ : Stage2Setting V3) (t k : ℕ), t ≤ σ.cP + 1 ∧ k < σ.b := by
  refine ⟨σN, 0, 0, Nat.zero_le _, ?_⟩
  rw [σN_b]; exact bN_pos

/-- Hypotheses of `eq_stage2_nested.spacers` (the setting only). -/
theorem eq_stage2_nested_spacers_hyps : Nonempty (Stage2Setting V3) := stage2b_setting_nonempty

/-- Hypotheses of `sec_stage2_slab.bands_exist` (the setting only). -/
theorem sec_stage2_slab_bands_exist_hyps : Nonempty (Stage2Setting V3) := stage2b_setting_nonempty

/-- Hypotheses of `thm_closing.step_setting` (the setting only). -/
theorem thm_closing_step_setting_hyps : Nonempty (Stage2Setting V3) := stage2b_setting_nonempty

/-! ## Statements over `Stage2Cuts` and `Stage2Slices` -/

/-- Hypotheses of `eq_stage2_nested` (the setting with the chain of cuts only). -/
theorem eq_stage2_nested_hyps : Nonempty (Stage2Cuts V3) := stage2b_cuts_nonempty

/-- Hypotheses of `sec_stage2_slab.bef_nested`. -/
theorem sec_stage2_slab_bef_nested_hyps :
    ∃ (τ : Stage2Slices V3) (t t' : ℕ), t ≤ t' ∧ t' ≤ τ.cP :=
  ⟨slicesN, 0, 1, by omega, by rw [slicesN_cP]; omega⟩

/-- Hypotheses of `sec_stage2_slab.good_window_sides`: the first window of `T₁`, the spacer `J₀` below it
and the spacer `J₁` above it. -/
theorem sec_stage2_slab_good_window_sides_hyps :
    ∃ (τ : Stage2Slices V3) (j k t t₂ : ℕ), τ.IsGoodWindow j k ∧ t ≤ τ.cP ∧
      IvBelow (τ.layout.spacer t) (τ.layout.window j k) ∧ t₂ ≤ τ.cP ∧
      IvBelow (τ.layout.window j k) (τ.layout.spacer t₂) := by
  have := perN_eq; have := sN_ge; have := bN_ge
  refine ⟨slicesN, 1, 0, 0, 1, goodN (by omega) bN_pos, by rw [slicesN_cP]; omega, ?_,
    by rw [slicesN_cP]; omega, ?_⟩ <;>
  · rw [slicesN_layout, layN_spacer, layN_window, IvBelow]; simp only; omegaN

/-- Hypotheses of `lem_good_windows`. -/
theorem lem_good_windows_hyps : ∃ (τ : Stage2Slices V3) (j : ℕ), j ≤ τ.cP + 1 :=
  ⟨slicesN, 0, Nat.zero_le _⟩

/-- Hypotheses of `lem_good_windows.step_sides`. -/
theorem lem_good_windows_step_sides_hyps :
    ∃ (τ : Stage2Slices V3) (j k t : ℕ), j ≤ τ.cP + 1 ∧ k < τ.b ∧ t ≤ τ.cP ∧ (t + 1 = j ∨ t = j) :=
  ⟨slicesN, 1, 0, 0, by rw [slicesN_cP]; omega, by rw [slicesN_b]; exact bN_pos,
    Nat.zero_le _, Or.inl rfl⟩

/-- Hypotheses of `lem_good_windows.step_excluded`. -/
theorem lem_good_windows_step_excluded_hyps : ∃ (τ : Stage2Slices V3) (j : ℕ), j ≤ τ.cP + 1 :=
  ⟨slicesN, 0, Nat.zero_le _⟩

open Classical in
/-- Hypotheses of `lem_good_windows.step_count`, for the first middle stretch `T₁` (both adjacent
slices): every window of the instance is good, so no window is excluded. -/
theorem lem_good_windows_step_count_hyps :
    ∃ (τ : Stage2Slices V3) (j : ℕ), j ≤ τ.cP + 1 ∧
      (1 ≤ j → ((Finset.range τ.b).filter
        (fun k => ¬ τ.partV (τ.layout.window j k) ⊆ τ.Bef (τ.sl (j - 1)))).card ≤ 2 * τ.r) ∧
      (j ≤ τ.cP → ((Finset.range τ.b).filter
        (fun k => ¬ Disjoint (τ.partV (τ.layout.window j k)) (τ.Bef (τ.sl j)))).card ≤ 2 * τ.r) := by
  refine ⟨slicesN, 1, by rw [slicesN_cP]; omega, fun _ => ?_, fun _ => ?_⟩ <;>
  · refine le_of_eq_of_le (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k hk => ?_))
      (Nat.zero_le _)
    rw [Finset.mem_range, slicesN_b] at hk
    have hg := goodN (j := 1) (by omega) hk
    first | exact not_not.2 (hg.2.2.1 le_rfl) | exact not_not.2 (hg.2.2.2 (by rw [slicesN_cP]; omega))

/-- Hypotheses of `sec_stage2_slab.fix_end_windows` (the setting with the slices only). -/
theorem sec_stage2_slab_fix_end_windows_hyps : Nonempty (Stage2Slices V3) := stage2b_slices_nonempty

/-- Hypotheses of `lem_ordered_middle.om_order.step_sides`. -/
theorem lem_ordered_middle_om_order_step_sides_hyps :
    ∃ (τ : Stage2Slices V3) (t t' : ℕ), t < t' ∧ t' ≤ τ.cP + 1 :=
  ⟨slicesN, 0, 1, by omega, by rw [slicesN_cP]; omega⟩

/-! ## Statements over `Stage2Slab` -/

/-- Hypotheses of `def_slab.subset_Gamma` (the setting with the slab only). -/
theorem def_slab_subset_Gamma_hyps : Nonempty (Stage2Slab V3) := stage2b_slab_nonempty

/-- Hypotheses of `def_slab.Fret_linkage`. -/
theorem def_slab_Fret_linkage_hyps : Nonempty (Stage2Slab V3) := stage2b_slab_nonempty

/-- Hypotheses of `sec_stage2_slab.slab_nested`. -/
theorem sec_stage2_slab_slab_nested_hyps : Nonempty (Stage2Slab V3) := stage2b_slab_nonempty

/-- Hypotheses of `lem_ordered_middle.om_rows`. -/
theorem lem_ordered_middle_om_rows_hyps : Nonempty (Stage2Slab V3) := stage2b_slab_nonempty

/-- Hypotheses of `lem_ordered_middle.om_order`: a good row (the row of slot `w₂'`), its vertex in the
first band of `W^∘` (a good window of `T_{P+1}`) and its vertex in the sixth band of `W₀`. -/
theorem lem_ordered_middle_om_order_hyps :
    ∃ (τ : Stage2Slab V3) (a : List V3) (t t' k k' : ℕ) (u v : V3), a ∈ τ.goodRows ∧ t < t' ∧
      t' ≤ τ.cP + 1 ∧ τ.IsGoodWindow t' k' ∧ τ.IsGoodWindow t k ∧ u ∈ a ∧ v ∈ a ∧
      τ.LiesIn u (τ.layout.window t' k') ∧ τ.LiesIn v (τ.layout.window t k) := by
  have hL := LpN_gt; have hW : hN < WN := by rw [WN_def]; have := rN_ge; omega
  refine ⟨slabN, rowN hN, 0, 769, 0, 0, (769 * perN + 16, hN, false), (16, hN, false),
    rowN_mem_goodRows le_rfl hW, by omega, by rw [slabN_cP], goodN le_rfl bN_pos,
    goodN (by omega) bN_pos, ?_, ?_, ?_, ?_⟩
  · rw [mem_rowN]; right; exact ⟨_, by simp [rowIdx], rfl⟩
  · rw [mem_rowN]; right; exact ⟨_, by simp [rowIdx], rfl⟩
  · rw [slabN_liesIn, slabN_layout, layN_window]; simp only; omega
  · rw [slabN_liesIn, slabN_layout, layN_window]; simp only; omega

/-- Hypotheses of `lem_ordered_middle.om_slab` (the setting; and a good window of a middle stretch for
its first conjunct). -/
theorem lem_ordered_middle_om_slab_hyps :
    ∃ (τ : Stage2Slab V3) (j k : ℕ), 1 ≤ j ∧ j ≤ τ.cP ∧ τ.IsGoodWindow j k :=
  ⟨slabN, 1, 0, le_rfl, by rw [slabN_cP]; omega, goodN (by omega) bN_pos⟩

/-- Hypotheses of `lem_ordered_middle.om_row`: a good row. -/
theorem lem_ordered_middle_om_row_hyps : ∃ (τ : Stage2Slab V3) (a : List V3), a ∈ τ.goodRows :=
  ⟨slabN, rowN hN, rowN_mem_goodRows le_rfl (by rw [WN_def]; have := rN_ge; omega)⟩

/-- Hypotheses of `lem_ordered_middle.om_forward`: a retained forward path. -/
theorem lem_ordered_middle_om_forward_hyps : ∃ (τ : Stage2Slab V3) (F : List V3), F ∈ τ.Fret :=
  ⟨slabN, fwdL (LpN + 1) 0, fwdL_mem_Fret (by have := hN_ge; omega)⟩

/-- Hypotheses of `lem_ordered_middle.om_linkages`. -/
theorem lem_ordered_middle_om_linkages_hyps : Nonempty (Stage2Slab V3) := stage2b_slab_nonempty

theorem stage2b_rows_all_good : ∀ a ∈ slabN.R, slabN.IsGoodRow a := by
  intro a ha
  obtain ⟨j, -, hj, rfl⟩ := mem_R0N.1 ha
  exact rowN_isGood hj

open Classical in
/-- Hypotheses of `lem_ordered_middle.om_rows.step_union`: in the instance all rows are simple at every
slice, meet every band `B^0_p`, `B^∘_p` (`p ≤ 6w`) and meet the slab. -/
theorem lem_ordered_middle_om_rows_step_union_hyps :
    ∃ τ : Stage2Slab V3,
      (∀ t ≤ τ.cP, (τ.nonSimple (τ.sl t)).card < τ.w0) ∧
      (∀ p ∈ Finset.Icc 1 (6 * τ.w),
        (τ.R.filter (fun a => ¬ τ.MeetsIv a (τ.B0 p))).card < τ.w0 ∧
        (τ.R.filter (fun a => ¬ τ.MeetsIv a (τ.Bc p))).card < τ.w0) ∧
      (τ.R.filter (fun a => ∀ v ∈ a, v ∉ τ.slab)).card < τ.w0 := by
  refine ⟨slabN, fun t _ => slabN.hsl.2.2.2 t ‹_›, fun p hp => ⟨?_, ?_⟩, ?_⟩
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a ha =>
      not_not.2 ((stage2b_rows_all_good a ha).2.1 p hp).1)]; exact Nat.zero_lt_succ _
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a ha =>
      not_not.2 ((stage2b_rows_all_good a ha).2.1 p hp).2)]; exact Nat.zero_lt_succ _
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a ha h => by
      obtain ⟨v, hv, hvs⟩ := (stage2b_rows_all_good a ha).2.2; exact h v hv hvs)]
    exact Nat.zero_lt_succ _

/-- Hypotheses of `lem_ordered_middle.om_order.step_prefix`: a good row and a slice index. -/
theorem lem_ordered_middle_om_order_step_prefix_hyps :
    ∃ (τ : Stage2Slab V3) (a : List V3) (t : ℕ), a ∈ τ.goodRows ∧ t ≤ τ.cP :=
  ⟨slabN, rowN hN, 0, rowN_mem_goodRows le_rfl (by rw [WN_def]; have := rN_ge; omega),
    Nat.zero_le _⟩

/-- Hypotheses of `lem_ordered_middle.om_row_forward.step_prefixes` (the setting; good rows and retained
forward paths exist, `lem_ordered_middle_om_row_hyps`, `lem_ordered_middle_om_forward_hyps`). -/
theorem lem_ordered_middle_om_row_forward_step_prefixes_hyps : Nonempty (Stage2Slab V3) :=
  stage2b_slab_nonempty

/-- Hypotheses of `lem_ordered_middle.om_row_forward.step_meets_slab`. -/
theorem lem_ordered_middle_om_row_forward_step_meets_slab_hyps : Nonempty (Stage2Slab V3) :=
  stage2b_slab_nonempty

/-- Hypotheses of `lem_ordered_middle.om_row_forward.step_interval`. -/
theorem lem_ordered_middle_om_row_forward_step_interval_hyps : Nonempty (Stage2Slab V3) :=
  stage2b_slab_nonempty

/-- Hypotheses of `lem_ordered_middle.om_row_forward.step_order`. -/
theorem lem_ordered_middle_om_row_forward_step_order_hyps : Nonempty (Stage2Slab V3) :=
  stage2b_slab_nonempty

/-- Hypotheses of `lem_ordered_middle.om_linkages.step_linkages`. -/
theorem lem_ordered_middle_om_linkages_step_linkages_hyps : Nonempty (Stage2Slab V3) :=
  stage2b_slab_nonempty

/-- Hypotheses of `lem_ordered_middle.om_linkages.step_retained`. -/
theorem lem_ordered_middle_om_linkages_step_retained_hyps : Nonempty (Stage2Slab V3) :=
  stage2b_slab_nonempty

/-- Hypotheses of `fig_stage2_return.order`. -/
theorem fig_stage2_return_order_hyps : Nonempty (Stage2Slab V3) := stage2b_slab_nonempty

/-- Hypotheses of `thm_closing.step_orders` (the setting and a choice of `side`). -/
theorem thm_closing_step_orders_hyps : ∃ (_ : Stage2Slab V3) (side : Bool), side = side :=
  ⟨slabN, true, rfl⟩

/-- Hypotheses of `thm_closing.step_bands_met`. -/
theorem thm_closing_step_bands_met_hyps : Nonempty (Stage2Slab V3) := stage2b_slab_nonempty

open Classical in
/-- Hypotheses of `clm_stage2_step1` and of `clm_stage2_step1.step_counts`: fewer than
`3w(P+2)+36w²` rows are not good (in the instance every row is good). -/
theorem clm_stage2_step1_hyps :
    ∃ τ : Stage2Slab V3,
      (τ.R.filter (fun a => ¬ τ.IsGoodRow a)).card < 3 * τ.w * (τ.cP + 2) + 36 * τ.w ^ 2 := by
  refine ⟨slabN, ?_⟩
  rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a ha =>
    not_not.2 (stage2b_rows_all_good a ha))]
  show 0 < 3 * 1 * (slabN.cP + 2) + 36 * 1 ^ 2
  omega

open Classical in
/-- Hypotheses of `clm_stage2_step1.step_counts` (the same as those of `clm_stage2_step1`). -/
theorem clm_stage2_step1_step_counts_hyps :
    ∃ τ : Stage2Slab V3,
      (τ.R.filter (fun a => ¬ τ.IsGoodRow a)).card < 3 * τ.w * (τ.cP + 2) + 36 * τ.w ^ 2 :=
  clm_stage2_step1_hyps

end Paper.Checks
