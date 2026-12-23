import Paper.Statements.Stage2b
import Paper.Statements.Stage2a
import Paper.Statements.Density
import Paper.Statements.PrelimWL
import Paper.Lib.Stage2b2
import Paper.Lib.Stage2b1

/-!
# Proofs of Section 12, second half, part 2: the proof of `thm:closing`

One theorem `Paper.Proofs.X` for each claim `Paper.Statements.X` among the steps of the proof of
`thm:closing` (lines 7910-7995): the setting, `clm:stage2-step1` and its steps, and the return walks,
whose hypotheses are the claims that the paper's proof of `X` uses.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib.Stage2b2

/-- Proof of `thm:closing` (lines 7911-7913). -/
theorem thm_closing.step_setting (hnb : Paper.Statements.sec_stage2_base.normalize_base)
    (hfe : Paper.Statements.sec_stage2_linkages.forward_exists)
    (hrows : Paper.Statements.sec_stage2_linkages.rows)
    (hce : Paper.Statements.sec_stage2_cuts.chain_exists)
    (hnest : Paper.Statements.eq_stage2_nested)
    (hfix : Paper.Statements.sec_stage2_slab.fix_end_windows) :
    Paper.Statements.thm_closing.step_setting := by
  intro V _ σ
  obtain ⟨τ1, h1⟩ := hnb V σ
  subst h1
  obtain ⟨F, hF, hFc⟩ := hfe V τ1
  let τ2 : Stage2Forward V := { τ1 with F := F, hF := hF, hFcard := hFc }
  obtain ⟨R, hR, hRF⟩ := hrows V τ2
  let τ3 : Stage2Rows V := { τ2 with R := R, hR := hR, hRF := hRF }
  obtain ⟨M, Ω, hc, hs⟩ := hce V τ3
  let τ4 : Stage2Cuts V := { τ3 with M := M, Ω := Ω, hchain := hc, hsep := hs }
  rcases hnest V τ4 with hcyc | ⟨sl, m, hsl⟩
  · exact Or.inl hcyc
  · let τ5 : Stage2Slices V := { τ4 with sl := sl, m := m, hsl := hsl }
    obtain ⟨-, τ6, h6⟩ := hfix V τ5
    refine Or.inr ⟨τ6, ?_⟩
    rw [show τ6.toStage2Setting = τ6.toStage2Slices.toStage2Setting from rfl, h6]

/-! ## `clm:stage2-step1` (lines 7916-7944) -/

/-- The good rows and the rows that are not good partition the rows. -/
private theorem card_bad_add_good {V : Type} [DecidableEq V] (τ : Stage2Slab V) :
    (open Classical in (τ.R.filter (fun a => ¬ τ.IsGoodRow a)).card) + τ.goodRows.card =
      τ.R.card := by
  classical
  rw [add_comm]
  unfold Stage2Slab.goodRows
  convert Finset.card_filter_add_card_filter_not (s := τ.R) τ.IsGoodRow

/-- Proof of `clm:stage2-step1` (lines 7921-7925). -/
theorem clm_stage2_step1.step_counts (hns : Paper.Statements.eq_stage2_reserves.nstar_ge)
    (hgg : Paper.Statements.eq_stage2_reserves.gamma_ge)
    (hsv : Paper.Statements.sec_stage2_params.setting_values)
    (hro : Paper.Statements.sec_stage2_linkages.rows_order)
    (hol : Paper.Statements.lem_ordered_middle.om_linkages) :
    Paper.Statements.clm_stage2_step1.step_counts := by
  intro V _ τ hbad
  obtain ⟨hRc, -⟩ := hro V τ.toStage2Rows
  obtain ⟨hr, -, -⟩ := hsv V τ.toStage2Setting
  obtain ⟨-, -, -, -, hV1, hV2, -⟩ := hol V τ
  have hn := hns τ.w τ.ℓ τ.hw τ.hℓ
  have hg := hgg τ.w τ.ℓ τ.hw τ.hℓ
  have hsplit := card_bad_add_good τ
  rw [hRc] at hsplit
  have hbad' : (((open Classical in τ.R.filter (fun a => ¬ τ.IsGoodRow a)).card : ℕ) : ℝ) <
      3 * τ.w * ((τ.cP : ℝ) + 2) + 36 * (τ.w : ℝ) ^ 2 := by exact_mod_cast hbad
  have hsplit' : (((open Classical in τ.R.filter (fun a => ¬ τ.IsGoodRow a)).card : ℕ) : ℝ) +
      (τ.goodRows.card : ℝ) = τ.r := by exact_mod_cast hsplit
  have hrN : (τ.r : ℝ) = 2 * closingNStar τ.w τ.ℓ := by rw [hr]; rfl
  have hP : (τ.cP : ℝ) = closingP τ.w τ.ℓ := rfl
  have hN1 : (τ.cN1 : ℝ) = closingN1 τ.w τ.ℓ := rfl
  have hn1 : (1 : ℝ) ≤ closingN1 τ.w τ.ℓ := by
    have := τ.hw
    have : 1 ≤ closingN1 τ.w τ.ℓ := Nat.one_le_iff_ne_zero.mpr (by unfold closingN1 closingL; positivity)
    exact_mod_cast this
  have hb0 : (0 : ℝ) ≤ 3 * τ.w * ((closingP τ.w τ.ℓ : ℝ) + 2) + 36 * (τ.w : ℝ) ^ 2 := by positivity
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · rw [hrN, hP]; linarith
  · have hr1 : (1 : ℝ) ≤ τ.r := by rw [hrN]; linarith
    have hγ0 : 0 ≤ closingGamma τ.w τ.ℓ := by linarith
    have := mul_le_mul_of_nonneg_left hr1 hγ0
    linarith

/-- Proof of `clm:stage2-step1` (lines 7926-7929). A counting step: the claim uses only the
definitions (`δ = 1/(4n₁)`, `numMet`, holes). -/
theorem clm_stage2_step1.step_hole_case : Paper.Statements.clm_stage2_step1.step_hole_case := by
  intro V _ τ h2n R2 hR2 hR2c hlt
  set Met := τ.Vcal.filter (fun x => ∃ a ∈ R2, ∃ v ∈ τ.slabSub a, v ∈ x) with hMet
  have hn1pos : (0 : ℝ) < τ.cN1 := by
    have := τ.hw
    have : 0 < τ.cN1 := by unfold Stage2Setting.cN1 closingN1 closingL; positivity
    exact_mod_cast this
  have hδ : (τ.cN1 : ℝ) * closingDelta τ.w τ.ℓ = 1 / 4 := by
    unfold closingDelta
    have : (τ.cN1 : ℝ) = closingN1 τ.w τ.ℓ := rfl
    rw [← this]; field_simp
  have hne : R2.Nonempty := by
    rw [← Finset.card_pos, hR2c]; exact_mod_cast hn1pos
  have h1 : (Met.card : ℝ) < τ.cN1 * closingDelta τ.w τ.ℓ * τ.Vcal.card := by
    have hsub : Met ⊆ R2.biUnion (fun a => τ.Vcal.filter (fun x => ∃ v ∈ τ.slabSub a, v ∈ x)) := by
      intro x hx
      obtain ⟨hxV, a, ha, hva⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hxV, hva⟩⟩
    have hle : Met.card ≤ ∑ a ∈ R2, numMet τ.Vcal (τ.slabSub a) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hsum : ∑ a ∈ R2, (numMet τ.Vcal (τ.slabSub a) : ℝ) <
        ∑ a ∈ R2, closingDelta τ.w τ.ℓ * τ.Vcal.card :=
      Finset.sum_lt_sum_of_nonempty hne hlt
    rw [Finset.sum_const, hR2c, nsmul_eq_mul] at hsum
    calc (Met.card : ℝ) ≤ ((∑ a ∈ R2, numMet τ.Vcal (τ.slabSub a) : ℕ) : ℝ) := by exact_mod_cast hle
      _ = ∑ a ∈ R2, (numMet τ.Vcal (τ.slabSub a) : ℝ) := by push_cast; rfl
      _ < τ.cN1 * (closingDelta τ.w τ.ℓ * τ.Vcal.card) := hsum
      _ = τ.cN1 * closingDelta τ.w τ.ℓ * τ.Vcal.card := by ring
  have h2 : (τ.cN1 : ℝ) * closingDelta τ.w τ.ℓ * τ.Vcal.card = (τ.Vcal.card : ℝ) / 4 := by
    rw [hδ]; ring
  refine ⟨h1, h2, ?_⟩
  have hMsub : Met ⊆ τ.Vcal := Finset.filter_subset _ _
  have hcard : τ.cN1 ≤ (τ.Vcal \ Met).card := by
    have e := Finset.card_sdiff_add_card_eq_card hMsub
    have e' : ((τ.Vcal \ Met).card : ℝ) + Met.card = τ.Vcal.card := by exact_mod_cast e
    have : (τ.cN1 : ℝ) ≤ (τ.Vcal \ Met).card := by
      rw [h2] at h1
      linarith
    exact_mod_cast this
  obtain ⟨Lc, hLc, hLcc⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨Lc, fun x hx => (Finset.mem_sdiff.mp (hLc hx)).1, hR2, hLcc, hR2c, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv hv'
  rw [Paper.Lib.mem_linkVerts] at hv hv'
  obtain ⟨x, hx, hvx⟩ := hv
  obtain ⟨y, hy, hvy⟩ := hv'
  simp only [Stage2Slab.slabSubs, Finset.mem_image] at hy
  obtain ⟨a, ha, rfl⟩ := hy
  have hxM := (Finset.mem_sdiff.mp (hLc hx)).2
  exact hxM (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hLc hx)).1, a, ha, v, hvy, hvx⟩)

/-- Proof of `clm:stage2-step1` (lines 7931-7932). "We can choose `n_*` good rows" needs `n_*` to be a
natural number, which the closed form of `sec_stage2_check.nstar_gamma_closed` shows (tacit). -/
theorem clm_stage2_step1.step_dense_choose (hol : Paper.Statements.lem_ordered_middle.om_linkages)
    (hng : Paper.Statements.sec_stage2_check.nstar_gamma_closed) :
    Paper.Statements.clm_stage2_step1.step_dense_choose := by
  intro V _ τ hc1 hc2 hno
  classical
  obtain ⟨-, -, hinj, -⟩ := hol V τ
  obtain ⟨-, hns, -, -⟩ := hng τ.w τ.ℓ τ.hw τ.hℓ
  obtain ⟨N, hN⟩ : ∃ N : ℕ, closingNStar τ.w τ.ℓ = (N : ℝ) :=
    ⟨2 ^ 138 * 3 ^ 8 * τ.w ^ 20 * closingL τ.ℓ ^ 20, by rw [hns]; push_cast; ring⟩
  set G := τ.goodRows.filter
    (fun a => closingDelta τ.w τ.ℓ * τ.Vcal.card ≤ (numMet τ.Vcal (τ.slabSub a) : ℝ)) with hG
  set B := τ.goodRows.filter
    (fun a => ¬ closingDelta τ.w τ.ℓ * τ.Vcal.card ≤ (numMet τ.Vcal (τ.slabSub a) : ℝ)) with hB
  have hBc : B.card < τ.cN1 := by
    by_contra h
    push Not at h
    obtain ⟨R2, hR2, hR2c⟩ := Finset.exists_subset_card_eq h
    refine hno ⟨R2, hR2.trans (Finset.filter_subset _ _), hR2c, fun a ha => ?_⟩
    have := (Finset.mem_filter.mp (hR2 ha)).2
    push Not at this
    exact this
  have hsplit : G.card + B.card = τ.goodRows.card := Finset.card_filter_add_card_filter_not _
  have hGN : N ≤ G.card := by
    have h1 : (G.card : ℝ) + B.card = τ.goodRows.card := by exact_mod_cast hsplit
    have h2 : (B.card : ℝ) < τ.cN1 := by exact_mod_cast hBc
    have : (N : ℝ) < G.card := by
      rw [← hN]; linarith
    exact_mod_cast this.le
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hGN
  have hSg : S ⊆ τ.goodRows := hS.trans (Finset.filter_subset _ _)
  refine ⟨S.image τ.slabSub, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨a, hSg ha, rfl⟩
  · rw [Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hSg)), hSc, hN]
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (hS ha)).2

/-- `D̄ ⊆ D`, from the data of the setting (`𝓡₀ ⊆ 𝓚`, a linkage of `D`, and the base path lies in `D`)
and `sec_prelim_digraphs.path_subgraph` (paths of `D` are subgraphs of `D`). -/
private theorem Dbar_sub_D {V : Type} [DecidableEq V]
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) (σ : Stage2Setting V) :
    σ.Dbar.IsSubgraph σ.D := by
  apply Paper.Lib.union_isSubgraph
  · apply Paper.Lib.linkGraph_isSubgraph hps
    intro Q hQ
    exact σ.hK.1.1 Q (σ.hR0 hQ)
  · exact part_isSubgraph hps σ.hbase

/-- Proof of `clm:stage2-step1` (lines 7933-7937). The linkages `𝓡` and `𝓕` of the minimal pair are
linkages of `D`: the rows lie in `D(𝓡₀ ∪ D₀) ⊆ D̄ ⊆ D` (`sec_stage2_linkages.rows_order` and the data of
the setting), the forward paths in `D₀ ⊆ D`; that `D̄` and `D₀` are subgraphs of `D` uses
`sec_prelim_digraphs.path_subgraph` (tacit). -/
theorem clm_stage2_step1.step_dense_hyp (hrow : Paper.Statements.lem_ordered_middle.om_row)
    (hfwd : Paper.Statements.lem_ordered_middle.om_forward)
    (hol : Paper.Statements.lem_ordered_middle.om_linkages)
    (hro : Paper.Statements.sec_stage2_linkages.rows_order)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.clm_stage2_step1.step_dense_hyp := by
  intro V _ τ T hT hTc hTd
  classical
  obtain ⟨hRc, -, -, hRlink, hRD⟩ := hro V τ.toStage2Rows
  obtain ⟨-, -, hinjC, -, hV1, hV2, hinjF⟩ := hol V τ
  have hDbD := Dbar_sub_D hps τ.toStage2Setting
  have hRD' : IsLinkage τ.D τ.R :=
    Paper.Lib.IsLinkage.mono (Paper.Lib.IsSubgraph.trans hRD hDbD) hRlink
  have hFD : IsLinkage τ.D τ.F := Paper.Lib.IsLinkage.mono (part_isSubgraph hps τ.hnf) τ.hF.1
  refine ⟨⟨hRD', hFD, τ.hRF⟩, hRc, ?_, ?_, le_of_eq hTc.symm, ?_, ?_⟩
  · refine ⟨Function.invFunOn τ.slabSub τ.goodRows, fun P hP => ?_, ?_⟩
    · have hex : ∃ a ∈ τ.goodRows, τ.slabSub a = P := by
        obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (hT hP); exact ⟨a, ha, he⟩
      have hmem : Function.invFunOn τ.slabSub τ.goodRows P ∈ τ.goodRows :=
        Function.invFunOn_mem (by exact_mod_cast hex)
      have heq : τ.slabSub (Function.invFunOn τ.slabSub τ.goodRows P) = P :=
        Function.invFunOn_eq (by exact_mod_cast hex)
      refine ⟨?_, ?_⟩
      · have := hmem; simp only [Stage2Slab.goodRows, Finset.mem_filter] at this; exact this.1
      · have := ((hrow V τ _ hmem).1.2.1); rwa [heq] at this
    · intro P hP P' hP' he
      have hex : ∀ P ∈ T, ∃ a ∈ (τ.goodRows : Set (List V)), τ.slabSub a = P := by
        intro P hP
        obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (hT hP); exact ⟨a, ha, he⟩
      rw [← Function.invFunOn_eq (hex P hP), ← Function.invFunOn_eq (hex P' hP'), he]
  · refine ⟨Function.invFunOn τ.slabSub τ.Fret, fun P hP => ?_, ?_⟩
    · have hex : ∃ F ∈ τ.Fret, τ.slabSub F = P := by
        obtain ⟨F, hF, he⟩ := Finset.mem_image.mp hP; exact ⟨F, hF, he⟩
      have hmem : Function.invFunOn τ.slabSub τ.Fret P ∈ τ.Fret :=
        Function.invFunOn_mem (by exact_mod_cast hex)
      have heq : τ.slabSub (Function.invFunOn τ.slabSub τ.Fret P) = P :=
        Function.invFunOn_eq (by exact_mod_cast hex)
      refine ⟨?_, ?_⟩
      · have := hmem; simp only [Stage2Slab.Fret, Finset.mem_filter] at this; exact this.1
      · have := ((hfwd V τ _ hmem).1.2.1); rwa [heq] at this
    · intro P hP P' hP' he
      have hex : ∀ P ∈ τ.Vcal, ∃ F ∈ (τ.Fret : Set (List V)), τ.slabSub F = P := by
        intro P hP
        obtain ⟨F, hF, he⟩ := Finset.mem_image.mp hP; exact ⟨F, hF, he⟩
      rw [← Function.invFunOn_eq (hex P hP), ← Function.invFunOn_eq (hex P' hP'), he]
  · change closingGamma τ.w τ.ℓ * τ.r ≤ _
    linarith
  · -- counting the meeting pairs by their first path
    have hcount : (meetPairs T τ.Vcal).card = ∑ x ∈ T, numMet τ.Vcal x := by
      unfold meetPairs numMet
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.card_filter]
    rw [hcount]
    push_cast
    calc closingDelta τ.w τ.ℓ * T.card * τ.Vcal.card =
        ∑ x ∈ T, closingDelta τ.w τ.ℓ * τ.Vcal.card := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ T, (numMet τ.Vcal x : ℝ) := Finset.sum_le_sum hTd

/-- Proof of `clm:stage2-step1` (line 7938). -/
theorem clm_stage2_step1.step_dense_apply (hcor : Paper.Statements.cor_timed_dense)
    (hdh : Paper.Statements.clm_stage2_step1.step_dense_hyp)
    (hdpv : Paper.Statements.sec_stage2_check.dense_params_valid) :
    Paper.Statements.clm_stage2_step1.step_dense_apply := by
  intro V _ τ T hT hTc hTd
  obtain ⟨hw0, hL3, -, -, hδ⟩ := hdpv τ.w τ.ℓ τ.hw τ.hℓ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hdh V τ T hT hTc hTd
  have h := hcor (closingW0 τ.w) (closingL τ.ℓ) (closingDelta τ.w τ.ℓ) hw0 hL3 hδ V τ.D τ.F τ.R T
    τ.Vcal τ.r h1 h2 h3 h4 h5 h6 h7
  have e : closingL τ.ℓ - 2 = τ.ℓ - 1 := by unfold closingL; omega
  rw [e] at h
  exact h

/-- A subset of a linkage is a linkage. -/
private theorem linkage_subset {V : Type} [DecidableEq V] {D : Digraph V} {X Y : Finset (List V)}
    (hXY : X ⊆ Y) (hY : IsLinkage D Y) : IsLinkage D X :=
  ⟨fun Q hQ => hY.1 Q (hXY hQ), fun _ hQ _ hQ' hne => hY.2 (hXY hQ) (hXY hQ') hne⟩

/-- The slab subpaths of good rows and of retained forward paths are paths of `D̄` all of whose
vertices lie in `Slab` (from `lem:ordered-middle` (iv), (v), `sec_stage2_linkages.rows_order` and
`sec_prelim_digraphs.subpath_wd`). -/
private theorem slabSubs_path {V : Type} [DecidableEq V] (τ : Stage2Slab V)
    (hrow : Paper.Statements.lem_ordered_middle.om_row)
    (hfwd : Paper.Statements.lem_ordered_middle.om_forward)
    (hro : Paper.Statements.sec_stage2_linkages.rows_order)
    (hswd : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    ∀ Q ∈ τ.Cminus ∪ τ.Vcal, IsPath τ.Dbar Q ∧ ∀ v ∈ Q, v ∈ τ.slab := by
  obtain ⟨-, -, -, hRlink, hRD⟩ := hro V τ.toStage2Rows
  have hD0 : τ.D0.IsSubgraph τ.Dbar :=
    Paper.Lib.IsSubgraph.trans (Paper.Lib.isSubgraph_union_right _ _) hRD
  have hslabSub : ∀ Q : List V, ∀ v ∈ τ.slabSub Q, v ∈ τ.slab := by
    intro Q v hv
    have := (List.mem_filter.mp hv).2
    simpa using this
  intro Q hQ
  rcases Finset.mem_union.mp hQ with hQC | hQV
  · obtain ⟨a, hag, rfl⟩ := Finset.mem_image.mp hQC
    obtain ⟨-, ⟨u, v, hu, huv, he⟩, -, -⟩ := (hrow V τ a hag).1
    have haR : a ∈ τ.R := by
      have := hag; simp only [Stage2Slab.goodRows, Finset.mem_filter] at this; exact this.1
    have hpa := Paper.Lib.IsPath.subpath hswd (hRlink.1 a haR) hu huv
    rw [← he] at hpa
    exact ⟨Paper.Lib.IsPath.mono hRD hpa, hslabSub a⟩
  · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hQV
    obtain ⟨-, ⟨u, v, hu, huv, he⟩, -, -⟩ := (hfwd V τ F hF).1
    have hFF : F ∈ τ.F := by
      have := hF; simp only [Stage2Slab.Fret, Finset.mem_filter] at this; exact this.1
    have hpF := Paper.Lib.IsPath.subpath hswd (τ.hF.1.1 F hFF) hu huv
    rw [← he] at hpF
    exact ⟨Paper.Lib.IsPath.mono hD0 hpF, hslabSub F⟩

/-- Proof of `clm:stage2-step1` (line 7940). "Lies in `D̄`" in the second case: the slab subpaths are
subpaths of rows and of forward paths, which lie in `D(𝓡₀ ∪ D₀) ⊆ D̄` (`sec_stage2_linkages.rows_order`,
tacit); the subpaths are paths (`sec_prelim_digraphs.subpath_wd`, tacit), and `D(𝓣 ∪ 𝓥) ⊆ D(𝓒^- ∪ 𝓥)`
is a subgraph of `D̄` because paths of `D̄` are subgraphs of `D̄` (`sec_prelim_digraphs.path_subgraph`,
tacit). -/
theorem clm_stage2_step1.step_superset (hsup : Paper.Statements.item_dense_superset)
    (hsub : Paper.Statements.item_dense_superset.sub) (hwl : Paper.Statements.obs_wl_basic.iii)
    (hol : Paper.Statements.lem_ordered_middle.om_linkages)
    (hrow : Paper.Statements.lem_ordered_middle.om_row)
    (hfwd : Paper.Statements.lem_ordered_middle.om_forward)
    (hro : Paper.Statements.sec_stage2_linkages.rows_order)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (hswd : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.clm_stage2_step1.step_superset := by
  intro V _ τ p hp
  obtain ⟨hCl, -, -, hVl, -, -, -⟩ := hol V τ
  rcases hp with ⟨Lc, R2, hH, hW, hS, hEM⟩ | ⟨T, hT, hW, hEM⟩
  · refine ⟨hW, hS, ?_⟩
    obtain ⟨hLV, hRG, -⟩ := hH
    have hR2C : τ.slabSubs R2 ⊆ τ.Cminus := Finset.image_subset_image hRG
    have hLcl := linkage_subset hLV hVl
    have hR2l := linkage_subset hR2C hCl
    rcases hEM with h | h
    · exact Or.inr (hsup V τ.Dbar τ.D p τ.w0 1 τ.ℓ Lc τ.Vcal (τ.slabSubs R2) τ.Cminus hW hLcl hVl
        hLV hR2l hCl hR2C h)
    · exact Or.inl (hsup V τ.Dbar τ.D p τ.w0 1 τ.ℓ (τ.slabSubs R2) τ.Cminus Lc τ.Vcal hW hR2l hCl
        hR2C hLcl hVl hLV h)
  · obtain ⟨hW', hEM'⟩ := hsub V τ.D τ.Cminus T τ.Vcal p τ.w0 1 τ.ℓ hCl hVl hT hW hEM
    have hall := slabSubs_path τ hrow hfwd hro hswd
    have hG : (linkGraph (τ.Cminus ∪ τ.Vcal)).IsSubgraph τ.Dbar :=
      Paper.Lib.linkGraph_isSubgraph hps (fun Q hQ => (hall Q hQ).1)
    refine ⟨(hwl V τ.Dbar _ p τ.w0 1 τ.ℓ hG).1 hW', ?_, hEM'⟩
    intro v hv
    have hv' := part_verts_subset hW' hv
    rw [Paper.Lib.linkGraph_verts, Paper.Lib.mem_linkVerts] at hv'
    obtain ⟨Q, hQ, hvQ⟩ := hv'
    exact (hall Q hQ).2 v hvQ

/-- Proof of `clm:stage2-step1` (lines 7941-7943). The extensions are the inverse maps of `a ↦ a^-` and
`F ↦ F^+` (bijections by `lem:ordered-middle` (vi)); the extended paths are rows and forward paths,
paths of `D(𝓡₀ ∪ D₀)` by the choice of the rows and of the forward paths. -/
theorem clm_stage2_step1.step_extension (hext : Paper.Statements.item_dense_extension)
    (hrow : Paper.Statements.lem_ordered_middle.om_row)
    (hfwd : Paper.Statements.lem_ordered_middle.om_forward)
    (hol : Paper.Statements.lem_ordered_middle.om_linkages) :
    Paper.Statements.clm_stage2_step1.step_extension := by
  intro V _ τ p hW hS hEM
  classical
  obtain ⟨hCl, -, hinjC, hVl, -, -, hinjF⟩ := hol V τ
  set φ := Function.invFunOn τ.slabSub (τ.goodRows : Set (List V)) with hφdef
  set ψ := Function.invFunOn τ.slabSub (τ.Fret : Set (List V)) with hψdef
  have hφ : ∀ P ∈ τ.Cminus, φ P ∈ τ.goodRows ∧ τ.slabSub (φ P) = P := by
    intro P hP
    have hex : ∃ a ∈ (τ.goodRows : Set (List V)), τ.slabSub a = P := by
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hP; exact ⟨a, ha, he⟩
    exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  have hψ : ∀ P ∈ τ.Vcal, ψ P ∈ τ.Fret ∧ τ.slabSub (ψ P) = P := by
    intro P hP
    have hex : ∃ F ∈ (τ.Fret : Set (List V)), τ.slabSub F = P := by
      obtain ⟨F, hF, he⟩ := Finset.mem_image.mp hP; exact ⟨F, hF, he⟩
    exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  have himφ : τ.Cminus.image φ = τ.goodRows := by
    ext a
    constructor
    · intro ha
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp ha
      exact (hφ P hP).1
    · intro ha
      have hP : τ.slabSub a ∈ τ.Cminus := Finset.mem_image_of_mem _ ha
      refine Finset.mem_image.mpr ⟨τ.slabSub a, hP, ?_⟩
      exact hinjC (hφ _ hP).1 ha (hφ _ hP).2
  have himψ : τ.Vcal.image ψ = τ.Fret := by
    ext a
    constructor
    · intro ha
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp ha
      exact (hψ P hP).1
    · intro ha
      have hP : τ.slabSub a ∈ τ.Vcal := Finset.mem_image_of_mem _ ha
      refine Finset.mem_image.mpr ⟨τ.slabSub a, hP, ?_⟩
      exact hinjF (hψ _ hP).1 ha (hψ _ hP).2
  have hgR : ∀ a ∈ τ.goodRows, a ∈ τ.R := by
    intro a hag; have := hag; simp only [Stage2Slab.goodRows, Finset.mem_filter] at this; exact this.1
  have hFF : ∀ F ∈ τ.Fret, F ∈ τ.F := by
    intro F hF; have := hF; simp only [Stage2Slab.Fret, Finset.mem_filter] at this; exact this.1
  have hRG := τ.hR.1
  have hFG : IsLinkage (linkUnion τ.R0 τ.D0) τ.F :=
    Paper.Lib.IsLinkage.mono (Paper.Lib.isSubgraph_union_right _ _) τ.hF.1
  have hslab : ∀ Q : List V, ∀ v ∈ Q, v ∉ τ.slabSub Q → v ∉ (p.part 1 τ.ℓ).verts := by
    intro Q v hvQ hv hvp
    exact hv (List.mem_filter.mpr ⟨hvQ, by simpa using hS hvp⟩)
  -- the five conditions of `item_dense_extension` for `φ` on `𝓒^-` and for `ψ` on `𝓥`
  have pφ : ∀ P ∈ τ.Cminus, IsPath (linkUnion τ.R0 τ.D0) (φ P) :=
    fun P hP => hRG.1 _ (hgR _ (hφ P hP).1)
  have pψ : ∀ P ∈ τ.Vcal, IsPath (linkUnion τ.R0 τ.D0) (ψ P) :=
    fun P hP => hFG.1 _ (hFF _ (hψ P hP).1)
  have dφ : ∀ P ∈ τ.Cminus, ∀ P' ∈ τ.Cminus, P ≠ P' → Disjoint (φ P).toFinset (φ P').toFinset := by
    intro P hP P' hP' hne
    refine hRG.2 (hgR _ (hφ P hP).1) (hgR _ (hφ P' hP').1) (fun he => hne ?_)
    rw [← (hφ P hP).2, ← (hφ P' hP').2, he]
  have dψ : ∀ P ∈ τ.Vcal, ∀ P' ∈ τ.Vcal, P ≠ P' → Disjoint (ψ P).toFinset (ψ P').toFinset := by
    intro P hP P' hP' hne
    refine hFG.2 (hFF _ (hψ P hP).1) (hFF _ (hψ P' hP').1) (fun he => hne ?_)
    rw [← (hψ P hP).2, ← (hψ P' hP').2, he]
  have iφ : ∀ P ∈ τ.Cminus, P <:+: φ P := by
    intro P hP
    obtain ⟨-, ⟨u, v, -, -, he⟩, -, -⟩ := (hrow V τ _ (hφ P hP).1).1
    rw [(hφ P hP).2] at he
    have hinf := Paper.Lib.subpath_infix (φ P) u v
    rw [← he] at hinf
    exact hinf
  have iψ : ∀ P ∈ τ.Vcal, P <:+: ψ P := by
    intro P hP
    obtain ⟨-, ⟨u, v, -, -, he⟩, -, -⟩ := (hfwd V τ _ (hψ P hP).1).1
    rw [(hψ P hP).2] at he
    have hinf := Paper.Lib.subpath_infix (ψ P) u v
    rw [← he] at hinf
    exact hinf
  have oφ : ∀ P ∈ τ.Cminus, ∀ v ∈ φ P, v ∉ P → v ∉ (p.part 1 τ.ℓ).verts := by
    intro P hP v hv hvP
    exact hslab (φ P) v hv (by rw [(hφ P hP).2]; exact hvP)
  have oψ : ∀ P ∈ τ.Vcal, ∀ v ∈ ψ P, v ∉ P → v ∉ (p.part 1 τ.ℓ).verts := by
    intro P hP v hv hvP
    exact hslab (ψ P) v hv (by rw [(hψ P hP).2]; exact hvP)
  rcases hEM with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨e1, e2, e3⟩ := hext V τ.Dbar τ.D (linkUnion τ.R0 τ.D0) p τ.w0 1 τ.ℓ τ.Cminus τ.Vcal φ ψ
      hW hCl hVl pφ pψ dφ dψ iφ iψ oφ oψ
    rw [himφ] at e1 e2
    rw [himψ] at e3
    exact Or.inl ⟨e1 h1, e2 h2, e3 h3⟩
  · obtain ⟨e1, e2, e3⟩ := hext V τ.Dbar τ.D (linkUnion τ.R0 τ.D0) p τ.w0 1 τ.ℓ τ.Vcal τ.Cminus ψ φ
      hW hVl hCl pψ pφ dψ dφ iψ iφ oψ oφ
    rw [himψ] at e1 e2
    rw [himφ] at e3
    exact Or.inr ⟨e1 h1, e2 h2, e3 h3⟩

/-- `clm:stage2-step1` (lines 7916-7944). -/
theorem clm_stage2_step1 (hcnt : Paper.Statements.clm_stage2_step1.step_counts)
    (hhc : Paper.Statements.clm_stage2_step1.step_hole_case) (hhole : Paper.Statements.thm_hole)
    (hdc : Paper.Statements.clm_stage2_step1.step_dense_choose)
    (hda : Paper.Statements.clm_stage2_step1.step_dense_apply)
    (hsup : Paper.Statements.clm_stage2_step1.step_superset)
    (hext : Paper.Statements.clm_stage2_step1.step_extension) :
    Paper.Statements.clm_stage2_step1 := by
  intro V _ τ hbad
  obtain ⟨c1, c2, c3, c4⟩ := hcnt V τ hbad
  have h2n : 2 * (τ.cN1 : ℝ) ≤ τ.Vcal.card := le_trans c4 c3
  by_cases hcase : ∃ R2 ⊆ τ.goodRows, R2.card = τ.cN1 ∧
      ∀ a ∈ R2, (numMet τ.Vcal (τ.slabSub a) : ℝ) < closingDelta τ.w τ.ℓ * τ.Vcal.card
  · obtain ⟨R2, hR2, hR2c, hlt⟩ := hcase
    obtain ⟨-, -, Lc, hH⟩ := hhc V τ h2n R2 hR2 hR2c hlt
    obtain ⟨p, hW, hS, hEM⟩ := hhole V τ Lc R2 hH
    obtain ⟨hW', hS', hEM'⟩ := hsup V τ p (Or.inl ⟨Lc, R2, hH, hW, hS, hEM⟩)
    exact ⟨p, hW', hS', hext V τ p hW' hS' hEM'⟩
  · obtain ⟨T, hT, hTc, hTd⟩ := hdc V τ c1 c2 hcase
    obtain ⟨p, hW, hEM⟩ := hda V τ T hT hTc hTd
    have e : τ.ℓ - 1 + 1 = τ.ℓ := by have := τ.hℓ; omega
    rw [e] at hW hEM
    obtain ⟨hW', hS', hEM'⟩ := hsup V τ p (Or.inr ⟨T, hT, hW, hEM⟩)
    exact ⟨p, hW', hS', hext V τ p hW' hS' hEM'⟩

/-! ## Part 2 of the proof of `thm:closing`: the return walks (lines 7946-7994) -/

/-- Proof of `thm:closing` (lines 7993-7994). A cycle of well-linked sets in `D(𝓢'',𝓟'') ∪ D_𝓦 ⊆ D̄` is one
in `D̄`: the path of the cycle by `obs_wl_basic.iii` (tacit), its return linkage since a linkage of a
subgraph is one of `D̄`. That `D(𝓢'',𝓟'') ⊆ D̄` uses that the paths of its linkages, paths of `D̄`, are
subgraphs of `D̄` (`sec_prelim_digraphs.path_subgraph`, tacit); the walks of `𝓦` are walks of `D̄`. -/
theorem thm_closing.step_close (hcc : Paper.Statements.lem_close_congestion)
    (hwl : Paper.Statements.obs_wl_basic.iii)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.thm_closing.step_close := by
  intro V _ τ p side W hS1 hWc hWw hst hinj hen hinj' hcong hvis
  obtain ⟨hWL, -, -⟩ := hS1
  obtain ⟨q, hq1, hq2, hq3, hq4, hq5⟩ :=
    hcc V τ.Dbar τ.w τ.ℓ τ.hw τ.hℓ p τ.w0 le_rfl hWL W hWc hWw hst hinj hen hinj' hcong hvis
  have hsub : (linkUnion W (p.part 1 τ.ℓ)).IsSubgraph τ.Dbar :=
    Paper.Lib.union_isSubgraph
      (Paper.Lib.biUnion_isSubgraph fun Λ hΛ => Paper.Lib.listGraph_isSubgraph_iff.2
        ⟨fun v hv => Paper.Lib.IsWalk.mem_verts (hWw Λ hΛ) hv,
          fun e he _ => Paper.Lib.IsWalk.mem_arcs (hWw Λ hΛ) he⟩)
      (part_isSubgraph hps hWL)
  exact ⟨q, hq1, (hwl V τ.Dbar _ q τ.w 0 (τ.ℓ - 1) hsub).1 hq2, Paper.Lib.IsXYLinkage.mono hsub hq3,
    hq4, hq5⟩

/-- Proof of `thm:closing` (lines 7957-7959). -/
theorem thm_closing.step_orders (hrow : Paper.Statements.lem_ordered_middle.om_row)
    (hfwd : Paper.Statements.lem_ordered_middle.om_forward) :
    Paper.Statements.thm_closing.step_orders := by
  intro V _ τ side
  cases side
  · change (∀ Q ∈ τ.Fret,
      (∀ u ∈ Q, τ.LiesIn u τ.Wc → ∀ v ∈ τ.slabSub Q, Precedes Q v u) ∧
      (∀ u ∈ Q, τ.LiesIn u τ.W0 → ∀ v ∈ τ.slabSub Q, Precedes Q u v)) ∧
    (∀ Q ∈ τ.goodRows,
      (∀ u ∈ Q, τ.LiesIn u τ.Wc → ∀ v ∈ τ.slabSub Q, Precedes Q u v) ∧
      (∀ u ∈ Q, τ.LiesIn u τ.W0 → ∀ v ∈ τ.slabSub Q, Precedes Q v u))
    exact ⟨fun Q hQ => ⟨(hfwd V τ Q hQ).2.2.2.2, (hfwd V τ Q hQ).2.2.2.1⟩,
      fun Q hQ => ⟨(hrow V τ Q hQ).2.2.2.1, (hrow V τ Q hQ).2.2.2.2⟩⟩
  · change (∀ Q ∈ τ.goodRows,
      (∀ u ∈ Q, τ.LiesIn u τ.W0 → ∀ v ∈ τ.slabSub Q, Precedes Q v u) ∧
      (∀ u ∈ Q, τ.LiesIn u τ.Wc → ∀ v ∈ τ.slabSub Q, Precedes Q u v)) ∧
    (∀ Q ∈ τ.Fret,
      (∀ u ∈ Q, τ.LiesIn u τ.W0 → ∀ v ∈ τ.slabSub Q, Precedes Q u v) ∧
      (∀ u ∈ Q, τ.LiesIn u τ.Wc → ∀ v ∈ τ.slabSub Q, Precedes Q v u))
    exact ⟨fun Q hQ => ⟨(hrow V τ Q hQ).2.2.2.2, (hrow V τ Q hQ).2.2.2.1⟩,
      fun Q hQ => ⟨(hfwd V τ Q hQ).2.2.2.1, (hfwd V τ Q hQ).2.2.2.2⟩⟩

/-- Proof of `thm:closing` (line 7960). For a forward path the band is met at a cluster of the band:
the band is a non-empty interval of `[1, ℓ'-1]` (`eq:stage2-layout`), every forward path meets every
cluster (`eq:stage2-forward`), and the index of a vertex of `S_i` is `i`
(`sec_stage2_base.f_well_defined`). -/
theorem thm_closing.step_bands_met (hfw : Paper.Statements.eq_stage2_forward)
    (hbe : Paper.Statements.sec_stage2_slab.bands_exist)
    (hlay : Paper.Statements.eq_stage2_layout)
    (hfwd : Paper.Statements.sec_stage2_base.f_well_defined) :
    Paper.Statements.thm_closing.step_bands_met := by
  intro V _ τ
  have h2 : 2 * τ.w0 = 6 * τ.w := by unfold Stage2Setting.w0 closingW0; ring
  refine ⟨h2, fun Q hQ p hp => ?_⟩
  rw [h2] at hp
  rcases Finset.mem_union.mp hQ with hg | hF
  · have := hg
    simp only [Stage2Slab.goodRows, Finset.mem_filter] at this
    exact this.2.2.1 p hp
  · have hQF : Q ∈ τ.F := by
      have := hF; simp only [Stage2Slab.Fret, Finset.mem_filter] at this; exact this.1
    obtain ⟨-, hsub⟩ := hbe V τ.toStage2Setting
    have hp' : p ∈ Finset.Icc 1 τ.cH0 := hsub hp
    have key : ∀ t k, t ≤ τ.cP + 1 → k < τ.b → τ.MeetsIv Q (τ.layout.band t k p) := by
      intro t k ht hk
      obtain ⟨hcard, hIco⟩ := (hlay V τ.toStage2Setting).1 t ht k hk p hp'
      have hne : (ivSet (τ.layout.band t k p)).Nonempty := by
        rw [← Finset.card_pos, hcard]; have := τ.hℓ; omega
      obtain ⟨i, hi⟩ := hne
      have hiℓ : i ≤ τ.ℓ' := (Finset.mem_Ico.mp (hIco hi)).2.le
      obtain ⟨v, hvQ, hvS⟩ := hfw V τ.toStage2Forward Q hQF i hiℓ
      have hvD0 : v ∈ τ.D0.verts :=
        mem_part_of_mem_S τ.nf (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hiℓ⟩) hvS
      have hf := (hfwd V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal v hvD0).2 i hiℓ hvS
      refine ⟨v, hvQ, hvD0, ?_⟩
      change nfIndex τ.nf τ.ℓ' v ∈ ivSet (τ.layout.band t k p)
      rw [hf]; exact hi
    exact ⟨key 0 τ.k0 (Nat.zero_le _) τ.hk0.2.1, key (τ.cP + 1) τ.kc le_rfl τ.hkc.2.1⟩

/-- The windows `U`, `U'` are windows of the layout (`0 ≤ t ≤ P+1`, `k < b`). -/
private theorem U_window {V : Type} [DecidableEq V] (τ : Stage2Slab V) (side : Bool) :
    (τ.tU side ≤ τ.cP + 1 ∧ τ.kU side < τ.b) ∧ (τ.tU' side ≤ τ.cP + 1 ∧ τ.kU' side < τ.b) := by
  cases side
  · exact ⟨⟨le_rfl, τ.hkc.2.1⟩, ⟨Nat.zero_le _, τ.hk0.2.1⟩⟩
  · exact ⟨⟨Nat.zero_le _, τ.hk0.2.1⟩, ⟨le_rfl, τ.hkc.2.1⟩⟩

/-- Proof of `thm:closing` (lines 7961-7969). -/
theorem thm_closing.step_terminals (hbands : Paper.Statements.eq_stage2_bands)
    (hsp : Paper.Statements.sec_stage2_slab.bands_spaced)
    (hbe : Paper.Statements.sec_stage2_slab.bands_exist) :
    Paper.Statements.thm_closing.step_terminals := by
  intro V _ τ p side c tm _ _ hT
  obtain ⟨h6, -⟩ := hbe V τ.toStage2Setting
  have hw0h : 2 * τ.w0 ≤ τ.cH0 := by
    have : τ.w0 = 3 * τ.w := rfl
    change 6 * τ.w ≤ τ.cH0 at h6
    omega
  obtain ⟨⟨htU, hkU⟩, ⟨htU', hkU'⟩⟩ := U_window τ side
  -- a family of vertices lying in the bands `o+1, …, o+w₀` of one window
  have gen : ∀ (t k o : ℕ) (g : ℕ → V), t ≤ τ.cP + 1 → k < τ.b → o + τ.w0 ≤ τ.cH0 →
      (∀ j ∈ Finset.Icc 1 τ.w0, τ.LiesIn (g j) (τ.layout.band t k (o + j))) →
      τ.Spaced ((Finset.Icc 1 τ.w0).image g) ∧ ((Finset.Icc 1 τ.w0).image g).card = τ.w0 := by
    intro t k o g ht hk ho hg
    have hmem : ∀ j ∈ Finset.Icc 1 τ.w0, o + j ∈ Finset.Icc 1 τ.cH0 := by
      intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    have hinj : Set.InjOn g (Finset.Icc 1 τ.w0 : Set ℕ) := by
      intro j hj j' hj' he
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hbands V τ.toStage2Normal t k (o + j) (o + j') (g j) (g j') ht hk (hmem j hj)
          (hmem j' hj') (by omega) (hg j hj) (hg j' hj')
        rw [he] at this; omega
      · have := hbands V τ.toStage2Normal t k (o + j') (o + j) (g j') (g j) ht hk (hmem j' hj')
          (hmem j hj) (by omega) (hg j' hj') (hg j hj)
        rw [he] at this; omega
    refine ⟨?_, by rw [Finset.card_image_of_injOn hinj]; simp⟩
    classical
    set β : V → ℕ := fun x => o + Function.invFunOn g (Finset.Icc 1 τ.w0 : Set ℕ) x
    have hβ : ∀ x ∈ (Finset.Icc 1 τ.w0).image g,
        Function.invFunOn g (Finset.Icc 1 τ.w0 : Set ℕ) x ∈ Finset.Icc 1 τ.w0 ∧
          g (Function.invFunOn g (Finset.Icc 1 τ.w0 : Set ℕ) x) = x := by
      intro x hx
      have hex : ∃ j ∈ (Finset.Icc 1 τ.w0 : Set ℕ), g j = x := by
        obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hx; exact ⟨j, hj, he⟩
      exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
    refine hsp V τ.toStage2Normal t k _ β ht hk (fun x hx => ⟨hmem _ (hβ x hx).1, ?_⟩) ?_
    · have := hg _ (hβ x hx).1
      rw [(hβ x hx).2] at this
      exact this
    · intro x hx x' hx' he
      have he' : Function.invFunOn g (Finset.Icc 1 τ.w0 : Set ℕ) x =
          Function.invFunOn g (Finset.Icc 1 τ.w0 : Set ℕ) x' := by
        simp only [β] at he; omega
      rw [← (hβ x hx).2, ← (hβ x' hx').2, he']
  have hx := gen (τ.tU side) (τ.kU side) 0 tm.x htU hkU (by omega)
    (fun j hj => by rw [zero_add]; exact (hT j hj).1.2)
  have hy := gen (τ.tU side) (τ.kU side) τ.w0 tm.y htU hkU (by omega) (fun j hj => (hT j hj).2.1.2)
  have hy' := gen (τ.tU' side) (τ.kU' side) 0 tm.y' htU' hkU' (by omega)
    (fun j hj => by rw [zero_add]; exact (hT j hj).2.2.1.2)
  have hx' := gen (τ.tU' side) (τ.kU' side) τ.w0 tm.x' htU' hkU' (by omega)
    (fun j hj => (hT j hj).2.2.2.2)
  refine ⟨hx.1, hy.1, hy'.1, hx'.1, hx.2, hy.2, hy'.2, hx'.2, fun j hj k hk => ⟨?_, ?_⟩⟩
  · have hj' := Finset.mem_Icc.mp hj
    have hk' := Finset.mem_Icc.mp hk
    exact hbands V τ.toStage2Normal _ _ j (τ.w0 + k) _ _ htU hkU
      (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
      (hT j hj).1.2 (hT k hk).2.1.2
  · have hj' := Finset.mem_Icc.mp hj
    have hk' := Finset.mem_Icc.mp hk
    exact hbands V τ.toStage2Normal _ _ j (τ.w0 + k) _ _ htU' hkU'
      (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
      (hT j hj).2.2.1.2 (hT k hk).2.2.2.2

/-- Proof of `thm:closing` (lines 7970-7972). "Inside `D₀[U]`": the linkage of `lem:spaced-routing` lies in
`D₀[min f(X), max f(Y)]`, which is a part of `D₀[U]` since the terminals lie in bands of `U`, the bands
`B_p`, `p ≤ 2w₀ ≤ h₀`, exist (`sec_stage2_slab.bands_exist`, tacit), and every band is contained in its
window by the definition of the layout (`def:layout`; `Paper.Lib.Stage2b1.band_sub_window`). -/
theorem thm_closing.step_routing (hterm : Paper.Statements.thm_closing.step_terminals)
    (hsr : Paper.Statements.lem_spaced_routing)
    (hr3 : Paper.Statements.eq_stage2_reserves.r_ge_3w)
    (hrh : Paper.Statements.eq_stage2_reserves.r_lt_h)
    (hhw : Paper.Statements.eq_stage2_reserves.h_le_wp)
    (hbe : Paper.Statements.sec_stage2_slab.bands_exist) :
    Paper.Statements.thm_closing.step_routing := by
  intro V _ τ p side c tm hS1 hRC hT
  obtain ⟨sx, sy, sy', sx', cx, cy, cy', cx', hidx⟩ := hterm V τ p side c tm hS1 hRC hT
  have hw0r : (τ.w0 : ℝ) = 3 * τ.w := by
    change ((closingW0 τ.w : ℕ) : ℝ) = _; unfold closingW0; push_cast; ring
  have hw0w' : (τ.w0 : ℝ) ≤ τ.w' := by
    have a := hr3 τ.w τ.ℓ τ.hw τ.hℓ
    have b := hrh τ.w τ.ℓ τ.hw τ.hℓ
    have c := hhw V τ.toStage2Setting
    linarith
  have hw0w'N : τ.w0 ≤ τ.w' := by exact_mod_cast hw0w'
  have hw01 : 1 ≤ τ.w0 := by have := τ.hw; change 1 ≤ closingW0 τ.w; unfold closingW0; omega
  obtain ⟨h6, -⟩ := hbe V τ.toStage2Setting
  have hw0h : 2 * τ.w0 ≤ τ.cH0 := by
    have : τ.w0 = 3 * τ.w := rfl
    change 6 * τ.w ≤ τ.cH0 at h6
    omega
  obtain ⟨⟨htU, hkU⟩, ⟨htU', hkU'⟩⟩ := U_window τ side
  -- a vertex lying in a band `B_q`, `q ∈ [1, h₀]`, of a window lies in the window
  have hbw : ∀ t k q (v : V), t ≤ τ.cP + 1 → k < τ.b → q ∈ Finset.Icc 1 τ.cH0 →
      τ.LiesIn v (τ.layout.band t k q) → τ.f v ∈ ivSet (τ.layout.window t k) := by
    intro t k q v _ _ hq hv
    exact Paper.Lib.Stage2b1.band_sub_window τ.layout t k q (Finset.mem_Icc.1 hq).1
      (Finset.mem_Icc.1 hq).2 hv.2
  -- the linkage of `lem:spaced-routing` lies in the part of the window
  have hroute : ∀ (t k o o' : ℕ) (g g' : ℕ → V), t ≤ τ.cP + 1 → k < τ.b →
      o + τ.w0 ≤ τ.cH0 → o' + τ.w0 ≤ τ.cH0 →
      (∀ j ∈ Finset.Icc 1 τ.w0, τ.LiesIn (g j) (τ.layout.band t k (o + j))) →
      (∀ j ∈ Finset.Icc 1 τ.w0, τ.LiesIn (g' j) (τ.layout.band t k (o' + j))) →
      τ.Spaced ((Finset.Icc 1 τ.w0).image g) → τ.Spaced ((Finset.Icc 1 τ.w0).image g') →
      ((Finset.Icc 1 τ.w0).image g).card = τ.w0 → ((Finset.Icc 1 τ.w0).image g').card = τ.w0 →
      (∀ j ∈ Finset.Icc 1 τ.w0, ∀ k ∈ Finset.Icc 1 τ.w0, τ.f (g j) + 2 ≤ τ.f (g' k)) →
      ∃ M, IsXYLinkage (τ.D0On (τ.layout.window t k)) ((Finset.Icc 1 τ.w0).image g)
        ((Finset.Icc 1 τ.w0).image g') M ∧ M.card = τ.w0 := by
    intro t k o o' g g' ht hk ho ho' hg hg' sg sg' cg cg' hgg
    obtain ⟨M, hM, hMc⟩ := hsr V τ.toStage2Normal τ.w0 _ _ hw01 hw0w'N sg sg' cg cg'
      (fun x hx y hy => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hy
        exact hgg j hj k' hk')
    have hq : ∀ o j, o + τ.w0 ≤ τ.cH0 → j ∈ Finset.Icc 1 τ.w0 → o + j ∈ Finset.Icc 1 τ.cH0 := by
      intro o j ho hj; rw [Finset.mem_Icc] at hj ⊢; omega
    have hne : ((Finset.Icc 1 τ.w0).image g).Nonempty := by
      rw [← Finset.card_pos, cg]; omega
    have hne' : ((Finset.Icc 1 τ.w0).image g').Nonempty := by
      rw [← Finset.card_pos, cg']; omega
    have hlo : (τ.layout.window t k).1 ≤ τ.minIdx ((Finset.Icc 1 τ.w0).image g) := by
      unfold Stage2Normal.minIdx nfMinIdx
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      apply Finset.le_min'
      intro i hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_Icc.mp (hbw t k _ _ ht hk (hq o j ho hj) (hg j hj))).1
    have hhi : τ.maxIdx ((Finset.Icc 1 τ.w0).image g') ≤ (τ.layout.window t k).2 := by
      unfold Stage2Normal.maxIdx nfMaxIdx
      rw [dite_eq_left_of_eq_true (eq_true hne')]
      apply Finset.max'_le
      intro i hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_Icc.mp (hbw t k _ _ ht hk (hq o' j ho' hj) (hg' j hj))).2
    exact ⟨M, Paper.Lib.IsXYLinkage.mono (part_mono τ.nf hlo hhi) hM, hMc⟩
  refine ⟨hw0w', ?_⟩
  obtain ⟨M, hM, hMc⟩ := hroute (τ.tU side) (τ.kU side) 0 τ.w0 tm.x tm.y htU hkU (by omega)
    (by omega) (fun j hj => by rw [zero_add]; exact (hT j hj).1.2) (fun j hj => (hT j hj).2.1.2)
    sx sy cx cy (fun j hj k hk => (hidx j hj k hk).1)
  obtain ⟨M', hM', hM'c⟩ := hroute (τ.tU' side) (τ.kU' side) 0 τ.w0 tm.y' tm.x' htU' hkU'
    (by omega) (by omega) (fun j hj => by rw [zero_add]; exact (hT j hj).2.2.1.2)
    (fun j hj => (hT j hj).2.2.2.2) sy' sx' cy' cx' (fun j hj k hk => (hidx j hj k hk).2)
  exact ⟨M, M', hM, hMc, hM', hM'c⟩

/-- The family `𝓧` (good rows or retained forward paths) consists of pairwise disjoint paths: the rows
form a linkage (`sec_stage2_linkages.rows_order`), and so do the retained forward paths
(`def_slab.Fret_linkage`). -/
private theorem Xfam_pairwise {V : Type} [DecidableEq V]
    (hro : Paper.Statements.sec_stage2_linkages.rows_order)
    (hFr : Paper.Statements.def_slab.Fret_linkage) (τ : Stage2Slab V) (side : Bool) :
    (τ.Xfam side : Set (List V)).Pairwise (fun Q Q' => Disjoint Q.toFinset Q'.toFinset) ∧
    (τ.Yfam side : Set (List V)).Pairwise (fun Q Q' => Disjoint Q.toFinset Q'.toFinset) := by
  obtain ⟨hg, hf⟩ := goodRows_Fret_pairwise hro hFr τ
  cases side
  · exact ⟨hf, hg⟩
  · exact ⟨hg, hf⟩

/-- Proof of `thm:closing` (lines 7949-7954). The named paths of (D1) cover the interface: they are `w₀`
pairwise disjoint paths, each with exactly one vertex in the interface of size `w₀` (the counting
argument of `rem:dense-D` (a), lines 4882-4884, done here directly; the consequence of that argument
stated in `item_dense_superset.named_paths` is not needed). That the paths of `𝓧` are pairwise disjoint
is used tacitly: the rows form a linkage (`sec_stage2_linkages.rows_order`), and so do the retained
forward paths (`def_slab.Fret_linkage`). -/
theorem thm_closing.step_choose_paths (hro : Paper.Statements.sec_stage2_linkages.rows_order)
    (hFr : Paper.Statements.def_slab.Fret_linkage) :
    Paper.Statements.thm_closing.step_choose_paths := by
  intro V _ τ p side hS1
  classical
  obtain ⟨hW, -, ⟨⟨X₁, hX₁, hX₁c, hX₁1⟩, ⟨X₂, hX₂, hX₂c, hX₂1⟩⟩, -, hD3⟩ := hS1
  have hw0 : 1 ≤ τ.w0 := hW.1
  have hℓ1 : 1 ≤ τ.ℓ := by have := τ.hℓ; omega
  obtain ⟨-, -, -, -, hint, -⟩ := hW
  obtain ⟨-, -, -, hAc, -, -⟩ := hint 1 le_rfl hℓ1
  obtain ⟨-, -, -, -, hBc, -⟩ := hint τ.ℓ hℓ1 le_rfl
  obtain ⟨hXd, -⟩ := Xfam_pairwise hro hFr τ side
  -- the named paths cover the interface
  have cover : ∀ (X₀ : Finset (List V)) (I : Finset V), X₀ ⊆ τ.Xfam side → X₀.card = τ.w0 →
      I.card = τ.w0 → (∀ P ∈ X₀, (P.toFinset ∩ I).card = 1) → ∀ b ∈ I, ∃ P ∈ X₀, b ∈ P := by
    intro X₀ I hsub hc hI h1 b hb
    by_contra hno
    push Not at hno
    have hT : X₀.biUnion (fun P => P.toFinset ∩ I) ⊆ I.erase b := by
      intro v hv
      obtain ⟨P, hP, hvP⟩ := Finset.mem_biUnion.mp hv
      rw [Finset.mem_inter, List.mem_toFinset] at hvP
      exact Finset.mem_erase.mpr ⟨fun e => hno P hP (e ▸ hvP.1), hvP.2⟩
    have hcard : (X₀.biUnion (fun P => P.toFinset ∩ I)).card = τ.w0 := by
      rw [Finset.card_biUnion, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, hc]
      intro P hP P' hP' hne
      exact Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left
          (hXd (hsub (Finset.mem_coe.mp hP)) (hsub (Finset.mem_coe.mp hP')) hne))
    have := Finset.card_le_card hT
    rw [hcard, Finset.card_erase_of_mem hb, hI] at this
    omega
  -- a named path has a unique vertex in the interface
  have uniq : ∀ (P : List V) (I : Finset V), (P.toFinset ∩ I).card = 1 → ∀ b ∈ I, ∀ b' ∈ I,
      b ∈ P → b' ∈ P → b = b' := by
    intro P I h1 b hb b' hb' hbP hb'P
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have e1 : b ∈ P.toFinset ∩ I := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hbP, hb⟩
    have e2 : b' ∈ P.toFinset ∩ I := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hb'P, hb'⟩
    rw [hx, Finset.mem_singleton] at e1 e2
    rw [e1, e2]
  -- enumerations of the interfaces and of `w₀` paths of `𝓨` missing `D''`
  have hBne : (p.B τ.ℓ).Nonempty := by rw [← Finset.card_pos, hBc]; omega
  have hAne : (p.A 1).Nonempty := by rw [← Finset.card_pos, hAc]; omega
  obtain ⟨b₀, -⟩ := hBne
  obtain ⟨bv, hbv⟩ := exists_bijOn_Icc (p.B τ.ℓ) b₀
  obtain ⟨cv, hcv⟩ := exists_bijOn_Icc (p.A 1) b₀
  rw [hBc] at hbv
  rw [hAc] at hcv
  obtain ⟨Ym, hYm, hYmc⟩ := Finset.exists_subset_card_eq hD3
  obtain ⟨Yv, hYv⟩ := exists_bijOn_Icc Ym []
  rw [hYmc] at hYv
  -- the paths `X_j ∋ b_j` and `X'_j ∋ c_j`
  have hcovB := cover X₂ (p.B τ.ℓ) hX₂ hX₂c hBc hX₂1
  have hcovA := cover X₁ (p.A 1) hX₁ hX₁c hAc hX₁1
  let Xc : V → List V := fun b => if h : ∃ P ∈ X₂, b ∈ P then Classical.choose h else []
  let X'c : V → List V := fun c => if h : ∃ P ∈ X₁, c ∈ P then Classical.choose h else []
  have hXc : ∀ b ∈ p.B τ.ℓ, Xc b ∈ X₂ ∧ b ∈ Xc b := by
    intro b hb
    have h := hcovB b hb
    simp only [Xc, h, ↓reduceDIte]
    exact Classical.choose_spec h
  have hX'c : ∀ c ∈ p.A 1, X'c c ∈ X₁ ∧ c ∈ X'c c := by
    intro c hc
    have h := hcovA c hc
    simp only [X'c, h, ↓reduceDIte]
    exact Classical.choose_spec h
  refine ⟨⟨bv, cv, fun j => Xc (bv j), fun j => X'c (cv j), Yv⟩, hbv, hcv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hb := hbv.1 (Finset.mem_coe.mpr hj)
    exact ⟨hX₂ (hXc _ hb).1, (hXc _ hb).2⟩
  · intro j hj k hk he
    have hb := hbv.1 hj
    have hb' := hbv.1 hk
    simp only at he
    have e := uniq (Xc (bv j)) (p.B τ.ℓ) (hX₂1 _ (hXc _ hb).1) (bv j) hb (bv k) hb' (hXc _ hb).2
      (he ▸ (hXc _ hb').2)
    exact hbv.2.1 hj hk e
  · intro j hj
    have hc := hcv.1 (Finset.mem_coe.mpr hj)
    exact ⟨hX₁ (hX'c _ hc).1, (hX'c _ hc).2⟩
  · intro j hj k hk he
    have hc := hcv.1 hj
    have hc' := hcv.1 hk
    simp only at he
    have e := uniq (X'c (cv j)) (p.A 1) (hX₁1 _ (hX'c _ hc).1) (cv j) hc (cv k) hc' (hX'c _ hc).2
      (he ▸ (hX'c _ hc').2)
    exact hcv.2.1 hj hk e
  · intro j hj
    have hy := Finset.mem_coe.mp (hYv.1 (Finset.mem_coe.mpr hj))
    have := Finset.mem_filter.mp (hYm hy)
    exact ⟨this.1, this.2⟩
  · exact hYv.2.1

end Paper.Proofs
