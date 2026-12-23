import Paper.Statements.Stage3b
import Paper.Statements.Stage3a
import Paper.Statements.PrelimWL
import Paper.Lib.Stage3b2

/-!
# Proofs of Section 13, second part (2): the proof of `thm:s3-extraction`

One theorem `Paper.Proofs.X` for each claim `Paper.Statements.X` of the proof of `thm:s3-extraction`
(lines 9384-9454), whose hypotheses are the claims that the paper's proof of `X` uses.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib.Stage3b2


theorem thm_s3_extraction.step_wl (hcons : Paper.Statements.lem_consecutive)
    (hlink : Paper.Statements.obs_linked.i) : Paper.Statements.thm_s3_extraction.step_wl := by
  intro V _ D P N m hP
  have hm : 1 ≤ m := hP.2.1
  have hw := hcons V D P N 1 m hP 1 m le_rfl hm le_rfl
  refine ⟨hw, fun A' hA' B' hB' => (hlink V (P.part 1 m) (P.A 1) (P.B m) ?_ ?_).1 hw A' hA' B' hB'⟩
  · exact ((hP.2.2.2.2.1 1 le_rfl hm).1).trans (S_verts_subset_part P le_rfl hm)
  · exact ((hP.2.2.2.2.1 m hm le_rfl).2.1).trans (S_verts_subset_part P hm le_rfl)

theorem thm_s3_extraction.step_words_L (hsw : Paper.Statements.lem_s3_short_words)
    (hlay : Paper.Statements.thm_s3_extraction.step_layout) :
    Paper.Statements.thm_s3_extraction.step_words_L := by
  intro V _ _ s hs w p hE
  obtain ⟨hp, hpw, hN, hm⟩ := hE
  refine ⟨?_, ?_⟩
  · unfold bufferL
    exact Nat.mul_le_mul_right _ (by omega)
  intro g hg i hi hlong Y hY γ
  obtain ⟨-, hT, hM, -⟩ := hlay p hp g hg
  have hTi := hT i hi
  simp only [Finset.mem_Icc] at hi
  have hmono := extJEnd_mono g (bufferT p) hi.2
  have hT1 : 1 ≤ bufferT p := by unfold bufferT; omega
  have hint : s.IsInterval (extJEnd g (bufferT p) (i - 1) + 2) (extJEnd g (bufferT p) i) := by
    refine ⟨by omega, by omega, ?_⟩
    rw [hm]; rcases hg with rfl | rfl <;> omega
  obtain ⟨l, hl, hw⟩ := hsw V s hs p hp _ _ hint _ le_rfl (by omega) hlong Y hY γ
  exact ⟨l, le_trans hl (by unfold bufferL; exact Nat.mul_le_mul_right _ (by omega)), hw⟩

theorem thm_s3_extraction.step_eta (hsize : Paper.Statements.item_s3_join_size)
    (hcomp : Paper.Statements.item_s3_join_comp)
    (hlay : Paper.Statements.thm_s3_extraction.step_layout) :
    Paper.Statements.thm_s3_extraction.step_eta := by
  intro V _ _ s hs w p hE g hg i hi Xi Yi hXi hYi hmax Y hY
  obtain ⟨hp, hpw, hN, hm⟩ := hE
  obtain ⟨-, -, hM, -⟩ := hlay p hp g hg
  simp only [Finset.mem_Icc] at hi
  set e := extJEnd g (bufferT p) (i - 1) with he
  have hmono := extJEnd_mono g (bufferT p) (show i - 1 ≤ bufferM p by omega)
  have hge : g + 1 ≤ e := by rw [he]; unfold extJEnd; omega
  have hint : s.IsInterval (e + 1) (e + 1) := by
    refine ⟨by omega, le_rfl, ?_⟩
    rw [hm]; rcases hg with rfl | rfl <;> omega
  obtain ⟨h1, -⟩ := hsize V s hs Yi Y hYi.1 hY.1 (by rw [hYi.2, hY.2]) (e + 1) (e + 1) hint
  obtain ⟨η, hη⟩ := Finset.card_pos.1 h1
  rw [← hmax]
  apply Finset.card_le_card_of_injOn (fun φ => φ.trans η)
  · intro φ hφ
    exact hcomp V s hs Xi Yi Y hXi.1 hYi.1 hY.1 (by rw [hXi.2, hYi.2]) (by rw [hYi.2, hY.2])
      (g + 1) e (e + 1) (by omega) hge (by omega) hint.2.2 φ η hφ hη
  · intro φ _ φ' _ h
    simp only at h
    ext x
    have := congrArg (fun f => η.symm (f x)) h
    simpa using this

theorem thm_s3_extraction.step_growth (hext : Paper.Statements.item_s3_join_ext)
    (hsize : Paper.Statements.item_s3_join_size) (hgrowth : Paper.Statements.lem_s3_growth)
    (hwords : Paper.Statements.thm_s3_extraction.step_words_L)
    (heta : Paper.Statements.thm_s3_extraction.step_eta)
    (hlay : Paper.Statements.thm_s3_extraction.step_layout)
    (hN : Paper.Statements.thm_s3_extraction.step_N) :
    Paper.Statements.thm_s3_extraction.step_growth := by
  intro V _ _ s hs w p hE g hg hlong hsmall i hi
  have hE' := hE
  obtain ⟨hp, hpw, hNs, hm⟩ := hE
  obtain ⟨-, hT, hM, -⟩ := hlay p hp g hg
  obtain ⟨-, hN1, hN2, -⟩ := hN w p hp hpw
  have hpN : p ≤ s.N := by rw [hNs]; omega
  have hi' := hi
  simp only [Finset.mem_Icc] at hi
  set e := extJEnd g (bufferT p) (i - 1) with he
  set e' := extJEnd g (bufferT p) i with he'
  have hTi := hT i hi'
  have hT1 : 1 ≤ bufferT p := by unfold bufferT; omega
  have hmonoM := extJEnd_mono g (bufferT p) hi.2
  have hge : g + 1 ≤ e := by rw [he]; unfold extJEnd; omega
  have he'm : e' ≤ s.m := by rw [hm]; rcases hg with rfl | rfl <;> omega
  -- the maximum fiber of `J_{i-1}`
  obtain ⟨Xi, Yi, hXi, hYi, hmax⟩ := exists_maxFiber s (g := g + 1) (h := e) hpN
  have ha := heta V s hs w p hE' g hg i hi' Xi Yi hXi hYi hmax
  -- `m_{i-1} ≥ 1`
  have ha1 : 1 ≤ s.maxFiber (g + 1) e p := by
    have hint : s.IsInterval (g + 1) e := ⟨by omega, hge, by omega⟩
    have := (hsize V s hs Xi Yi hXi.1 hYi.1 (by rw [hXi.2, hYi.2]) (g + 1) e hint).1
    omega
  -- `m_i ≤ m_M ≤ p!/2`
  have hb : (s.maxFiber (g + 1) e' p : ℝ) ≤ (p.factorial : ℝ) / 2 := by
    refine le_trans ?_ hsmall
    have : s.maxFiber (g + 1) e' p ≤ s.maxFiber (g + 1) (extJEnd g (bufferT p) (bufferM p)) p := by
      apply maxFiber_le
      intro X Y hX hY
      refine le_trans (Finset.card_le_card ?_) (le_maxFiber s hX hY)
      exact hext V s hs X Y hX.1 hY.1 (by rw [hX.2, hY.2]) (g + 1) (g + 1) e' _ (by omega) le_rfl
        (by omega) hmonoM (by rw [hm]; rcases hg with rfl | rfl <;> omega)
    exact_mod_cast this
  have hL : 1 ≤ bufferL p := by
    have : 0 < bufferL p := by unfold bufferL; positivity
    omega
  have key := hgrowth V s hs p (by omega) hpN (g + 1) (e + 1) e' (by omega) (by omega) (by omega)
    he'm (bufferL p) hL (hwords V s hs w p hE' |>.2 g hg i hi' (hlong i hi'))
    (s.maxFiber (g + 1) e p) (by exact_mod_cast ha1)
    ⟨Xi, hXi, fun Y hY => by exact_mod_cast ha Y hY⟩ hb
  rw [mul_comm]; exact key

theorem thm_s3_extraction.step_large_fiber (hgr : Paper.Statements.thm_s3_extraction.step_growth)
    (hcon : Paper.Statements.thm_s3_extraction.step_contradiction)
    (hsize : Paper.Statements.item_s3_join_size) (hN : Paper.Statements.thm_s3_extraction.step_N) :
    Paper.Statements.thm_s3_extraction.step_large_fiber := by
  intro V _ _ s hs w p hE g hg hlong
  have hE' := hE
  obtain ⟨hp, hpw, hNs, hm⟩ := hE
  obtain ⟨-, hN1, hN2, -⟩ := hN w p hp hpw
  have hpN : p ≤ s.N := by rw [hNs]; omega
  by_contra hcon'
  push Not at hcon'
  have hsmall : (s.maxFiber (g + 1) (extJEnd g (bufferT p) (bufferM p)) p : ℝ) ≤
      (p.factorial : ℝ) / 2 := by
    obtain ⟨X, Y, hX, hY, hmax⟩ := exists_maxFiber s (g := g + 1)
      (h := extJEnd g (bufferT p) (bufferM p)) hpN
    rw [← hmax]; exact hcon' X Y hX hY
  have hchain := hgr V s hs w p hE' g hg hlong hsmall
  have hL : 1 ≤ bufferL p := by
    have : 0 < bufferL p := by unfold bufferL; positivity
    omega
  -- `m_0 ≥ 1`
  have hm0 : (1 : ℝ) ≤ (s.maxFiber (g + 1) (extJEnd g (bufferT p) 0) p : ℝ) := by
    obtain ⟨X, hX⟩ := exists_pset hpN
    have hint : s.IsInterval (g + 1) (extJEnd g (bufferT p) 0) := by
      have hQ3 : 3 ≤ bufferQ p := by unfold bufferQ; omega
      refine ⟨by omega, by unfold extJEnd; omega, ?_⟩
      rw [hm]; simp only [extJEnd, zero_mul, add_zero]; rcases hg with rfl | rfl <;> omega
    have h1 := (hsize V s hs X X hX.1 hX.1 rfl (g + 1) _ hint).1
    have := le_maxFiber s (g := g + 1) (h := extJEnd g (bufferT p) 0) hX hX
    exact_mod_cast le_trans h1 this
  have hc := hcon p (bufferL p) hp hL (fun i => (s.maxFiber (g + 1) (extJEnd g (bufferT p) i) p : ℝ))
    hm0 (by simpa [bufferM] using hchain)
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hM : bufferM p = 2 * bufferL p * p ^ 2 := rfl
  rw [← hM] at c1 c2
  have hpos : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  linarith



theorem thm_s3_extraction.step_all_bijections (hsize : Paper.Statements.item_s3_join_size)
    (hcomp : Paper.Statements.item_s3_join_comp)
    (hfib : Paper.Statements.thm_s3_extraction.step_fibers) :
    Paper.Statements.thm_s3_extraction.step_all_bijections := by
  intro V _ _ s hs w p hE U₁ V₁ U₂ V₂ hU₁ hV₁ hU₂ hV₂ hA hB X Y hX hY φ
  obtain ⟨hp, hpw, hNs, hm⟩ := hE
  obtain ⟨-, -, -, h2Q, -, -, -⟩ := hfib p hp
  set Q := bufferQ p with hQdef
  have hcard : ∀ {Z Z' : Finset ℕ}, IsPSet s.N p Z → IsPSet s.N p Z' → Z.card = Z'.card :=
    fun hZ hZ' => by rw [hZ.2, hZ'.2]
  obtain ⟨σ, hσ⟩ := Finset.card_pos.1 (hsize V s hs X U₁ hX.1 hU₁.1 (hcard hX hU₁) 1 1
    ⟨le_rfl, le_rfl, by rw [hm]; omega⟩).1
  obtain ⟨τ, hτ⟩ := Finset.card_pos.1 (hsize V s hs V₁ U₂ hV₁.1 hU₂.1 (hcard hV₁ hU₂) Q (Q + 1)
    ⟨by omega, by omega, by rw [hm]; omega⟩).1
  obtain ⟨ω, hω⟩ := Finset.card_pos.1 (hsize V s hs V₂ Y hV₂.1 hY.1 (hcard hV₂ hY) (2 * Q) (2 * Q)
    ⟨by omega, le_rfl, by rw [hm]⟩).1
  set F1 : Finset (↥U₂ ≃ ↥Y) :=
    (s.fiber 2 (Q - 1) U₁ V₁).image (fun α => ((σ.trans α).trans τ).symm.trans φ) with hF1def
  set F2 : Finset (↥U₂ ≃ ↥Y) := (s.fiber (Q + 2) (2 * Q - 1) U₂ V₂).image (fun β => β.trans ω)
    with hF2def
  have hF1 : F1.card = (s.fiber 2 (Q - 1) U₁ V₁).card := by
    apply Finset.card_image_of_injective
    intro α α' h
    simp only at h
    ext u
    have := congrArg (fun f => τ.symm (f.symm (φ (σ.symm u)))) h
    simpa using this
  have hF2 : F2.card = (s.fiber (Q + 2) (2 * Q - 1) U₂ V₂).card := by
    apply Finset.card_image_of_injective
    intro β β' h
    simp only at h
    ext u
    have := congrArg (fun f => ω.symm (f u)) h
    simpa using this
  have hU2Y : Fintype.card (↥U₂ ≃ ↥Y) = p.factorial := by
    have e : ↥U₂ ≃ ↥Y := Fintype.equivOfCardEq (by simp [hU₂.2, hY.2])
    rw [Fintype.card_equiv e]; simp [hU₂.2]
  have hinter : (F1 ∩ F2).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := Finset.card_union_add_card_inter F1 F2
    rw [h, Finset.card_empty, add_zero] at h1
    have h2 := Finset.card_le_univ (F1 ∪ F2)
    rw [hU2Y, h1, hF1, hF2] at h2
    have h3 : ((s.fiber 2 (Q - 1) U₁ V₁).card : ℝ) + (s.fiber (Q + 2) (2 * Q - 1) U₂ V₂).card ≤
        p.factorial := by exact_mod_cast h2
    linarith
  obtain ⟨f, hf⟩ := hinter
  obtain ⟨α, hα, hαf⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hf).1
  obtain ⟨β, hβ, hβf⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hf).2
  have hφ : φ = (((σ.trans α).trans τ).trans β).trans ω := by
    ext x
    have := congrArg (fun g => g (τ (α (σ x)))) (hβf.trans hαf.symm)
    simp only [Equiv.trans_apply] at this
    have h' : ((σ.trans α).trans τ).symm (τ (α (σ x))) = x := by
      rw [Equiv.symm_apply_eq]; rfl
    rw [h'] at this
    simp only [Equiv.trans_apply, this]
  have e1 : Q - 1 + 1 = Q := by omega
  have e2 : 2 * Q - 1 + 1 = 2 * Q := by omega
  have h1 : σ.trans α ∈ s.fiber 1 (Q - 1) X V₁ :=
    hcomp V s hs X U₁ V₁ hX.1 hU₁.1 hV₁.1 (hcard hX hU₁) (hcard hU₁ hV₁) 1 1 (Q - 1) le_rfl le_rfl
      (by omega) (by rw [hm]; omega) σ α hσ hα
  have h2 : (σ.trans α).trans τ ∈ s.fiber 1 (Q + 1) X U₂ :=
    hcomp V s hs X V₁ U₂ hX.1 hV₁.1 hU₂.1 (hcard hX hV₁) (hcard hV₁ hU₂) 1 (Q - 1) (Q + 1) le_rfl
      (by omega) (by omega) (by rw [hm]; omega) _ τ h1 (by rw [e1]; exact hτ)
  have h3 : ((σ.trans α).trans τ).trans β ∈ s.fiber 1 (2 * Q - 1) X V₂ :=
    hcomp V s hs X U₂ V₂ hX.1 hU₂.1 hV₂.1 (hcard hX hU₂) (hcard hU₂ hV₂) 1 (Q + 1) (2 * Q - 1)
      le_rfl (by omega) (by omega) (by rw [hm]; omega) _ β h2 hβ
  have h4 : (((σ.trans α).trans τ).trans β).trans ω ∈ s.fiber 1 (2 * Q) X Y :=
    hcomp V s hs X V₂ Y hX.1 hV₂.1 hY.1 (hcard hX hV₂) (hcard hV₂ hY) 1 (2 * Q - 1) (2 * Q)
      le_rfl (by omega) (by omega) (by rw [hm]) _ ω h3 (by rw [e2]; exact hω)
  rw [hφ]; exact (mem_fiber_iff s _).1 h4

theorem thm_s3_extraction.step_smaller_rank (hrestr : Paper.Statements.item_s3_join_restr)
    (hN : Paper.Statements.thm_s3_extraction.step_N) :
    Paper.Statements.thm_s3_extraction.step_smaller_rank := by
  intro V _ _ s hs w p hE hall X Y hX hY hXY hXp φ
  obtain ⟨hp, hpw, hNs, hm⟩ := hE
  obtain ⟨-, hN1, hN2, -⟩ := hN w p hp hpw
  have hpN : p ≤ s.N := by rw [hNs]; omega
  -- complete `X` and `Y` to `p`-sets
  have hcX : p - X.card ≤ (Finset.Icc 1 s.N \ X).card := by
    rw [Finset.card_sdiff_of_subset hX]; simp; omega
  have hcY : p - Y.card ≤ (Finset.Icc 1 s.N \ Y).card := by
    rw [Finset.card_sdiff_of_subset hY]; simp; omega
  obtain ⟨X2, hX2s, hX2c⟩ := Finset.exists_subset_card_eq hcX
  obtain ⟨Y2, hY2s, hY2c⟩ := Finset.exists_subset_card_eq hcY
  have hdX : Disjoint X X2 := by
    rw [Finset.disjoint_left]; intro x hx hx2; exact (Finset.mem_sdiff.1 (hX2s hx2)).2 hx
  have hdY : Disjoint Y Y2 := by
    rw [Finset.disjoint_left]; intro x hx hx2; exact (Finset.mem_sdiff.1 (hY2s hx2)).2 hx
  set X' := X ∪ X2
  set Y' := Y ∪ Y2
  have hX'c : X'.card = p := by rw [Finset.card_union_of_disjoint hdX, hX2c]; omega
  have hY'c : Y'.card = p := by rw [Finset.card_union_of_disjoint hdY, hY2c]; omega
  have hX'N : X' ⊆ Finset.Icc 1 s.N :=
    Finset.union_subset hX (hX2s.trans Finset.sdiff_subset)
  have hY'N : Y' ⊆ Finset.Icc 1 s.N :=
    Finset.union_subset hY (hY2s.trans Finset.sdiff_subset)
  have e2 : ↥X2 ≃ ↥Y2 := Fintype.equivOfCardEq (by simp [hX2c, hY2c, hXY])
  let f : ↥X' → ↥Y' := fun x =>
    if h : (x : ℕ) ∈ X then ⟨φ ⟨x, h⟩, Finset.mem_union_left _ (φ ⟨x, h⟩).2⟩
    else ⟨e2 ⟨x, by
      rcases Finset.mem_union.1 x.2 with h' | h'
      · exact absurd h' h
      · exact h'⟩, Finset.mem_union_right _ (e2 _).2⟩
  have hf : Function.Injective f := by
    intro x y hxy
    simp only [f] at hxy
    by_cases hx : (x : ℕ) ∈ X <;> by_cases hy : (y : ℕ) ∈ X <;> simp only [hx, hy, dite_true,
      dite_false, Subtype.mk.injEq] at hxy
    · exact Subtype.ext (by simpa using congrArg Subtype.val (φ.injective (Subtype.ext hxy)))
    · exact absurd (hxy ▸ (φ ⟨x, hx⟩).2) (Finset.disjoint_right.1 hdY (e2 _).2)
    · exact absurd (hxy ▸ (e2 _).2) (Finset.disjoint_left.1 hdY (φ ⟨y, hy⟩).2)
    · exact Subtype.ext (by simpa using congrArg Subtype.val (e2.injective (Subtype.ext hxy)))
  set φ' := equivOfInj f hf (by rw [hX'c, hY'c])
  have hφ'mem : φ' ∈ s.fiber 1 (2 * bufferQ p) X' Y' :=
    (mem_fiber_iff s _).2 (hall X' Y' ⟨hX'N, hX'c⟩ ⟨hY'N, hY'c⟩ φ')
  have hval : ∀ (x : ↥X') (h : (x : ℕ) ∈ X), (φ' x : ℕ) = φ ⟨x, h⟩ := by
    intro x h; simp [φ', equivOfInj_apply, f, h]
  have himg : ∀ y, y ∈ Y ↔ y ∈ equivImage φ' X := by
    intro y
    simp only [equivImage, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · intro hy
      refine ⟨⟨φ.symm ⟨y, hy⟩, Finset.mem_union_left _ (φ.symm ⟨y, hy⟩).2⟩,
        (φ.symm ⟨y, hy⟩).2, ?_⟩
      rw [hval _ (φ.symm ⟨y, hy⟩).2]; simp
    · rintro ⟨x, hx, rfl⟩; rw [hval x hx]; exact (φ _).2
  let ψ : ↥X ≃ ↥(equivImage φ' X) := φ.trans (Equiv.subtypeEquivRight himg)
  have hψ := hrestr V s hs X' Y' hX'N hY'N (by rw [hX'c, hY'c]) 1 (2 * bufferQ p)
    ⟨le_rfl, by unfold bufferQ; omega, by rw [hm]⟩ φ' hφ'mem X Finset.subset_union_left ψ (by
      intro x y hxy
      have hy : (y : ℕ) ∈ X := hxy ▸ x.2
      rw [hval y hy]
      have : x = ⟨y, hy⟩ := Subtype.ext hxy
      subst this; simp [ψ])
  exact isRealized_of_values s ψ φ (fun x => by simp [ψ]) ((mem_fiber_iff s _).1 hψ)



theorem thm_s3_extraction.step_final (hwl : Paper.Statements.thm_s3_extraction.step_wl)
    (hbij : Paper.Statements.sec_s3_pairing.refs_bijective)
    (hN : Paper.Statements.thm_s3_extraction.step_N) :
    Paper.Statements.thm_s3_extraction.step_final := by
  intro V _ _ s hs w p hE hall
  obtain ⟨hp, hpw, hNs, hm⟩ := hE
  obtain ⟨-, hN1, hN2, -⟩ := hN w p hp hpw
  have hwN : w ≤ s.N := by rw [hNs]; omega
  have hQ3 : 3 ≤ bufferQ p := by unfold bufferQ; omega
  set m := 2 * bufferQ p with hmdef
  have hm1 : 1 ∈ Finset.Icc 1 s.m := by simp; omega
  have hmm : m ∈ Finset.Icc 1 s.m := by simp; omega
  obtain ⟨-, hA, -⟩ := hbij V s hs 1 hm1
  obtain ⟨-, -, hB⟩ := hbij V s hs m hmm
  have hP : IsWLPath s.D s.P s.N 1 s.m := hs.2.1
  rw [hm] at hP
  set W := Finset.Icc 1 w with hWdef
  have hWN : (W : Set ℕ) ⊆ (Finset.Icc 1 s.N : Set ℕ) := by
    intro x hx; simp [hWdef] at hx ⊢; omega
  have hAinj : Set.InjOn (s.a 1) (W : Set ℕ) := hA.injOn.mono hWN
  have hBinj : Set.InjOn (s.b m) (W : Set ℕ) := hB.injOn.mono hWN
  set oa := (List.range' 1 w).map (s.a 1) with hoa
  set ob := (List.range' 1 w).map (s.b m) with hob
  have hmemW : ∀ x, x ∈ List.range' 1 w ↔ x ∈ W := by intro x; simp [hWdef]; omega
  have hoaN : oa.Nodup := (List.nodup_range').map_on (fun x hx y hy h =>
    hAinj ((hmemW x).1 hx) ((hmemW y).1 hy) h)
  have hobN : ob.Nodup := (List.nodup_range').map_on (fun x hx y hy h =>
    hBinj ((hmemW x).1 hx) ((hmemW y).1 hy) h)
  have hmemoa : ∀ v, v ∈ oa ↔ ∃ x ∈ W, s.a 1 x = v := by
    intro v; simp only [hoa, List.mem_map, hmemW]
  have hmemob : ∀ v, v ∈ ob ↔ ∃ x ∈ W, s.b m x = v := by
    intro v; simp only [hob, List.mem_map, hmemW]
  set As := W.image (s.a 1)
  set Bs := W.image (s.b m)
  have hAs : As ⊆ s.P.A 1 := by
    intro v hv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv; exact hA.mapsTo (hWN hx)
  have hBs : Bs ⊆ s.P.B m := by
    intro v hv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv; exact hB.mapsTo (hWN hx)
  have hoaA : oa.toFinset = As := by ext v; simp only [List.mem_toFinset, hmemoa, As, Finset.mem_image]
  have hobB : ob.toFinset = Bs := by ext v; simp only [List.mem_toFinset, hmemob, Bs, Finset.mem_image]
  have hwlink := (hwl V s.D s.P s.N m hP).2 As hAs Bs hBs
  have hAv : s.P.A 1 ⊆ (s.P.part 1 m).verts :=
    (hP.2.2.2.2.1 1 le_rfl (by omega)).1.trans (S_verts_subset_part s.P le_rfl (by omega))
  have hBv : s.P.B m ⊆ (s.P.part 1 m).verts :=
    (hP.2.2.2.2.1 m (by omega) le_rfl).2.1.trans (S_verts_subset_part s.P (by omega) le_rfl)
  refine ⟨As, Bs, hAs, hBs, by rw [Finset.card_image_of_injOn hAinj]; simp [hWdef],
    by rw [Finset.card_image_of_injOn hBinj]; simp [hWdef], ⟨oa, ob, ⟨hoaN, hoaA⟩, ⟨hobN, hobB⟩, ?_⟩,
    hwlink⟩
  have hdisj : Disjoint As Bs := Finset.disjoint_of_subset_left hAs
    (Finset.disjoint_of_subset_right hBs (outer_disjoint hP (by omega)))
  refine ⟨⟨hoaN, hobN, by rw [hoaA, hobB]; exact hdisj,
    by rw [hoaA]; exact hAs.trans hAv, by rw [hobB]; exact hBs.trans hBv⟩, ?_⟩
  intro M hM _ hMp
  -- labels of the entries of the pairs of `M`
  classical
  let lab1 : V → ℕ := Function.invFunOn (s.a 1) (W : Set ℕ)
  let lab2 : V → ℕ := Function.invFunOn (s.b m) (W : Set ℕ)
  have hl1 : ∀ e ∈ M, lab1 e.1 ∈ W ∧ s.a 1 (lab1 e.1) = e.1 := by
    intro e he
    obtain ⟨x, hx, hxe⟩ := (hmemoa e.1).1 (hM.1 e he).1
    exact Function.invFunOn_pos ⟨x, hx, hxe⟩
  have hl2 : ∀ e ∈ M, lab2 e.2 ∈ W ∧ s.b m (lab2 e.2) = e.2 := by
    intro e he
    obtain ⟨x, hx, hxe⟩ := (hmemob e.2).1 (hM.1 e he).2
    exact Function.invFunOn_pos ⟨x, hx, hxe⟩
  have hinj1 : ∀ e ∈ M, ∀ e' ∈ M, lab1 e.1 = lab1 e'.1 → e = e' := by
    intro e he e' he' h
    apply hM.2.1 e he e' he'
    rw [← (hl1 e he).2, ← (hl1 e' he').2, h]
  have hinj2 : ∀ e ∈ M, ∀ e' ∈ M, lab2 e.2 = lab2 e'.2 → e = e' := by
    intro e he e' he' h
    apply hM.2.2 e he e' he'
    rw [← (hl2 e he).2, ← (hl2 e' he').2, h]
  set X := M.image (fun e => lab1 e.1)
  set Y := M.image (fun e => lab2 e.2)
  have hXc : X.card = M.card := Finset.card_image_of_injOn (fun e he e' he' h => hinj1 e he e' he' h)
  have hYc : Y.card = M.card := Finset.card_image_of_injOn (fun e he e' he' h => hinj2 e he e' he' h)
  have hpick : ∀ x : ↥X, ∃ e ∈ M, lab1 e.1 = x := fun x => by
    obtain ⟨e, he, h⟩ := Finset.mem_image.1 x.2; exact ⟨e, he, h⟩
  let pick : ↥X → V × V := fun x => Classical.choose (hpick x)
  have hpick_spec : ∀ x, pick x ∈ M ∧ lab1 (pick x).1 = x := fun x => Classical.choose_spec (hpick x)
  let f : ↥X → ↥Y := fun x => ⟨lab2 (pick x).2, Finset.mem_image.2 ⟨pick x, (hpick_spec x).1, rfl⟩⟩
  have hf : Function.Injective f := by
    intro x x' h
    simp only [f, Subtype.mk.injEq] at h
    have := hinj2 _ (hpick_spec x).1 _ (hpick_spec x').1 h
    apply Subtype.ext; rw [← (hpick_spec x).2, ← (hpick_spec x').2, this]
  set φ := equivOfInj f hf (by rw [hXc, hYc])
  have hXN : X ⊆ Finset.Icc 1 s.N := by
    intro x hx; obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx; exact hWN (hl1 e he).1
  have hYN : Y ⊆ Finset.Icc 1 s.N := by
    intro x hx; obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx; exact hWN (hl2 e he).1
  obtain ⟨Q, hQ, hQd⟩ := hall X Y hXN hYN (by rw [hXc, hYc]) (by rw [hXc]; exact hMp) φ
  have hmemX : ∀ e ∈ M, lab1 e.1 ∈ X := fun e he => Finset.mem_image.2 ⟨e, he, rfl⟩
  refine ⟨fun e => if h : lab1 e.1 ∈ X then Q ⟨lab1 e.1, h⟩ else [], ?_, ?_⟩
  · intro e he
    simp only [hmemX e he, dite_true]
    obtain ⟨h1, h2, h3⟩ := hQ ⟨lab1 e.1, hmemX e he⟩
    refine ⟨h1, by rw [(hl1 e he).2] at h2; exact h2, ?_⟩
    have hpe : pick ⟨lab1 e.1, hmemX e he⟩ = e :=
      hinj1 _ (hpick_spec _).1 e he (hpick_spec _).2
    have : (φ ⟨lab1 e.1, hmemX e he⟩ : ℕ) = lab2 e.2 := by
      simp only [φ, equivOfInj_apply, f, hpe]
    rw [this, (hl2 e he).2] at h3; exact h3
  · intro e he e' he' hne
    simp only [hmemX e he, hmemX e' he', dite_true]
    apply hQd
    intro h
    exact hne (hinj1 e he e' he' (congrArg Subtype.val h))



theorem thm_s3_extraction
    (hid : Paper.Statements.def_s3_oneshift_refs.identity_exists)
    (hrefs : Paper.Statements.def_s3_temporal.refs_linkage)
    (hN : Paper.Statements.thm_s3_extraction.step_N)
    (hcase : Paper.Statements.thm_s3_extraction.step_case_no_long_pair)
    (hlarge : Paper.Statements.thm_s3_extraction.step_large_fiber)
    (hfib : Paper.Statements.thm_s3_extraction.step_fibers)
    (hall : Paper.Statements.thm_s3_extraction.step_all_bijections)
    (hsmall : Paper.Statements.thm_s3_extraction.step_smaller_rank)
    (hfinal : Paper.Statements.thm_s3_extraction.step_final) :
    Paper.Statements.thm_s3_extraction := by
  intro w p hp hpw V _ D P hP hos
  classical
  obtain ⟨-, hN1, hN2, -⟩ := hN w p hp hpw
  set N := bufferN p w with hNdef
  set m := 2 * bufferQ p with hmdef
  have hQ3 : 3 ≤ bufferQ p := by unfold bufferQ; omega
  have hN1' : 1 ≤ N := by omega
  -- orders witnessing one-shift routing
  let ordA : ℕ → List V := fun i =>
    if h : ClusterHasOneShiftRouting P i then Classical.choose h else []
  let ordB : ℕ → List V := fun i =>
    if h : ClusterHasOneShiftRouting P i then Classical.choose (Classical.choose_spec h) else []
  have hord : ∀ i ∈ Finset.Icc 1 m, IsOrderOf (ordA i) (P.A i) ∧ IsOrderOf (ordB i) (P.B i) ∧
      HasOneShiftRouting (P.S i) (ordA i) (ordB i) := by
    intro i hi
    have h := hos i hi
    simp only [ordA, ordB, h, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec h)
  -- linkages realizing the identity matchings
  let L : ℕ → Finset (List V) := fun i =>
    if h : HasOneShiftRouting (P.S i) (ordA i) (ordB i) then Classical.choose (hid V (P.S i) _ _ h)
    else ∅
  have hL : ∀ i ∈ Finset.Icc 1 m, IsLinkage (P.S i) (L i) ∧ (L i).card = (ordA i).length ∧
      ∀ e ∈ ((ordA i).zip (ordB i)).toFinset, ∃ Q ∈ L i, StartsAt Q e.1 ∧ EndsAt Q e.2 := by
    intro i hi
    have h := (hord i hi).2.2
    simp only [L, h, ↓reduceDIte]
    exact Classical.choose_spec (hid V (P.S i) _ _ h)
  have hlenA : ∀ i ∈ Finset.Icc 1 m, (ordA i).length = N := by
    intro i hi
    have h := (hord i hi).1
    have := List.toFinset_card_of_nodup h.1
    rw [h.2, (hP.2.2.2.2.1 i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2).2.2.2.1] at this
    exact this.symm
  have hrc : IsRefChoice P N 1 m L := by
    intro i hi
    obtain ⟨hoA, hoB, hos'⟩ := hord i hi
    obtain ⟨hLl, hLc, hLz⟩ := hL i hi
    have hxy := isXYLinkage_of_zip hoA.1 hos'.2.1 hLl hLc hLz
    rw [hoA.2, hoB.2] at hxy
    exact ⟨hxy, by rw [hLc, hlenA i hi]⟩
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hRl, hRc⟩ := hrefs V D P N m L ⟨hm1, hP, hrc⟩
  -- a vertex (for the junk values of the setting)
  obtain ⟨x0, -⟩ : (P.A 1).Nonempty := by
    rw [← Finset.card_pos, (hP.2.2.2.2.1 1 le_rfl hm1).2.2.2.1]; omega
  have : Inhabited V := ⟨x0⟩
  -- the labelling of the references
  obtain ⟨ref, href⟩ := exists_bijOn_Icc (references P L 1 m) [x0]
  rw [hRc] at href
  let s : S3Refs V := ⟨D, P, N, m, ordA, ordB, L, ref⟩
  have hs : s.IsSetting := by
    refine ⟨hN1', hP, ?_, href⟩
    intro i hi
    obtain ⟨hoA, hoB, hos'⟩ := hord i hi
    obtain ⟨hLl, hLc, hLz⟩ := hL i hi
    exact ⟨hoA, hoB, hos', hLl, by rw [hLc, hlenA i hi], hLz⟩
  have hE : s.ExtrHyp w p := ⟨hp, hpw, rfl, rfl⟩
  by_cases hc : ∃ g : ℕ, (g = 1 ∨ g = bufferQ p + 1) ∧ ∃ i ∈ Finset.Icc 1 (bufferM p),
      ¬ s.HasLongPair p (extJEnd g (bufferT p) (i - 1) + 2) (extJEnd g (bufferT p) i)
        (extJEnd g (bufferT p) (i - 1) + 2)
  · obtain ⟨g, hg, i, hi, hno⟩ := hc
    exact hcase V s hs w p hE g hg i hi hno
  · push Not at hc
    obtain ⟨U₁, V₁, hU₁, hV₁, hA⟩ := hlarge V s hs w p hE 1 (Or.inl rfl) (hc 1 (Or.inl rfl))
    obtain ⟨U₂, V₂, hU₂, hV₂, hB⟩ := hlarge V s hs w p hE (bufferQ p + 1) (Or.inr rfl)
      (hc _ (Or.inr rfl))
    obtain ⟨e1, e2, -⟩ := hfib p hp
    rw [e1] at hA
    rw [e2] at hB
    have hall' := hall V s hs w p hE U₁ V₁ U₂ V₂ hU₁ hV₁ hU₂ hV₂ hA hB
    exact hfinal V s hs w p hE (hsmall V s hs w p hE hall')



theorem thm_s3_extraction.step_case_no_long_pair (hwin : Paper.Statements.lem_s3_window)
    (hext : Paper.Statements.item_s3_join_ext) (hbij : Paper.Statements.sec_s3_pairing.refs_bijective)
    (hwl : Paper.Statements.thm_s3_extraction.step_wl)
    (hlay : Paper.Statements.thm_s3_extraction.step_layout) :
    Paper.Statements.thm_s3_extraction.step_case_no_long_pair := by
  intro V _ _ s hs w p hE g hg i hi hno
  classical
  have hE' := hE
  obtain ⟨hp, hpw, hNs, hm⟩ := hE
  obtain ⟨-, hT, hM, -⟩ := hlay p hp g hg
  have hTi := hT i hi
  have hi' := Finset.mem_Icc.1 hi
  have hmono := extJEnd_mono g (bufferT p) hi'.2
  have hQ3 : 3 ≤ bufferQ p := by unfold bufferQ; omega
  set a := extJEnd g (bufferT p) (i - 1) + 2 with ha
  set b := extJEnd g (bufferT p) i with hb
  set m := 2 * bufferQ p with hmdef
  have hbm : b ≤ s.m := by rw [hm]; rcases hg with rfl | rfl <;> omega
  have hT4 : bufferT p = 4 * p - 3 := rfl
  have hwh : s.WindowHyp w p a b a := ⟨hp, hpw, by rw [hNs]; rfl, ⟨by omega, by omega, hbm⟩,
    by omega, le_rfl, by omega, hno⟩
  obtain ⟨lam, ⟨hlamN, hlaminj⟩, hreal⟩ := hwin V s hs w p a b a hwh
  have hm1 : 1 ∈ Finset.Icc 1 s.m := by simp; omega
  have hmm : m ∈ Finset.Icc 1 s.m := by simp; omega
  obtain ⟨-, hA, -⟩ := hbij V s hs 1 hm1
  obtain ⟨-, -, hB⟩ := hbij V s hs m hmm
  have hP : IsWLPath s.D s.P s.N 1 s.m := hs.2.1
  rw [hm] at hP
  set la : ℕ → V := fun t => s.a 1 (lam t)
  set lb : ℕ → V := fun t => s.b m (lam t)
  have hw1 : 1 ≤ w := by omega
  have hlaI : Set.InjOn la (Set.Ico 1 (1 + w)) := by
    intro x hx y hy h
    simp only [Set.mem_Ico] at hx hy
    have hx' : x ∈ Finset.Icc 1 (2 * w - 1) := by simp; omega
    have hy' : y ∈ Finset.Icc 1 (2 * w - 1) := by simp; omega
    exact hlaminj hx' hy' (hA.injOn (hlamN x hx') (hlamN y hy') h)
  have hlbI : Set.InjOn lb (Set.Ico w (w + w)) := by
    intro x hx y hy h
    simp only [Set.mem_Ico] at hx hy
    have hx' : x ∈ Finset.Icc 1 (2 * w - 1) := by simp; omega
    have hy' : y ∈ Finset.Icc 1 (2 * w - 1) := by simp; omega
    exact hlaminj hx' hy' (hB.injOn (hlamN x hx') (hlamN y hy') h)
  set oa := (List.range' 1 w).map la with hoa
  set ob := (List.range' w w).map lb with hob
  have hoaN : oa.Nodup := nodup_map_range' hlaI
  have hobN : ob.Nodup := nodup_map_range' hlbI
  have hmemoa : ∀ v, v ∈ oa ↔ ∃ t, 1 ≤ t ∧ t ≤ w ∧ la t = v := by
    intro v; simp only [hoa, List.mem_map, List.mem_range']
    constructor
    · rintro ⟨t, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨1 + c, by omega, by omega, by rw [one_mul]⟩
    · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t, ⟨t - 1, by omega, by omega⟩, rfl⟩
  have hmemob : ∀ v, v ∈ ob ↔ ∃ u, w ≤ u ∧ u ≤ 2 * w - 1 ∧ lb u = v := by
    intro v; simp only [hob, List.mem_map, List.mem_range']
    constructor
    · rintro ⟨t, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨w + c, by omega, by omega, by rw [one_mul]⟩
    · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t, ⟨t - w, by omega, by omega⟩, rfl⟩
  have hlamN' : ∀ t, 1 ≤ t → t ≤ 2 * w - 1 → lam t ∈ Finset.Icc 1 s.N := fun t h1 h2 =>
    hlamN t (by simp; omega)
  have hAs : oa.toFinset ⊆ s.P.A 1 := by
    intro v hv; obtain ⟨t, h1, h2, rfl⟩ := (hmemoa v).1 (List.mem_toFinset.1 hv)
    exact hA.mapsTo (hlamN' t h1 (by omega))
  have hBs : ob.toFinset ⊆ s.P.B m := by
    intro v hv; obtain ⟨t, h1, h2, rfl⟩ := (hmemob v).1 (List.mem_toFinset.1 hv)
    exact hB.mapsTo (hlamN' t (by omega) h2)
  have hAv : s.P.A 1 ⊆ (s.P.part 1 m).verts :=
    (hP.2.2.2.2.1 1 le_rfl (by omega)).1.trans (S_verts_subset_part s.P le_rfl (by omega))
  have hBv : s.P.B m ⊆ (s.P.part 1 m).verts :=
    (hP.2.2.2.2.1 m (by omega) le_rfl).2.1.trans (S_verts_subset_part s.P (by omega) le_rfl)
  have hdisj : Disjoint oa.toFinset ob.toFinset := Finset.disjoint_of_subset_left hAs
    (Finset.disjoint_of_subset_right hBs (outer_disjoint hP (by omega)))
  refine ⟨oa.toFinset, ob.toFinset, hAs, hBs, by rw [List.toFinset_card_of_nodup hoaN]; simp [hoa],
    by rw [List.toFinset_card_of_nodup hobN]; simp [hob], ⟨oa, ob, ⟨hoaN, rfl⟩, ⟨hobN, rfl⟩,
    ⟨⟨hoaN, hobN, hdisj, hAs.trans hAv, hBs.trans hBv⟩, ?_⟩⟩,
    (hwl V s.D s.P s.N m hP).2 _ hAs _ hBs⟩
  -- realizing an increasing partial matching of rank at most `p`
  intro M hM hMinc hMp
  let tl : V → ℕ := Function.invFunOn la (Set.Icc 1 w)
  let ul : V → ℕ := Function.invFunOn lb (Set.Icc w (2 * w - 1))
  have htl : ∀ e ∈ M, 1 ≤ tl e.1 ∧ tl e.1 ≤ w ∧ la (tl e.1) = e.1 := by
    intro e he
    obtain ⟨t, h1, h2, h3⟩ := (hmemoa e.1).1 (hM.1 e he).1
    have := Function.invFunOn_pos (f := la) (s := Set.Icc 1 w) ⟨t, ⟨h1, h2⟩, h3⟩
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hul : ∀ e ∈ M, w ≤ ul e.2 ∧ ul e.2 ≤ 2 * w - 1 ∧ lb (ul e.2) = e.2 := by
    intro e he
    obtain ⟨t, h1, h2, h3⟩ := (hmemob e.2).1 (hM.1 e he).2
    have := Function.invFunOn_pos (f := lb) (s := Set.Icc w (2 * w - 1)) ⟨t, ⟨h1, h2⟩, h3⟩
    exact ⟨this.1.1, this.1.2, this.2⟩
  have htlinj : ∀ e ∈ M, ∀ e' ∈ M, tl e.1 = tl e'.1 → e = e' := by
    intro e he e' he' h
    apply hM.2.1 e he e' he'; rw [← (htl e he).2.2, ← (htl e' he').2.2, h]
  have hidxa : ∀ e ∈ M, oa.idxOf e.1 = tl e.1 - 1 := by
    intro e he
    have := idxOf_map_range' hlaI (htl e he).1 (by have := (htl e he).2.1; omega)
    rw [(htl e he).2.2] at this; exact this
  have hidxb : ∀ e ∈ M, ob.idxOf e.2 = ul e.2 - w := by
    intro e he
    have := idxOf_map_range' hlbI (hul e he).1 (by have := (hul e he).2.1; omega)
    rw [(hul e he).2.2] at this; exact this
  have hincr : ∀ e ∈ M, ∀ e' ∈ M, tl e.1 < tl e'.1 → ul e.2 < ul e'.2 := by
    intro e he e' he' h
    have := hMinc e he e' he' (by rw [hidxa e he, hidxa e' he']; have := (htl e he).1; omega)
    rw [hidxb e he, hidxb e' he'] at this
    have := (hul e he).1; have := (hul e' he').1; omega
  -- sorting the sources
  set r := M.card
  set T1 := M.image (fun e => tl e.1)
  have hT1c : T1.card = r := Finset.card_image_of_injOn (fun e he e' he' h => htlinj e he e' he' h)
  let ιe := T1.orderEmbOfFin hT1c
  let ι : ℕ → ℕ := fun c => if h : c - 1 < r then ιe ⟨c - 1, h⟩ else 0
  have hιT : ∀ c ∈ Finset.Icc 1 r, ι c ∈ T1 := by
    intro c hc; simp only [Finset.mem_Icc] at hc
    simp only [ι, show c - 1 < r by omega, ↓reduceDIte]; exact T1.orderEmbOfFin_mem hT1c _
  have hpe : ∀ c ∈ Finset.Icc 1 r, ∃ e ∈ M, tl e.1 = ι c := by
    intro c hc; obtain ⟨e, he, h⟩ := Finset.mem_image.1 (hιT c hc); exact ⟨e, he, h⟩
  let pe : ℕ → V × V := fun c => if h : c ∈ Finset.Icc 1 r then Classical.choose (hpe c h) else (default, default)
  have hpe' : ∀ c ∈ Finset.Icc 1 r, pe c ∈ M ∧ tl (pe c).1 = ι c := by
    intro c hc; simp only [pe, hc, ↓reduceDIte]; exact Classical.choose_spec (hpe c hc)
  let o : ℕ → ℕ := fun c => ul (pe c).2
  have hιmono : StrictMonoOn ι (Set.Icc 1 r) := by
    intro c hc c' hc' hlt
    simp only [Set.mem_Icc] at hc hc'
    simp only [ι, show c - 1 < r by omega, show c' - 1 < r by omega, ↓reduceDIte]
    exact ιe.strictMono (show (⟨c - 1, _⟩ : Fin r) < ⟨c' - 1, _⟩ by rw [Fin.lt_def]; simp; omega)
  have homono : StrictMonoOn o (Set.Icc 1 r) := by
    intro c hc c' hc' hlt
    have h1 := hpe' c (by simpa using hc)
    have h2 := hpe' c' (by simpa using hc')
    exact hincr _ h1.1 _ h2.1 (by rw [h1.2, h2.2]; exact hιmono hc hc' hlt)
  have hidx : IsWindowIndices w r ι o := by
    refine ⟨hιmono, homono, fun c hc => ?_⟩
    obtain ⟨h1, h2⟩ := hpe' c hc
    obtain ⟨t1, t2, -⟩ := htl _ h1
    obtain ⟨u1, u2, -⟩ := hul _ h1
    exact ⟨by rw [← h2]; exact t1, by rw [← h2]; exact t2, u1, u2⟩
  -- the bijection `λ_{i_e} ↦ λ_{o_e}` and its realization
  set X := (Finset.Icc 1 r).image (fun c => lam (ι c))
  set Y := (Finset.Icc 1 r).image (fun c => lam (o c))
  have hιr : ∀ c ∈ Finset.Icc 1 r, 1 ≤ ι c ∧ ι c ≤ 2 * w - 1 := fun c hc =>
    ⟨(hidx.2.2 c hc).1, by have := (hidx.2.2 c hc).2.1; omega⟩
  have hor : ∀ c ∈ Finset.Icc 1 r, 1 ≤ o c ∧ o c ≤ 2 * w - 1 := fun c hc =>
    ⟨by have := (hidx.2.2 c hc).2.2.1; omega, (hidx.2.2 c hc).2.2.2⟩
  have hlamιinj : Set.InjOn (fun c => lam (ι c)) (Finset.Icc 1 r : Set ℕ) := by
    intro c hc c' hc' h
    have := hlaminj (by simp; exact hιr c hc) (by simp; exact hιr c' hc') h
    exact hιmono.injOn (by simpa using hc) (by simpa using hc') this
  have hlamoinj : Set.InjOn (fun c => lam (o c)) (Finset.Icc 1 r : Set ℕ) := by
    intro c hc c' hc' h
    have := hlaminj (by simp; exact hor c hc) (by simp; exact hor c' hc') h
    exact homono.injOn (by simpa using hc) (by simpa using hc') this
  have hXc : X.card = r := by rw [Finset.card_image_of_injOn hlamιinj]; simp
  have hYc : Y.card = r := by rw [Finset.card_image_of_injOn hlamoinj]; simp
  have hcx : ∀ x : ↥X, ∃ c ∈ Finset.Icc 1 r, lam (ι c) = x := fun x => by
    obtain ⟨c, hc, h⟩ := Finset.mem_image.1 x.2; exact ⟨c, hc, h⟩
  let cx : ↥X → ℕ := fun x => Classical.choose (hcx x)
  have hcx' : ∀ x, cx x ∈ Finset.Icc 1 r ∧ lam (ι (cx x)) = x := fun x => Classical.choose_spec (hcx x)
  let f : ↥X → ↥Y := fun x => ⟨lam (o (cx x)), Finset.mem_image.2 ⟨cx x, (hcx' x).1, rfl⟩⟩
  have hf : Function.Injective f := by
    intro x x' h
    simp only [f, Subtype.mk.injEq] at h
    have := hlamoinj (hcx' x).1 (hcx' x').1 h
    apply Subtype.ext; rw [← (hcx' x).2, ← (hcx' x').2, this]
  set φ := equivOfInj f hf (by rw [hXc, hYc])
  have hφv : ∀ (x : ↥X), ∀ c ∈ Finset.Icc 1 r, (x : ℕ) = lam (ι c) → (φ x : ℕ) = lam (o c) := by
    intro x c hc hxc
    have : cx x = c := hlamιinj (hcx' x).1 hc ((hcx' x).2.trans hxc)
    simp only [φ, equivOfInj_apply, f, this]
  have hXN : X ⊆ Finset.Icc 1 s.N := by
    intro x hx; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    exact hlamN' _ (hιr c hc).1 (hιr c hc).2
  have hYN : Y ⊆ Finset.Icc 1 s.N := by
    intro x hx; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    exact hlamN' _ (hor c hc).1 (hor c hc).2
  have hrealab := hreal r (by omega) ι o hidx φ hφv
  have hrealm : s.IsRealized 1 m φ := (mem_fiber_iff s φ).1
    (hext V s hs X Y hXN hYN (by rw [hXc, hYc]) 1 a b m le_rfl (by omega) (by omega) (by omega)
      (by rw [hm]) ((mem_fiber_iff s φ).2 hrealab))
  obtain ⟨Q, hQ, hQd⟩ := hrealm
  -- the paths for the pairs of `M`
  have hmemX : ∀ e ∈ M, lam (tl e.1) ∈ X := by
    intro e he
    have : tl e.1 ∈ T1 := Finset.mem_image.2 ⟨e, he, rfl⟩
    have h2 : tl e.1 ∈ Set.range ιe := by rw [Finset.range_orderEmbOfFin]; exact this
    obtain ⟨⟨c, hc⟩, hceq⟩ := h2
    refine Finset.mem_image.2 ⟨c + 1, by simp; omega, ?_⟩
    simp only [ι, Nat.add_sub_cancel, hc, ↓reduceDIte]
    show lam (ιe ⟨c, hc⟩) = _
    rw [hceq]
  refine ⟨fun e => if h : e ∈ M then Q ⟨lam (tl e.1), hmemX e h⟩ else [], ?_, ?_⟩
  · intro e he
    simp only [he, ↓reduceDIte]
    obtain ⟨h1, h2, h3⟩ := hQ ⟨lam (tl e.1), hmemX e he⟩
    have hte := (htl e he).2.2
    have hue := (hul e he).2.2
    simp only [la, lb] at hte hue
    refine ⟨h1, by rw [hte] at h2; exact h2, ?_⟩
    -- the image of `λ_{tl e}`
    obtain ⟨c, hc, hceq⟩ := Finset.mem_image.1 (hmemX e he)
    have hc' := hpe' c hc
    have hpee : pe c = e := htlinj _ hc'.1 e he (by
      rw [hc'.2]; exact hlaminj (by simp; exact hιr c hc)
        (by simp; have := htl e he; omega) hceq)
    have hφe := hφv ⟨lam (tl e.1), hmemX e he⟩ c hc hceq.symm
    rw [hφe] at h3
    have : o c = ul e.2 := by simp only [o, hpee]
    rw [this, hue] at h3
    exact h3
  · intro e he e' he' hne
    simp only [he, he', ↓reduceDIte]
    apply hQd
    intro h
    have h' := congrArg Subtype.val h
    simp only at h'
    have := hlaminj (by simp; have := htl e he; omega) (by simp; have := htl e' he'; omega) h'
    exact hne (htlinj e he e' he' this)

end Paper.Proofs
