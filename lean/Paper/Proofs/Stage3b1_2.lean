import Paper.Statements.Stage3b
import Paper.Lib.Stage3b1
import Mathlib.Tactic.Linarith

/-!
# Proofs of the claims of `sec:s3-proper` (Section 13): the moves and the composition in the proof of
`lem:s3-window`, and the lemma itself

Each theorem `Paper.Proofs.X` proves `Paper.Statements.X` from the claims that the paper's proof of `X`
uses (its hypotheses).
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib.Stage3b1

theorem lem_s3_window.step_moves (hos : Paper.Statements.item_s3_OS) :
    Paper.Statements.lem_s3_window.step_moves := by
  intro V _ _ s hs w p g h j hW lam js hlam hjs r hr1 hrp ι o hio k hk ψ hψ1 hψ2
  obtain ⟨hp, hpw, hN, hgh, hF, hgj, hjh, hnl⟩ := hW
  obtain ⟨hjsm, hjsr, hjsp⟩ := hjs
  obtain ⟨hιm, hom, hiob⟩ := hio
  simp only [Finset.mem_Icc] at hk
  have hkp : k ∈ Finset.Icc 1 p := Finset.mem_Icc.2 ⟨hk.1, by omega⟩
  have hi : js k ∈ Finset.Icc 1 s.m := by
    have := hjsr k hkp
    exact Finset.mem_Icc.2 ⟨hgh.1.trans this.1, this.2.trans hgh.2.2⟩
  set e := r + 1 - k with he
  have heI : e ∈ Finset.Icc 1 r := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  -- positions along the window in `<_{j_k}`
  have hPt : ∀ t, 1 ≤ t → t ≤ 2 * w - 1 →
      s.pos (js k) (lam t) = s.pos (js k) (lam 1) + (t - 1) := by
    intro t ht1 ht2
    induction t with
    | zero => omega
    | succ t ih =>
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · rfl
      · have := hjsp k hkp t (Finset.mem_Icc.2 ⟨htp, by omega⟩)
        rw [this, ih htp (by omega)]
        omega
  have hPlt : ∀ t t', 1 ≤ t → t' ≤ 2 * w - 1 → t < t' →
      s.pos (js k) (lam t) < s.pos (js k) (lam t') := by
    intro t t' h1 h2 h3
    rw [hPt t h1 (by omega), hPt t' (by omega) h2]; omega
  have hPle : ∀ t t', 1 ≤ t → t' ≤ 2 * w - 1 → t ≤ t' →
      s.pos (js k) (lam t) ≤ s.pos (js k) (lam t') := by
    intro t t' h1 h2 h3
    rw [hPt t h1 (by omega), hPt t' (by omega) h2]; omega
  have hbd := fun e' (he' : e' ∈ Finset.Icc 1 r) => hiob e' he'
  have hTok : ∀ k', winTok lam ι o r k' ⊆ Finset.Icc 1 s.N := by
    intro k' x hx
    rcases mem_winTok.1 hx with ⟨e', he', -, rfl⟩ | ⟨e', he', -, rfl⟩
    · have := hbd e' he'; exact hlam.1 _ (Finset.mem_Icc.2 ⟨this.1, by omega⟩)
    · have := hbd e' he'; exact hlam.1 _ (Finset.mem_Icc.2 ⟨by omega, this.2.2.2⟩)
  have hx₀ : lam (ι e) ∈ winTok lam ι o r (k - 1) :=
    mem_winTok.2 (Or.inl ⟨e, heI, by omega, rfl⟩)
  have hψx₀ : ((ψ ⟨lam (ι e), hx₀⟩ : ↥(winTok lam ι o r k)) : ℕ) = lam (o e) := hψ1 _ rfl
  have hbe := hbd e heI
  have hr := hos V s hs (js k) hi _ _ (hTok _) (hTok _) ⟨lam (ι e), hx₀⟩ ψ
    (fun x hx => hψ2 x (fun h' => hx (Subtype.ext h')))
    (by rw [hψx₀]; exact hPle _ _ hbe.1 (by omega) (by omega))
    (by
      intro x hx
      have hxv : (x : ℕ) ≠ lam (ι e) := fun h' => hx (Subtype.ext h')
      rw [hψx₀]
      rcases mem_winTok.1 x.2 with ⟨e', he', hk', hxe⟩ | ⟨e', he', hk', hxe⟩
      · left
        have hne : e' ≠ e := by rintro rfl; exact hxv hxe
        have hlt : e' < e := by omega
        have h1 := hbd e' he'
        have h2 : ι e' < ι e := hιm (show e' ∈ Set.Icc 1 r by
          have := Finset.mem_Icc.1 he'; exact ⟨this.1, this.2⟩)
          (show e ∈ Set.Icc 1 r by have := Finset.mem_Icc.1 heI; exact ⟨this.1, this.2⟩) hlt
        rw [hxe]
        exact hPlt _ _ h1.1 (by omega) h2
      · right
        have hlt : e < e' := by omega
        have h1 := hbd e' he'
        have h2 : o e < o e' := hom (show e ∈ Set.Icc 1 r by
          have := Finset.mem_Icc.1 heI; exact ⟨this.1, this.2⟩)
          (show e' ∈ Set.Icc 1 r by have := Finset.mem_Icc.1 he'; exact ⟨this.1, this.2⟩) hlt
        rw [hxe]
        exact hPlt _ _ (by omega) h1.2.2.2 h2)
  exact (mem_fiber s).1 hr

theorem lem_s3_window.step_compose (hid : Paper.Statements.item_s3_join_id)
    (hcomp : Paper.Statements.item_s3_join_comp) (hext : Paper.Statements.item_s3_join_ext) :
    Paper.Statements.lem_s3_window.step_compose := by
  intro V _ _ s hs w p g h j hW lam js hlam hjs r hrp ι o hio hmoves φ hφ
  obtain ⟨hp, hpw, hN, hgh, hF, hgj, hjh, hnl⟩ := hW
  obtain ⟨hjsm, hjsr, hjsp⟩ := hjs
  obtain ⟨hιm, hom, hiob⟩ := hio
  have hbd := fun e' (he' : e' ∈ Finset.Icc 1 r) => hiob e' he'
  have hTok : ∀ k', winTok lam ι o r k' ⊆ Finset.Icc 1 s.N := by
    intro k' x hx
    rcases mem_winTok.1 hx with ⟨e', he', -, rfl⟩ | ⟨e', he', -, rfl⟩
    · have := hbd e' he'; exact hlam.1 _ (Finset.mem_Icc.2 ⟨this.1, by omega⟩)
    · have := hbd e' he'; exact hlam.1 _ (Finset.mem_Icc.2 ⟨by omega, this.2.2.2⟩)
  have hX0 : (Finset.Icc 1 r).image (fun e => lam (ι e)) = winTok lam ι o r 0 := by
    ext x
    rw [mem_winTok, Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩; exact Or.inl ⟨e, he, by simp at he; omega, rfl⟩
    · rintro (⟨e, he, -, rfl⟩ | ⟨e, he, hk, -⟩)
      · exact ⟨e, he, rfl⟩
      · simp at he; omega
  have hYr : (Finset.Icc 1 r).image (fun e => lam (o e)) = winTok lam ι o r r := by
    ext x
    rw [mem_winTok, Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩; exact Or.inr ⟨e, he, by simp at he; omega, rfl⟩
    · rintro (⟨e, he, hk, -⟩ | ⟨e, he, -, rfl⟩)
      · simp at he; omega
      · exact ⟨e, he, rfl⟩
  rcases Nat.eq_zero_or_pos r with hr0 | hr1
  · -- `r = 0`: the empty bijection
    subst hr0
    have h0 := hid V s hs ∅ (Finset.empty_subset _) g h hgh
    exact isRealized_congr s (X' := ∅) (Y' := ∅) (by simp) (by simp) φ (Equiv.refl _)
      (fun x => absurd x.2 (by simp)) ((mem_fiber s).1 h0)
  -- index facts
  have hlab : ∀ a b, a ∈ Finset.Icc 1 (2 * w - 1) → b ∈ Finset.Icc 1 (2 * w - 1) →
      lam a = lam b → a = b := fun a b ha hb hab => hlam.2 ha hb hab
  have hmem : ∀ e ∈ Finset.Icc 1 r, e ∈ Set.Icc 1 r := fun e he => by
    have := Finset.mem_Icc.1 he; exact ⟨this.1, this.2⟩
  have hιI : ∀ e ∈ Finset.Icc 1 r, ι e ∈ Finset.Icc 1 (2 * w - 1) := fun e he => by
    have := hbd e he; exact Finset.mem_Icc.2 ⟨this.1, by omega⟩
  have hoI : ∀ e ∈ Finset.Icc 1 r, o e ∈ Finset.Icc 1 (2 * w - 1) := fun e he => by
    have := hbd e he; exact Finset.mem_Icc.2 ⟨by omega, this.2.2.2⟩
  have hιinj : ∀ e ∈ Finset.Icc 1 r, ∀ e' ∈ Finset.Icc 1 r, lam (ι e) = lam (ι e') → e = e' := by
    intro e he e' he' h1
    have h2 := hlab _ _ (hιI e he) (hιI e' he') h1
    exact hιm.injOn (hmem e he) (hmem e' he') h2
  have hoinj : ∀ e ∈ Finset.Icc 1 r, ∀ e' ∈ Finset.Icc 1 r, lam (o e) = lam (o e') → e = e' := by
    intro e he e' he' h1
    have h2 := hlab _ _ (hoI e he) (hoI e' he') h1
    exact hom.injOn (hmem e he) (hmem e' he') h2
  have hr1' : 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.2 ⟨le_rfl, hr1⟩
  have hrr : r ∈ Finset.Icc 1 r := Finset.mem_Icc.2 ⟨hr1, le_rfl⟩
  have hιo : ∀ e ∈ Finset.Icc 1 r, ∀ e' ∈ Finset.Icc 1 r, lam (o e) = lam (ι e') → e = 1 ∧ e' = r := by
    intro e he e' he' h1
    have h2 := hlab _ _ (hoI e he) (hιI e' he') h1
    have b1 := hbd e he; have b2 := hbd e' he'
    constructor
    · by_contra hne
      have : o 1 < o e := hom (hmem 1 hr1') (hmem e he) (by simp at he; omega)
      have := hbd 1 hr1'
      omega
    · by_contra hne
      have : ι e' < ι r := hιm (hmem e' he') (hmem r hrr) (by simp at he'; omega)
      have := hbd r hrr
      omega
  -- the moves
  have hmove : ∀ k ∈ Finset.Icc 1 r, Set.BijOn
      (fun x => if x = lam (ι (r + 1 - k)) then lam (o (r + 1 - k)) else x)
      (winTok lam ι o r (k - 1) : Set ℕ) (winTok lam ι o r k : Set ℕ) := by
    intro k hk
    have hkI := Finset.mem_Icc.1 hk
    have he₀ : r + 1 - k ∈ Finset.Icc 1 r := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_coe] at hx ⊢
      by_cases hxe : x = lam (ι (r + 1 - k))
      · simp only [hxe, ite_true]
        exact mem_winTok.2 (Or.inr ⟨_, he₀, by omega, rfl⟩)
      · simp only [hxe, ite_false]
        rcases mem_winTok.1 hx with ⟨e', he', hk', rfl⟩ | ⟨e', he', hk', rfl⟩
        · have : e' ≠ r + 1 - k := fun h' => hxe (h' ▸ rfl)
          exact mem_winTok.2 (Or.inl ⟨e', he', by omega, rfl⟩)
        · exact mem_winTok.2 (Or.inr ⟨e', he', by omega, rfl⟩)
    · intro x hx y hy hxy
      simp only [Finset.mem_coe] at hx hy
      simp only at hxy
      by_cases hxe : x = lam (ι (r + 1 - k)) <;> by_cases hye : y = lam (ι (r + 1 - k))
      · rw [hxe, hye]
      · simp only [hxe, hye, ite_true, ite_false] at hxy
        exfalso
        rcases mem_winTok.1 hy with ⟨e', he', hk', rfl⟩ | ⟨e', he', hk', rfl⟩
        · obtain ⟨h1, h2⟩ := hιo _ he₀ e' he' hxy
          apply hye; rw [show e' = r + 1 - k by omega]
        · have := hoinj _ he₀ e' he' hxy; omega
      · simp only [hxe, hye, ite_true, ite_false] at hxy
        exfalso
        rcases mem_winTok.1 hx with ⟨e', he', hk', rfl⟩ | ⟨e', he', hk', rfl⟩
        · obtain ⟨h1, h2⟩ := hιo _ he₀ e' he' hxy.symm
          apply hxe; rw [show e' = r + 1 - k by omega]
        · have := hoinj _ he₀ e' he' hxy.symm; omega
      · simpa [hxe, hye] using hxy
    · intro y hy
      simp only [Finset.mem_coe] at hy
      rcases mem_winTok.1 hy with ⟨e', he', hk', rfl⟩ | ⟨e', he', hk', rfl⟩
      · refine ⟨lam (ι e'), mem_winTok.2 (Or.inl ⟨e', he', by omega, rfl⟩), ?_⟩
        have : lam (ι e') ≠ lam (ι (r + 1 - k)) := fun h' => by
          have := hιinj _ he' _ he₀ h'; omega
        simp [this]
      · by_cases he : e' = r + 1 - k
        · refine ⟨lam (ι (r + 1 - k)), mem_winTok.2 (Or.inl ⟨_, he₀, by omega, rfl⟩), ?_⟩
          simp [he]
        · refine ⟨lam (o e'), mem_winTok.2 (Or.inr ⟨e', he', by omega, rfl⟩), ?_⟩
          have : lam (o e') ≠ lam (ι (r + 1 - k)) := fun h' => by
            have := hιo _ he' _ he₀ h'; omega
          simp [this]
  let ψ : ∀ k ∈ Finset.Icc 1 r, ↥(winTok lam ι o r (k - 1)) ≃ ↥(winTok lam ι o r k) :=
    fun k hk => equivOfBijOn _ _ _ (hmove k hk)
  have hψr : ∀ k (hk : k ∈ Finset.Icc 1 r), s.IsRealized (js k) (js k) (ψ k hk) := by
    intro k hk
    apply hmoves k hk (ψ k hk)
    · intro x hx
      show (if (x : ℕ) = _ then _ else _) = _
      simp [hx]
    · intro x hx
      show (if (x : ℕ) = _ then _ else _) = _
      simp [hx]
  have hcardT : ∀ k ∈ Finset.Icc 1 r, (winTok lam ι o r (k - 1)).card = (winTok lam ι o r k).card := by
    intro k hk
    have := Fintype.card_congr (ψ k hk)
    simpa using this
  have hkr : ∀ k ∈ Finset.Icc 1 p, g ≤ js k ∧ js k ≤ h := hjsr
  -- the composites
  have key : ∀ k, 1 ≤ k → k ≤ r → ∃ Φ : ↥(winTok lam ι o r 0) ≃ ↥(winTok lam ι o r k),
      Φ ∈ s.fiber g (js k) _ _ ∧ (winTok lam ι o r 0).card = (winTok lam ι o r k).card ∧
      ∀ x : ↥(winTok lam ι o r 0), ∀ e ∈ Finset.Icc 1 r, (x : ℕ) = lam (ι e) →
        (Φ x : ℕ) = if e + k ≤ r then lam (ι e) else lam (o e) := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
      intro h1r
      have hk : 1 ∈ Finset.Icc 1 r := hr1'
      have hjs1 := hkr 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
      refine ⟨ψ 1 hk, hext V s hs _ _ (hTok _) (hTok _) (hcardT 1 hk) g (js 1) (js 1) (js 1)
        hgh.1 hjs1.1 le_rfl le_rfl (hjs1.2.trans hgh.2.2)
        ((mem_fiber s).2 (hψr 1 hk)), hcardT 1 hk, ?_⟩
      intro x e he hxe
      show (if (x : ℕ) = _ then _ else _) = _
      by_cases her : e = r
      · subst her; simp [hxe]
      · have : lam (ι e) ≠ lam (ι (r + 1 - 1)) := fun h' => by
          have := hιinj _ he _ (by simpa using hrr) h'; omega
        rw [hxe]
        simp only [this, ite_false]
        rw [ite_eq_left (by simp at he; omega)]
    | succ k hk1 ih =>
      intro hkr'
      obtain ⟨Φ, hΦ, hΦc, hΦv⟩ := ih (by omega)
      have hk : k + 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.2 ⟨by omega, hkr'⟩
      have hjk := hkr k (Finset.mem_Icc.2 ⟨hk1, by omega⟩)
      have hjk1 := hkr (k + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      have hlt : js k < js (k + 1) := hjsm (show k ∈ Set.Icc 1 p from ⟨hk1, by omega⟩)
        (show k + 1 ∈ Set.Icc 1 p from ⟨by omega, by omega⟩) (by omega)
      have hψ' : ψ (k + 1) hk ∈ s.fiber (js k + 1) (js (k + 1)) _ _ :=
        hext V s hs _ _ (hTok _) (hTok _) (hcardT (k + 1) hk) (js k + 1) (js (k + 1)) (js (k + 1))
          (js (k + 1)) (by omega) (by omega) le_rfl le_rfl (hjk1.2.trans hgh.2.2)
          ((mem_fiber s).2 (hψr (k + 1) hk))
      refine ⟨Φ.trans (ψ (k + 1) hk), hcomp V s hs _ _ _ (hTok _) (hTok _) (hTok _) hΦc
        (hcardT (k + 1) hk) g (js k) (js (k + 1)) hgh.1 hjk.1 hlt
        (hjk1.2.trans hgh.2.2) Φ (ψ (k + 1) hk) hΦ hψ', hΦc.trans (hcardT (k + 1) hk), ?_⟩
      intro x e he hxe
      have hv := hΦv x e he hxe
      simp only [Equiv.trans_apply]
      show (if ((Φ x : ↥(winTok lam ι o r k)) : ℕ) = _ then _ else _) = _
      rw [hv]
      have he₀ : r + 1 - (k + 1) ∈ Finset.Icc 1 r := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      by_cases h1 : e + (k + 1) ≤ r
      · have h2 : e + k ≤ r := by omega
        have : lam (ι e) ≠ lam (ι (r + 1 - (k + 1))) := fun h' => by
          have := hιinj _ he _ he₀ h'; omega
        simp only [h2, ite_true, this, ite_false, h1]
      · by_cases h2 : e + k ≤ r
        · have : e = r + 1 - (k + 1) := by omega
          simp only [h2, ite_true, h1, ite_false]
          rw [ite_eq_left (by rw [this])]
          rw [this]
        · have : lam (o e) ≠ lam (ι (r + 1 - (k + 1))) := fun h' => by
            have := hιo _ he _ he₀ h'; omega
          simp only [h2, ite_false, this, h1]
  obtain ⟨Φ, hΦ, -, hΦv⟩ := key r hr1 le_rfl
  have hjr := hkr r (Finset.mem_Icc.2 ⟨hr1, hrp⟩)
  have hΦ' := hext V s hs _ _ (hTok _) (hTok _) (by
      have := Fintype.card_congr Φ; simpa using this) g g (js r) h hgh.1 le_rfl hjr.1 hjr.2
    hgh.2.2 hΦ
  apply isRealized_congr s hX0 hYr φ Φ _ ((mem_fiber s).1 hΦ')
  intro x
  obtain ⟨e, he, hxe⟩ := Finset.mem_image.1 x.2
  rw [hΦv _ e he hxe.symm, hφ x e he hxe.symm]
  simp at he
  rw [ite_eq_right (by omega)]

theorem lem_s3_window (havg : Paper.Statements.lem_s3_window.step_averaging)
    (hdir : Paper.Statements.lem_s3_window.step_direction)
    (hmoves : Paper.Statements.lem_s3_window.step_moves)
    (hcomp : Paper.Statements.lem_s3_window.step_compose) : Paper.Statements.lem_s3_window := by
  intro V _ _ s hs w p g h j hW
  obtain ⟨c, hc1, hcw, -, hcp⟩ := havg V s hs w p g h j hW
  obtain ⟨lam, hlam, -, js, hjs⟩ := hdir V s hs w p g h j hW c hc1 hcw hcp
  refine ⟨lam, hlam, fun r hrp ι o hio φ hφ => ?_⟩
  apply hcomp V s hs w p g h j hW lam js hlam hjs r hrp ι o hio _ φ hφ
  intro k hk ψ hψ1 hψ2
  have hr1 : 1 ≤ r := le_trans (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
  exact hmoves V s hs w p g h j hW lam js hlam hjs r hr1 hrp ι o hio k hk ψ hψ1 hψ2

end Paper.Proofs
