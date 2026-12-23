import Paper.Statements.Stage3b
import Paper.Statements.Stage3a
import Paper.Statements.PrelimWL
import Paper.Statements.PrelimTextbook
import Paper.Lib.Stage3b1
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Proofs of the claims of `sec:s3-pairing` to `sec:s3-growth` (Section 13, second part)

Each theorem `Paper.Proofs.X` proves `Paper.Statements.X` from the claims that the paper's proof of `X`
uses (its hypotheses).
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib.Stage3b1

/-! ### Patterns, (P1) -/

theorem item_s3_P1.comp : Paper.Statements.item_s3_P1.comp := by
  intro α β γ r _ ex ey ez f g
  ext c
  simp [pat]

theorem item_s3_P1.inv : Paper.Statements.item_s3_P1.inv := by
  intro α β r _ ex ey f
  ext c
  simp [pat]

theorem item_s3_P1.id : Paper.Statements.item_s3_P1.id := by
  intro α r _ ex
  ext c
  simp [pat]

theorem item_s3_P1.incr : Paper.Statements.item_s3_P1.incr := by
  intro α β r _ ex ey f hf
  have hs : StrictMono (pat ex ey f) := fun c c' h => by simpa [pat] using hf c c' h
  have : (pat ex ey f : Fin r → Fin r) = _root_.id :=
    (hs.range_inj_of_wellFoundedLT strictMono_id).1 (by simp [Set.range_id])
  ext c
  simp [this]

theorem item_s3_P1.unique : Paper.Statements.item_s3_P1.unique := by
  intro α β r _ ex ey σ
  refine ⟨?_, ?_⟩
  · ext c; simp [pat]
  · intro f hf
    subst hf
    ext x; simp [pat]

theorem lem_s3_growth.step_conclude : Paper.Statements.lem_s3_growth.step_conclude := by
  intro a b L hL h
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h2 : (0 : ℝ) < 2 * L := by positivity
  rw [mul_add, mul_one, mul_one_div]
  have : a / (2 * L) ≤ b - a := by
    rw [div_le_iff₀ h2]; linarith
  linarith

theorem lem_s3_growth.step_expectation_lower :
    Paper.Statements.lem_s3_growth.step_expectation_lower := by
  intro c p h
  have hp : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  have hc : (0 : ℝ) ≤ c := by positivity
  have : (2 : ℝ) * c / p.factorial ≤ 1 := by rw [div_le_one hp]; linarith
  have e : 2 * (c : ℝ) * (1 - (c : ℝ) / (p.factorial : ℝ)) = c + c * (1 - 2 * c / p.factorial) := by
    ring
  rw [e]
  nlinarith

theorem lem_s3_short_words.step_length : Paper.Statements.lem_s3_short_words.step_length := by
  intro p l hp hl
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hl' : (2 * l : ℚ) ≤ p * (p - 1) := by
    have : ((2 * l : ℕ) : ℚ) ≤ ((p * (p - 1) : ℕ) : ℚ) := by exact_mod_cast hl
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at this
    linarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

theorem lem_s3_window.step_segment_count : Paper.Statements.lem_s3_window.step_segment_count := by
  intro N p w hp hpw hN
  have h7 : 7 ≤ 4 * p := by omega
  have hN' : (4 * (4 * (p : ℤ) - 7) * (w - 1)) ≤ N := by
    have : ((4 * (4 * p - 7) * (w - 1) : ℕ) : ℤ) ≤ N := by exact_mod_cast hN
    push_cast [Nat.cast_sub h7, Nat.cast_sub (by omega : 1 ≤ w)] at this
    linarith
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp
  have hw' : (p : ℤ) ≤ w := by exact_mod_cast hpw
  constructor <;> nlinarith

theorem lem_s3_window.step_failing_bound : Paper.Statements.lem_s3_window.step_failing_bound := by
  intro N p w hp hpw hN
  have h7 : 7 ≤ 4 * p := by omega
  have hN' : (4 * (4 * (p : ℚ) - 7) * (w - 1)) ≤ N := by
    have : ((4 * (4 * p - 7) * (w - 1) : ℕ) : ℚ) ≤ N := by exact_mod_cast hN
    push_cast [Nat.cast_sub h7, Nat.cast_sub (by omega : 1 ≤ w)] at this
    linarith
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hw' : (p : ℚ) ≤ w := by exact_mod_cast hpw
  nlinarith

theorem lem_s3_window.step_edge_in_segments :
    Paper.Statements.lem_s3_window.step_edge_in_segments := by
  intro N w c' hw
  calc ((Finset.Icc 1 N).filter
        (fun c => c + 2 * w ≤ N + 2 ∧ c ≤ c' ∧ c' + 1 ≤ c + 2 * w - 2)).card
      ≤ (Finset.range (2 * w - 2)).card := by
        apply Finset.card_le_card_of_injOn (fun c => c' - c)
        · intro c hc
          simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hc
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro c hc d hd hcd
          simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hc hd
          simp only at hcd
          omega
    _ = 2 * w - 2 := Finset.card_range _

theorem lem_s3_short_words.step_N : Paper.Statements.lem_s3_short_words.step_N := by
  intro V _ _ s _ p hp g h j x y hxy
  obtain ⟨-, -, -, h1, h2, h3⟩ := hxy
  omega

theorem fig_s3_tokens : Paper.Statements.fig_s3_tokens := by
  unfold Paper.Statements.fig_s3_tokens
  simp only [IsFreeMove]
  decide

theorem lem_s3_short_words.step_factor (hadj : Paper.Statements.sec_prelim_textbook.adjacent_transpositions) :
    Paper.Statements.lem_s3_short_words.step_factor := by
  intro p hp π
  obtain ⟨l, hl, hlen, hprod⟩ := hadj p (by omega) π
  have key : ∀ l : List (Equiv.Perm (Fin p)), (∀ σ ∈ l, IsAdjTransp σ) →
      ∃ ts : List ℕ, ts.length = l.length ∧ (∀ t ∈ ts, 1 ≤ t ∧ t < p) ∧
        (ts.map (adjTransp p)).prod = l.prod := by
    intro l hl
    induction l with
    | nil => exact ⟨[], rfl, by simp, by simp⟩
    | cons σ l ih =>
      obtain ⟨ts, h1, h2, h3⟩ := ih (fun τ hτ => hl τ (List.mem_cons_of_mem _ hτ))
      obtain ⟨i, j, hij, rfl⟩ := hl σ (List.mem_cons_self ..)
      refine ⟨(i.1 + 1) :: ts, by simp [h1], ?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨by omega, by have := j.2; omega⟩
        · exact h2 t ht
      · simp only [List.map_cons, List.prod_cons, h3]
        congr 1
        have hj : (i.1 + 1) < p := by have := j.2; omega
        simp only [adjTransp, show 1 ≤ i.1 + 1 ∧ i.1 + 1 < p from ⟨by omega, hj⟩]
        have : j = ⟨i.1 + 1, hj⟩ := Fin.ext hij
        subst this
        rfl
  obtain ⟨ts, h1, h2, h3⟩ := key l hl
  refine ⟨ts, ?_, h2, by rw [h3, hprod]⟩
  rw [h1]
  have hev : 2 ∣ p * (p - 1) := (Nat.even_mul_pred_self p).two_dvd
  calc 2 * l.length ≤ 2 * (p * (p - 1) / 2) := by omega
    _ = p * (p - 1) := Nat.mul_div_cancel' hev

theorem sec_s3_growth.bounds_polynomial : Paper.Statements.sec_s3_growth.bounds_polynomial := by
  refine ⟨4 * (4 * MvPolynomial.X 0 - 7) * (MvPolynomial.X 1 - 1),
    2 * (3 + 2 * ((12 * MvPolynomial.X 0 + 1) * MvPolynomial.X 0 ^ 3) * MvPolynomial.X 0 ^ 2 *
      (4 * MvPolynomial.X 0 - 2)), ?_⟩
  intro p w hp hpw
  constructor
  · simp only [map_mul, map_sub, map_ofNat, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, bufferN]
    push_cast [Nat.cast_sub (by omega : 7 ≤ 4 * p), Nat.cast_sub (by omega : 1 ≤ w)]
    ring
  · simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, map_one, MvPolynomial.eval_X,
      Matrix.cons_val_zero, bufferQ, bufferM, bufferL, bufferT]
    push_cast [Nat.cast_sub (by omega : 3 ≤ 4 * p)]
    ring

theorem lem_s3_growth.step_average : Paper.Statements.lem_s3_growth.step_average := by
  intro X Y p hX hY B
  have hfac : Fintype.card (Equiv.Perm ↥Y) = p.factorial := by
    rw [Fintype.card_perm, Fintype.card_coe, hY]
  have hcard : ∀ γ : Equiv.Perm ↥Y, (compSet γ B).card = B.card := fun γ =>
    Finset.card_image_of_injective _ (fun φ ψ h => by
      ext x
      have := congrArg (fun χ : ↥X ≃ ↥Y => γ.symm (χ x)) h
      simpa using this)
  have hmem : ∀ (γ : Equiv.Perm ↥Y) (ψ : ↥X ≃ ↥Y), ψ ∈ compSet γ B ↔ ψ.trans γ.symm ∈ B := by
    intro γ ψ
    simp only [compSet, Finset.mem_image]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      convert hφ using 1
      ext x; simp
    · intro h
      exact ⟨_, h, by ext x; simp⟩
  have hfib : ∀ ψ : ↥X ≃ ↥Y,
      (Finset.univ.filter (fun γ : Equiv.Perm ↥Y => ψ ∈ compSet γ B)).card = B.card := by
    intro ψ
    apply Finset.card_nbij' (fun γ => ψ.trans γ.symm) (fun φ => φ.symm.trans ψ)
    · intro γ hγ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hγ
      exact (hmem γ ψ).1 hγ
    · intro φ hφ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rw [hmem]
      have : ψ.trans (φ.symm.trans ψ).symm = φ := by ext x; simp
      rw [this]; exact hφ
    · intro γ _
      ext y; simp
    · intro φ _
      ext x; simp
  have hsum : ∑ γ : Equiv.Perm ↥Y, ((compSet γ B) ∩ B).card = B.card * B.card := by
    have : ∀ γ : Equiv.Perm ↥Y, ((compSet γ B) ∩ B).card =
        ∑ ψ ∈ B, if ψ ∈ compSet γ B then 1 else 0 := by
      intro γ
      rw [Finset.inter_comm, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
    simp_rw [this]
    rw [Finset.sum_comm]
    have : ∀ ψ ∈ B, (∑ γ : Equiv.Perm ↥Y, if ψ ∈ compSet γ B then 1 else 0) = B.card := by
      intro ψ _
      rw [Finset.sum_boole, Nat.cast_id, hfib]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  have htot : (∑ γ : Equiv.Perm ↥Y, (symmDiff (compSet γ B) B).card) + 2 * (B.card * B.card) =
      2 * B.card * p.factorial := by
    rw [← hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have : ∀ γ : Equiv.Perm ↥Y, (symmDiff (compSet γ B) B).card + 2 * ((compSet γ B) ∩ B).card =
        2 * B.card := by
      intro γ; rw [card_symmDiff_add, hcard]; ring
    rw [Finset.sum_congr rfl (fun γ _ => this γ), Finset.sum_const, Finset.card_univ, hfac,
      smul_eq_mul]
    ring
  have hp : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  have htotR : (∑ γ : Equiv.Perm ↥Y, ((symmDiff (compSet γ B) B).card : ℝ)) =
      2 * B.card * p.factorial - 2 * (B.card * B.card) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) htot
    push_cast at this
    linear_combination this
  rw [htotR]
  field_simp

theorem sec_s3_pairing.pattern_example : Paper.Statements.sec_s3_pairing.pattern_example := by
  intro f hf ex ey hex hey
  have rx := listing_rank id ex hex
  have ry : ∀ c : Fin 3, _ := listing_rank id ey hey
  have pv := pat_val id ex ey hey f
  have hx : ∀ c : Fin 3, (ex c : ℕ) = (c : ℕ) + 1 := by
    intro c
    have hr := rx c
    have hm := (ex c).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    fin_cases c <;> rcases hm with h | h | h <;> rw [h] at hr ⊢ <;> revert hr <;> decide
  have hy : ∀ c : Fin 3, (ey c : ℕ) = if (c : ℕ) = 0 then 2 else if (c : ℕ) = 1 then 5 else 7 := by
    intro c
    have hr := ry c
    have hm := (ey c).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    fin_cases c <;> rcases hm with h | h | h <;> rw [h] at hr ⊢ <;> revert hr <;> decide
  refine ⟨?_, ?_, ?_⟩
  · rw [pv, hf, hx]; decide
  · rw [pv, hf, hx]; decide
  · rw [pv, hf, hx]; decide

/-! ### Fibers (`lem:s3-join-pairings`) and words -/

theorem item_s3_join_restr : Paper.Statements.item_s3_join_restr := by
  intro V _ _ s _ X Y _ _ _ g h _ φ hφ X' hX' ψ hψ
  rw [mem_fiber] at hφ ⊢
  obtain ⟨Q, hQ, hdis⟩ := hφ
  refine ⟨fun x => Q ⟨x.1, hX' x.2⟩, fun x => ?_, fun x x' hne => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hQ ⟨x.1, hX' x.2⟩
    refine ⟨h1, h2, ?_⟩
    rw [hψ x ⟨x.1, hX' x.2⟩ rfl]
    exact h3
  · apply hdis
    intro h
    apply hne
    exact Subtype.ext (by simpa using congrArg Subtype.val h)

theorem item_s3_join_ext (hid : Paper.Statements.item_s3_join_id)
    (hcomp : Paper.Statements.item_s3_join_comp) : Paper.Statements.item_s3_join_ext := by
  intro V _ _ s hs X Y hX hY hXY g' g h h' hg' hgg hgh hhh hh' φ hφ
  -- extend to the left
  have hleft : φ ∈ s.fiber g' h X Y := by
    rcases Nat.eq_or_lt_of_le hgg with heq | hlt
    · subst heq; exact hφ
    · have hid' := hid V s hs X hX g' (g - 1) ⟨hg', by omega, by omega⟩
      have := hcomp V s hs X X Y hX hX hY rfl hXY g' (g - 1) h hg' (by omega) (by omega) (by omega)
        (Equiv.refl _) φ hid' (by rwa [show g - 1 + 1 = g by omega])
      simpa using this
  rcases Nat.eq_or_lt_of_le hhh with heq | hlt
  · subst heq; exact hleft
  · have hid' := hid V s hs Y hY (h + 1) h' ⟨by omega, by omega, hh'⟩
    have := hcomp V s hs X Y Y hX hY hY hXY rfl g' h h' hg' (by omega) hlt hh' φ (Equiv.refl _)
      hleft hid'
    simpa using this

theorem sec_s3_pairing.word_compose : Paper.Statements.sec_s3_pairing.word_compose := by
  intro V _ _ s _ p _ _ g h _ X Y Z f f' l l' hf hf'
  induction hf' with
  | nil hY => simpa using hf
  | snoc f' l' e _ hZ he ih =>
    have := S3Refs.IsWord.snoc (f.trans f') (l + l') e ih hZ he
    rw [← add_assoc]
    simpa [Equiv.trans_assoc] using this

theorem sec_s3_pairing.word_inverse (hcomp : Paper.Statements.sec_s3_pairing.word_compose) :
    Paper.Statements.sec_s3_pairing.word_inverse := by
  intro V _ _ s hs p hp hpN g h hgh X Y f l hf
  induction hf with
  | nil hX => simpa using S3Refs.IsWord.nil _ hX
  | snoc f l e hw hZ he ih =>
    have h1 : s.IsWord p g h _ _ e.symm 1 := by
      have := S3Refs.IsWord.snoc (Equiv.refl _) 0 e.symm (S3Refs.IsWord.nil _ hZ)
        (IsWord.psets s hw).2 (by rcases he with he | he; exact Or.inr (by simpa using he); exact Or.inl he)
      simpa using this
    have := hcomp V s hs p hp hpN g h hgh _ _ _ e.symm f.symm 1 l h1 ih
    rw [add_comm]
    simpa using this

/-! ### `lem:s3-growth` -/

theorem lem_s3_growth.step_bounds (hext : Paper.Statements.item_s3_join_ext) :
    Paper.Statements.lem_s3_growth.step_bounds := by
  intro V _ _ s hs p g h h' L a X hG Y hY
  obtain ⟨hp, hpN, hg, hgh, hhh, hh', hL, hw, ha, hX, hXa⟩ := hG
  refine ⟨hXa Y hY, ?_⟩
  calc (s.fiber g h X Y).card ≤ (s.fiber g h' X Y).card :=
        Finset.card_le_card (hext V s hs X Y hX.1 hY.1 (by rw [hX.2, hY.2]) g g h h' hg le_rfl hgh
          hhh.le hh')
    _ ≤ s.maxFiber g h' p := card_fiber_le_maxFiber s hX hY

theorem lem_s3_growth.step_letter (hcomp : Paper.Statements.item_s3_join_comp)
    (hext : Paper.Statements.item_s3_join_ext) (hb : Paper.Statements.lem_s3_growth.step_bounds) :
    Paper.Statements.lem_s3_growth.step_letter := by
  intro V _ _ s hs p g h h' L a X hG Y Z hY hZ β hβ
  have hG' := hG
  obtain ⟨hp, hpN, hg, hgh, hhh, hh', hL, hw, ha, hX, hXa⟩ := hG'
  -- the two sets lie in Φ_{g,h'}(X,Z)
  have hsub1 : compSet β (s.fiber g h X Y) ⊆ s.fiber g h' X Z := by
    intro χ hχ
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hχ
    exact hcomp V s hs X Y Z hX.1 hY.1 hZ.1 (by rw [hX.2, hY.2]) (by rw [hY.2, hZ.2]) g h h' hg hgh
      hhh hh' φ β hφ ((mem_fiber s).2 hβ)
  have hsub2 : s.fiber g h X Z ⊆ s.fiber g h' X Z :=
    hext V s hs X Z hX.1 hZ.1 (by rw [hX.2, hZ.2]) g g h h' hg le_rfl hgh hhh.le hh'
  have hU : (compSet β (s.fiber g h X Y) ∪ s.fiber g h X Z).card ≤ s.maxFiber g h' p :=
    le_trans (Finset.card_le_card (Finset.union_subset hsub1 hsub2))
      (card_fiber_le_maxFiber s hX hZ)
  have hA := (hb V s hs p g h h' L a X hG Y hY).1
  have hB := (hb V s hs p g h h' L a X hG Z hZ).1
  rw [← card_compSet β] at hA
  have key : ∀ (A B : Finset (↥X ≃ ↥Z)), a ≤ (A.card : ℝ) → a ≤ (B.card : ℝ) →
      (A ∪ B).card ≤ s.maxFiber g h' p →
      ((symmDiff A B).card : ℝ) ≤ 2 * ((s.maxFiber g h' p : ℝ) - a) := by
    intro A B hA hB hU
    have h1 := card_symmDiff_add A B
    have h2 := Finset.card_union_add_card_inter A B
    have hU' : ((A ∪ B).card : ℝ) ≤ s.maxFiber g h' p := by exact_mod_cast hU
    have h1' : ((symmDiff A B).card : ℝ) + 2 * (A ∩ B).card = A.card + B.card := by
      exact_mod_cast h1
    have h2' : ((A ∪ B).card : ℝ) + (A ∩ B).card = A.card + B.card := by exact_mod_cast h2
    linarith
  refine ⟨key _ _ hA hB hU, ?_⟩
  have e : symmDiff (compSet β.symm (s.fiber g h X Z)) (s.fiber g h X Y) =
      compSet β.symm (symmDiff (s.fiber g h X Z) (compSet β (s.fiber g h X Y))) := by
    rw [compSet_symmDiff, compSet_symm_compSet]
  rw [e, card_compSet, symmDiff_comm]
  exact key _ _ hA hB hU

theorem lem_s3_growth.step_word (hl : Paper.Statements.lem_s3_growth.step_letter) :
    Paper.Statements.lem_s3_growth.step_word := by
  intro V _ _ s hs p g h h' L a X hG Y Z f l hf
  induction hf with
  | nil hY => simp [compSet_refl]
  | snoc f l e hw hZ he ih =>
    have hps := IsWord.psets s hw
    rw [compSet_trans]
    have htri := card_symmDiff_triangle (compSet e (compSet f (s.fiber g h X _)))
      (compSet e (s.fiber g h X _)) (s.fiber g h X _)
    rw [card_compSet_symmDiff] at htri
    have h2 : ((symmDiff (compSet e (s.fiber g h X _)) (s.fiber g h X _)).card : ℝ) ≤
        2 * ((s.maxFiber g h' p : ℝ) - a) := by
      rcases he with he | he
      · exact (hl V s hs p g h h' L a X hG _ _ hps.2 hZ e he).1
      · simpa using (hl V s hs p g h h' L a X hG _ _ hZ hps.2 e.symm he).2
    have htri' : ((symmDiff (compSet e (compSet f (s.fiber g h X _))) (s.fiber g h X _)).card : ℝ) ≤
        (symmDiff (compSet f (s.fiber g h X _)) (s.fiber g h X _)).card +
        (symmDiff (compSet e (s.fiber g h X _)) (s.fiber g h X _)).card := by exact_mod_cast htri
    push_cast
    linarith

theorem lem_s3_growth.step_expectation_upper (hw : Paper.Statements.lem_s3_growth.step_word)
    (hb : Paper.Statements.lem_s3_growth.step_bounds) :
    Paper.Statements.lem_s3_growth.step_expectation_upper := by
  intro V _ _ s hs p g h h' L a X hG Y hY
  have hG' := hG
  obtain ⟨hp, hpN, hg, hgh, hhh, hh', hL, hword, ha, hX, hXa⟩ := hG'
  have hba : a ≤ (s.maxFiber g h' p : ℝ) := by
    have := hb V s hs p g h h' L a X hG Y hY
    exact le_trans this.1 (by exact_mod_cast this.2)
  have hfac : Fintype.card (Equiv.Perm ↥Y) = p.factorial := by
    rw [Fintype.card_perm, Fintype.card_coe, hY.2]
  have hp0 : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  rw [div_le_iff₀ hp0]
  have : ∀ γ : Equiv.Perm ↥Y,
      ((symmDiff (compSet γ (s.fiber g h X Y)) (s.fiber g h X Y)).card : ℝ) ≤
        2 * L * ((s.maxFiber g h' p : ℝ) - a) := by
    intro γ
    obtain ⟨l, hlL, hl⟩ := hword Y hY γ
    have := hw V s hs p g h h' L a X hG Y Y γ l hl
    have hlL' : (l : ℝ) ≤ L := by exact_mod_cast hlL
    nlinarith
  calc (∑ γ : Equiv.Perm ↥Y, ((symmDiff (compSet γ (s.fiber g h X Y)) (s.fiber g h X Y)).card : ℝ))
      ≤ ∑ γ : Equiv.Perm ↥Y, 2 * (L : ℝ) * ((s.maxFiber g h' p : ℝ) - a) :=
        Finset.sum_le_sum (fun γ _ => this γ)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, hfac, nsmul_eq_mul]; ring

theorem lem_s3_growth (hb : Paper.Statements.lem_s3_growth.step_bounds)
    (hup : Paper.Statements.lem_s3_growth.step_expectation_upper)
    (havg : Paper.Statements.lem_s3_growth.step_average)
    (hlow : Paper.Statements.lem_s3_growth.step_expectation_lower)
    (hconc : Paper.Statements.lem_s3_growth.step_conclude) :
    Paper.Statements.lem_s3_growth := by
  intro V _ _ s hs p hp hpN g h h' hg hgh hhh hh' L hL hword a ha ⟨X, hX, hXa⟩ hbound
  have hG : s.GrowthHyp p g h h' L a X := ⟨hp, hpN, hg, hgh, hhh, hh', hL, hword, ha, hX, hXa⟩
  have hY : IsPSet s.N p X := hX
  obtain ⟨hcA, hcB⟩ := hb V s hs p g h h' L a X hG X hY
  have havg' := havg X X p hX.2 hX.2 (s.fiber g h X X)
  have hc : ((s.fiber g h X X).card : ℝ) ≤ (p.factorial : ℝ) / 2 :=
    le_trans (by exact_mod_cast hcB) hbound
  have hlow' := hlow _ p hc
  have hup' := hup V s hs p g h h' L a X hG X hY
  apply hconc a _ L hL
  rw [havg'] at hup'
  linarith

/-! ### Local orders -/

theorem def_s3_oneshift_refs.local_order (hrb : Paper.Statements.sec_s3_pairing.refs_bijective) :
    Paper.Statements.def_s3_oneshift_refs.local_order := by
  intro V _ _ s hs i hi
  have hA := (hrb V s hs i hi).2.1
  obtain ⟨hnd, hfin⟩ := (set_cluster hs hi).1
  have hA' : Set.BijOn (s.a i) (Finset.Icc 1 s.N : Set ℕ) ((s.ordA i).toFinset : Set V) := by
    rw [hfin]; exact hA
  have hpos : ∀ x ∈ Finset.Icc 1 s.N, s.pos i x = (s.ordA i).idxOf (s.a i x) + 1 := by
    intro x hx
    unfold S3Refs.pos S3Refs.lt
    rw [card_filter_precedes hnd hA' hx]
  have hlen := set_lengthA hs hi
  have hmem : ∀ x ∈ Finset.Icc 1 s.N, s.a i x ∈ s.ordA i := fun x hx =>
    List.mem_toFinset.1 (hA'.mapsTo hx)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    have := List.idxOf_lt_length_iff.2 (hmem x hx)
    simp only [Finset.coe_Icc, Set.mem_Icc] at hx ⊢
    rw [hpos x (Finset.mem_Icc.2 hx)]
    omega
  · intro x hx y hy hxy
    rw [hpos x hx, hpos y hy] at hxy
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 (hmem x hx))
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 (hmem y hy))
    have : s.a i x = s.a i y := by
      rw [← h1, ← h2]
      simp only [Nat.add_right_cancel_iff] at hxy
      simp only [hxy]
    exact hA'.injOn hx hy this
  · intro k hk
    simp only [Finset.coe_Icc, Set.mem_Icc] at hk
    have hk' : k - 1 < (s.ordA i).length := by omega
    obtain ⟨x, hx, hxa⟩ := hA'.surjOn (List.mem_toFinset.2 (List.getElem_mem hk'))
    refine ⟨x, hx, ?_⟩
    rw [hpos x hx, hxa, List.Nodup.idxOf_getElem hnd]
    omega
  · intro x hx y hy
    unfold S3Refs.lt
    rw [Paper.Lib.precedes_iff_idxOf hnd, hpos x hx, hpos y hy]
    simp [hmem x hx, hmem y hy]

theorem lem_s3_normalization.increasing_unique
    (hlo : Paper.Statements.def_s3_oneshift_refs.local_order) :
    Paper.Statements.lem_s3_normalization.increasing_unique := by
  intro V _ _ s hs j hj p X Y hX hY
  have hinj := (hlo V s hs j hj).1.injOn
  have hXi : Set.InjOn (s.pos j) X := hinj.mono (by exact_mod_cast hX.1)
  have hYi : Set.InjOn (s.pos j) Y := hinj.mono (by exact_mod_cast hY.1)
  obtain ⟨ex, hex⟩ := exists_listing hXi hX.2
  obtain ⟨ey, hey⟩ := exists_listing hYi hY.2
  refine ⟨ex.symm.trans ey, fun x x' hxx => ?_, fun f hf => ?_⟩
  · have : ex.symm x < ex.symm x' := by
      have := hex.lt_iff_lt (a := ex.symm x) (b := ex.symm x')
      simp only [Equiv.apply_symm_apply] at this
      exact this.1 hxx
    exact hey this
  · ext x
    have h1 := rk_of_incr hXi f hf x
    have h2 := rk_of_incr hXi (ex.symm.trans ey) (fun x x' hxx => by
      have : ex.symm x < ex.symm x' := by
        have := hex.lt_iff_lt (a := ex.symm x) (b := ex.symm x')
        simp only [Equiv.apply_symm_apply] at this
        exact this.1 hxx
      exact hey this) x
    exact rk_injOn hYi (f x).2 ((ex.symm.trans ey) x).2 (h1.trans h2.symm)

theorem sec_s3_proper.long_pair_restatement
    (hlo : Paper.Statements.def_s3_oneshift_refs.local_order) :
    Paper.Statements.sec_s3_proper.long_pair_restatement := by
  intro V _ _ s hs p hp g h hgh j hgj hjh x hx y hy hxy hcons
  have hj : j ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hgh.1.trans hgj, hjh.trans hgh.2.2⟩
  have hne : s.pos j x ≠ s.pos j y := fun h => hxy ((hlo V s hs j hj).1.injOn hx hy h)
  have hcons' : ∃ i, g ≤ i ∧ i ≤ h ∧ s.Consec i y x := by
    obtain ⟨i, h1, h2, h3⟩ := hcons
    exact ⟨i, h1, h2, h3.symm⟩
  unfold S3Refs.IsLongPair S3Refs.Consec
  unfold S3Refs.Consec at hcons'
  constructor
  · rintro (⟨-, -, -, h1, h2, h3⟩ | ⟨-, -, -, h1, h2, h3⟩) <;> omega
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · left; exact ⟨hx, hy, hcons, by omega, by omega, by omega⟩
    · right; exact ⟨hy, hx, hcons', by omega, by omega, by omega⟩

theorem lem_s3_short_words.step_select (hlo : Paper.Statements.def_s3_oneshift_refs.local_order) :
    Paper.Statements.lem_s3_short_words.step_select := by
  intro V _ _ s hs p hp g h hgh j hgj hjh u v huv t ht
  have hj : j ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hgh.1.trans hgj, hjh.trans hgh.2.2⟩
  have hb := (hlo V s hs j hj).1
  obtain ⟨hu, hv, -, h1, h2, h3⟩ := huv
  have hvN : s.pos j v ≤ s.N := (Finset.mem_Icc.1 (hb.mapsTo hv)).2
  simp only [Finset.mem_Icc] at ht
  obtain ⟨m, hm, hmpos⟩ := hb.surjOn (show s.pos j u + 1 ∈ (Finset.Icc 1 s.N : Set ℕ) by
    simp only [Finset.coe_Icc, Set.mem_Icc]; omega)
  refine ⟨m, hm, by omega, by omega, ?_⟩
  refine ⟨(Finset.Icc 1 s.N).filter (fun z => 0 < s.pos j z ∧ s.pos j z < t),
    Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · rw [card_filter_bijOn hb (fun k => 0 < k ∧ k < t), card_filter_Icc_between _ _ _ (by omega)]
    omega
  · intro z hz; simp only [Finset.mem_filter] at hz; omega
  refine ⟨(Finset.Icc 1 s.N).filter (fun z => s.pos j v < s.pos j z ∧ s.pos j z < s.pos j v + (p - t)),
    Finset.filter_subset _ _, ?_, ?_⟩
  · rw [card_filter_bijOn hb (fun k => s.pos j v < k ∧ k < s.pos j v + (p - t)),
      card_filter_Icc_between _ _ _ (by omega)]
    omega
  · intro z hz; simp only [Finset.mem_filter] at hz; omega

theorem lem_s3_normalization.step_move (hos : Paper.Statements.item_s3_OS)
    (hext : Paper.Statements.item_s3_join_ext) : Paper.Statements.lem_s3_normalization.step_move := by
  intro V _ _ s hs p hp hpN g h hgh j hgj hjh X Y hX hY x₀ ψ hfix hle hout
  have hj : j ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hgh.1.trans hgj, hjh.trans hgh.2.2⟩
  have h1 := hos V s hs j hj X Y hX.1 hY.1 x₀ ψ hfix hle hout
  have h2 := hext V s hs X Y hX.1 hY.1 (hX.2.trans hY.2.symm) g j j h hgh.1 hgj le_rfl hjh
    hgh.2.2 h1
  have := S3Refs.IsWord.snoc (Equiv.refl _) 0 ψ (S3Refs.IsWord.nil X hX) hY
    (Or.inl ((mem_fiber s).1 h2))
  simpa using this

/-! ### `lem:s3-short-words`: the letters `h_s` -/

theorem lem_s3_short_words.step_hs_word (hos : Paper.Statements.item_s3_OS)
    (hext : Paper.Statements.item_s3_join_ext)
    (hlo : Paper.Statements.def_s3_oneshift_refs.local_order) :
    Paper.Statements.lem_s3_short_words.step_hs_word := by
  intro V _ _ s hset p hp g h hgh j hgj hjh u v huv t ht m hm hum hmv Lo hLo hLoc hLop Hi hHi hHic
    hHip φ hφu hφfix
  have hpN := hgh
  obtain ⟨hu, hv, ⟨i, hgi, hih, hcons⟩, h1, h2, h3⟩ := huv
  simp only [Finset.mem_Icc] at ht
  -- the domain and the image
  have hvD : v ∉ insert u (insert m (Lo ∪ Hi)) := by
    simp only [Finset.mem_insert, Finset.mem_union, not_or]
    refine ⟨fun e => by subst e; omega, fun e => by subst e; omega, fun hz => ?_, fun hz => ?_⟩
    · have := hLop v hz; omega
    · have := hHip v hz; omega
  have huI : u ∉ insert v (insert m (Lo ∪ Hi)) := by
    simp only [Finset.mem_insert, Finset.mem_union, not_or]
    refine ⟨fun e => by subst e; omega, fun e => by subst e; omega, fun hz => ?_, fun hz => ?_⟩
    · have := hLop u hz; omega
    · have := hHip u hz; omega
  have hcard : ∀ w, s.pos j w < s.pos j m ∨ s.pos j v ≤ s.pos j w → w ∉ Lo ∪ Hi → w ≠ m →
      (insert w (insert m (Lo ∪ Hi))).card = p := by
    intro w _ hw hwm
    have hmLH : m ∉ Lo ∪ Hi := by
      simp only [Finset.mem_union, not_or]
      exact ⟨fun hz => by have := hLop m hz; omega, fun hz => by have := hHip m hz; omega⟩
    have hdis : Disjoint Lo Hi := Finset.disjoint_left.2 fun z hz hz' => by
      have := hLop z hz; have := hHip z hz'; omega
    rw [Finset.card_insert_of_notMem (by simp [hwm, hw]), Finset.card_insert_of_notMem hmLH,
      Finset.card_union_of_disjoint hdis, hLoc, hHic]
    omega
  have huLH : u ∉ Lo ∪ Hi := by
    simp only [Finset.mem_union, not_or]
    exact ⟨fun hz => by have := hLop u hz; omega, fun hz => by have := hHip u hz; omega⟩
  have hvLH : v ∉ Lo ∪ Hi := fun hz => hvD (by simp [hz])
  have hD : IsPSet s.N p (insert u (insert m (Lo ∪ Hi))) :=
    ⟨by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_union] at hz
      rcases hz with rfl | rfl | hz | hz
      · exact hu
      · exact hm
      · exact hLo hz
      · exact hHi hz,
     hcard u (Or.inl hum) huLH (fun e => by subst e; omega)⟩
  have hI : IsPSet s.N p (insert v (insert m (Lo ∪ Hi))) :=
    ⟨by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_union] at hz
      rcases hz with rfl | rfl | hz | hz
      · exact hv
      · exact hm
      · exact hLo hz
      · exact hHi hz,
     hcard v (Or.inr le_rfl) hvLH (fun e => by subst e; omega)⟩
  have hi : i ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hgh.1.trans hgi, hih.trans hgh.2.2⟩
  have hinj := (hlo V s hset i hi).1.injOn
  unfold S3Refs.Consec at hcons
  rcases hcons with hc | hc
  · -- `u <_i v`: `φ` itself is realized in `[i,i]`
    have hr := hos V s hset i hi _ _ hD.1 hI.1 ⟨u, by simp⟩ φ
      (fun x hx => hφfix x (fun e => hx (Subtype.ext e)))
      (by rw [hφu _ rfl]; dsimp only; omega)
      (by
        intro x hx
        have hxu : (x : ℕ) ≠ u := fun e => hx (Subtype.ext e)
        have hxv : (x : ℕ) ≠ v := fun e => hvD (e ▸ x.2)
        have h1 : s.pos i x ≠ s.pos i u := fun e => hxu (hinj (hD.1 x.2) hu e)
        have h2 : s.pos i x ≠ s.pos i v := fun e => hxv (hinj (hD.1 x.2) hv e)
        rw [hφu _ rfl]
        dsimp only
        omega)
    have h2 := hext V s hset _ _ hD.1 hI.1 (hD.2.trans hI.2.symm) g i i h hgh.1 hgi le_rfl hih
      hgh.2.2 hr
    have := S3Refs.IsWord.snoc (Equiv.refl _) 0 φ (S3Refs.IsWord.nil _ hD) hI
      (Or.inl ((mem_fiber s).1 h2))
    simpa using this
  · -- `v <_i u`: the inverse of `φ` is realized in `[i,i]`
    have hsymm_v : ((φ.symm ⟨v, by simp⟩ : ↥(insert u (insert m (Lo ∪ Hi)))) : ℕ) = u := by
      by_contra hne
      have := hφfix (φ.symm ⟨v, by simp⟩) hne
      simp only [Equiv.apply_symm_apply] at this
      exact hvD (this ▸ (φ.symm ⟨v, by simp⟩).2)
    have hr := hos V s hset i hi _ _ hI.1 hD.1 ⟨v, by simp⟩ φ.symm
      (by
        intro x hx
        have hxv : (x : ℕ) ≠ v := fun e => hx (Subtype.ext e)
        by_contra hne
        have hne' : ((φ.symm x : ↥(insert u (insert m (Lo ∪ Hi)))) : ℕ) ≠ u := by
          intro e
          have := hφu (φ.symm x) e
          simp only [Equiv.apply_symm_apply] at this
          exact hxv this
        have := hφfix (φ.symm x) hne'
        simp only [Equiv.apply_symm_apply] at this
        exact hne this.symm)
      (by rw [hsymm_v]; dsimp only; omega)
      (by
        intro x hx
        have hxv : (x : ℕ) ≠ v := fun e => hx (Subtype.ext e)
        have hxu : (x : ℕ) ≠ u := fun e => huI (e ▸ x.2)
        have h1 : s.pos i x ≠ s.pos i u := fun e => hxu (hinj (hI.1 x.2) hu e)
        have h2 : s.pos i x ≠ s.pos i v := fun e => hxv (hinj (hI.1 x.2) hv e)
        rw [hsymm_v]
        dsimp only
        omega)
    have h2 := hext V s hset _ _ hI.1 hD.1 (hI.2.trans hD.2.symm) g i i h hgh.1 hgi le_rfl hih
      hgh.2.2 hr
    have := S3Refs.IsWord.snoc (Equiv.refl _) 0 φ (S3Refs.IsWord.nil _ hD) hI
      (Or.inr ((mem_fiber s).1 h2))
    simpa using this

theorem lem_s3_short_words.step_hs_pattern : Paper.Statements.lem_s3_short_words.step_hs_pattern := by
  intro V _ _ s hset p hp g h hgh j hgj hjh u v huv t ht m hm hum hmv Lo hLo hLoc hLop Hi hHi hHic
    hHip φ hφu hφfix
  obtain ⟨hu, hv, -, h1, h2, h3⟩ := huv
  simp only [Finset.mem_Icc] at ht
  set key := s.pos j with hkey
  generalize hD : insert u (insert m (Lo ∪ Hi)) = D at φ hφu hφfix ⊢
  generalize hI : insert v (insert m (Lo ∪ Hi)) = I at φ hφu hφfix ⊢
  have huLo : u ∉ Lo := fun hz => by have := hLop u hz; omega
  have hmLo : m ∉ Lo := fun hz => by have := hLop m hz; omega
  -- ranks
  have rDu : rk D key u = t - 1 := by
    unfold rk
    have : D.filter (fun z => key z < key u) = Lo := by
      ext z
      rw [← hD]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | rfl | hz | hz, hk⟩
        · omega
        · omega
        · exact hz
        · have := hHip z hz; omega
      · intro hz; exact ⟨Or.inr (Or.inr (Or.inl hz)), hLop z hz⟩
    rw [this, hLoc]
  have rDm : rk D key m = t := by
    unfold rk
    have : D.filter (fun z => key z < key m) = insert u Lo := by
      ext z
      rw [← hD]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | rfl | hz | hz, hk⟩
        · exact Or.inl rfl
        · omega
        · exact Or.inr hz
        · have := hHip z hz; omega
      · rintro (rfl | hz)
        · exact ⟨Or.inl rfl, hum⟩
        · exact ⟨Or.inr (Or.inr (Or.inl hz)), by have := hLop z hz; omega⟩
    rw [this, Finset.card_insert_of_notMem huLo, hLoc]; omega
  have rIv : rk I key v = t := by
    unfold rk
    have : I.filter (fun z => key z < key v) = insert m Lo := by
      ext z
      rw [← hI]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | rfl | hz | hz, hk⟩
        · omega
        · exact Or.inl rfl
        · exact Or.inr hz
        · have := hHip z hz; omega
      · rintro (rfl | hz)
        · exact ⟨Or.inr (Or.inl rfl), hmv⟩
        · exact ⟨Or.inr (Or.inr (Or.inl hz)), by have := hLop z hz; omega⟩
    rw [this, Finset.card_insert_of_notMem hmLo, hLoc]; omega
  have rIm : rk I key m = t - 1 := by
    unfold rk
    have : I.filter (fun z => key z < key m) = Lo := by
      ext z
      rw [← hI]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | rfl | hz | hz, hk⟩
        · omega
        · omega
        · exact hz
        · have := hHip z hz; omega
      · intro hz; exact ⟨Or.inr (Or.inr (Or.inl hz)), by have := hLop z hz; omega⟩
    rw [this, hLoc]
  have rLo : ∀ z ∈ Lo, rk I key z = rk D key z ∧ rk D key z < t - 1 := by
    intro z hz
    have hzu := hLop z hz
    have eD : D.filter (fun y => key y < key z) = (Lo ∪ Hi).filter (fun y => key y < key z) := by
      ext y
      rw [← hD]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | rfl | hy | hy, hk⟩
        · omega
        · omega
        · exact ⟨Or.inl hy, hk⟩
        · exact ⟨Or.inr hy, hk⟩
      · rintro ⟨hy | hy, hk⟩
        · exact ⟨Or.inr (Or.inr (Or.inl hy)), hk⟩
        · exact ⟨Or.inr (Or.inr (Or.inr hy)), hk⟩
    have eI : I.filter (fun y => key y < key z) = (Lo ∪ Hi).filter (fun y => key y < key z) := by
      ext y
      rw [← hI]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | rfl | hy | hy, hk⟩
        · omega
        · omega
        · exact ⟨Or.inl hy, hk⟩
        · exact ⟨Or.inr hy, hk⟩
      · rintro ⟨hy | hy, hk⟩
        · exact ⟨Or.inr (Or.inr (Or.inl hy)), hk⟩
        · exact ⟨Or.inr (Or.inr (Or.inr hy)), hk⟩
    refine ⟨by unfold rk; rw [eD, eI], ?_⟩
    unfold rk
    rw [eD, ← hLoc]
    apply Finset.card_lt_card
    refine ⟨fun y hy => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_union] at hy
      rcases hy with ⟨hy | hy, hk⟩
      · exact hy
      · have := hHip y hy; have := hLop z hz; omega
    · have := hsub hz
      simp at this
  have rHi : ∀ z ∈ Hi, rk I key z = rk D key z ∧ t + 1 ≤ rk D key z := by
    intro z hz
    have hzv := hHip z hz
    have eD : D.filter (fun y => key y < key z) =
        insert u (insert m ((Lo ∪ Hi).filter (fun y => key y < key z))) := by
      ext y
      rw [← hD]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | rfl | hy | hy, hk⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨Or.inl hy, hk⟩)
        · exact Or.inr (Or.inr ⟨Or.inr hy, hk⟩)
      · rintro (rfl | rfl | ⟨hy | hy, hk⟩)
        · exact ⟨Or.inl rfl, by omega⟩
        · exact ⟨Or.inr (Or.inl rfl), by omega⟩
        · exact ⟨Or.inr (Or.inr (Or.inl hy)), hk⟩
        · exact ⟨Or.inr (Or.inr (Or.inr hy)), hk⟩
    have eI : I.filter (fun y => key y < key z) =
        insert v (insert m ((Lo ∪ Hi).filter (fun y => key y < key z))) := by
      ext y
      rw [← hI]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | rfl | hy | hy, hk⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨Or.inl hy, hk⟩)
        · exact Or.inr (Or.inr ⟨Or.inr hy, hk⟩)
      · rintro (rfl | rfl | ⟨hy | hy, hk⟩)
        · exact ⟨Or.inl rfl, by omega⟩
        · exact ⟨Or.inr (Or.inl rfl), by omega⟩
        · exact ⟨Or.inr (Or.inr (Or.inl hy)), hk⟩
        · exact ⟨Or.inr (Or.inr (Or.inr hy)), hk⟩
    have hmF : m ∉ (Lo ∪ Hi).filter (fun y => key y < key z) := by
      simp only [Finset.mem_filter, Finset.mem_union, not_and]
      rintro (hy | hy)
      · exact absurd hy hmLo
      · have := hHip m hy; omega
    have huF : u ∉ insert m ((Lo ∪ Hi).filter (fun y => key y < key z)) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_union, not_or, not_and]
      refine ⟨fun e => by rw [← e] at hum; omega, ?_⟩
      rintro (hy | hy)
      · exact absurd hy huLo
      · have := hHip u hy; omega
    have hvF : v ∉ insert m ((Lo ∪ Hi).filter (fun y => key y < key z)) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_union, not_or, not_and]
      refine ⟨fun e => by rw [← e] at hmv; omega, ?_⟩
      rintro (hy | hy)
      · have := hLop v hy; omega
      · have := hHip v hy; omega
    refine ⟨by unfold rk; rw [eD, eI, Finset.card_insert_of_notMem huF,
      Finset.card_insert_of_notMem hvF], ?_⟩
    unfold rk
    rw [eD, Finset.card_insert_of_notMem huF, Finset.card_insert_of_notMem hmF]
    have : Lo ⊆ (Lo ∪ Hi).filter (fun y => key y < key z) := fun y hy =>
      Finset.mem_filter.2 ⟨Finset.mem_union_left _ hy, by have := hLop y hy; omega⟩
    have := Finset.card_le_card this
    omega
  -- the pattern
  intro ex ey hex hey
  have htp : 1 ≤ t ∧ t < p := ⟨ht.1, by omega⟩
  rw [adjTransp, dite_eq_left_of_eq_true (eq_true htp)]
  ext c
  rw [pat_val key ex ey hey φ c]
  have hc := rk_listing ex hex c
  change rk I key (φ (ex c)) = _
  rw [Equiv.swap_apply_def]
  have hxD : ((ex c : ↥D) : ℕ) ∈ insert u (insert m (Lo ∪ Hi)) := hD ▸ (ex c).2
  simp only [Finset.mem_insert, Finset.mem_union] at hxD
  rcases hxD with hx | hx | hx | hx
  · rw [hφu _ hx, rIv]
    rw [hx, rDu] at hc
    have : c = ⟨t - 1, by omega⟩ := Fin.ext hc.symm
    simp [this]
  · have hne : ((ex c : ↥D) : ℕ) ≠ u := by rw [hx]; intro e; rw [e] at hum; omega
    rw [hφfix _ hne, hx, rIm]
    rw [hx, rDm] at hc
    have : c = ⟨t, by omega⟩ := Fin.ext hc.symm
    have ht1 : t ≠ t - 1 := by omega
    simp [this, ht1]
  · have hne : ((ex c : ↥D) : ℕ) ≠ u := fun e => huLo (e ▸ hx)
    rw [hφfix _ hne, (rLo _ hx).1, hc]
    have := (rLo _ hx).2
    rw [hc] at this
    have h1 : c ≠ ⟨t - 1, by omega⟩ := fun e => by rw [e] at this; simp at this
    have h2 : c ≠ ⟨t, by omega⟩ := fun e => by rw [e] at this; simp at this; omega
    simp [h1, h2]
  · have hne : ((ex c : ↥D) : ℕ) ≠ u := fun e => by
      have := hHip _ hx; rw [e] at this; omega
    rw [hφfix _ hne, (rHi _ hx).1, hc]
    have := (rHi _ hx).2
    rw [hc] at this
    have h1 : c ≠ ⟨t - 1, by omega⟩ := fun e => by rw [e] at this; simp at this; omega
    have h2 : c ≠ ⟨t, by omega⟩ := fun e => by rw [e] at this; simp at this
    simp [h1, h2]

/-! ### (OS) -/

theorem item_s3_OS.step_matching (hpf : Paper.Statements.sec_s3_pairing.pos_formula)
    (hrb : Paper.Statements.sec_s3_pairing.refs_bijective) :
    Paper.Statements.item_s3_OS.step_matching := by
  intro V _ _ s hs i hi X Y hX hY x₀ ψ hfix hle hout
  obtain ⟨-, hbA, hbB⟩ := hrb V s hs i hi
  obtain ⟨⟨hndA, hfinA⟩, ⟨hndB, hfinB⟩, -⟩ := set_cluster hs hi
  have hxN : ∀ x : ↥X, (x : ℕ) ∈ Finset.Icc 1 s.N := fun x => hX x.2
  have hyN : ∀ y : ↥Y, (y : ℕ) ∈ Finset.Icc 1 s.N := fun y => hY y.2
  -- indices
  have idxA : ∀ x ∈ Finset.Icc 1 s.N, (s.ordA i).idxOf (s.a i x) = s.pos i x - 1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 (hpf V s hs i hi x hx).1
    rw [← h2, List.Nodup.idxOf_getElem hndA]
  have idxB : ∀ x ∈ Finset.Icc 1 s.N, (s.ordB i).idxOf (s.b i x) = s.pos i x - 1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 (hpf V s hs i hi x hx).2
    rw [← h2, List.Nodup.idxOf_getElem hndB]
  have hpos1 : ∀ x, 1 ≤ s.pos i x := fun x => by unfold S3Refs.pos; omega
  have hψ : ∀ x : ↥X, x ≠ x₀ → s.pos i (ψ x) = s.pos i x := fun x hx => by rw [hfix x hx]
  set M := Finset.univ.image (fun x : ↥X => (s.a i x, s.b i (ψ x))) with hM
  have memM : ∀ e ∈ M, ∃ x : ↥X, e = (s.a i x, s.b i (ψ x)) := by
    intro e he
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 he
    exact ⟨x, rfl⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, rfl⟩ := memM e he
    refine ⟨?_, ?_⟩
    · rw [← List.mem_toFinset, hfinA]; exact hbA.mapsTo (hxN x)
    · rw [← List.mem_toFinset, hfinB]; exact hbB.mapsTo (hyN (ψ x))
  · intro e he e' he' h
    obtain ⟨x, rfl⟩ := memM e he
    obtain ⟨x', rfl⟩ := memM e' he'
    have : x = x' := Subtype.ext (hbA.injOn (hxN x) (hxN x') h)
    rw [this]
  · intro e he e' he' h
    obtain ⟨x, rfl⟩ := memM e he
    obtain ⟨x', rfl⟩ := memM e' he'
    have : ψ x = ψ x' := Subtype.ext (hbB.injOn (hyN (ψ x)) (hyN (ψ x')) h)
    rw [ψ.injective this]
  · intro e he e' he' h
    obtain ⟨x, rfl⟩ := memM e he
    obtain ⟨x', rfl⟩ := memM e' he'
    simp only at h ⊢
    rw [idxA _ (hxN x), idxA _ (hxN x')] at h
    rw [idxB _ (hyN (ψ x)), idxB _ (hyN (ψ x'))]
    have h1 := hpos1 x; have h2 := hpos1 x'
    have h3 := hpos1 (ψ x); have h4 := hpos1 (ψ x')
    by_cases hx : x = x₀
    · subst hx
      by_cases hx' : x' = x
      · subst hx'; omega
      · have := hψ x' hx'
        rcases hout x' hx' with h5 | h5 <;> omega
    · have := hψ x hx
      by_cases hx' : x' = x₀
      · subst hx'; omega
      · have := hψ x' hx'; omega
  · intro e he
    obtain ⟨x, rfl⟩ := memM e he
    unfold IsIdentityPair IsForwardShift
    simp only
    rw [idxA _ (hxN x), idxB _ (hyN (ψ x))]
    have h1 := hpos1 x; have h3 := hpos1 (ψ x)
    by_cases hx : x = x₀
    · subst hx; omega
    · have := hψ x hx; omega
  · intro e he e' he' hf hf'
    obtain ⟨x, rfl⟩ := memM e he
    obtain ⟨x', rfl⟩ := memM e' he'
    unfold IsForwardShift at hf hf'
    simp only at hf hf'
    rw [idxA _ (hxN x), idxB _ (hyN (ψ x))] at hf
    rw [idxA _ (hxN x'), idxB _ (hyN (ψ x'))] at hf'
    have hx : x = x₀ := by
      by_contra hx; have := hψ x hx; omega
    have hx' : x' = x₀ := by
      by_contra hx'; have := hψ x' hx'; omega
    rw [hx, hx']

theorem item_s3_OS (hm : Paper.Statements.item_s3_OS.step_matching)
    (hrb : Paper.Statements.sec_s3_pairing.refs_bijective) : Paper.Statements.item_s3_OS := by
  intro V _ _ s hs i hi X Y hX hY x₀ ψ hfix hle hout
  obtain ⟨M1, M2, M3, M4⟩ := hm V s hs i hi X Y hX hY x₀ ψ hfix hle hout
  obtain ⟨-, -, hosr, -⟩ := set_cluster hs hi
  obtain ⟨P, hP, hPdis⟩ := hosr.2.2 _ M1 M2 M3 M4
  have hbA := (hrb V s hs i hi).2.1
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
  rw [mem_fiber]
  refine ⟨fun x => P (s.a i x, s.b i (ψ x)), fun x => ?_, fun x x' hne => ?_⟩
  · have := hP _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    exact ⟨Paper.Lib.IsPath.mono (S_isSubgraph_part le_rfl le_rfl) this.1, this.2.1, this.2.2⟩
  · apply hPdis _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ x'))
    intro heq
    apply hne
    exact Subtype.ext (hbA.injOn (hX x.2) (hX x'.2) (congrArg Prod.fst heq))

/-! ### `lem:s3-normalization` -/

theorem lem_s3_normalization.step_compose (hinv : Paper.Statements.sec_s3_pairing.word_inverse)
    (hcomp : Paper.Statements.sec_s3_pairing.word_compose)
    (huniq : Paper.Statements.lem_s3_normalization.increasing_unique)
    (hlo : Paper.Statements.def_s3_oneshift_refs.local_order) :
    Paper.Statements.lem_s3_normalization.step_compose := by
  intro V _ _ s hs p hp hpN g h hgh j hgj hjh X Y hX hY fX fY hfX hfY hwX hwY f hf
  have hj : j ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hgh.1.trans hgj, hjh.trans hgh.2.2⟩
  have hinj := (hlo V s hs j hj).1.injOn
  have hYi : Set.InjOn (s.pos j) Y := hinj.mono (by exact_mod_cast hY.1)
  -- the composite is increasing
  have hinc : IsIncrBy (s.pos j) (fX.trans fY.symm) := by
    intro x x' hxx
    have h1 := hfX x x' hxx
    simp only [Equiv.trans_apply]
    rcases lt_trichotomy (s.pos j (fY.symm (fX x))) (s.pos j (fY.symm (fX x'))) with h2 | h2 | h2
    · exact h2
    · exfalso
      have := fY.symm.injective (Subtype.ext (hYi (fY.symm (fX x)).2 (fY.symm (fX x')).2 h2))
      rw [this] at h1; exact lt_irrefl _ h1
    · exfalso
      have := hfY _ _ h2
      simp only [Equiv.apply_symm_apply] at this
      exact lt_asymm h1 this
  obtain ⟨f₀, -, hu⟩ := huniq V s hs j hj p X Y hX hY
  have hff : f = fX.trans fY.symm := (hu f hf).trans (hu _ hinc).symm
  refine ⟨hff, ?_⟩
  obtain ⟨l₁, hl₁, hw₁⟩ := hwX
  obtain ⟨l₂, hl₂, hw₂⟩ := hwY
  have := hcomp V s hs p hp hpN g h hgh _ _ _ fX fY.symm l₁ l₂ hw₁
    (hinv V s hs p hp hpN g h hgh _ _ fY l₂ hw₂)
  exact ⟨l₁ + l₂, by omega, hff ▸ this⟩

theorem lem_s3_normalization.step_pack (hmove : Paper.Statements.lem_s3_normalization.step_move)
    (hcomp : Paper.Statements.sec_s3_pairing.word_compose)
    (hlo : Paper.Statements.def_s3_oneshift_refs.local_order) :
    Paper.Statements.lem_s3_normalization.step_pack := by
  intro V _ _ s hs p hp hpN g h hgh j hgj hjh X hX
  have hj : j ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hgh.1.trans hgj, hjh.trans hgh.2.2⟩
  have hb := (hlo V s hs j hj).1
  have hkN : ∀ x ∈ Finset.Icc 1 s.N, 1 ≤ s.pos j x ∧ s.pos j x ≤ s.N := fun x hx => by
    have := hb.mapsTo hx; simpa using this
  -- the labels at the last `k` positions
  have hcardP : ∀ k ≤ s.N, ((Finset.Icc 1 s.N).filter (fun x => s.N < s.pos j x + k)).card = k := by
    intro k hk
    rw [card_filter_bijOn hb (fun c => s.N < c + k)]
    have : (Finset.Icc 1 s.N).filter (fun c => s.N < c + k) = Finset.Icc (s.N + 1 - k) s.N := by
      ext c; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [this, Nat.card_Icc]; omega
  -- the invariant
  have inv : ∀ k ≤ p, ∃ Z : Finset ℕ, ∃ f : ↥X ≃ ↥Z, s.IsWordLE p g h f k ∧ IsIncrBy (s.pos j) f ∧
      IsPSet s.N p Z ∧ ∀ x ∈ Finset.Icc 1 s.N, s.N < s.pos j x + k → x ∈ Z := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨X, Equiv.refl _, ⟨0, le_rfl, by simpa using S3Refs.IsWord.nil X hX⟩,
        fun x x' h => h, hX, fun x hx hk => ?_⟩
      have := hkN x hx; omega
    | succ k ih =>
      intro hk
      obtain ⟨Z, f, hfw, hfi, hZ, hP⟩ := ih (by omega)
      set Pk := (Finset.Icc 1 s.N).filter (fun x => s.N < s.pos j x + k) with hPk
      have hPkZ : Pk ⊆ Z := fun x hx => hP x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
      have hPkc : Pk.card = k := hcardP k (by omega)
      have hne : (Z \ Pk).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hPkZ, hZ.2, hPkc]; omega
      obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image (Z \ Pk) (s.pos j) hne
      have hx₀Z : x₀ ∈ Z := (Finset.mem_sdiff.1 hx₀).1
      have hx₀N : x₀ ∈ Finset.Icc 1 s.N := hZ.1 hx₀Z
      have hx₀P : s.pos j x₀ + k ≤ s.N := by
        by_contra hc
        exact (Finset.mem_sdiff.1 hx₀).2 (Finset.mem_filter.2 ⟨hx₀N, by omega⟩)
      -- the target
      obtain ⟨t, htN, htk⟩ := hb.surjOn (show s.N - k ∈ (Finset.Icc 1 s.N : Set ℕ) by
        simp only [Finset.coe_Icc, Set.mem_Icc]; omega)
      have hkey_lt : ∀ x ∈ Z, x ≠ x₀ → s.pos j x < s.pos j x₀ ∨ s.pos j t < s.pos j x := by
        intro x hx hxx
        by_cases hxP : x ∈ Pk
        · right; rw [htk]; have := (Finset.mem_filter.1 hxP).2; omega
        · left
          have h1 := hmax x (Finset.mem_sdiff.2 ⟨hx, hxP⟩)
          rcases lt_or_eq_of_le h1 with h1 | h1
          · exact h1
          · exact absurd (hb.injOn (hZ.1 hx) hx₀N h1) hxx
      have ht : t ∉ Z.erase x₀ := by
        intro htZ
        obtain ⟨htx, htZ⟩ := Finset.mem_erase.1 htZ
        rcases hkey_lt t htZ htx with h1 | h1
        · rw [htk] at h1; omega
        · exact lt_irrefl _ h1
      let ψ := moveEquiv Z hx₀Z t ht
      have hψ : ∀ x : ↥Z, ((ψ x : ↥(insert t (Z.erase x₀))) : ℕ) = if (x : ℕ) = x₀ then t else x :=
        moveEquiv_apply Z hx₀Z t ht
      have hZ' : IsPSet s.N p (insert t (Z.erase x₀)) := by
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact htN
          · exact hZ.1 (Finset.mem_erase.1 hx).2
        · rw [Finset.card_insert_of_notMem ht, Finset.card_erase_of_mem hx₀Z, hZ.2]
          have : 1 ≤ p := hp
          omega
      have hψw : s.IsWord p g h _ _ ψ 1 := by
        apply hmove V s hs p hp hpN g h hgh j hgj hjh Z _ hZ hZ' ⟨x₀, hx₀Z⟩ ψ
        · intro x hx
          rw [hψ]
          have : (x : ℕ) ≠ x₀ := fun e => hx (Subtype.ext e)
          simp [this]
        · rw [hψ]; rw [ite_eq_left rfl]; rw [htk]; dsimp only; omega
        · intro x hx
          have hxx : (x : ℕ) ≠ x₀ := fun e => hx (Subtype.ext e)
          rw [hψ]; rw [ite_eq_left rfl]
          exact hkey_lt x x.2 hxx
      have hψi : IsIncrBy (s.pos j) ψ := by
        intro x x' hxx
        rw [hψ, hψ]
        by_cases h1 : (x : ℕ) = x₀
        · have h2 : (x' : ℕ) ≠ x₀ := by rw [← h1] at *; intro e; rw [e] at hxx; exact lt_irrefl _ hxx
          rw [ite_eq_left h1, ite_eq_right h2]
          rcases hkey_lt x' x'.2 h2 with h3 | h3
          · rw [h1] at hxx; exact absurd (lt_trans hxx h3) (lt_irrefl _)
          · exact h3
        · by_cases h2 : (x' : ℕ) = x₀
          · rw [ite_eq_right h1, ite_eq_left h2]
            rw [h2] at hxx
            rw [htk]
            omega
          · rw [ite_eq_right h1, ite_eq_right h2]
            exact hxx
      obtain ⟨l, hl, hw⟩ := hfw
      refine ⟨_, f.trans ψ, ⟨l + 1, by omega, hcomp V s hs p hp hpN g h hgh _ _ _ f ψ l 1 hw hψw⟩,
        fun x x' hxx => hψi _ _ (hfi x x' hxx), hZ', fun x hx hxk => ?_⟩
      by_cases hxt : s.pos j x + k = s.N
      · have : x = t := hb.injOn hx htN (by rw [htk]; omega)
        rw [this]; exact Finset.mem_insert_self _ _
      · have hxZ := hP x hx (by omega)
        have : x ≠ x₀ := by rintro rfl; omega
        exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨this, hxZ⟩)
  obtain ⟨Z, f, hfw, hfi, hZ, hP⟩ := inv p le_rfl
  have hZL : Z = s.lastLabels j p := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      exact hP x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
    · rw [hZ.2]
      unfold S3Refs.lastLabels
      rw [hcardP p hpN]
  subst hZL
  exact ⟨f, hfi, hfw⟩

theorem lem_s3_normalization (hpack : Paper.Statements.lem_s3_normalization.step_pack)
    (hcomp : Paper.Statements.lem_s3_normalization.step_compose) :
    Paper.Statements.lem_s3_normalization := by
  intro V _ _ s hs p hp hpN g h hgh j hgj hjh X Y hX hY f hf
  obtain ⟨fX, hfX, hwX⟩ := hpack V s hs p hp hpN g h hgh j hgj hjh X hX
  obtain ⟨fY, hfY, hwY⟩ := hpack V s hs p hp hpN g h hgh j hgj hjh Y hY
  exact (hcomp V s hs p hp hpN g h hgh j hgj hjh X Y hX hY fX fY hfX hfY hwX hwY f hf).2

/-! ### `lem:s3-short-words` -/

theorem lem_s3_short_words.step_compose (hnorm : Paper.Statements.lem_s3_normalization)
    (huniq : Paper.Statements.lem_s3_normalization.increasing_unique)
    (hP1c : Paper.Statements.item_s3_P1.comp) (hP1i : Paper.Statements.item_s3_P1.incr)
    (hP1u : Paper.Statements.item_s3_P1.unique)
    (hcomp : Paper.Statements.sec_s3_pairing.word_compose)
    (hlo : Paper.Statements.def_s3_oneshift_refs.local_order) :
    Paper.Statements.lem_s3_short_words.step_compose := by
  intro V _ _ s hs p hp hpN g h hgh j hgj hjh D I φ hφ Y hY γ ts hts hγ
  have hj : j ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hgh.1.trans hgj, hjh.trans hgh.2.2⟩
  have hinj := (hlo V s hs j hj).1.injOn
  have hlist : ∀ A : Finset ℕ, IsPSet s.N p A → ∃ e : Fin p ≃ ↥A, IsListingBy (s.pos j) e :=
    fun A hA => exists_listing (hinj.mono (by exact_mod_cast hA.1)) hA.2
  -- increasing bijections
  have hincr : ∀ A B : Finset ℕ, IsPSet s.N p A → IsPSet s.N p B →
      ∃ f : ↥A ≃ ↥B, s.IsWordLE p g h f (2 * p) ∧ IsPatBy (s.pos j) f (1 : Equiv.Perm (Fin p)) := by
    intro A B hA hB
    obtain ⟨f, hf, -⟩ := huniq V s hs j hj p A B hA hB
    refine ⟨f, hnorm V s hs p (by omega) hpN g h hgh j hgj hjh A B hA hB f hf, ?_⟩
    intro ex ey hex hey
    apply hP1i _ _ p (by omega) ex ey f
    intro c c' hcc
    have h1 : s.pos j (ex c) < s.pos j (ex c') := hex hcc
    have h2 := hf _ _ h1
    have := hey.lt_iff_lt (a := ey.symm (f (ex c))) (b := ey.symm (f (ex c')))
    simp only [Equiv.apply_symm_apply] at this
    exact this.1 h2
  -- patterns compose
  have hpat : ∀ (A B C : Finset ℕ), IsPSet s.N p B → ∀ (f : ↥A ≃ ↥B) (f' : ↥B ≃ ↥C)
      (σ σ' : Equiv.Perm (Fin p)), IsPatBy (s.pos j) f σ → IsPatBy (s.pos j) f' σ' →
      IsPatBy (s.pos j) (f.trans f') (σ' * σ) := by
    intro A B C hB f f' σ σ' hf hf' ex ez hex hez
    obtain ⟨eb, heb⟩ := hlist B hB
    rw [hP1c _ _ _ p (by omega) ex eb ez f f', hf ex eb hex heb, hf' eb ez heb hez]
  -- words compose
  have hwc : ∀ (A B C : Finset ℕ) (f : ↥A ≃ ↥B) (f' : ↥B ≃ ↥C) (L L' : ℕ),
      s.IsWordLE p g h f L → s.IsWordLE p g h f' L' → s.IsWordLE p g h (f.trans f') (L + L') := by
    intro A B C f f' L L' ⟨l, hl, hw⟩ ⟨l', hl', hw'⟩
    exact ⟨l + l', by omega, hcomp V s hs p (by omega) hpN g h hgh _ _ _ f f' l l' hw hw'⟩
  have claim : ∀ ts : List ℕ, (∀ t ∈ ts, 1 ≤ t ∧ t < p) → ∀ Z : Finset ℕ, IsPSet s.N p Z →
      ∃ f : ↥Y ≃ ↥Z, s.IsWordLE p g h f (ts.length + 2 * p * (ts.length + 1)) ∧
        IsPatBy (s.pos j) f ((ts.map (adjTransp p)).prod) := by
    intro ts
    induction ts with
    | nil =>
      intro _ Z hZ
      obtain ⟨f, hw, hpf⟩ := hincr Y Z hY hZ
      exact ⟨f, by simpa using hw, by simpa using hpf⟩
    | cons t ts ih =>
      intro hts Z hZ
      have ht := hts t (List.mem_cons_self ..)
      have htI : t ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.2 ⟨ht.1, by omega⟩
      obtain ⟨hD, hI, hw1, hpt⟩ := hφ t htI
      obtain ⟨f₀, hw₀, hp₀⟩ := ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')) (D t) hD
      obtain ⟨ι, hwι, hpι⟩ := hincr (I t) Z hI hZ
      refine ⟨f₀.trans ((φ t).trans ι), ?_, ?_⟩
      · have := hwc _ _ _ f₀ ((φ t).trans ι) _ _ hw₀ (hwc _ _ _ (φ t) ι 1 _ ⟨1, le_rfl, hw1⟩ hwι)
        obtain ⟨l, hl, hw⟩ := this
        refine ⟨l, ?_, hw⟩
        simp only [List.length_cons]
        nlinarith
      · have := hpat _ _ _ hD f₀ ((φ t).trans ι) _ _ hp₀ (hpat _ _ _ hI (φ t) ι _ _ hpt hpι)
        simpa [List.map_cons, List.prod_cons, mul_assoc] using this
  obtain ⟨f, hw, hpf⟩ := claim ts hts Y hY
  obtain ⟨ey, hey⟩ := hlist Y hY
  have h1 := (hP1u _ _ p (by omega) ey ey ((ts.map (adjTransp p)).prod)).2 f (hpf ey ey hey hey)
  have h2 := (hP1u _ _ p (by omega) ey ey ((ts.map (adjTransp p)).prod)).2 γ (hγ ey ey hey hey)
  rw [h2, ← h1]
  exact hw

theorem lem_s3_short_words (hN : Paper.Statements.lem_s3_short_words.step_N)
    (hsel : Paper.Statements.lem_s3_short_words.step_select)
    (hword : Paper.Statements.lem_s3_short_words.step_hs_word)
    (hpat : Paper.Statements.lem_s3_short_words.step_hs_pattern)
    (hfac : Paper.Statements.lem_s3_short_words.step_factor)
    (hcomp : Paper.Statements.lem_s3_short_words.step_compose)
    (hlen : Paper.Statements.lem_s3_short_words.step_length) :
    Paper.Statements.lem_s3_short_words := by
  intro V _ _ s hs p hp g h hgh j hgj hjh ⟨u, v, huv⟩ Y hY γ
  have hpN : p ≤ s.N := by have := hN V s hs p hp g h j u v huv; omega
  have huv' := huv
  obtain ⟨hu, hv, -, h1, h2, h3⟩ := huv'
  -- the letters
  have hlet : ∀ t ∈ Finset.Icc 1 (p - 1), ∃ x : Σ (A B : Finset ℕ), ↥A ≃ ↥B,
      IsPSet s.N p x.1 ∧ IsPSet s.N p x.2.1 ∧ s.IsWord p g h x.1 x.2.1 x.2.2 1 ∧
        IsPatBy (s.pos j) x.2.2 (adjTransp p t) := by
    intro t ht
    obtain ⟨m, hm, hum, hmv, Lo, hLo, hLoc, hLop, Hi, hHi, hHic, hHip⟩ :=
      hsel V s hs p hp g h hgh j hgj hjh u v huv t ht
    have hu' : u ∉ insert m (Lo ∪ Hi) := by
      simp only [Finset.mem_insert, Finset.mem_union, not_or]
      refine ⟨fun e => by subst e; omega, fun hz => ?_, fun hz => ?_⟩
      · have := hLop u hz; omega
      · have := hHip u hz; omega
    have hv' : v ∉ insert m (Lo ∪ Hi) := by
      simp only [Finset.mem_insert, Finset.mem_union, not_or]
      refine ⟨fun e => by subst e; omega, fun hz => ?_, fun hz => ?_⟩
      · have := hLop v hz; omega
      · have := hHip v hz; omega
    let ψ := swapInsert u v (insert m (Lo ∪ Hi)) hu' hv'
    have hψu : ∀ z : ↥(insert u (insert m (Lo ∪ Hi))), (z : ℕ) = u → (ψ z : ℕ) = v := by
      intro z hz; rw [swapInsert_apply]; simp [hz]
    have hψf : ∀ z : ↥(insert u (insert m (Lo ∪ Hi))), (z : ℕ) ≠ u → (ψ z : ℕ) = z := by
      intro z hz; rw [swapInsert_apply]; simp [hz]
    have hw := hword V s hs p hp g h hgh j hgj hjh u v huv t ht m hm hum hmv Lo hLo hLoc hLop
      Hi hHi hHic hHip ψ hψu hψf
    have hps := IsWord.psets s hw
    exact ⟨⟨_, _, ψ⟩, hps.1, hps.2, hw, hpat V s hs p hp g h hgh j hgj hjh u v huv t ht m hm hum hmv
      Lo hLo hLoc hLop Hi hHi hHic hHip ψ hψu hψf⟩
  classical
  let F : ℕ → Σ (A B : Finset ℕ), ↥A ≃ ↥B := fun t =>
    if ht : t ∈ Finset.Icc 1 (p - 1) then Classical.choose (hlet t ht) else ⟨∅, ∅, Equiv.refl _⟩
  have hF : ∀ t ∈ Finset.Icc 1 (p - 1), IsPSet s.N p (F t).1 ∧ IsPSet s.N p (F t).2.1 ∧
      s.IsWord p g h (F t).1 (F t).2.1 (F t).2.2 1 ∧ IsPatBy (s.pos j) (F t).2.2 (adjTransp p t) := by
    intro t ht
    have e : F t = Classical.choose (hlet t ht) := dite_eq_left_of_eq_true (eq_true ht)
    rw [e]
    exact Classical.choose_spec (hlet t ht)
  -- the pattern of `γ`
  have hjm : j ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hgh.1.trans hgj, hjh.trans hgh.2.2⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin p), IsPatBy (s.pos j) γ σ := by
    by_cases hl : ∃ e : Fin p ≃ ↥Y, IsListingBy (s.pos j) e
    · obtain ⟨e, he⟩ := hl
      refine ⟨pat e e γ, fun ex ey hex hey => ?_⟩
      have hxe : ex = e := Equiv.ext fun c => by
        apply e.symm.injective
        simp only [Equiv.symm_apply_apply]
        apply Fin.ext
        rw [listing_symm_val (s.pos j) e he, listing_rank (s.pos j) ex hex]
      have hye : ey = e := Equiv.ext fun c => by
        apply e.symm.injective
        simp only [Equiv.symm_apply_apply]
        apply Fin.ext
        rw [listing_symm_val (s.pos j) e he, listing_rank (s.pos j) ey hey]
      rw [hxe, hye]
    · exact ⟨1, fun ex ey hex _ => absurd ⟨ex, hex⟩ hl⟩
  obtain ⟨ts, hts2, hts, hσts⟩ := hfac p hp σ
  have hw := hcomp V s hs p hp hpN g h hgh j hgj hjh (fun t => (F t).1) (fun t => (F t).2.1)
    (fun t => (F t).2.2) hF Y hY γ ts hts (hσts ▸ hσ)
  obtain ⟨l, hl, hwl⟩ := hw
  refine ⟨l, ?_, hwl⟩
  have hb := hlen p ts.length hp hts2
  have : ((ts.length + 2 * p * (ts.length + 1) : ℕ) : ℚ) ≤ ((2 * p ^ 3 : ℕ) : ℚ) := by
    push_cast; linarith [hb.1, hb.2.1, hb.2.2]
  have := Nat.cast_le.1 this
  omega

/-! ### `lem:s3-window` -/

theorem lem_s3_window.step_touch (hlo : Paper.Statements.def_s3_oneshift_refs.local_order) :
    Paper.Statements.lem_s3_window.step_touch := by
  intro V _ _ s hs w p g h j hW j' hgj' hj'h x hx y hy hxy hnc
  obtain ⟨hp, hpw, hN, hgh, hF, hgj, hjh, hnl⟩ := hW
  have hj : j ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hgh.1.trans hgj, hjh.trans hgh.2.2⟩
  have hinj := (hlo V s hs j hj).1.injOn
  have hne : x ≠ y := by rintro rfl; omega
  have hpne : s.pos j x ≠ s.pos j y := fun e => hne (hinj hx hy e)
  by_contra hc
  simp only [not_or, S3Refs.lamLabels, Finset.mem_filter, not_and, not_or, not_le] at hc
  obtain ⟨hcx, hcy⟩ := hc
  have h1 := hcx hx
  have h2 := hcy hy
  unfold S3Refs.Consec at hnc
  apply hnl
  rcases Nat.lt_or_gt_of_ne hpne with hlt | hlt
  · exact ⟨x, y, hx, hy, ⟨j', hgj', hj'h, Or.inl hxy.symm⟩, by omega, by omega, by omega⟩
  · exact ⟨y, x, hy, hx, ⟨j', hgj', hj'h, Or.inr hxy.symm⟩, by omega, by omega, by omega⟩

theorem lem_s3_window.step_few_chords (htouch : Paper.Statements.lem_s3_window.step_touch)
    (hlo : Paper.Statements.def_s3_oneshift_refs.local_order) :
    Paper.Statements.lem_s3_window.step_few_chords := by
  intro V _ _ s hs w p g h j hW j' hgj' hj'h
  have hW' := hW
  obtain ⟨hp, hpw, hN, hgh, hF, hgj, hjh, hnl⟩ := hW'
  have hj : j ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hgh.1.trans hgj, hjh.trans hgh.2.2⟩
  have hj' : j' ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hgh.1.trans hgj', hj'h.trans hgh.2.2⟩
  have hb := (hlo V s hs j hj).1
  have hb' := (hlo V s hs j' hj').1
  constructor
  · -- every chord has an end in `Λ`; each label is an end of at most two edges of the path
    let inc : ℕ → Finset (Sym2 ℕ) := fun l => (orderPathEdges s.N (s.pos j')).filter (fun e => l ∈ e)
    have hsub : orderPathEdges s.N (s.pos j') \ orderPathEdges s.N (s.pos j) ⊆
        (s.lamLabels j p).biUnion inc := by
      intro e he
      obtain ⟨he1, he2⟩ := Finset.mem_sdiff.1 he
      obtain ⟨x, y, hx, hy, hk, rfl⟩ := mem_orderPathEdges.1 he1
      have hnc : ¬ s.Consec j x y := by
        intro hc
        apply he2
        rw [mk_mem_orderPathEdges]
        exact ⟨hx, hy, by unfold S3Refs.Consec at hc; omega⟩
      rcases htouch V s hs w p g h j hW j' hgj' hj'h x hx y hy hk hnc with hl | hl
      · exact Finset.mem_biUnion.2 ⟨x, hl, Finset.mem_filter.2 ⟨he1, Sym2.mem_mk_left _ _⟩⟩
      · exact Finset.mem_biUnion.2 ⟨y, hl, Finset.mem_filter.2 ⟨he1, Sym2.mem_mk_right _ _⟩⟩
    have hinc : ∀ l, (inc l).card ≤ 2 := by
      intro l
      -- the edges at `l` go to its predecessor or its successor in `<_{j'}`
      have : inc l ⊆ ((Finset.Icc 1 s.N).filter (fun y => s.pos j' y = s.pos j' l + 1 ∨
          s.pos j' l = s.pos j' y + 1)).image (fun y => s(l, y)) := by
        intro e he
        obtain ⟨he1, hle⟩ := Finset.mem_filter.1 he
        obtain ⟨x, y, hx, hy, hk, rfl⟩ := mem_orderPathEdges.1 he1
        rcases Sym2.mem_iff.1 hle with rfl | rfl
        · exact Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy, Or.inl hk⟩, rfl⟩
        · exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, Or.inr hk⟩, Sym2.eq_swap⟩
      refine le_trans (Finset.card_le_card this) (le_trans Finset.card_image_le ?_)
      have h2 : (Finset.Icc 1 s.N).filter (fun y => s.pos j' y = s.pos j' l + 1 ∨
          s.pos j' l = s.pos j' y + 1) ⊆
          ((Finset.Icc 1 s.N).filter (fun y => s.pos j' y = s.pos j' l + 1)) ∪
          ((Finset.Icc 1 s.N).filter (fun y => s.pos j' l = s.pos j' y + 1)) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_union] at hy ⊢
        tauto
      refine le_trans (Finset.card_le_card h2) (le_trans (Finset.card_union_le _ _) ?_)
      have hle1 : ∀ c, ((Finset.Icc 1 s.N).filter (fun y => s.pos j' y = c)).card ≤ 1 := by
        intro c
        apply Finset.card_le_one.2
        intro a ha b hb
        simp only [Finset.mem_filter] at ha hb
        exact hb'.injOn ha.1 hb.1 (ha.2.trans hb.2.symm)
      have e1 := hle1 (s.pos j' l + 1)
      have e2 : ((Finset.Icc 1 s.N).filter (fun y => s.pos j' l = s.pos j' y + 1)).card ≤ 1 := by
        apply Finset.card_le_one.2
        intro a ha b hb
        simp only [Finset.mem_filter] at ha hb
        exact hb'.injOn ha.1 hb.1 (by omega)
      omega
    calc _ ≤ ((s.lamLabels j p).biUnion inc).card := Finset.card_le_card hsub
      _ ≤ ∑ l ∈ s.lamLabels j p, (inc l).card := Finset.card_biUnion_le
      _ ≤ ∑ l ∈ s.lamLabels j p, 2 := Finset.sum_le_sum (fun l _ => hinc l)
      _ = 2 * (s.lamLabels j p).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · -- `|Λ| ≤ 2(p-2)`
    have hsub : s.lamLabels j p ⊆ ((Finset.Icc 1 s.N).filter (fun x => s.pos j x + 2 ≤ p)) ∪
        ((Finset.Icc 1 s.N).filter (fun x => s.N + 3 ≤ s.pos j x + p)) := by
      intro x hx
      simp only [S3Refs.lamLabels, Finset.mem_filter, Finset.mem_union] at hx ⊢
      tauto
    have c1 : ((Finset.Icc 1 s.N).filter (fun x => s.pos j x + 2 ≤ p)).card ≤ p - 2 := by
      rw [card_filter_bijOn hb (fun c => c + 2 ≤ p)]
      calc _ ≤ (Finset.Icc 1 (p - 2)).card := Finset.card_le_card (fun c hc => by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hc ⊢; omega)
        _ = p - 2 := by rw [Nat.card_Icc]; omega
    have c2 : ((Finset.Icc 1 s.N).filter (fun x => s.N + 3 ≤ s.pos j x + p)).card ≤ p - 2 := by
      rw [card_filter_bijOn hb (fun c => s.N + 3 ≤ c + p)]
      calc _ ≤ (Finset.Icc (s.N + 3 - p) s.N).card := Finset.card_le_card (fun c hc => by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hc ⊢; omega)
        _ ≤ p - 2 := by rw [Nat.card_Icc]; omega
    have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega

theorem lem_s3_window.step_missing_edges (hfew : Paper.Statements.lem_s3_window.step_few_chords)
    (hlo : Paper.Statements.def_s3_oneshift_refs.local_order) :
    Paper.Statements.lem_s3_window.step_missing_edges := by
  intro V _ _ s hs w p g h j hW j' hgj' hj'h
  have hW' := hW
  obtain ⟨hp, hpw, hN, hgh, hF, hgj, hjh, hnl⟩ := hW'
  have hj : j ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hgh.1.trans hgj, hjh.trans hgh.2.2⟩
  have hj' : j' ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hgh.1.trans hgj', hj'h.trans hgh.2.2⟩
  have c1 := card_orderPathEdges (hlo V s hs j hj).1
  have c2 := card_orderPathEdges (hlo V s hs j' hj').1
  have h1 := Finset.card_sdiff_add_card_inter (orderPathEdges s.N (s.pos j))
    (orderPathEdges s.N (s.pos j'))
  have h2 := Finset.card_sdiff_add_card_inter (orderPathEdges s.N (s.pos j'))
    (orderPathEdges s.N (s.pos j))
  rw [Finset.inter_comm] at h2
  have := hfew V s hs w p g h j hW j' hgj' hj'h
  omega

theorem lem_s3_window.step_failing_segments
    (hmiss : Paper.Statements.lem_s3_window.step_missing_edges)
    (hedge : Paper.Statements.lem_s3_window.step_edge_in_segments) :
    Paper.Statements.lem_s3_window.step_failing_segments := by
  intro V _ _ s hs w p g h j hW j' hgj' hj'h
  have hW' := hW
  obtain ⟨hp, hpw, hN, hgh, hF, hgj, hjh, hnl⟩ := hW'
  classical
  -- for every missing edge, the starting position `c'` of the edge in `<_j`
  let M := orderPathEdges s.N (s.pos j) \ orderPathEdges s.N (s.pos j')
  let segs : Sym2 ℕ → Finset ℕ := fun e => (Finset.Icc 1 s.N).filter (fun c => c + 2 * w ≤ s.N + 2 ∧
    ∃ x y, s.pos j y = s.pos j x + 1 ∧ e = s(x, y) ∧ c ≤ s.pos j x ∧ s.pos j x + 1 ≤ c + 2 * w - 2)
  have hsub : (Finset.Icc 1 s.N).filter (fun c => c + 2 * w ≤ s.N + 2 ∧
      ¬ segEdges s.N (s.pos j) c w ⊆ orderPathEdges s.N (s.pos j')) ⊆ M.biUnion segs := by
    intro c hc
    simp only [Finset.mem_filter] at hc
    obtain ⟨hcN, hcw, hns⟩ := hc
    obtain ⟨e, he, hne⟩ := Finset.not_subset.1 hns
    obtain ⟨x, y, hx, hy, hk, h1, h2, rfl⟩ := mem_segEdges.1 he
    refine Finset.mem_biUnion.2 ⟨s(x, y), Finset.mem_sdiff.2 ⟨segEdges_subset _ _ _ _ he, hne⟩, ?_⟩
    exact Finset.mem_filter.2 ⟨hcN, hcw, x, y, hk, rfl, h1, by omega⟩
  have hsegs : ∀ e ∈ M, (segs e).card ≤ 2 * w - 2 := by
    intro e he
    obtain ⟨x, y, hx, hy, hk, rfl⟩ := mem_orderPathEdges.1 (Finset.mem_sdiff.1 he).1
    refine le_trans (Finset.card_le_card ?_) (hedge s.N w (s.pos j x) (by omega))
    intro c hc
    simp only [segs, Finset.mem_filter] at hc ⊢
    obtain ⟨hcN, hcw, a, b, hab, he', h1, h2⟩ := hc
    rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hcN, hcw, h1, h2⟩
    · omega
  calc _ ≤ (M.biUnion segs).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ M, (segs e).card := Finset.card_biUnion_le
    _ ≤ ∑ e ∈ M, (2 * w - 2) := Finset.sum_le_sum hsegs
    _ = M.card * (2 * w - 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (4 * p - 8) * (2 * w - 2) :=
        Nat.mul_le_mul_right _ (hmiss V s hs w p g h j hW j' hgj' hj'h)

theorem lem_s3_window.step_averaging
    (hfail : Paper.Statements.lem_s3_window.step_failing_segments)
    (hbound : Paper.Statements.lem_s3_window.step_failing_bound)
    (hcount : Paper.Statements.lem_s3_window.step_segment_count) :
    Paper.Statements.lem_s3_window.step_averaging := by
  intro V _ _ s hs w p g h j hW
  have hW' := hW
  obtain ⟨hp, hpw, hN, hgh, hF, hgj, hjh, hnl⟩ := hW'
  classical
  let C := (Finset.Icc 1 s.N).filter (fun c => c + 2 * w ≤ s.N + 2)
  let good : ℕ → Finset ℕ := fun c => (Finset.Icc g h).filter
    (fun i => segEdges s.N (s.pos j) c w ⊆ orderPathEdges s.N (s.pos i))
  have hcnt := hcount s.N p w hp hpw hN
  have hwN : 2 * w ≤ s.N + 1 := by
    have h1 := hcnt.1; have h2 := hcnt.2
    have : (1 : ℤ) ≤ (s.N : ℤ) - 2 * w + 2 := le_trans h2 h1
    omega
  have hC : C.card = s.N + 2 - 2 * w := by
    have : C = Finset.Icc 1 (s.N + 2 - 2 * w) := by
      ext c; simp only [C, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [this, Nat.card_Icc]; omega
  set B := (4 * p - 8) * (2 * w - 2) with hB
  have hbd := hbound s.N p w hp hpw hN
  have h2B : 2 * B < C.card := by
    have : (2 * B : ℚ) < C.card := by
      rw [hC, hB]
      push_cast [Nat.cast_sub (show 8 ≤ 4 * p by omega), Nat.cast_sub (show 2 ≤ 2 * w by omega),
        Nat.cast_sub (show 2 * w ≤ s.N + 2 by omega)]
      linarith
    exact_mod_cast this
  -- each cluster has more than `|C|/2` good segments
  have hper : ∀ i ∈ Finset.Icc g h, C.card ≤ (C.filter (fun c => i ∈ good c)).card + B := by
    intro i hi
    have hf := hfail V s hs w p g h j hW i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2
    have : C ⊆ C.filter (fun c => i ∈ good c) ∪ (Finset.Icc 1 s.N).filter (fun c => c + 2 * w ≤ s.N + 2 ∧
        ¬ segEdges s.N (s.pos j) c w ⊆ orderPathEdges s.N (s.pos i)) := by
      intro c hc
      by_cases hg : segEdges s.N (s.pos j) c w ⊆ orderPathEdges s.N (s.pos i)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hc, Finset.mem_filter.2 ⟨hi, hg⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hc).1,
          (Finset.mem_filter.1 hc).2, hg⟩)
    exact le_trans (Finset.card_le_card this) (le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add_left hf _))
  -- double counting
  have hdc : ∑ c ∈ C, (good c).card = ∑ i ∈ Finset.Icc g h, (C.filter (fun c => i ∈ good c)).card := by
    simp only [good, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro c hc
    simp [hi]
  have hFpos : 0 < (Finset.Icc g h).card := by rw [Nat.card_Icc]; omega
  by_contra hcon
  have hle : ∀ c ∈ C, 2 * (good c).card ≤ h + 1 - g := by
    intro c hc
    obtain ⟨hcN, hcw⟩ := Finset.mem_filter.1 hc
    by_contra h'
    apply hcon
    have h1 : h + 1 - g < 2 * (good c).card := by omega
    have h2 : 2 * p - 1 ≤ (good c).card := by omega
    exact ⟨c, (Finset.mem_Icc.1 hcN).1, hcw, h1, h2⟩
  have hsum1 : 2 * ∑ c ∈ C, (good c).card ≤ C.card * (h + 1 - g) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ c ∈ C, (h + 1 - g) := Finset.sum_le_sum hle
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hsum2 : (Finset.Icc g h).card * (C.card - B) ≤ ∑ c ∈ C, (good c).card := by
    rw [hdc]
    calc _ = ∑ i ∈ Finset.Icc g h, (C.card - B) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun i hi => by have := hper i hi; omega)
  rw [Nat.card_Icc] at hsum2
  have hFF : h + 1 - g ≥ 1 := by omega
  have : (h + 1 - g) * (2 * (C.card - B)) ≤ (h + 1 - g) * C.card := by nlinarith
  have := Nat.le_of_mul_le_mul_left this hFF
  omega

theorem lem_s3_window.step_direction (hlo : Paper.Statements.def_s3_oneshift_refs.local_order) :
    Paper.Statements.lem_s3_window.step_direction := by
  intro V _ _ s hs w p g h j hW c hc hcw hgood
  obtain ⟨hp, hpw, hN, hgh, hF, hgj, hjh, hnl⟩ := hW
  have hjm : j ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hgh.1.trans hgj, hjh.trans hgh.2.2⟩
  have hb := (hlo V s hs j hjm).1
  classical
  -- the labels of the segment, by position in `<_j`
  let μ : ℕ → ℕ := fun k => Function.invFunOn (s.pos j) (Finset.Icc 1 s.N : Set ℕ) (c + k)
  have hμ : ∀ k, k ≤ 2 * w - 2 → μ k ∈ Finset.Icc 1 s.N ∧ s.pos j (μ k) = c + k := by
    intro k hk
    have hmem : c + k ∈ s.pos j '' (Finset.Icc 1 s.N : Set ℕ) := hb.surjOn
      (show c + k ∈ (Finset.Icc 1 s.N : Set ℕ) by simp only [Finset.coe_Icc, Set.mem_Icc]; omega)
    exact ⟨Function.invFunOn_mem hmem, Function.invFunOn_eq hmem⟩
  set G := (Finset.Icc g h).filter
    (fun i => segEdges s.N (s.pos j) c w ⊆ orderPathEdges s.N (s.pos i)) with hG
  -- in a good cluster, consecutive labels of the segment are adjacent
  have hadj : ∀ i ∈ G, ∀ k, k + 1 ≤ 2 * w - 2 →
      s.pos i (μ (k + 1)) = s.pos i (μ k) + 1 ∨ s.pos i (μ k) = s.pos i (μ (k + 1)) + 1 := by
    intro i hi k hk
    have hsub := (Finset.mem_filter.1 hi).2
    have hk1 := hμ k (by omega)
    have hk2 := hμ (k + 1) hk
    have he : s(μ k, μ (k + 1)) ∈ segEdges s.N (s.pos j) c w :=
      mem_segEdges.2 ⟨μ k, μ (k + 1), hk1.1, hk2.1, by omega, by omega, by omega, rfl⟩
    exact (mk_mem_orderPathEdges.1 (hsub he)).2.2
  -- the direction is constant
  have hdir : ∀ i ∈ G, (∀ k, k + 1 ≤ 2 * w - 2 → s.pos i (μ (k + 1)) = s.pos i (μ k) + 1) ∨
      (∀ k, k + 1 ≤ 2 * w - 2 → s.pos i (μ k) = s.pos i (μ (k + 1)) + 1) := by
    intro i hi
    have him : i ∈ Finset.Icc 1 s.m := by
      have := Finset.mem_Icc.1 (Finset.mem_filter.1 hi).1
      exact Finset.mem_Icc.2 ⟨hgh.1.trans this.1, this.2.trans hgh.2.2⟩
    have hinj := (hlo V s hs i him).1.injOn
    have hnot2 : ∀ k, k + 2 ≤ 2 * w - 2 → s.pos i (μ (k + 1 + 1)) ≠ s.pos i (μ k) := by
      intro k hk e
      have := hinj (hμ (k + 1 + 1) hk).1 (hμ k (by omega)).1 e
      have h1 := (hμ (k + 1 + 1) hk).2
      rw [this, (hμ k (by omega)).2] at h1
      omega
    rcases hadj i hi 0 (by omega) with h0 | h0
    · left
      intro k hk
      induction k with
      | zero => exact h0
      | succ k ih =>
        have := ih (by omega)
        rcases hadj i hi (k + 1) hk with h1 | h1
        · exact h1
        · exact absurd (by omega) (hnot2 k hk)
    · right
      intro k hk
      induction k with
      | zero => exact h0
      | succ k ih =>
        have := ih (by omega)
        rcases hadj i hi (k + 1) hk with h1 | h1
        · exact absurd (by omega) (hnot2 k hk)
        · exact h1
  -- one direction occurs in at least `p` clusters
  set Gu := G.filter (fun i => s.pos i (μ 1) = s.pos i (μ 0) + 1) with hGu
  set Gd := G.filter (fun i => ¬ s.pos i (μ 1) = s.pos i (μ 0) + 1) with hGd
  have hcard : Gu.card + Gd.card = G.card := Finset.card_filter_add_card_filter_not _
  have hw2 : 2 ≤ w := le_trans hp hpw
  by_cases hu : p ≤ Gu.card
  · obtain ⟨js, hjs, hjsG⟩ := exists_strictMonoOn_of_card hu
    refine ⟨fun t => μ (t - 1), ⟨fun t ht => (hμ (t - 1) (by simp at ht; omega)).1, ?_⟩,
      Or.inl (fun t ht => by
        have := (hμ (t - 1) (by simp at ht; omega)).2; simp at ht
        show s.pos j (μ (t - 1)) + 1 = c + t; omega),
      js, hjs, fun e he => ?_, fun e he t ht => ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      have h1 := (hμ (a - 1) (by omega)).2
      have h2 := (hμ (b - 1) (by omega)).2
      simp only at hab
      rw [hab] at h1
      omega
    · have := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_filter.1 (hjsG e he)).1).1
      exact this
    · have hi := hjsG e he
      have hiG := (Finset.mem_filter.1 hi).1
      simp only [Finset.mem_Icc] at ht
      rcases hdir _ hiG with hd | hd
      · have := hd (t - 1) (by omega)
        simp only [show t + 1 - 1 = t - 1 + 1 by omega]
        exact this
      · exfalso
        have h1 := hd 0 (by omega)
        have h2 := (Finset.mem_filter.1 hi).2
        simp only [zero_add] at h1
        omega
  · have hd' : p ≤ Gd.card := by omega
    obtain ⟨js, hjs, hjsG⟩ := exists_strictMonoOn_of_card hd'
    refine ⟨fun t => μ (2 * w - 1 - t), ⟨fun t ht => (hμ (2 * w - 1 - t) (by simp at ht; omega)).1, ?_⟩,
      Or.inr (fun t ht => by
        have := (hμ (2 * w - 1 - t) (by simp at ht; omega)).2; simp at ht
        show s.pos j (μ (2 * w - 1 - t)) + t = c + 2 * w - 1; omega),
      js, hjs, fun e he => ?_, fun e he t ht => ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      have h1 := (hμ (2 * w - 1 - a) (by omega)).2
      have h2 := (hμ (2 * w - 1 - b) (by omega)).2
      simp only at hab
      rw [hab] at h1
      omega
    · have := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_filter.1 (hjsG e he)).1).1
      exact this
    · have hi := hjsG e he
      have hiG := (Finset.mem_filter.1 hi).1
      simp only [Finset.mem_Icc] at ht
      rcases hdir _ hiG with hd | hd
      · exfalso
        have h1 := hd 0 (by omega)
        have h2 := (Finset.mem_filter.1 hi).2
        simp only [zero_add] at h1
        exact h2 h1
      · have := hd (2 * w - 2 - t) (by omega)
        simp only [show 2 * w - 1 - (t + 1) = 2 * w - 2 - t by omega,
          show 2 * w - 1 - t = 2 * w - 2 - t + 1 by omega]
        exact this

end Paper.Proofs
