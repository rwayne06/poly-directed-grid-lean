import Paper.Statements.Intro
import Paper.Statements.Main
import Paper.Statements.Algorithms
import Paper.Statements.Stage1
import Paper.Statements.Stage2a
import Paper.Statements.Stage3a
import Paper.Cited.CLNS26Sec1
import Paper.Statements.PrelimWL
import Paper.Lib.EmbedStage1Intro

/-!
# Proofs of the claims of the introduction (Section 1)

`thm:grid-main`, the three simplified stages, and the unlabelled claims of the introduction
(polynomial grid theorem, the remark on [HKMM26b, Question 6.2], Younger's conjecture with a
polynomial bound, the gloss on good paths, the agreement of the informal and formal definitions, and
the bramble of a cylindrical grid).
-/

namespace Paper.Proofs

open Paper.Defs

theorem sec_intro.webs_questions.q62 (h₁ : Paper.Statements.sec_intro.poly_dgt)
    (h₂ : Paper.Cited.HKMM26b_sec_6_remark) : Paper.Statements.sec_intro.webs_questions.q62 :=
  h₂ h₁

theorem thm_grid_main (h₁ : Paper.Statements.thm_grid_main.step_deg)
    (h₂ : Paper.Statements.thm_grid_main.step_good_path)
    (h₃ : Paper.Statements.thm_grid_main.step_cycle)
    (h₄ : Paper.Statements.thm_grid_main.step_grid) : Paper.Statements.thm_grid_main := by
  refine ⟨pk, h₁, ?_⟩
  intro k hk V _ D hD
  exact h₄ k hk V D (h₃ k hk V D (h₂ k hk V D hD))

/-- Line 356: the width `3p(r)+1` of the decomposition given by the width test is bounded by a
polynomial in `k+ℓ`. By `lem:pk-degree`, `p` agrees at every integer `≥ 2` with a rational polynomial `P`;
with `d = deg P` and `C` the sum of the absolute values of its coefficients,
`p(r) ≤ C r^d ≤ C (k+ℓ)^d` (`thm_long_cycle_algorithm.step_poly_exponent`, lines 10279-10281), so
`Q = 3C X^d + 1` works. -/
theorem sec_intro.long_cycle_width (hpk : Paper.Statements.lem_pk_degree)
    (hexp : Paper.Statements.thm_long_cycle_algorithm.step_poly_exponent) :
    Paper.Statements.sec_intro.long_cycle_width := by
  obtain ⟨-, -, ⟨P, -, hP⟩, -⟩ := hpk
  set c : ℚ := ∑ i ∈ P.support, |P.coeff i| with hc
  refine ⟨Polynomial.C (3 * (c : ℝ)) * Polynomial.X ^ P.natDegree + 1, fun k ℓ hk hℓ => ?_⟩
  obtain ⟨-, -, -, hb⟩ := hexp k ℓ hk hℓ
  obtain ⟨h1, h2⟩ := hb P hP
  have hq : (pk (longCycleR k ℓ) : ℚ) ≤ c * ((k + ℓ : ℕ) : ℚ) ^ P.natDegree := h1.trans h2
  have hr : (pk (longCycleR k ℓ) : ℝ) ≤ (c : ℝ) * ((k + ℓ : ℕ) : ℝ) ^ P.natDegree := by
    have := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at this ⊢
    exact this
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  push_cast at hr ⊢
  linarith

theorem sec_intro_stages.good_routable : Paper.Statements.sec_intro_stages.good_routable := by
  intro V _ D p w ℓ h
  have hB := (h.1.2.2.2.2.1 ℓ (Nat.zero_le _) le_rfl)
  have hA := (h.1.2.2.2.2.1 0 le_rfl (Nat.zero_le _))
  obtain ⟨R, hR, hc⟩ := h.2 (p.B ℓ) subset_rfl (p.A 0) subset_rfl (by rw [hB.2.2.2.2.1, hA.2.2.2.1])
  exact ⟨R, hR, by rw [hc, hB.2.2.2.2.1]⟩

theorem thm_intro_stage1.step_O_bound : Paper.Statements.thm_intro_stage1.step_O_bound := by
  intro w ℓ _ hℓ
  have h : (ℓ + 4) ^ 3064 ≤ 5 ^ 3064 * ℓ ^ 3064 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  rw [show (5164 : ℕ) = 2100 + 3064 from rfl, pow_add]
  generalize (6 : ℕ) * 2 ^ 54126 = c
  generalize (5 : ℕ) ^ 3064 = f at h ⊢
  generalize (ℓ + 4) ^ 3064 = A at h ⊢
  generalize ℓ ^ 3064 = B at h ⊢
  generalize ℓ ^ 2100 = E
  generalize w ^ 4512 = F
  calc c * F * E * A ≤ c * F * E * (f * B) := Nat.mul_le_mul_left _ h
    _ = c * f * F * (E * B) := by ring

theorem thm_intro_stage1 (h₁ : Paper.Statements.thm_stage1)
    (h₂ : Paper.Statements.thm_intro_stage1.step_O_bound) : Paper.Statements.thm_intro_stage1 := by
  refine ⟨fun w ℓ => (tPwl w ℓ).toNat, ⟨6 * 2 ^ 54126 * 5 ^ 3064, ?_⟩, ?_⟩
  · intro w ℓ hw hℓ
    refine le_trans ?_ (h₂ w ℓ hw hℓ)
    rw [Int.toNat_le]
    have := (h₁ w ℓ hw hℓ).2
    refine le_trans this (le_of_eq ?_)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  · intro w ℓ hw hℓ V _ D hD
    exact (h₁ w ℓ hw hℓ).1 V D (le_trans (Int.self_le_toNat _) hD)


theorem sec_intro.poly_dgt (h₁ : Paper.Statements.thm_grid_main) :
    Paper.Statements.sec_intro.poly_dgt := by
  obtain ⟨f, ⟨C, hC⟩, hf⟩ := h₁
  refine ⟨Polynomial.C (C : ℝ) * Polynomial.X ^ 20031568, ?_⟩
  intro k hk V _ D hD
  apply hf k hk V D
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hD
  have h1 : ((f k : ℕ) : ℝ) ≤ ((C * k ^ 20031568 : ℕ) : ℝ) := by exact_mod_cast hC k hk
  have h2 : ((f k : ℤ) : ℝ) ≤ ((dtw D : ℤ) : ℝ) := by
    push_cast at h1 ⊢
    exact le_trans h1 hD
  exact_mod_cast h2

theorem thm_intro_stage2 (h₁ : Paper.Statements.thm_closing.good)
    (h₂ : Paper.Statements.thm_closing.sizes) : Paper.Statements.thm_intro_stage2 := by
  obtain ⟨_, ⟨cw, Cw, _, _, hW⟩, ⟨cl, Cl, _, _, hL⟩⟩ := h₂
  refine ⟨fun w ℓ => ⌈closingW2 w ℓ⌉₊, fun w ℓ => ⌈closingEll2 w ℓ⌉₊, ⟨⌈Cw⌉₊, ?_⟩, ⟨⌈Cl⌉₊, ?_⟩, ?_⟩
  · intro w ℓ hw hℓ
    have := Paper.Lib.EmbedStage1Intro.ceil_le_ceil_mul (m := w ^ 29 * ℓ ^ 30)
      (x := closingW2 w ℓ) (C := Cw) (by push_cast; rw [← mul_assoc]; exact (hW w ℓ hw hℓ).2)
    simpa only [mul_assoc] using this
  · intro w ℓ hw hℓ
    have := Paper.Lib.EmbedStage1Intro.ceil_le_ceil_mul (m := w ^ 23 * ℓ ^ 24)
      (x := closingEll2 w ℓ) (C := Cl) (by push_cast; rw [← mul_assoc]; exact (hL w ℓ hw hℓ).2)
    simpa only [mul_assoc] using this
  · intro w ℓ hw hℓ V _ D w₁ ℓ₁ hw₁ hℓ₁ ⟨p, hp⟩
    exact h₁ V D w ℓ hw hℓ p w₁ ℓ₁ hp (Nat.ceil_le.1 hw₁) (Nat.ceil_le.1 hℓ₁)

theorem thm_intro_stage3 (h₁ : Paper.Statements.thm_stage3)
    (h₂ : Paper.Statements.thm_stage3.degrees) : Paper.Statements.thm_intro_stage3 := by
  obtain ⟨P₃, Q₃, hP, hQ, hPQ⟩ := h₂
  refine ⟨w₃, ℓ₃, ?_, ?_, ?_⟩
  · exact Paper.Lib.EmbedStage1Intro.exists_nat_bound_of_poly w₃ P₃ 20 2 (by norm_num) hP.le
      (fun k hk => (hPQ k hk).1)
  · exact Paper.Lib.EmbedStage1Intro.exists_nat_bound_of_poly ℓ₃ Q₃ 58 2 (by norm_num) hQ.le
      (fun k hk => (hPQ k hk).2)
  · intro k hk V _ D w₁ ℓ₁ hw hℓ ⟨p, hp⟩
    exact (h₁ k hk V D p w₁ ℓ₁ hw hℓ hp).2

theorem sec_intro.younger_answers_q10_1 (h₁ : Paper.Statements.cor_younger)
    (h₂ : Paper.Statements.lem_pk_degree)
    (h₃ : Paper.Statements.sec_main_younger.tau_well_defined) :
    Paper.Statements.sec_intro.younger_answers_q10_1 := by
  obtain ⟨P, -, hP⟩ := h₂.2.2.1
  refine ⟨(Polynomial.X - 1) * P.map (algebraMap ℚ ℝ), ?_⟩
  intro k V _ D
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Or.inl ⟨∅, ⟨by simp, by simp⟩, by simp⟩
  by_cases hc : HasCyclePacking D k
  · exact Or.inl hc
  right
  obtain ⟨X, hX, hXc⟩ := (h₃ V D).2.1
  refine ⟨X, hX, ?_⟩
  have ht := h₁.1 k hk V D hc
  have heval : ((Polynomial.X - 1) * P.map (algebraMap ℚ ℝ)).eval (k : ℝ) =
      ((k : ℝ) - 1) * (pk k : ℝ) := by
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_map, Polynomial.eval₂_at_natCast]
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have : k = 1 := by omega
      subst this; simp only [Nat.cast_one, sub_self, zero_mul]
    · rw [hP k hk2, map_natCast]
  rw [heval, hXc]
  have : ((tau D : ℤ) : ℝ) ≤ (((k : ℤ) - 1) * (pk k : ℤ) : ℤ) := by exact_mod_cast ht
  push_cast at this
  exact this


theorem sec_intro_stages.formal_defs (h₁ : Paper.Statements.obs_wl_basic.i) :
    Paper.Statements.sec_intro_stages.formal_defs := by
  have key : ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ : ℕ), 1 ≤ w →
      (IsIntroWLPath D p w ℓ ↔ IsWLPath D p w 0 ℓ) := by
    intro V _ D p w ℓ hw
    constructor
    · rintro ⟨hS, hdis, hP, hPdis, hint, hQ⟩
      have hcl : IsWLClusters D p w 0 ℓ := ⟨hw, Nat.zero_le _, fun i _ hi => hS i hi,
        fun i j _ hi _ hj hij => hdis i j hi hj hij, fun i _ hi => hint i hi⟩
      refine ⟨hw, Nat.zero_le _, fun i _ hi => hS i hi, fun i j _ hi _ hj hij => hdis i j hi hj hij,
        fun i _ hi => hint i hi, fun i j _ hi _ hj hij => hPdis i j hi hj hij, ?_⟩
      intro i _ hi
      refine ⟨⟨(hP i hi).1, fun Q hQm => (hQ i hi Q hQm).1⟩, (hP i hi).2, ?_⟩
      intro Q hQm
      have hpath : IsPath D Q := (hP i hi).1.1 Q hQm
      have hmeet : MeetsOnlyInEnds Q (clusterVerts p 0 ℓ) := by
        intro v hv hvX
        obtain ⟨h, hh, hvh⟩ := Finset.mem_biUnion.1 hvX
        exact (hQ i hi Q hQm).2 h (Finset.mem_Icc.1 hh).2 v hv hvh
      exact ((h₁ V D p w 0 ℓ hcl i (Nat.zero_le _) hi Q hpath (hQ i hi Q hQm).1).1).2 hmeet
    · rintro ⟨-, -, hS, hdis, hint, hPdis, hP⟩
      have hcl : IsWLClusters D p w 0 ℓ := ⟨hw, Nat.zero_le _, hS, hdis, hint⟩
      refine ⟨fun i hi => hS i (Nat.zero_le _) hi,
        fun i j hi hj hij => hdis i j (Nat.zero_le _) hi (Nat.zero_le _) hj hij,
        fun i hi => ⟨(hP i (Nat.zero_le _) hi).1.1, (hP i (Nat.zero_le _) hi).2.1⟩,
        fun i j hi hj hij => hPdis i j (Nat.zero_le _) hi (Nat.zero_le _) hj hij,
        fun i hi => hint i (Nat.zero_le _) hi, ?_⟩
      intro i hi Q hQm
      have hxy := (hP i (Nat.zero_le _) hi).1.2 Q hQm
      have hpath := (hP i (Nat.zero_le _) hi).1.1.1 Q hQm
      have hd := (hP i (Nat.zero_le _) hi).2.2 Q hQm
      have hmeet := ((h₁ V D p w 0 ℓ hcl i (Nat.zero_le _) hi Q hpath hxy).1).1 hd
      refine ⟨hxy, fun h hh v hv hvS => hmeet v hv ?_⟩
      exact Finset.mem_biUnion.2 ⟨h, Finset.mem_Icc.2 ⟨Nat.zero_le _, hh⟩, hvS⟩
  intro V _ D p w ℓ hw
  refine ⟨key V D p w ℓ hw, and_congr_left' (key V D p w ℓ hw), ?_⟩
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, (key V D p w (ℓ - 1) hw).1 h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, (key V D p w (ℓ - 1) hw).2 h2, h3⟩

theorem sec_intro.bramble_from_grid (h₁ : Paper.Cited.CLNS26_sec_1_grid_bramble) :
    Paper.Statements.sec_intro.bramble_from_grid := by
  intro k hk V _ D hD
  obtain ⟨B, hinj, hB, htouch, hcong⟩ := h₁ k hk V D hD
  refine ⟨B, hinj, ⟨fun i => ⟨(hB i).1, ?_, (hB i).2⟩, htouch⟩, hcong⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by rw [← h] at h0; simp at h0⟩
    · exact ⟨⟨0, by omega⟩, fun h => by rw [← h] at h0; simp at h0⟩
  rcases htouch i j hj.symm with h | ⟨⟨e, -, he, -⟩, -⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro hne; apply h; rw [hne]; exact Finset.disjoint_empty_left _
  · exact ⟨_, he⟩

end Paper.Proofs
