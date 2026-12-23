import Paper.Statements.Density
import Paper.Statements.PrelimDigraphs
import Paper.Statements.PrelimWL
import Paper.Statements.PrelimTextbook
import Paper.Statements.Chains
import Paper.Lib.Density1
import Paper.Lib.PrelimDigraphs
import Mathlib.Algebra.BigOperators.Field

/-!
# Proofs of Section 6 (`sec:density`), part 2: the steps of the proof of `thm:density`

Slots and retained columns (lines 4945-4966), the orientations and (O1)-(O3) (lines 4968-4994).
-/

namespace Paper.Proofs

open Paper.Defs Paper.Statements Paper.Lib.Density1

/-- Proof of `thm:density`, lines 4946-4947. -/
theorem thm_density.d_bound (h_pp : Paper.Statements.sec_density.params_pos_int) :
    Paper.Statements.thm_density.d_bound := by
  intro w0 L δ ξ V _ D T C t hyp
  obtain ⟨⟨nK, hnK, hK⟩, -, -, -, -, -, hν0, hν1⟩ := h_pp w0 L δ hyp.hw0 hyp.hL hyp.hδ
  obtain ⟨hr, hh⟩ := hyp.G4
  rw [div_le_iff₀ hν0] at hh
  have hw : (1 : ℝ) ≤ w0 := by exact_mod_cast hyp.hw0
  have hK0 : (0 : ℝ) ≤ densK w0 L δ + 1 := by rw [hK]; positivity
  have hd0 : 0 ≤ ξ * (densK w0 L δ + 1) := mul_nonneg hyp.hξ hK0
  have hr0 : (0 : ℝ) ≤ T.card := by positivity
  have hh0 : (0 : ℝ) ≤ C.card := by positivity
  have h1 : (w0 : ℝ) * T.card + ξ * (densK w0 L δ + 1) ≤ densNu w0 L δ * C.card / 8 := by linarith
  have h2 : densNu w0 L δ * C.card ≤ C.card := by nlinarith
  refine ⟨h1, by nlinarith, hr, by nlinarith⟩

/-- Proof of `thm:density`, lines 4948-4949. -/
theorem thm_density.e_mono_subadd : Paper.Statements.thm_density.e_mono_subadd := by
  intro V _ T C t J J'
  have hden : (0 : ℝ) ≤ (T.card : ℝ) * C.card := by positivity
  unfold thm_density.e
  constructor
  · intro hJ
    apply div_le_div_of_nonneg_right _ hden
    exact_mod_cast Finset.card_le_card (hitPairs_mono subset_rfl subset_rfl hJ)
  · rw [← add_div]
    apply div_le_div_of_nonneg_right _ hden
    have hsub : hitPairs T C t (J ∪ J') ⊆ hitPairs T C t J ∪ hitPairs T C t J' := by
      intro x hx
      rw [mem_hitPairs] at hx
      obtain ⟨h1, h2, v, hv1, hv2, hv3 | hv3⟩ := hx
      · exact Finset.mem_union_left _ (mem_hitPairs.2 ⟨h1, h2, v, hv1, hv2, hv3⟩)
      · exact Finset.mem_union_right _ (mem_hitPairs.2 ⟨h1, h2, v, hv1, hv2, hv3⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Proof of `thm:density`, lines 4952-4953. Besides (G2) and the subadditivity of `e`, the strict bound
uses `ν > 0` (`sec_density.params_pos_int`, tacit). -/
theorem thm_density.slot_bounds (h_e : Paper.Statements.thm_density.e_mono_subadd)
    (h_pp : Paper.Statements.sec_density.params_pos_int) :
    Paper.Statements.thm_density.slot_bounds := by
  intro w0 L δ ξ V _ D T C t hyp τprev τ ⟨hν_le, hleast⟩
  obtain ⟨-, -, -, -, -, -, hν0, -⟩ := h_pp w0 L δ hyp.hw0 hyp.hL hyp.hδ
  refine ⟨hν_le, ?_⟩
  have hlt : τprev < τ := by
    by_contra hle
    rw [Set.Ioc_eq_empty hle, e_empty] at hν_le
    linarith
  have hsplit : Set.Ioc τprev τ = Set.Ioc τprev (τ - 1) ∪ {τ} := by
    ext x; simp only [Set.mem_Ioc, Set.mem_union, Set.mem_singleton_iff]; omega
  have h1 : thm_density.e T C t (Set.Ioc τprev (τ - 1)) < densNu w0 L δ := by
    by_contra h
    have := hleast (τ - 1) (not_lt.1 h)
    omega
  have h2 : thm_density.e T C t {τ} ≤ densNu w0 L δ := by
    unfold thm_density.e
    apply div_le_of_le_mul₀ (by positivity) hν0.le
    have := hyp.G2 τ
    linarith [this]
  have h3 := (h_e V T C t (Set.Ioc τprev (τ - 1)) {τ}).2
  rw [← hsplit] at h3
  linarith

/-- Proof of `thm:density`, lines 4954-4955. -/
theorem thm_density.slots_remaining (h_e : Paper.Statements.thm_density.e_mono_subadd)
    (h_sb : Paper.Statements.thm_density.slot_bounds)
    (h_ke : Paper.Statements.sec_density.K_eps_nu)
    (h_ed : Paper.Statements.sec_density.eps_le_delta)
    (h_pp : Paper.Statements.sec_density.params_pos_int)
    (h_db : Paper.Statements.thm_density.d_bound) :
    Paper.Statements.thm_density.slots_remaining := by
  intro w0 L δ ξ V _ D T C t hyp Kn hKn τ i hi1 hiK hτ0 hprev
  obtain ⟨⟨nK, hnK, hK⟩, -, -, ⟨nS, hnS, hS⟩, -, -, hν0, -⟩ :=
    h_pp w0 L δ hyp.hw0 hyp.hL hyp.hδ
  obtain ⟨hKε, hKν⟩ := h_ke w0 L δ hyp.hw0 hyp.hL hyp.hδ
  have hεδ := h_ed w0 L δ hyp.hw0 hyp.hL hyp.hδ
  obtain ⟨-, -, hSr, hrh⟩ := h_db w0 L δ ξ V D T C t hyp
  have hr : (0 : ℝ) < T.card := by
    have : (0 : ℝ) < nS := by exact_mod_cast hnS
    linarith
  have hh : (0 : ℝ) < C.card := by linarith
  have hrh0 : (0 : ℝ) < T.card * C.card := mul_pos hr hh
  -- `e(J) ≥ δ` for the set `J = (τ₀, ∞)` of all times, by (G5)
  have hA : δ ≤ thm_density.e T C t (Set.Ioi (τ 0)) := by
    unfold thm_density.e
    rw [le_div_iff₀ hrh0]
    refine le_trans (by linarith [hyp.G5]) (show ((meetPairs T C).card : ℝ) ≤ _ from ?_)
    apply Nat.cast_le.2
    apply Finset.card_le_card
    intro x hx
    unfold meetPairs at hx
    rw [Finset.mem_filter, Finset.mem_product] at hx
    obtain ⟨⟨h1, h2⟩, v, hv1, hv2⟩ := hx
    exact mem_hitPairs.2 ⟨h1, h2, v, hv1, hv2, Set.mem_Ioi.2
      (hτ0 v (Paper.Lib.mem_linkVerts_of_mem (Finset.mem_union_left _ h1) hv1))⟩
  -- subadditivity along the chosen slots
  have hB : ∀ m, m ≤ i - 1 → thm_density.e T C t (Set.Ioi (τ 0)) ≤
      ∑ j ∈ Finset.Icc 1 m, thm_density.e T C t (Set.Ioc (τ (j - 1)) (τ j)) +
        thm_density.e T C t (Set.Ioi (τ m)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hsub : Set.Ioi (τ m) ⊆ Set.Ioc (τ m) (τ (m + 1)) ∪ Set.Ioi (τ (m + 1)) := by
        intro x hx
        simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc] at hx ⊢
        omega
      have h1 := (h_e V T C t _ _).1 hsub
      have h2 := (h_e V T C t (Set.Ioc (τ m) (τ (m + 1))) (Set.Ioi (τ (m + 1)))).2
      rw [Finset.sum_Icc_succ_top (by omega)]
      simp only [Nat.add_sub_cancel]
      linarith [ih (by omega)]
  have hC : ∑ j ∈ Finset.Icc 1 (i - 1), thm_density.e T C t (Set.Ioc (τ (j - 1)) (τ j)) ≤
      2 * densK w0 L δ * densNu w0 L δ := by
    calc ∑ j ∈ Finset.Icc 1 (i - 1), thm_density.e T C t (Set.Ioc (τ (j - 1)) (τ j))
        ≤ ∑ j ∈ Finset.Icc 1 (i - 1), 2 * densNu w0 L δ := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_Icc] at hj
          exact (h_sb w0 L δ ξ V D T C t hyp _ _ (hprev j hj.1 (by omega))).2.le
      _ = ((i - 1 : ℕ) : ℝ) * (2 * densNu w0 L δ) := by simp
      _ ≤ (Kn : ℝ) * (2 * densNu w0 L δ) := by
          gcongr
          exact_mod_cast (show i - 1 ≤ Kn by omega)
      _ = 2 * densK w0 L δ * densNu w0 L δ := by rw [hKn]; ring
  have hKpos : (1 : ℝ) ≤ densK w0 L δ := by rw [hK]; exact_mod_cast hnK
  refine ⟨by linarith [hB (i - 1) le_rfl], by linarith, ?_⟩
  nlinarith


/-- Proof of `thm:density`, lines 4952-4954: the slots exist. A least end exists because the admissible
ends are bounded below, which uses `ν > 0` (`sec_density.params_pos_int`, tacit), and some end is
admissible by `slots_remaining`. -/
theorem thm_density.slots_exist (h_sr : Paper.Statements.thm_density.slots_remaining)
    (h_pp : Paper.Statements.sec_density.params_pos_int) :
    Paper.Statements.thm_density.slots_exist := by
  classical
  intro w0 L δ ξ V _ D T C t hyp Kn hKn
  obtain ⟨-, -, -, -, -, -, hν0, -⟩ := h_pp w0 L δ hyp.hw0 hyp.hL hyp.hδ
  -- a bound `B` on the absolute values of all times
  let B : ℤ := ∑ v ∈ linkVerts (T ∪ C), |t v|
  have hbound : ∀ v ∈ linkVerts (T ∪ C), |t v| ≤ B := fun v hv =>
    Finset.single_le_sum (f := fun v => |t v|) (fun _ _ => abs_nonneg _) hv
  have hlow : ∀ v ∈ linkVerts (T ∪ C), -B - 1 < t v := by
    intro v hv; have := hbound v hv; have := neg_abs_le (t v); linarith
  have hup : ∀ v ∈ linkVerts (T ∪ C), t v ≤ B := fun v hv => (le_abs_self _).trans (hbound v hv)
  -- every hit has time at most `B`, so `e((a, B]) = e((a, ∞))`
  have hIoc : ∀ a, thm_density.e T C t (Set.Ioc a B) = thm_density.e T C t (Set.Ioi a) := by
    intro a
    unfold thm_density.e
    congr 3
    ext x
    simp only [mem_hitPairs, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨h1, h2, v, hv1, hv2, hv3⟩; exact ⟨h1, h2, v, hv1, hv2, hv3.1⟩
    · rintro ⟨h1, h2, v, hv1, hv2, hv3⟩
      exact ⟨h1, h2, v, hv1, hv2, hv3,
        hup v (Paper.Lib.mem_linkVerts_of_mem (Finset.mem_union_left _ h1) hv1)⟩
  have hexists : ∀ a, densNu w0 L δ ≤ thm_density.e T C t (Set.Ioi a) →
      ∃ τ', thm_density.IsLeastEnd T C t (densNu w0 L δ) a τ' := by
    intro a ha
    obtain ⟨lb, hlb, hmin⟩ := Int.exists_least_of_bdd
      (P := fun τ' => densNu w0 L δ ≤ thm_density.e T C t (Set.Ioc a τ'))
      ⟨a + 1, fun z hz => by
        by_contra h
        rw [Set.Ioc_eq_empty (by omega), e_empty] at hz
        linarith⟩
      ⟨B, by show densNu w0 L δ ≤ thm_density.e T C t (Set.Ioc a B); rw [hIoc]; exact ha⟩
    exact ⟨lb, hlb, hmin⟩
  -- the successive least ends
  let next : ℤ → ℤ := fun a =>
    if h : ∃ τ', thm_density.IsLeastEnd T C t (densNu w0 L δ) a τ' then h.choose else a
  let τ : ℕ → ℤ := fun n => Nat.rec (-B - 1) (fun _ a => next a) n
  have hτsucc : ∀ n, τ (n + 1) = next (τ n) := fun n => rfl
  refine ⟨τ, hlow, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi1 hiK
    have hprev : ∀ j : ℕ, 1 ≤ j → j < i →
        thm_density.IsLeastEnd T C t (densNu w0 L δ) (τ (j - 1)) (τ j) :=
      fun j hj1 hji => ih j hji hj1 (by omega)
    obtain ⟨h1, h2, h3⟩ := h_sr w0 L δ ξ V D T C t hyp Kn hKn τ i hi1 hiK hlow hprev
    have hex := hexists (τ (i - 1)) (by linarith)
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hex ⊢
    rw [hτsucc]
    simp only [next, dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec

/-- Proof of `thm:density`, line 4956. -/
theorem thm_density.slot_sum (h_sb : Paper.Statements.thm_density.slot_bounds)
    (h_ke : Paper.Statements.sec_density.K_eps_nu)
    (h_pp : Paper.Statements.sec_density.params_pos_int) :
    Paper.Statements.thm_density.slot_sum := by
  intro V _ S hS
  have hyp := hS.hyp
  obtain ⟨⟨nK, hnK, hK⟩, -⟩ := h_pp S.w0 S.L S.δ hyp.hw0 hyp.hL hyp.hδ
  obtain ⟨-, hKν⟩ := h_ke S.w0 S.L S.δ hyp.hw0 hyp.hL hyp.hδ
  have hKn : S.Kn = nK := by exact_mod_cast hS.hK.trans hK
  have hKn1 : 1 ≤ S.Kn := by omega
  calc ∑ i ∈ Finset.Icc 1 S.Kn, S.e (S.J i) < ∑ i ∈ Finset.Icc 1 S.Kn, 2 * S.ν := by
        apply Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hKn1⟩⟩
        intro i hi
        rw [Finset.mem_Icc] at hi
        exact (h_sb S.w0 S.L S.δ S.ξ V S.D S.T S.C S.t hyp _ _ (hS.slots.2 i hi.1 hi.2)).2
    _ = 2 * S.ε := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        unfold thm_density.Setup.ν thm_density.Setup.ε
        rw [hS.hK, ← hKν]; ring

/-- Proof of `thm:density`, lines 4958-4964. -/
theorem thm_density.retained (h_db : Paper.Statements.thm_density.d_bound) :
    Paper.Statements.thm_density.retained := by
  intro V _ S hS
  have hyp := hS.hyp
  obtain ⟨-, hdh, -, -⟩ := h_db S.w0 S.L S.δ S.ξ V S.D S.T S.C S.t hyp
  have hdh' : S.d ≤ S.h / 8 := hdh
  -- `𝓥' ⊆ 𝓥`: by the definition of the retained columns
  have hsub : S.Vr ⊆ S.C := by
    unfold thm_density.Setup.Vr
    split_ifs
    · exact subset_rfl
    · exact Finset.filter_subset _ _
  have hd0 : 0 ≤ S.d := by
    unfold thm_density.Setup.d thm_density.Setup.K
    rw [← hS.hK]; exact mul_nonneg hyp.hξ (by positivity)
  have hdiff : ((S.C \ S.Vr).card : ℝ) ≤ S.d := by
    by_cases hf : S.first
    · have : S.Vr = S.C := by unfold thm_density.Setup.Vr; rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
      rw [this, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]; exact hd0
    · rcases hS.hX with h | h
      · exact absurd h hf
      have hVr : S.Vr = S.C.filter (fun Q => Disjoint Q.toFinset
          ((Finset.range (S.Kn + 1)).biUnion (fun i => S.X (S.τ i)))) := by
        unfold thm_density.Setup.Vr; rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
      set Xs := (Finset.range (S.Kn + 1)).biUnion (fun i => S.X (S.τ i)) with hXs
      have h1 : (S.C \ S.Vr).card ≤ Xs.card := by
        calc (S.C \ S.Vr).card = ∑ Q ∈ S.C \ S.Vr, 1 := by simp
          _ ≤ ∑ Q ∈ S.C \ S.Vr, (Q.toFinset ∩ Xs).card := by
              apply Finset.sum_le_sum
              intro Q hQ
              rw [Finset.mem_sdiff, hVr, Finset.mem_filter] at hQ
              have : ¬ Disjoint Q.toFinset Xs := fun h => hQ.2 ⟨hQ.1, h⟩
              rw [Finset.not_disjoint_iff] at this
              obtain ⟨v, hv1, hv2⟩ := this
              exact Finset.card_pos.2 ⟨v, Finset.mem_inter.2 ⟨hv1, hv2⟩⟩
          _ = ((S.C \ S.Vr).biUnion (fun Q => Q.toFinset ∩ Xs)).card := by
              rw [Finset.card_biUnion]
              intro Q hQ Q' hQ' hne
              exact Finset.disjoint_of_subset_left Finset.inter_subset_left
                (Finset.disjoint_of_subset_right Finset.inter_subset_left
                  (Paper.Lib.IsLinkage.disjoint hyp.hC (Finset.mem_sdiff.1 hQ).1
                    (Finset.mem_sdiff.1 hQ').1 hne))
          _ ≤ Xs.card := Finset.card_le_card (Finset.biUnion_subset.2 fun Q _ => Finset.inter_subset_right)
      have h2 : (Xs.card : ℝ) ≤ S.d := by
        calc (Xs.card : ℝ) ≤ ∑ i ∈ Finset.range (S.Kn + 1), ((S.X (S.τ i)).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ i ∈ Finset.range (S.Kn + 1), S.ξ := Finset.sum_le_sum (fun i _ => (h (S.τ i)).1)
          _ = S.d := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              unfold thm_density.Setup.d thm_density.Setup.K
              rw [← hS.hK]; push_cast; ring
      exact (Nat.cast_le.2 h1).trans h2
  have hcard : ((S.C \ S.Vr).card : ℝ) + S.Vr.card = S.h := by
    unfold thm_density.Setup.h
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  refine ⟨hsub, hdiff, by linarith, ?_⟩
  unfold thm_density.Setup.h
  exact_mod_cast Finset.card_le_card hsub

/-- Proof of `thm:density`, lines 4965-4966 and 4988. Tacit use of `thm_density.retained` (first
conjunct, `𝓥' ⊆ 𝓥`: a retained column is a column, hence a path along which (G1)/(G3) apply). -/
theorem thm_density.sublevel (h_pre : Paper.Statements.obs_prefix.iii)
    (h_ret : Paper.Statements.thm_density.retained) :
    Paper.Statements.thm_density.sublevel := by
  intro V _ S hS j hj
  have hyp := hS.hyp
  refine ⟨fun R hR => ((h_pre V S.D R ℤ S.t (S.τ j) (hyp.hT.1 R hR)).1 (hyp.G1 R hR)).2,
    fun Q hQ => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · exact ((h_pre V S.D Q ℤ S.t (S.τ j) (hyp.hC.1 Q (Vr_subset h_ret hS hQ))).1
      (hf Q (Vr_subset h_ret hS hQ))).2
  · rcases hS.hX with h | h
    · exact absurd h hf
    have hVr : S.Vr = S.C.filter (fun Q => Disjoint Q.toFinset
        ((Finset.range (S.Kn + 1)).biUnion (fun i => S.X (S.τ i)))) := by
      unfold thm_density.Setup.Vr; rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
    rw [hVr, Finset.mem_filter] at hQ
    have hdisj : Disjoint Q.toFinset (S.X (S.τ j)) :=
      Finset.disjoint_of_subset_right
        (Finset.subset_biUnion_of_mem (fun i => S.X (S.τ i)) (Finset.mem_range.2 (by omega))) hQ.2
    exact (h (S.τ j)).2 Q hQ.1 hdisj

/-- Proof of `thm:density`, line 4988 (the sublevel sets at the slot boundaries are nested). The
boundaries increase since `e(J_i) ≥ ν > 0` (`sec_density.params_pos_int`, tacit). -/
theorem thm_density.sublevel_nested (h_pp : Paper.Statements.sec_density.params_pos_int) :
    Paper.Statements.thm_density.sublevel_nested := by
  intro V _ S hS i j hij hj x _ v hv
  have hyp := hS.hyp
  obtain ⟨-, -, -, -, -, -, hν0, -⟩ := h_pp S.w0 S.L S.δ hyp.hw0 hyp.hL hyp.hδ
  have hτ := tau_mono hS.slots hν0 hij hj
  unfold thm_density.Setup.sublevel at hv ⊢
  rw [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, hv.2.trans hτ⟩

/-- Proof of `thm:density`, lines 4968-4976. -/
theorem thm_density.orientation_bounds (h_ret : Paper.Statements.thm_density.retained)
    (h_db : Paper.Statements.thm_density.d_bound) :
    Paper.Statements.thm_density.orientation_bounds := by
  intro V _ S hS fwd
  have hyp := hS.hyp
  obtain ⟨hsub, -, h78, hle⟩ := h_ret V S hS
  obtain ⟨-, -, hnr, hrh⟩ := h_db S.w0 S.L S.δ S.ξ V S.D S.T S.C S.t hyp
  have hcount : ∀ J, ((hitPairs S.T S.Vr S.t J).card : ℝ) ≤ S.e J * S.r * S.h := by
    intro J
    have hle1 : (hitPairs S.T S.Vr S.t J).card ≤ (hitPairs S.T S.C S.t J).card :=
      Finset.card_le_card (hitPairs_mono subset_rfl hsub subset_rfl)
    by_cases h0 : (S.T.card : ℝ) * S.C.card = 0
    · have h2 : (hitPairs S.T S.C S.t J).card ≤ S.T.card * S.C.card := by
        rw [← Finset.card_product]
        apply Finset.card_le_card
        intro x hx
        rw [mem_hitPairs] at hx
        exact Finset.mem_product.2 ⟨hx.1, hx.2.1⟩
      have h3 : ((hitPairs S.T S.Vr S.t J).card : ℝ) ≤ 0 := by
        rw [← h0]; exact_mod_cast hle1.trans h2
      have : 0 ≤ S.e J * S.r * S.h :=
        mul_nonneg (mul_nonneg (e_nonneg S.T S.C S.t J) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      linarith
    · have := e_mul (t := S.t) J h0
      unfold thm_density.Setup.r thm_density.Setup.h thm_density.Setup.e
      rw [this]
      exact_mod_cast hle1
  cases fwd
  · simp only [lines_false, cross_false, rA_false, rB_false]
    have hr0 : (0 : ℝ) ≤ S.r := by unfold thm_density.Setup.r; positivity
    refine ⟨hle, by unfold thm_density.Setup.r at hr0 ⊢; linarith, le_rfl, by ring, hnr, fun J => ?_⟩
    rw [card_hitPairs_swap]
    linarith [hcount J]
  · simp only [lines_true, cross_true, rA_true, rB_true]
    exact ⟨le_rfl, h78, hle, trivial, le_trans hnr hrh, hcount⟩

/-- Proof of `thm:density`, (O1), lines 4984 and 4988-4989: the sublevel sets are nested prefixes or
nested suffixes (`thm_density.sublevel`, `thm_density.sublevel_nested`), and by `obs:prefix` (ii) their
differences are subpaths. Tacit use of `thm_density.retained` (`𝓥' ⊆ 𝓥`: a retained column is a path
of `D`). -/
theorem thm_density.O1 (h_sl : Paper.Statements.thm_density.sublevel)
    (h_nest : Paper.Statements.thm_density.sublevel_nested)
    (h_pii : Paper.Statements.obs_prefix.ii) (h_ret : Paper.Statements.thm_density.retained) :
    Paper.Statements.thm_density.O1 := by
  intro V _ S hS i j hij hj x hx
  have hyp := hS.hyp
  have hxTC : x ∈ S.T ∪ S.C := Finset.union_subset_union subset_rfl (Vr_subset h_ret hS) hx
  have hpath : IsPath S.D x := by
    rcases Finset.mem_union.1 hxTC with h | h
    · exact hyp.hT.1 x h
    · exact hyp.hC.1 x h
  have heq : x.toFinset.filter (fun v => S.τ i < S.t v ∧ S.t v ≤ S.τ j) =
      S.sublevel j x \ S.sublevel i x := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff, thm_density.Setup.sublevel]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, fun h => by omega⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, by by_contra h; exact h2 ⟨h1, by omega⟩, h3⟩
  rw [heq]
  obtain ⟨-, -, hpd, hsd⟩ := h_pii V S.D x hpath
  have hnest := h_nest V S hS i j hij.le hj x hx
  have hsli := h_sl V S hS i (by omega)
  have hslj := h_sl V S hS j hj
  have key : (IsPrefixSet x (S.sublevel i x) ∧ IsPrefixSet x (S.sublevel j x)) ∨
      (IsSuffixSet x (S.sublevel i x) ∧ IsSuffixSet x (S.sublevel j x)) := by
    by_cases hxT : x ∈ S.T
    · exact Or.inl ⟨hsli.1 x hxT, hslj.1 x hxT⟩
    · have hxV : x ∈ S.Vr := by
        rcases Finset.mem_union.1 hx with h | h
        · exact absurd h hxT
        · exact h
      by_cases hf : S.first
      · exact Or.inl ⟨(hsli.2 x hxV).1 hf, (hslj.2 x hxV).1 hf⟩
      · exact Or.inr ⟨(hsli.2 x hxV).2 hf, (hslj.2 x hxV).2 hf⟩
  rcases key with ⟨hi, hj'⟩ | ⟨hi, hj'⟩
  · exact hpd _ _ hi hj' hnest
  · exact hsd _ _ hi hj' hnest

/-- Proof of `thm:density`, (O3), line 4993: `𝓐 ∪ 𝓑 = 𝓣 ∪ 𝓥' ⊆ 𝓣 ∪ 𝓥`, using `𝓥' ⊆ 𝓥`
(`thm_density.retained`, first conjunct). -/
theorem thm_density.O3_union (h_ret : Paper.Statements.thm_density.retained) :
    Paper.Statements.thm_density.O3_union := by
  intro V _ S hS fwd
  have hsub := (h_ret V S hS).1
  have hLC : S.lines fwd ∪ S.cross fwd ⊆ S.T ∪ S.C := by
    rw [lines_union_cross]; exact Finset.union_subset_union subset_rfl hsub
  refine ⟨Paper.Lib.linkGraph_mono hLC, ?_⟩
  cases fwd
  · simp only [lines_false, cross_false]
    exact Or.inr ⟨hsub, subset_rfl⟩
  · simp only [lines_true, cross_true]
    exact Or.inl ⟨subset_rfl, hsub⟩

/-- Proof of `thm:density`, (O3), lines 4986 and 4993-4994: by `thm_density.O3_union` and
`rem:dense-D`(a) (`item_dense_superset`); `obs_wl_basic.iii` moves the path of well-linked sets from
`F` to `D(𝓣 ∪ 𝓥)`. -/
theorem thm_density.O3 (h_sup : Paper.Statements.item_dense_superset)
    (h_wl : Paper.Statements.obs_wl_basic.iii) (h_un : Paper.Statements.thm_density.O3_union) :
    Paper.Statements.thm_density.O3 := by
  intro V _ S hS fwd F p hF hp hem
  have hyp := hS.hyp
  obtain ⟨hsubG, hcases⟩ := h_un V S hS fwd
  have hFG : F.IsSubgraph (linkGraph (S.T ∪ S.C)) := Paper.Lib.IsSubgraph.trans hF hsubG
  have hpG := (h_wl V (linkGraph (S.T ∪ S.C)) F p S.w0 1 (S.L - 1) hFG).1 hp
  have hL : S.L - 2 + 1 = S.L - 1 := by have := hyp.hL; omega
  refine ⟨p, by rw [hL]; exact hpG, ?_⟩
  rw [hL]
  rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact Or.inl (h_sup V F S.D p S.w0 1 (S.L - 1) (S.lines fwd) S.T (S.cross fwd) S.C hp
      (Paper.Lib.IsLinkage.subset hyp.hT hA) hyp.hT hA (Paper.Lib.IsLinkage.subset hyp.hC hB) hyp.hC hB
      hem)
  · exact Or.inr (h_sup V F S.D p S.w0 1 (S.L - 1) (S.lines fwd) S.C (S.cross fwd) S.T hp
      (Paper.Lib.IsLinkage.subset hyp.hC hA) hyp.hC hA (Paper.Lib.IsLinkage.subset hyp.hT hB) hyp.hT hB
      hem)

/-- Proof of `thm:density`, (O2), line 4990: the slots are pairwise disjoint since their boundaries
increase, which holds since `e(J_i) ≥ ν > 0` (`sec_density.params_pos_int`, tacit); a vertex in two
windows would have its time in two slots. -/
theorem thm_density.windows_disjoint (h_pp : Paper.Statements.sec_density.params_pos_int) :
    Paper.Statements.thm_density.windows_disjoint := by
  intro V _ S hS i hi i' hi' hne
  have hyp := hS.hyp
  obtain ⟨-, -, -, -, -, -, hν0, -⟩ := h_pp S.w0 S.L S.δ hyp.hw0 hyp.hL hyp.hδ
  have hslots : Disjoint (S.J i) (S.J i') := by
    rw [Set.disjoint_left]
    intro s h1 h2
    simp only [thm_density.Setup.J, Set.mem_Ioc] at h1 h2
    rw [Finset.mem_Icc] at hi hi'
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_irrefl s (slot_lt S hS hν0 h hi'.2 h1.2 h2.1)
    · exact lt_irrefl s (slot_lt S hS hν0 h hi.2 h2.2 h1.1)
  refine ⟨hslots, Finset.disjoint_left.2 fun v hv hv' => ?_⟩
  rw [mem_window] at hv hv'
  have h1 : S.t v ∈ S.J i := by simp only [thm_density.Setup.J, Set.mem_Ioc]; exact hv.2
  have h2 : S.t v ∈ S.J i' := by simp only [thm_density.Setup.J, Set.mem_Ioc]; exact hv'.2
  exact Set.disjoint_left.1 hslots h1 h2

/-- Proof of `thm:density`, (O2), line 4991: by `obs:prefix` (i), a prefix contains every vertex that
precedes one of its vertices, and a suffix every vertex that follows one of its vertices. -/
theorem thm_density.nested_diff_order (h_pi : Paper.Statements.obs_prefix.i) :
    Paper.Statements.thm_density.nested_diff_order := by
  intro V _ D Q X X' hQ _
  refine ⟨fun hX hX' u hu v hv => ?_, fun hX hX' u hu v hv => ?_⟩
  · obtain ⟨hXQ, hXcl⟩ := (h_pi V D Q hQ X).1.1 hX
    obtain ⟨hX'Q, -⟩ := (h_pi V D Q hQ X').1.1 hX'
    obtain ⟨hvX', hvX⟩ := Finset.mem_sdiff.1 hv
    have huv : u ≠ v := fun h => hvX (h ▸ hu)
    rcases Paper.Lib.precedes_or_precedes (List.mem_toFinset.1 (hXQ hu))
      (List.mem_toFinset.1 (hX'Q hvX')) huv with h | h
    · exact h
    · exact absurd (hXcl u hu v h) hvX
  · obtain ⟨hXQ, hXcl⟩ := (h_pi V D Q hQ X).2.1 hX
    obtain ⟨hX'Q, -⟩ := (h_pi V D Q hQ X').2.1 hX'
    obtain ⟨huX', huX⟩ := Finset.mem_sdiff.1 hu
    have huv : u ≠ v := fun h => huX (h ▸ hv)
    rcases Paper.Lib.precedes_or_precedes (List.mem_toFinset.1 (hX'Q huX'))
      (List.mem_toFinset.1 (hXQ hv)) huv with h | h
    · exact h
    · exact absurd (hXcl v hv u h) huX

/-- Proof of `thm:density`, (O2), lines 4985 and 4990-4992: the windows are pairwise disjoint
(`thm_density.windows_disjoint`); by (O1) the non-empty parts of the pairwise disjoint crossers in a
window are subpaths, so they form a linkage inside it; and since the sublevel sets are nested prefixes or
nested suffixes (`thm_density.sublevel`, `thm_density.sublevel_nested`) and the difference of two nested
prefixes comes after the smaller prefix, that of two nested suffixes before the smaller suffix
(`thm_density.nested_diff_order`), the parts of every line occur in the chosen order of the windows.
Tacit uses: `thm_density.retained` (`𝓥' ⊆ 𝓥`: the lines and crossers are rows or columns, so paths of
`D`) and `sec_prelim_digraphs.subpath_wd` (a subpath of a path is a path). -/
theorem thm_density.O2 (h_O1 : Paper.Statements.thm_density.O1)
    (h_sl : Paper.Statements.thm_density.sublevel)
    (h_nest : Paper.Statements.thm_density.sublevel_nested)
    (h_wd : Paper.Statements.thm_density.windows_disjoint)
    (h_ndo : Paper.Statements.thm_density.nested_diff_order)
    (h_ret : Paper.Statements.thm_density.retained)
    (h_sp : Paper.Statements.sec_prelim_digraphs.subpath_wd) : Paper.Statements.thm_density.O2 := by
  intro V _ S hS fwd
  have hyp := hS.hyp
  have hsubV := Vr_subset h_ret hS
  have hTC : ∀ x ∈ S.T ∪ S.Vr, x ∈ S.T ∪ S.C := fun x hx =>
    Finset.union_subset_union subset_rfl hsubV hx
  have hpath : ∀ x ∈ S.T ∪ S.Vr, IsPath S.D x := by
    intro x hx
    rcases Finset.mem_union.1 (hTC x hx) with h | h
    · exact hyp.hT.1 x h
    · exact hyp.hC.1 x h
  -- the part of a row or a retained column in a slot is empty or a subpath (O1)
  have hpart : ∀ x ∈ S.T ∪ S.Vr, ∀ i ∈ Finset.Icc 1 S.Kn,
      S.part x i = [] ∨ IsSubpath x (S.part x i) := by
    intro x hx i hi
    rw [Finset.mem_Icc] at hi
    have h := h_O1 V S hS (i - 1) i (by omega) hi.2 x hx
    exact filter_empty_or_subpath (Paper.Lib.IsPath.nodup (hpath x hx)) _ h
  have hpart_infix : ∀ x ∈ S.T ∪ S.Vr, ∀ i ∈ Finset.Icc 1 S.Kn, S.part x i <:+: x := by
    intro x hx i hi
    rcases hpart x hx i hi with h | ⟨u, v, -, -, he⟩
    · rw [h]; exact List.nil_infix
    · rw [he]; exact Paper.Lib.subpath_infix x u v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show IsLinkage S.D (S.lines fwd)
    cases fwd
    · exact Paper.Lib.IsLinkage.subset hyp.hC hsubV
    · exact hyp.hT
  · intro k _ v hv
    rw [show (S.web fwd).I k = S.window (S.order fwd k) from rfl, mem_window] at hv
    have hv1 : v ∈ linkVerts S.T ∪ linkVerts S.C := by rw [← Paper.Lib.linkVerts_union]; exact hv.1
    rcases Finset.mem_union.1 hv1 with h | h
    · exact Paper.Lib.IsLinkage.linkVerts_subset hyp.hT h
    · exact Paper.Lib.IsLinkage.linkVerts_subset hyp.hC h
  · intro k hk k' hk' hne
    -- the windows are pairwise disjoint, since the slots are
    have hne' : S.order fwd k ≠ S.order fwd k' := fun h => hne (order_inj S fwd hk hk' h)
    exact (h_wd V S hS _ (order_mem S fwd hk) _ (order_mem S fwd hk') hne').2
  · intro k hk
    have hi := order_mem S fwd hk
    show IsLinkage S.D (S.Q fwd (S.order fwd k)) ∧ ∀ q ∈ S.Q fwd (S.order fwd k), ∀ v ∈ q,
      v ∈ S.window (S.order fwd k)
    refine ⟨⟨fun q hq => ?_, fun q hq q' hq' hne => ?_⟩, fun q hq v hv => ?_⟩
    · obtain ⟨⟨b, hb, rfl⟩, hne⟩ := (mem_Q S).1 hq
      rcases hpart b (cross_subset S fwd hb) _ hi with h | ⟨u, w, hu, huw, he⟩
      · exact absurd h hne
      · rw [he]; exact Paper.Lib.IsPath.subpath h_sp (hpath b (cross_subset S fwd hb)) hu huw
    · obtain ⟨⟨b, hb, rfl⟩, -⟩ := (mem_Q S).1 hq
      obtain ⟨⟨b', hb', rfl⟩, -⟩ := (mem_Q S).1 hq'
      have hbb : b ≠ b' := fun h => hne (by rw [h])
      have hlink : IsLinkage S.D (S.cross fwd) := by
        cases fwd
        · exact hyp.hT
        · exact Paper.Lib.IsLinkage.subset hyp.hC hsubV
      have hd := Paper.Lib.IsLinkage.disjoint hlink hb hb' hbb
      rw [Finset.disjoint_left] at hd ⊢
      intro v hv hv'
      exact hd (List.mem_toFinset.2 ((mem_part S).1 (List.mem_toFinset.1 hv)).1)
        (List.mem_toFinset.2 ((mem_part S).1 (List.mem_toFinset.1 hv')).1)
    · obtain ⟨⟨b, hb, rfl⟩, -⟩ := (mem_Q S).1 hq
      obtain ⟨hvb, h1, h2⟩ := (mem_part S).1 hv
      exact (mem_window S).2 ⟨Paper.Lib.mem_linkVerts_of_mem (hTC b (cross_subset S fwd hb)) hvb,
        h1, h2⟩
  · intro a ha k hk
    have ha' := lines_subset S fwd ha
    rw [web_piece_eq_part S fwd (hTC a ha') k]
    exact hpart_infix a ha' _ (order_mem S fwd hk)
  · intro a ha k hk k' hk' hkk' u hu v hv
    have ha' := lines_subset S fwd ha
    have hpa := hpath a ha'
    rw [web_piece_eq_part S fwd (hTC a ha') k, mem_part] at hu
    rw [web_piece_eq_part S fwd (hTC a ha') k', mem_part] at hv
    have hk1 := Finset.mem_Icc.1 (show k ∈ Finset.Icc 1 S.Kn from hk)
    have hk1' := Finset.mem_Icc.1 (show k' ∈ Finset.Icc 1 S.Kn from hk')
    have memsub : ∀ j w, w ∈ S.sublevel j a ↔ w ∈ a ∧ S.t w ≤ S.τ j := by
      intro j w
      unfold thm_density.Setup.sublevel
      rw [Finset.mem_filter, List.mem_toFinset]
    by_cases hcase : fwd = false ∧ ¬ S.first
    · obtain ⟨rfl, hf⟩ := hcase
      have ho : ∀ k, S.order false k = S.Kn + 1 - k := fun k => by
        unfold thm_density.Setup.order; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hf⟩)
      rw [ho] at hu hv
      have haV : a ∈ S.Vr := ha
      -- the slot of `v` comes before the slot of `u`: nested suffixes `X ⊆ X'`
      set X := S.sublevel (S.Kn + 1 - k') a with hXdef
      set X' := S.sublevel (S.Kn + 1 - k) a with hX'def
      have hXX' : X ⊆ X' := h_nest V S hS _ _ (by omega) (by omega) a ha'
      have hsuf : IsSuffixSet a X := ((h_sl V S hS (S.Kn + 1 - k') (by omega)).2 a haV).2 hf
      have hsuf' : IsSuffixSet a X' := ((h_sl V S hS (S.Kn + 1 - k) (by omega)).2 a haV).2 hf
      have hvX : v ∈ X := (memsub _ v).2 ⟨hv.1, hv.2.2⟩
      have huX' : u ∈ X' := (memsub _ u).2 ⟨hu.1, hu.2.2⟩
      have huX : u ∉ X := by
        intro huX
        have h := h_nest V S hS (S.Kn + 1 - k') (S.Kn + 1 - k - 1) (by omega) (by omega) a ha' huX
        have := ((memsub _ u).1 h).2
        omega
      exact (h_ndo V S.D a X X' hpa hXX').2 hsuf hsuf' u (Finset.mem_sdiff.2 ⟨huX', huX⟩) v hvX
    · have ho : ∀ k, S.order fwd k = k := fun k => by
        unfold thm_density.Setup.order; exact ite_eq_right_of_eq_false _ _ (eq_false hcase)
      rw [ho] at hu hv
      -- the slot of `u` comes before the slot of `v`: nested prefixes `X ⊆ X'`
      have hpre : ∀ j ≤ S.Kn, IsPrefixSet a (S.sublevel j a) := by
        intro j hj
        cases fwd
        · have haV : a ∈ S.Vr := ha
          have hf : S.first := by
            by_contra hf; exact hcase ⟨rfl, hf⟩
          exact ((h_sl V S hS j hj).2 a haV).1 hf
        · exact (h_sl V S hS j hj).1 a ha
      set X := S.sublevel k a with hXdef
      set X' := S.sublevel k' a with hX'def
      have hXX' : X ⊆ X' := h_nest V S hS _ _ hkk'.le hk1'.2 a ha'
      have huX : u ∈ X := (memsub _ u).2 ⟨hu.1, hu.2.2⟩
      have hvX' : v ∈ X' := (memsub _ v).2 ⟨hv.1, hv.2.2⟩
      have hvX : v ∉ X := by
        intro hvX
        have h := h_nest V S hS k (k' - 1) (by omega) (by omega) a ha' hvX
        have := ((memsub _ v).1 h).2
        omega
      exact (h_ndo V S.D a X X' hpa hXX').1 (hpre k hk1.2) (hpre k' hk1'.2) u huX v
        (Finset.mem_sdiff.2 ⟨hvX', hvX⟩)

/-- Proof of `thm:density`, lines 4998-5002. The strict inequality uses `r_A ≥ n_* > 0`
(`sec_density.params_pos_int`, tacit). -/
theorem thm_density.weight_sum (h_ob : Paper.Statements.thm_density.orientation_bounds)
    (h_ss : Paper.Statements.thm_density.slot_sum)
    (h_pp : Paper.Statements.sec_density.params_pos_int) :
    Paper.Statements.thm_density.weight_sum := by
  intro V _ S hS fwd
  have hyp := hS.hyp
  obtain ⟨-, -, -, ⟨nS, hnS, hnS'⟩, -⟩ := h_pp S.w0 S.L S.δ hyp.hw0 hyp.hL hyp.hδ
  obtain ⟨-, -, -, -, -, hJ⟩ := h_ob V S hS fwd
  have hrB0 := rB_nonneg S fwd
  have hrA0 := rA_nonneg S fwd
  have hslot : ∀ i, ∑ x ∈ S.lines fwd, S.weight fwd x i ≤ S.rA fwd * S.e (S.J i) := by
    intro i
    unfold thm_density.Setup.weight
    rw [← Finset.sum_div, ← card_hitPairs_slot]
    rcases eq_or_lt_of_le hrB0 with h | h
    · rw [← h, div_zero]
      exact mul_nonneg hrA0 (e_nonneg _ _ _ _)
    · rw [div_le_iff₀ h]
      have := hJ (S.J i)
      linarith
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hslot i)
  · -- `r_A ≥ n_* > 0`
    have hrA : S.nStar ≤ S.rA fwd := by
      have := (h_ob V S hS (!fwd)).2.2.2.2.1
      cases fwd <;> simpa using this
    have hn : (0 : ℝ) < S.nStar := by
      unfold thm_density.Setup.nStar; rw [hnS']; exact_mod_cast hnS
    have hss := h_ss V S hS
    calc S.rA fwd * ∑ i ∈ Finset.Icc 1 S.Kn, S.e (S.J i) < S.rA fwd * (2 * S.ε) :=
          mul_lt_mul_of_pos_left hss (by linarith)
      _ = 2 * S.ε * S.rA fwd := by ring

/-- Proof of `thm:density`, lines 5003-5007. -/
theorem thm_density.breaks_block : Paper.Statements.thm_density.breaks_block := by
  intro ρ m K hρ hm
  have hblock : ∀ i ∈ thm_density.greedyBreaks ρ m K,
      ρ ≤ ∑ j ∈ thm_density.breakBlock (thm_density.greedyBreaks ρ m K) i, m j := by
    intro i hi
    rw [breakBlock_eq ρ m hi]
    have hi' := (mem_scan_breaks ρ m K i).1 hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hle := scan_sup_le ρ m k
    rw [Nat.add_sub_cancel] at hi' ⊢
    rw [Finset.sum_Ioc_succ_top hle, ← scan_sum]
    exact hi'.2.2
  have key : ∀ i ∈ thm_density.greedyBreaks ρ m K, ∀ i' ∈ thm_density.greedyBreaks ρ m K, i < i' →
      Disjoint (thm_density.breakBlock (thm_density.greedyBreaks ρ m K) i)
        (thm_density.breakBlock (thm_density.greedyBreaks ρ m K) i') := by
    intro i hi i' hi' hlt
    unfold thm_density.breakBlock
    rw [Finset.disjoint_left]
    intro j hj hj'
    rw [Finset.mem_Ioc] at hj hj'
    have : i ≤ ((thm_density.greedyBreaks ρ m K).filter (fun j => j < i')).sup id :=
      Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hi, hlt⟩)
    omega
  have hdisj : ∀ i ∈ thm_density.greedyBreaks ρ m K, ∀ i' ∈ thm_density.greedyBreaks ρ m K, i ≠ i' →
      Disjoint (thm_density.breakBlock (thm_density.greedyBreaks ρ m K) i)
        (thm_density.breakBlock (thm_density.greedyBreaks ρ m K) i') := by
    intro i hi i' hi' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i hi i' hi' h
    · exact (key i' hi' i hi h).symm
  refine ⟨hblock, hdisj, ?_⟩
  have hsub : (thm_density.greedyBreaks ρ m K).biUnion
      (thm_density.breakBlock (thm_density.greedyBreaks ρ m K)) ⊆ Finset.Icc 1 K := by
    intro j hj
    obtain ⟨i, hi, hj⟩ := Finset.mem_biUnion.1 hj
    unfold thm_density.breakBlock at hj
    rw [Finset.mem_Ioc] at hj
    have := Finset.mem_Icc.1 (scan_breaks_subset ρ m K hi)
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  calc ρ * (thm_density.greedyBreaks ρ m K).card = ∑ i ∈ thm_density.greedyBreaks ρ m K, ρ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ thm_density.greedyBreaks ρ m K,
          ∑ j ∈ thm_density.breakBlock (thm_density.greedyBreaks ρ m K) i, m j :=
        Finset.sum_le_sum hblock
    _ = ∑ j ∈ (thm_density.greedyBreaks ρ m K).biUnion
          (thm_density.breakBlock (thm_density.greedyBreaks ρ m K)), m j :=
        (Finset.sum_biUnion (fun i hi i' hi' hne => hdisj i hi i' hi' hne)).symm
    _ ≤ ∑ j ∈ Finset.Icc 1 K, m j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hm j hj)

/-- Proof of `thm:density`, lines 5007-5010. -/
theorem thm_density.breaks (h_bb : Paper.Statements.thm_density.breaks_block)
    (h_ws : Paper.Statements.thm_density.weight_sum)
    (h_er : Paper.Statements.sec_density.eps_le_rho) : Paper.Statements.thm_density.breaks := by
  intro V _ S hS fwd
  have hyp := hS.hyp
  have hρ := rho_pos S hS
  obtain ⟨h1, h2, h3⟩ := h_er S.w0 S.L S.δ hyp.hw0 hyp.hL hyp.hδ
  have hερ : 160 * S.ε ≤ S.ρ := by
    unfold thm_density.Setup.ε thm_density.Setup.ρ; linarith
  obtain ⟨hw1, hw2⟩ := h_ws V S hS fwd
  have hrA0 := rA_nonneg S fwd
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have := (h_bb S.ρ (S.weight fwd x) S.Kn hρ (fun i _ => weight_nonneg S fwd x i)).2.2
    rw [one_div, le_inv_mul_iff₀ hρ]
    exact this
  · have hlt : ∑ x ∈ S.lines fwd, ∑ i ∈ Finset.Icc 1 S.Kn, S.weight fwd x i < 2 * S.ε * S.rA fwd := by
      linarith
    calc 1 / S.ρ * ∑ x ∈ S.lines fwd, ∑ i ∈ Finset.Icc 1 S.Kn, S.weight fwd x i
        < 1 / S.ρ * (2 * S.ε * S.rA fwd) := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = 2 * S.ε * S.rA fwd / S.ρ := by ring
  · rw [div_le_div_iff₀ hρ (by norm_num)]
    nlinarith

/-- Proof of `thm:density`, lines 5011-5012. -/
theorem thm_density.ranges : Paper.Statements.thm_density.ranges := by
  intro ρ m K hρ hm
  refine ⟨?_, ?_⟩
  · calc (thm_density.runRanges K (thm_density.greedyBreaks ρ m K)).card
        ≤ (insert 1 ((thm_density.greedyBreaks ρ m K).image (· + 1))).card := by
          apply Finset.card_le_card_of_injOn (fun Λ => Λ.1)
          · intro Λ hΛ
            obtain ⟨a1, a2, a3, a4, a5, a6⟩ := mem_runRanges.1 hΛ
            rcases a5 with h | h
            · simp [h]
            · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨Λ.1 - 1, h, by
                show Λ.1 - 1 + 1 = Λ.1; omega⟩)
          · intro Λ hΛ Λ' hΛ' he
            have a := mem_runRanges.1 hΛ
            have b := mem_runRanges.1 hΛ'
            simp only at he
            exact runRanges_eq_of_mem hΛ hΛ' (i := Λ.1) (Finset.mem_Icc.2 ⟨le_rfl, a.2.1⟩)
              (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      _ ≤ ((thm_density.greedyBreaks ρ m K).image (· + 1)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (thm_density.greedyBreaks ρ m K).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
  · intro Λ hΛ
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := mem_runRanges.1 hΛ
    have hhi : Λ.2 ∉ thm_density.greedyBreaks ρ m K := a4 Λ.2 (Finset.mem_Icc.2 ⟨a2, le_rfl⟩)
    have hlt : (thm_density.greedyScan ρ m (Λ.2 - 1)).1 + m Λ.2 < ρ := by
      by_contra h
      exact hhi ((mem_scan_breaks ρ m K Λ.2).2 ⟨by omega, a3, not_lt.1 h⟩)
    have hsup : (thm_density.greedyScan ρ m (Λ.2 - 1)).2.sup id = Λ.1 - 1 := by
      rw [← scan_breaks_filter ρ m (show Λ.2 - 1 ≤ K by omega)]
      apply le_antisymm
      · apply Finset.sup_le
        intro b hb
        rw [Finset.mem_filter] at hb
        by_contra h
        exact a4 b (Finset.mem_Icc.2 ⟨by simp only [id_eq] at h; omega, by omega⟩) hb.1
      · rcases a5 with h | h
        · rw [h]; exact Nat.zero_le _
        · exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨h, by omega⟩)
    rw [scan_sum, hsup] at hlt
    have hsum : ∑ i ∈ Finset.Icc Λ.1 Λ.2, m i = ∑ i ∈ Finset.Ioc (Λ.1 - 1) (Λ.2 - 1), m i + m Λ.2 := by
      obtain ⟨k, hk⟩ : ∃ k, Λ.2 = k + 1 := ⟨Λ.2 - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, ← Finset.sum_Ioc_succ_top (by omega)]
      congr 1
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    linarith

/-- Proof of `thm:density`, line 5068: without breaks, a maximal run starts at `1` and ends at `K`. -/
theorem thm_density.range_nobreak : Paper.Statements.thm_density.range_nobreak := by
  intro K hK
  ext Λ
  unfold thm_density.runRanges
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.notMem_empty,
    not_false_eq_true, implies_true, true_and, or_false, Finset.mem_singleton]
  constructor
  · rintro ⟨-, -, h1, h2⟩
    exact Prod.ext h1 h2
  · rintro rfl
    exact ⟨⟨⟨le_rfl, hK⟩, hK, le_rfl⟩, hK, rfl, rfl⟩

/-- Proof of `thm:density`, lines 5013-5014. The union of the slots of a range is an interval of times
`(τ_{lo-1}, τ_{hi}]` because the `τ_i` increase (`ν > 0`, `sec_density.params_pos_int`, tacit). Tacit
use of `thm_density.retained` (`𝓥' ⊆ 𝓥`: a line is a row or a column, hence a path). -/
theorem thm_density.piece_subpath (h_O1 : Paper.Statements.thm_density.O1)
    (h_pp : Paper.Statements.sec_density.params_pos_int)
    (h_ret : Paper.Statements.thm_density.retained) :
    Paper.Statements.thm_density.piece_subpath := by
  intro V _ S hS fwd xΛ hxΛ
  have hyp := hS.hyp
  obtain ⟨-, -, -, -, -, -, hν0, -⟩ := h_pp S.w0 S.L S.δ hyp.hw0 hyp.hL hyp.hδ
  obtain ⟨hx, hΛ⟩ := (mem_allRanges S).1 hxΛ
  obtain ⟨a1, a2, a3⟩ := mem_rangesOf S hΛ
  have hx' := lines_subset S fwd hx
  have hpath : IsPath S.D xΛ.1 := by
    rcases Finset.mem_union.1 hx' with h | h
    · exact hyp.hT.1 _ h
    · exact hyp.hC.1 _ (Vr_subset h_ret hS h)
  have heq : S.piece xΛ.1 xΛ.2 = xΛ.1.filter
      (fun v => decide (S.τ (xΛ.2.1 - 1) < S.t v ∧ S.t v ≤ S.τ xΛ.2.2)) := by
    unfold thm_density.Setup.piece
    apply List.filter_congr
    intro v _
    exact decide_eq_decide.2 (mem_slots_iff S hS hν0 a1 a2 a3 _)
  have h := h_O1 V S hS (xΛ.2.1 - 1) xΛ.2.2 (by omega) a3 xΛ.1 hx'
  rw [heq]
  exact filter_empty_or_subpath (Paper.Lib.IsPath.nodup hpath) _ h

/-- `eq:dens-piece`, lines 5015-5018. The count `r_B ∑ m_x(i)` of the crossers meeting the piece needs
`r_B ≠ 0`; in the degenerate case `r_B = 0` the bound holds since `|𝓑| ≤ r_B`
(`thm_density.orientation_bounds`, tacit). -/
theorem eq_dens_piece (h_ra : Paper.Statements.thm_density.ranges)
    (h_ob : Paper.Statements.thm_density.orientation_bounds) :
    Paper.Statements.eq_dens_piece := by
  intro V _ S hS fwd xΛ hxΛ
  obtain ⟨-, hΛ⟩ := (mem_allRanges S).1 hxΛ
  have hρ := rho_pos S hS
  have hlt := (h_ra S.ρ (S.weight fwd xΛ.1) S.Kn hρ (fun i _ => weight_nonneg S fwd xΛ.1 i)).2 xΛ.2 hΛ
  have hsub : (S.cross fwd).filter (fun b => ∃ v ∈ S.piece xΛ.1 xΛ.2, v ∈ b) ⊆
      (Finset.Icc xΛ.2.1 xΛ.2.2).biUnion (fun i => (S.cross fwd).filter
        (fun b => ∃ v ∈ xΛ.1, v ∈ b ∧ S.τ (i - 1) < S.t v ∧ S.t v ≤ S.τ i)) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    obtain ⟨hbc, v, hv, hvb⟩ := hb
    obtain ⟨hvx, i, hi, h1, h2⟩ := (mem_piece S).1 hv
    exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨hbc, v, hvx, hvb, h1, h2⟩⟩
  have hrB0 := rB_nonneg S fwd
  rcases eq_or_lt_of_le hrB0 with h0 | hpos
  · have : (((S.cross fwd).filter (fun b => ∃ v ∈ S.piece xΛ.1 xΛ.2, v ∈ b)).card : ℝ) ≤ 0 := by
      rw [h0]
      exact le_trans (by exact_mod_cast Finset.card_filter_le _ _) (h_ob V S hS fwd).2.2.1
    rw [← h0, mul_zero]; exact this
  · calc (((S.cross fwd).filter (fun b => ∃ v ∈ S.piece xΛ.1 xΛ.2, v ∈ b)).card : ℝ)
        ≤ (((Finset.Icc xΛ.2.1 xΛ.2.2).biUnion (fun i => (S.cross fwd).filter
            (fun b => ∃ v ∈ xΛ.1, v ∈ b ∧ S.τ (i - 1) < S.t v ∧ S.t v ≤ S.τ i))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ i ∈ Finset.Icc xΛ.2.1 xΛ.2.2, (((S.cross fwd).filter
            (fun b => ∃ v ∈ xΛ.1, v ∈ b ∧ S.τ (i - 1) < S.t v ∧ S.t v ≤ S.τ i)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = S.rB fwd * ∑ i ∈ Finset.Icc xΛ.2.1 xΛ.2.2, S.weight fwd xΛ.1 i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          unfold thm_density.Setup.weight
          field_simp
      _ ≤ S.ρ * S.rB fwd := by nlinarith

/-- Proof of `thm:density`, lines 5020-5023. Tacit facts used: the order of the vertices of a piece is their
order on the line (`obs_subpath.i_order`), the parts of the crossers are subpaths ((O1); for the union
of the web of pieces), the slots are pairwise disjoint (`thm_density.windows_disjoint`, the step of the
proof of (O2)), a line is a row or a column (`thm_density.retained`, `𝓥' ⊆ 𝓥`), and a subpath of a
path is a path (`sec_prelim_digraphs.subpath_wd`). -/
theorem thm_density.pieces_web (h_O2 : Paper.Statements.thm_density.O2)
    (h_O1 : Paper.Statements.thm_density.O1)
    (h_ps : Paper.Statements.thm_density.piece_subpath)
    (h_miw : Paper.Statements.sec_chains.meet_in_window)
    (h_ord : Paper.Statements.obs_subpath.i_order)
    (h_wd : Paper.Statements.thm_density.windows_disjoint)
    (h_ret : Paper.Statements.thm_density.retained)
    (h_sp : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.thm_density.pieces_web := by
  intro V _ S hS fwd
  have hyp := hS.hyp
  have hW := h_O2 V S hS fwd
  obtain ⟨hWA, hWI, hWdisj, hWQ, hWinf, hWord⟩ := hW
  have hsubV := Vr_subset h_ret hS
  have hTC : ∀ x ∈ S.T ∪ S.Vr, x ∈ S.T ∪ S.C := fun x hx =>
    Finset.union_subset_union subset_rfl hsubV hx
  have hpath : ∀ x ∈ S.T ∪ S.Vr, IsPath S.D x := by
    intro x hx
    rcases Finset.mem_union.1 (hTC x hx) with h | h
    · exact hyp.hT.1 x h
    · exact hyp.hC.1 x h
  -- a non-empty piece is a contiguous segment of its line
  have hpinf : ∀ xΛ ∈ S.allRanges fwd, S.piece xΛ.1 xΛ.2 <:+: xΛ.1 := by
    intro xΛ hxΛ
    rcases h_ps V S hS fwd xΛ hxΛ with h | ⟨u, v, -, -, he⟩
    · rw [h]; exact List.nil_infix
    · rw [he]; exact Paper.Lib.subpath_infix _ u v
  -- the time of a vertex of a piece lies in a slot of its range
  have hslot_piece : ∀ (x : List V) (Λ : ℕ × ℕ) (v : V), v ∈ S.piece x Λ →
      ∃ i ∈ Finset.Icc Λ.1 Λ.2, S.τ (i - 1) < S.t v ∧ S.t v ≤ S.τ i := fun x Λ v hv =>
    ((mem_piece S).1 hv).2
  -- (2): the part of a piece in a window
  have h2 : ∀ xΛ ∈ S.allRanges fwd, ∀ k ∈ Finset.Icc 1 S.Kn,
      (S.pieceWeb fwd).piece (S.piece xΛ.1 xΛ.2) k =
        if S.order fwd k ∈ Finset.Icc xΛ.2.1 xΛ.2.2 then (S.web fwd).piece xΛ.1 k else [] := by
    intro xΛ hxΛ k hk
    obtain ⟨hx, hΛ⟩ := (mem_allRanges S).1 hxΛ
    obtain ⟨a1, a2, a3⟩ := mem_rangesOf S hΛ
    have hxTC := hTC _ (lines_subset S fwd hx)
    have hok := order_mem S fwd hk
    unfold WindowedWeb.piece
    show List.filter (fun v => decide (v ∈ S.window (S.order fwd k))) (S.piece xΛ.1 xΛ.2) = _
    unfold thm_density.Setup.piece
    rw [List.filter_filter]
    split_ifs with hin
    · show _ = List.filter (fun v => decide (v ∈ S.window (S.order fwd k))) xΛ.1
      apply List.filter_congr
      intro v hv
      by_cases hw : v ∈ S.window (S.order fwd k)
      · have hw' := ((mem_window S).1 hw).2
        simp only [hw, decide_true]
        exact decide_eq_true ⟨S.order fwd k, hin, hw'⟩
      · simp [hw]
    · rw [List.filter_eq_nil_iff]
      intro v _ hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hw, ⟨i, hi, hi'⟩⟩ := hv
      have := slot_unique h_wd hS (Finset.mem_Icc.2 ⟨by have := Finset.mem_Icc.1 hi; omega,
        by have := Finset.mem_Icc.1 hi; omega⟩) hok hi' ((mem_window S).1 hw).2
      exact hin (this ▸ hi)
  refine ⟨?_, h2, ?_, ?_, ?_⟩
  · -- (1) the pieces form a windowed web
    refine ⟨⟨fun z hz => ?_, fun z hz z' hz' hne => ?_⟩, hWI, hWdisj, hWQ, ?_, ?_⟩
    · obtain ⟨⟨xΛ, hxΛ, rfl⟩, hne⟩ := (mem_pieces S).1 hz
      rcases h_ps V S hS fwd xΛ hxΛ with h | ⟨u, w, hu, huw, he⟩
      · exact absurd h hne
      · rw [he]
        exact Paper.Lib.IsPath.subpath h_sp (hpath _ (lines_subset S fwd ((mem_allRanges S).1 hxΛ).1)) hu huw
    · obtain ⟨⟨xΛ, hxΛ, rfl⟩, -⟩ := (mem_pieces S).1 hz
      obtain ⟨⟨xΛ', hxΛ', rfl⟩, -⟩ := (mem_pieces S).1 hz'
      rw [Finset.disjoint_left]
      intro v hv hv'
      have hv1 := List.mem_toFinset.1 hv
      have hv2 := List.mem_toFinset.1 hv'
      have hvx := (piece_sublist S _ _).subset hv1
      have hvx' := (piece_sublist S _ _).subset hv2
      obtain ⟨hx, hΛ⟩ := (mem_allRanges S).1 hxΛ
      obtain ⟨hx', hΛ'⟩ := (mem_allRanges S).1 hxΛ'
      have hxx : xΛ.1 = xΛ'.1 := Paper.Lib.IsLinkage.eq_of_mem hWA hx hx' hvx hvx'
      obtain ⟨i, hi, hti⟩ := hslot_piece _ _ v hv1
      obtain ⟨i', hi', hti'⟩ := hslot_piece _ _ v hv2
      obtain ⟨a1, a2, a3⟩ := mem_rangesOf S hΛ
      obtain ⟨b1, b2, b3⟩ := mem_rangesOf S hΛ'
      have hii := slot_unique h_wd hS
        (Finset.mem_Icc.2 ⟨by have := Finset.mem_Icc.1 hi; omega, by have := Finset.mem_Icc.1 hi; omega⟩)
        (Finset.mem_Icc.2 ⟨by have := Finset.mem_Icc.1 hi'; omega, by have := Finset.mem_Icc.1 hi'; omega⟩)
        hti hti'
      rw [hxx] at hΛ
      have hΛΛ := runRanges_eq_of_mem hΛ hΛ' hi (hii ▸ hi')
      exact hne (by rw [hxx, hΛΛ])
    · intro z hz k hk
      obtain ⟨⟨xΛ, hxΛ, rfl⟩, -⟩ := (mem_pieces S).1 hz
      exact filter_infix_of_infix (hWinf _ ((mem_allRanges S).1 hxΛ).1 k hk) (hpinf xΛ hxΛ)
    · intro z hz k hk k' hk' hkk' u hu v hv
      obtain ⟨⟨xΛ, hxΛ, rfl⟩, hne⟩ := (mem_pieces S).1 hz
      have hx := ((mem_allRanges S).1 hxΛ).1
      have hux : u ∈ (S.web fwd).piece xΛ.1 k := by
        unfold WindowedWeb.piece at hu ⊢
        rw [List.mem_filter] at hu ⊢
        exact ⟨(piece_sublist S _ _).subset hu.1, hu.2⟩
      have hvx : v ∈ (S.web fwd).piece xΛ.1 k' := by
        unfold WindowedWeb.piece at hv ⊢
        rw [List.mem_filter] at hv ⊢
        exact ⟨(piece_sublist S _ _).subset hv.1, hv.2⟩
      have hprec := hWord _ hx k hk k' hk' hkk' u hux v hvx
      have hxpath := hpath _ (lines_subset S fwd hx)
      have hzpath : IsPath S.D (S.piece xΛ.1 xΛ.2) :=
        Paper.Lib.PrelimDigraphs.isPath_of_infix h_sp hxpath (hpinf xΛ hxΛ) hne
      have hu' : u ∈ S.piece xΛ.1 xΛ.2 := by
        unfold WindowedWeb.piece at hu; exact (List.mem_filter.1 hu).1
      have hv' : v ∈ S.piece xΛ.1 xΛ.2 := by
        unfold WindowedWeb.piece at hv; exact (List.mem_filter.1 hv).1
      exact (h_ord V S.D xΛ.1 _ hxpath hzpath
        (Paper.Lib.listGraph_isSubgraph_of_infix (hpinf xΛ hxΛ)) u hu' v hv').2 hprec
  · -- (3) replacing the lines by their pieces preserves the first-hit order
    intro k hk q hq xΛ hxΛ xΛ' hxΛ' hin hin'
    have hfirst : ∀ xΛ ∈ S.allRanges fwd, S.order fwd k ∈ Finset.Icc xΛ.2.1 xΛ.2.2 →
        WindowedWeb.firstOn q (S.piece xΛ.1 xΛ.2) = WindowedWeb.firstOn q xΛ.1 := by
      intro xΛ hxΛ hin
      have hx := ((mem_allRanges S).1 hxΛ).1
      unfold WindowedWeb.firstOn
      apply find?_congr
      intro v hvq
      apply decide_eq_decide.2
      constructor
      · intro hv; exact (piece_sublist S _ _).subset hv
      · intro hv
        have hmeet := (h_miw V S.D (S.web fwd) ⟨hWA, hWI, hWdisj, hWQ, hWinf, hWord⟩ k hk q hq xΛ.1 hx
          ⟨v, hvq, hv⟩).1 v hvq hv
        rw [web_piece_eq_part S fwd (hTC _ (lines_subset S fwd hx)), mem_part] at hmeet
        exact (mem_piece S).2 ⟨hv, S.order fwd k, hin, hmeet.2⟩
    unfold WindowedWeb.Sees
    rw [hfirst xΛ hxΛ hin, hfirst xΛ' hxΛ' hin']
  · -- (4) at most one piece of a line meets a window
    intro x hx k hk Λ hΛ Λ' hΛ' ⟨v, hv, hvw⟩ ⟨v', hv', hvw'⟩
    have hok := order_mem S fwd hk
    obtain ⟨i, hi, hti⟩ := hslot_piece x Λ v hv
    obtain ⟨i', hi', hti'⟩ := hslot_piece x Λ' v' hv'
    obtain ⟨a1, a2, a3⟩ := mem_rangesOf S hΛ
    obtain ⟨b1, b2, b3⟩ := mem_rangesOf S hΛ'
    have e1 := slot_unique h_wd hS
      (Finset.mem_Icc.2 ⟨by have := Finset.mem_Icc.1 hi; omega, by have := Finset.mem_Icc.1 hi; omega⟩)
      hok hti ((mem_window S).1 hvw).2
    have e2 := slot_unique h_wd hS
      (Finset.mem_Icc.2 ⟨by have := Finset.mem_Icc.1 hi'; omega, by have := Finset.mem_Icc.1 hi'; omega⟩)
      hok hti' ((mem_window S).1 hvw').2
    exact runRanges_eq_of_mem hΛ hΛ' (e1 ▸ hi) (e2 ▸ hi')
  · -- (5) the union of the web of pieces lies in the union of the lines and the crossers
    apply linkGraph_isSubgraph_of_infix
    intro Y hY
    rcases Finset.mem_union.1 hY with h | h
    · obtain ⟨⟨xΛ, hxΛ, rfl⟩, -⟩ := (mem_pieces S).1 h
      exact ⟨xΛ.1, Finset.mem_union_left _ ((mem_allRanges S).1 hxΛ).1, hpinf xΛ hxΛ⟩
    · obtain ⟨k, hk, hq⟩ := Finset.mem_biUnion.1 h
      have hok := order_mem S fwd hk
      obtain ⟨⟨b, hb, rfl⟩, hne⟩ := (mem_Q S).1 hq
      refine ⟨b, Finset.mem_union_right _ hb, ?_⟩
      have hb' := cross_subset S fwd hb
      have hO := h_O1 V S hS (S.order fwd k - 1) (S.order fwd k)
        (by have := Finset.mem_Icc.1 hok; omega) (Finset.mem_Icc.1 hok).2 b hb'
      rcases filter_empty_or_subpath (Paper.Lib.IsPath.nodup (hpath b hb')) _ hO with h | ⟨u, w, -, -, he⟩
      · exact absurd h hne
      · show S.part b (S.order fwd k) <:+: b
        unfold thm_density.Setup.part
        rw [he]; exact Paper.Lib.subpath_infix b u w

/-- Proof of `thm:density`, lines 5025-5030. -/
theorem thm_density.cover_chains (h_prune : Paper.Statements.lem_prune)
    (h_cs : Paper.Statements.sec_chains_def.chain_subset) :
    Paper.Statements.thm_density.cover_chains := by
  intro V _ D W w0 k Ycal y ν ord hw0 hW hk hY hYy hy hν hnd hord
  dsimp only
  have hθ0 : 0 < ν * y / 16 := by positivity
  have hchain : ∀ q ∈ W.Q k, W.IsChain w0 ⟨k, q, W.pruned w0 k Ycal q⟩ :=
    (h_prune V D W w0 hW hw0 k hk Ycal hY).1
  generalize hθ : ν * y / 16 = θ at hθ0 ⊢
  generalize hYm : W.pruned w0 k Ycal = Ym at hchain ⊢
  unfold thm_density.greedyCover
  -- the invariant of the process
  let Inv : Finset (List V) × List (List V × Finset (List V)) → Prop := fun st =>
    (∀ a, a ∈ st.1 ↔ ∃ qZ ∈ st.2, a ∈ qZ.2) ∧ st.2.Pairwise (fun r r' => Disjoint r.2 r'.2) ∧
    (∀ qZ ∈ st.2, θ ≤ (qZ.2.card : ℝ) ∧ qZ.2 ⊆ Ym qZ.1) ∧ θ * st.2.length ≤ (st.1.card : ℝ)
  have hstep : ∀ st q, Inv st → Inv (thm_density.coverStep θ Ym st q) := by
    rintro st q ⟨h1, h2, h3, h4⟩
    unfold thm_density.coverStep
    split_ifs with h
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro a
        simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_append, List.mem_singleton]
        constructor
        · rintro (ha | ⟨ha, hna⟩)
          · obtain ⟨qZ, hqZ, ha⟩ := (h1 a).1 ha; exact ⟨qZ, Or.inl hqZ, ha⟩
          · exact ⟨(q, Ym q \ st.1), Or.inr rfl, Finset.mem_sdiff.2 ⟨ha, hna⟩⟩
        · rintro ⟨qZ, hqZ | rfl, ha⟩
          · exact Or.inl ((h1 a).2 ⟨qZ, hqZ, ha⟩)
          · exact Or.inr (Finset.mem_sdiff.1 ha)
      · rw [List.pairwise_append]
        refine ⟨h2, List.pairwise_singleton _ _, ?_⟩
        intro r hr r' hr'
        rw [List.mem_singleton] at hr'
        subst hr'
        rw [Finset.disjoint_left]
        intro a ha ha'
        exact (Finset.mem_sdiff.1 ha').2 ((h1 a).2 ⟨r, hr, ha⟩)
      · intro qZ hqZ
        rcases List.mem_append.1 hqZ with hqZ | hqZ
        · exact h3 qZ hqZ
        · rw [List.mem_singleton] at hqZ; subst hqZ; exact ⟨h, Finset.sdiff_subset⟩
      · simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        rw [Finset.card_union_of_disjoint Finset.disjoint_sdiff]
        push_cast
        linarith
    · exact ⟨h1, h2, h3, h4⟩
  have hfold : ∀ (l : List (List V)) st, Inv st → Inv (l.foldl (thm_density.coverStep θ Ym) st) := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons q l ih => intro st h; exact ih _ (hstep st q h)
  have hmono : ∀ st q, st.1 ⊆ (thm_density.coverStep θ Ym st q).1 := by
    intro st q
    unfold thm_density.coverStep
    split_ifs
    · exact Finset.subset_union_left
    · exact subset_rfl
  have hfoldmono : ∀ (l : List (List V)) st, st.1 ⊆ (l.foldl (thm_density.coverStep θ Ym) st).1 := by
    intro l
    induction l with
    | nil => intro st; exact subset_rfl
    | cons q l ih => intro st; exact (hmono st q).trans (ih _)
  have hfst : ∀ (l : List (List V)) st, ∃ l₀, l₀.Sublist l ∧
      (l.foldl (thm_density.coverStep θ Ym) st).2.map Prod.fst = st.2.map Prod.fst ++ l₀ := by
    intro l
    induction l with
    | nil => intro st; exact ⟨[], List.Sublist.slnil, by simp⟩
    | cons q l ih =>
      intro st
      obtain ⟨l₀, hl₀, he⟩ := ih (thm_density.coverStep θ Ym st q)
      rw [List.foldl_cons, he]
      unfold thm_density.coverStep
      split_ifs
      · exact ⟨q :: l₀, hl₀.cons_cons q, by simp⟩
      · exact ⟨l₀, hl₀.cons q, rfl⟩
  have hsmall : ∀ (l : List (List V)) st, ∀ q ∈ l,
      ((Ym q \ (l.foldl (thm_density.coverStep θ Ym) st).1).card : ℝ) < θ := by
    intro l
    induction l with
    | nil => intro st q hq; simp at hq
    | cons q' l ih =>
      intro st q hq
      rw [List.foldl_cons]
      rcases List.mem_cons.1 hq with rfl | hq
      · have h0 : ((Ym q \ (thm_density.coverStep θ Ym st q).1).card : ℝ) < θ := by
          unfold thm_density.coverStep
          split_ifs with h
          · have : Ym q \ (st.1 ∪ (Ym q \ st.1)) = ∅ := by
              ext a; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty, iff_false]
              tauto
            simp only [this, Finset.card_empty, Nat.cast_zero]
            exact hθ0
          · exact not_le.1 h
        refine lt_of_le_of_lt ?_ h0
        exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff subset_rfl (hfoldmono l _))
      · exact ih _ q hq
  have hInv0 : Inv (∅, []) := ⟨by simp, List.Pairwise.nil, by simp, by simp⟩
  obtain ⟨h1, h2, h3, h4⟩ := hfold ord _ hInv0
  obtain ⟨l₀, hl₀, he⟩ := hfst ord (∅, [])
  simp only [List.map_nil, List.nil_append] at he
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · rw [he]; exact hnd.sublist hl₀
  · intro qZ hqZ
    obtain ⟨hθle, hsub⟩ := h3 qZ hqZ
    have hq : qZ.1 ∈ W.Q k := by
      have : qZ.1 ∈ (ord.foldl (thm_density.coverStep θ Ym) (∅, [])).2.map Prod.fst :=
        List.mem_map_of_mem hqZ
      rw [he] at this
      rw [← hord]; exact List.mem_toFinset.2 (hl₀.subset this)
    refine ⟨?_, hsub, ?_⟩
    · rw [← Finset.card_pos]; exact_mod_cast lt_of_lt_of_le hθ0 hθle
    · exact h_cs V D W w0 hW hw0 k qZ.1 _ qZ.2 (hchain qZ.1 hq) hsub
  · have hνy : 0 < ν * y := by positivity
    rw [le_div_iff₀ hνy]
    have : ν * y = 16 * θ := by rw [← hθ]; ring
    rw [this]
    nlinarith [h4]
  · intro q hq
    exact hsmall ord _ q (by rw [← List.mem_toFinset, hord]; exact hq)

/-- Proof of `thm:density`, lines 5031-5036. -/
theorem thm_density.uncovered (h_prune : Paper.Statements.lem_prune)
    (h_cc : Paper.Statements.thm_density.cover_chains) :
    Paper.Statements.thm_density.uncovered := by
  intro V _ D W w0 k Ycal y ν rB ord hw0 hW hk hY hYy hy hν hnd hord hrB
  dsimp only
  have hcc := h_cc V D W w0 k Ycal y ν ord hw0 hW hk hY hYy hy hν hnd hord
  dsimp only at hcc
  obtain ⟨-, -, -, -, -, hsmall⟩ := hcc
  have hpr := (h_prune V D W w0 hW hw0 k hk Ycal hY).2
  set Cv := (thm_density.greedyCover (ν * y / 16) (W.pruned w0 k Ycal) ord).1 with hCv
  have hw1 : ((w0 - 1 : ℕ) : ℝ) = (w0 : ℝ) - 1 := by
    rw [Nat.cast_sub hw0]; simp
  refine ⟨?_, ?_⟩
  · have hq : ∀ q ∈ W.Q k, ((WindowedWeb.metLines Ycal q \ Cv).card : ℝ) ≤
        ((W.pruned w0 k Ycal q \ Cv).card : ℝ) +
          ((WindowedWeb.metLines Ycal q \ W.pruned w0 k Ycal q).card : ℝ) := by
      intro q _
      have hsub : WindowedWeb.metLines Ycal q \ Cv ⊆
          (W.pruned w0 k Ycal q \ Cv) ∪ (WindowedWeb.metLines Ycal q \ W.pruned w0 k Ycal q) := by
        intro a ha
        rw [Finset.mem_sdiff] at ha
        by_cases hap : a ∈ W.pruned w0 k Ycal q
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hap, ha.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨ha.1, hap⟩)
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    calc ∑ q ∈ W.Q k, ((WindowedWeb.metLines Ycal q \ Cv).card : ℝ)
        ≤ ∑ q ∈ W.Q k, (((W.pruned w0 k Ycal q \ Cv).card : ℝ) +
          ((WindowedWeb.metLines Ycal q \ W.pruned w0 k Ycal q).card : ℝ)) := Finset.sum_le_sum hq
      _ = ∑ q ∈ W.Q k, ((W.pruned w0 k Ycal q \ Cv).card : ℝ) +
          ((∑ q ∈ W.Q k, (WindowedWeb.metLines Ycal q \ W.pruned w0 k Ycal q).card : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib]; push_cast; rfl
      _ ≤ ∑ q ∈ W.Q k, ((W.pruned w0 k Ycal q \ Cv).card : ℝ) + ((w0 : ℝ) - 1) * (Ycal.card : ℝ) ^ 2 := by
          rw [← hw1]
          have : ((∑ q ∈ W.Q k, (WindowedWeb.metLines Ycal q \ W.pruned w0 k Ycal q).card : ℕ) : ℝ) ≤
              (((w0 - 1) * Ycal.card ^ 2 : ℕ) : ℝ) := by exact_mod_cast hpr
          push_cast at this ⊢
          linarith
  · have h1 : ∑ q ∈ W.Q k, ((W.pruned w0 k Ycal q \ Cv).card : ℝ) ≤ ν * y * rB / 16 := by
      calc ∑ q ∈ W.Q k, ((W.pruned w0 k Ycal q \ Cv).card : ℝ)
          ≤ ∑ q ∈ W.Q k, ν * y / 16 := Finset.sum_le_sum (fun q hq => (hsmall q hq).le)
        _ = ((W.Q k).card : ℝ) * (ν * y / 16) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ rB * (ν * y / 16) := by gcongr
        _ = ν * y * rB / 16 := by ring
    have hw : (0 : ℝ) ≤ (w0 : ℝ) - 1 := by
      have : (1 : ℝ) ≤ w0 := by exact_mod_cast hw0
      linarith
    have hY0 : (0 : ℝ) ≤ Ycal.card := Nat.cast_nonneg _
    have h2 : ((w0 : ℝ) - 1) * (Ycal.card : ℝ) ^ 2 ≤ w0 * y ^ 2 := by
      have : (Ycal.card : ℝ) ^ 2 ≤ y ^ 2 := by gcongr
      nlinarith
    linarith


/-- `eq:dens-cover`, lines 5037-5040. The bijection `(z, b) ↦ (z, b[i])` between the pairs with a hit of
time in `J_i` and uncovered incidences is elementary (the crossers are disjoint; tacit use of
`thm_density.retained`, `𝓥' ⊆ 𝓥`, for the crossers `𝓥'` of the forward orientation); the threshold
`νy/16` of the covering is positive since `ν > 0` (`sec_density.params_pos_int`, tacit). -/
theorem eq_dens_cover (h_unc : Paper.Statements.thm_density.uncovered)
    (h_O2 : Paper.Statements.thm_density.O2) (h_pw : Paper.Statements.thm_density.pieces_web)
    (h_ob : Paper.Statements.thm_density.orientation_bounds)
    (h_pp : Paper.Statements.sec_density.params_pos_int)
    (h_ret : Paper.Statements.thm_density.retained) : Paper.Statements.eq_dens_cover := by
  intro V _ S hS fwd pc Ycal y ord i hY hYy hy hEnum hi
  have hyp := hS.hyp
  obtain ⟨-, -, -, -, -, -, hν0, -⟩ := h_pp S.w0 S.L S.δ hyp.hw0 hyp.hL hyp.hδ
  have hW : IsWindowedWeb S.D (S.webOf fwd pc) := by
    cases pc
    · exact h_O2 V S hS fwd
    · exact (h_pw V S hS fwd).1
  have hk : S.order fwd i ∈ (S.webOf fwd pc).windows := by
    cases pc <;> exact order_mem S fwd hi
  obtain ⟨hnd, hord⟩ := hEnum i hi
  have hQk : (S.webOf fwd pc).Q (S.order fwd i) = S.Q fwd i := by
    cases pc <;> exact congrArg (S.Q fwd) (order_order S fwd hi)
  have hQcard : ((S.Q fwd i).card : ℝ) ≤ S.rB fwd := by
    have h1 : (S.Q fwd i).card ≤ (S.cross fwd).card := by
      unfold thm_density.Setup.Q
      exact (Finset.card_filter_le _ _).trans Finset.card_image_le
    exact le_trans (by exact_mod_cast h1) (h_ob V S hS fwd).2.2.1
  have hu := h_unc V S.D (S.webOf fwd pc) S.w0 (S.order fwd i) Ycal y S.ν (S.rB fwd) (ord i)
    hyp.hw0 hW hk hY hYy hy hν0 hnd hord (by rw [hQk]; exact hQcard)
  dsimp only at hu
  rw [hQk] at hu
  obtain ⟨hu1, hu2⟩ := hu
  have hCv : (S.cover fwd pc Ycal y i (ord i)).1 = (thm_density.greedyCover (S.ν * y / 16)
      ((S.webOf fwd pc).pruned S.w0 (S.order fwd i) Ycal) (ord i)).1 := rfl
  rw [hCv]
  generalize (thm_density.greedyCover (S.ν * y / 16)
      ((S.webOf fwd pc).pruned S.w0 (S.order fwd i) Ycal) (ord i)).1 = Cv at hu1 hu2 ⊢
  have hlink : IsLinkage S.D (S.cross fwd) := by
    cases fwd
    · exact hyp.hT
    · exact Paper.Lib.IsLinkage.subset hyp.hC (Vr_subset h_ret hS)
  -- a pair `(z, b)` with a hit of time in `J_i` gives the uncovered incidence `(z, b[i])`
  have hinj : (hitPairs (Ycal \ Cv) (S.cross fwd) S.t (S.J i)).card ≤
      (((S.Q fwd i) ×ˢ (Ycal \ Cv)).filter (fun qz => WindowedWeb.Meets qz.1 qz.2)).card := by
    apply Finset.card_le_card_of_injOn (fun zb => (S.part zb.2 i, zb.1))
    · intro zb hzb
      rw [Finset.mem_coe, mem_hitPairs] at hzb
      obtain ⟨hz, hb, v, hvz, hvb, hvt⟩ := hzb
      have hvp : v ∈ S.part zb.2 i := (mem_part S).2 ⟨hvb, hvt.1, hvt.2⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(mem_Q S).2 ⟨⟨zb.2, hb, rfl⟩, List.ne_nil_of_mem hvp⟩, hz⟩, v, hvp, hvz⟩
    · intro zb hzb zb' hzb' he
      rw [Finset.mem_coe, mem_hitPairs] at hzb hzb'
      obtain ⟨hz, hb, v, hvz, hvb, hvt⟩ := hzb
      obtain ⟨hz', hb', -⟩ := hzb'
      simp only [Prod.mk.injEq] at he
      have hvp : v ∈ S.part zb.2 i := (mem_part S).2 ⟨hvb, hvt.1, hvt.2⟩
      rw [he.1] at hvp
      have hvb' := ((mem_part S).1 hvp).1
      exact Prod.ext he.2 (Paper.Lib.IsLinkage.eq_of_mem hlink hb hb' hvb hvb')
  have hcount : ((((S.Q fwd i) ×ˢ (Ycal \ Cv)).filter
      (fun qz => WindowedWeb.Meets qz.1 qz.2)).card : ℝ) =
      ∑ q ∈ S.Q fwd i, ((WindowedWeb.metLines Ycal q \ Cv).card : ℝ) := by
    rw [card_filter_product (S.Q fwd i) (Ycal \ Cv) (fun q z => WindowedWeb.Meets q z)]
    push_cast
    apply Finset.sum_congr rfl
    intro q _
    congr 2
    ext z
    unfold WindowedWeb.metLines
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  calc ((hitPairs (Ycal \ Cv) (S.cross fwd) S.t (S.J i)).card : ℝ)
      ≤ ((((S.Q fwd i) ×ˢ (Ycal \ Cv)).filter (fun qz => WindowedWeb.Meets qz.1 qz.2)).card : ℝ) := by
        exact_mod_cast hinj
    _ = ∑ q ∈ S.Q fwd i, ((WindowedWeb.metLines Ycal q \ Cv).card : ℝ) := hcount
    _ ≤ S.ν * y * S.rB fwd / 16 + S.w0 * y ^ 2 := hu1.trans hu2

/-- Proof of `thm:density`, lines 5043-5049. -/
theorem thm_density.forward_count (h_sb : Paper.Statements.thm_density.slot_bounds)
    (h_ret : Paper.Statements.thm_density.retained) (h_dc : Paper.Statements.eq_dens_cover)
    (h_db : Paper.Statements.thm_density.d_bound) : Paper.Statements.thm_density.forward_count := by
  intro V _ S hS ord hEnum i hi
  have hyp := hS.hyp
  have hi' := Finset.mem_Icc.1 hi
  obtain ⟨hνe, he2⟩ := h_sb S.w0 S.L S.δ S.ξ V S.D S.T S.C S.t hyp _ _ (hS.slots.2 i hi'.1 hi'.2)
  have hνe' : S.ν ≤ S.e (S.J i) := hνe
  have he2' : S.e (S.J i) < 2 * S.ν := he2
  have hν : 0 < S.ν := by linarith
  have hepos : 0 < S.e (S.J i) := lt_of_lt_of_le hν hνe'
  have hrh : (S.T.card : ℝ) * S.C.card ≠ 0 := by
    intro h
    unfold thm_density.Setup.e thm_density.e at hepos
    rw [h, div_zero] at hepos
    exact lt_irrefl _ hepos
  have hr : 0 < S.r := by
    unfold thm_density.Setup.r
    rcases eq_or_lt_of_le (Nat.cast_nonneg S.T.card : (0 : ℝ) ≤ S.T.card) with h | h
    · rw [← h, zero_mul] at hrh; exact absurd rfl hrh
    · exact h
  have hh : 0 < S.h := by
    unfold thm_density.Setup.h
    rcases eq_or_lt_of_le (Nat.cast_nonneg S.C.card : (0 : ℝ) ≤ S.C.card) with h | h
    · rw [← h, mul_zero] at hrh; exact absurd rfl hrh
    · exact h
  obtain ⟨hsub, hdiff, -, -⟩ := h_ret V S hS
  obtain ⟨hdb, -, -, -⟩ := h_db S.w0 S.L S.δ S.ξ V S.D S.T S.C S.t hyp
  have hdb' : (S.w0 : ℝ) * S.r + S.d ≤ S.ν * S.h / 8 := hdb
  have hPi : S.ν * S.r * S.h ≤ (hitPairs S.T S.C S.t (S.J i)).card := by
    rw [← e_mul (S.J i) hrh]
    have : S.ν * S.r * S.h ≤ S.e (S.J i) * S.r * S.h := by
      have := mul_le_mul_of_nonneg_right hνe' hr.le
      exact mul_le_mul_of_nonneg_right this hh.le
    exact this
  have hdc := h_dc V S hS true false S.T S.r ord i (fun x hx => hx) le_rfl hr hEnum hi
  simp only [cross_true, rB_true] at hdc
  have hdc' : ((hitPairs (S.T \ S.Rfwd ord i) S.Vr S.t (S.J i)).card : ℝ) ≤
      S.ν * S.r * S.h / 16 + S.w0 * S.r ^ 2 := hdc
  have hsplit : hitPairs S.T S.C S.t (S.J i) ⊆ (hitPairs (S.Rfwd ord i) S.Vr S.t (S.J i) ∪
      hitPairs (S.T \ S.Rfwd ord i) S.Vr S.t (S.J i)) ∪ (S.T ×ˢ (S.C \ S.Vr)) := by
    intro x hx
    have hx' := mem_hitPairs.1 hx
    obtain ⟨h1, h2, v, hv1, hv2, hv3⟩ := hx'
    by_cases hV : x.2 ∈ S.Vr
    · by_cases hR : x.1 ∈ S.Rfwd ord i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_hitPairs.2 ⟨hR, hV, v, hv1, hv2, hv3⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_hitPairs.2 ⟨Finset.mem_sdiff.2 ⟨h1, hR⟩, hV, v, hv1, hv2, hv3⟩))
    · exact Finset.mem_union_right _ (Finset.mem_product.2 ⟨h1, Finset.mem_sdiff.2 ⟨h2, hV⟩⟩)
  have hcard : ((hitPairs S.T S.C S.t (S.J i)).card : ℝ) ≤
      (hitPairs (S.Rfwd ord i) S.Vr S.t (S.J i)).card +
        (hitPairs (S.T \ S.Rfwd ord i) S.Vr S.t (S.J i)).card + S.r * (S.C \ S.Vr).card := by
    have := (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [Finset.card_product] at this
    unfold thm_density.Setup.r
    exact_mod_cast this
  have hrd : S.r * ((S.C \ S.Vr).card : ℝ) ≤ S.r * S.d := mul_le_mul_of_nonneg_left hdiff hr.le
  have h1 : S.ν * S.r * S.h - S.d * S.r - S.ν * S.r * S.h / 16 - S.w0 * S.r ^ 2 ≤
      ((hitPairs (S.Rfwd ord i) S.Vr S.t (S.J i)).card : ℝ) := by nlinarith
  have hrh0 : 0 ≤ S.ν * S.r * S.h := by positivity
  have h2 : 3 / 4 * S.ν * S.r * S.h ≤
      S.ν * S.r * S.h - S.d * S.r - S.ν * S.r * S.h / 16 - S.w0 * S.r ^ 2 := by
    have := mul_le_mul_of_nonneg_left hdb' hr.le
    nlinarith
  refine ⟨h1, h2, ?_⟩
  have hpos : (0 : ℝ) < (hitPairs (S.Rfwd ord i) S.Vr S.t (S.J i)).card := by
    have : 0 < 3 / 4 * S.ν * S.r * S.h := by positivity
    linarith
  have hne : (S.Rfwd ord i).Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
    exact ⟨x.1, (mem_hitPairs.1 hx).1⟩
  unfold thm_density.Setup.f
  have : (0 : ℝ) < (S.Rfwd ord i).card := by exact_mod_cast Finset.card_pos.2 hne
  positivity

end Paper.Proofs
