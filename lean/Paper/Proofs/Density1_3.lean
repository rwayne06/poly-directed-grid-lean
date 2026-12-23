import Paper.Statements.Density
import Paper.Statements.PrelimTextbook
import Paper.Lib.Density1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proofs of Section 6 (`sec:density`), part 3: weighted counts and the assembly of `thm:density`

The Cauchy-Schwarz step, the normalized incidences and the scores (lines 5051-5066), and
`thm:density` assembled from the steps of its proof.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Statements Paper.Lib.Density1

/-- Proof of `thm:density`, lines 5051-5056. -/
theorem thm_density.cauchy_schwarz (h_fc : Paper.Statements.thm_density.forward_count)
    (h_cs : Paper.Statements.sec_prelim_textbook.cauchy_schwarz)
    (h_ke : Paper.Statements.sec_density.K_eps_nu) :
    Paper.Statements.thm_density.cauchy_schwarz := by
  intro V _ S hS ord hEnum hsum
  have hyp := hS.hyp
  obtain ⟨hKε, hKν⟩ := h_ke S.w0 S.L S.δ hyp.hw0 hyp.hL hyp.hδ
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast hyp.hL
  have hKn : (S.Kn : ℝ) = densK S.w0 S.L S.δ := hS.hK
  have hKpos : 0 < (S.Kn : ℝ) := by
    rcases eq_or_lt_of_le (Nat.cast_nonneg S.Kn : (0 : ℝ) ≤ S.Kn) with h | h
    · exfalso
      rw [hKn] at h
      rw [← h, zero_mul] at hKε
      have : (0 : ℝ) < 2 ^ 9 * (S.L : ℝ) ^ 2 := by positivity
      linarith
    · exact h
  have hKn1 : 1 ≤ S.Kn := by exact_mod_cast hKpos
  have hε : 0 < densEps S.w0 S.L S.δ := by
    have : 0 < densK S.w0 S.L S.δ * densEps S.w0 S.L S.δ := by rw [hKε]; positivity
    rw [← hKn] at this
    exact pos_of_mul_pos_right this hKpos.le
  have hν : 0 < S.ν := by
    have : 0 < densK S.w0 S.L S.δ * densNu S.w0 S.L S.δ := by rw [hKν]; exact hε
    rw [← hKn] at this
    exact pos_of_mul_pos_right this hKpos.le
  have hf : ∀ i ∈ Finset.Icc 1 S.Kn, 0 < S.f (S.Rfwd ord) i := fun i hi =>
    (h_fc V S hS ord hEnum i hi).2.2
  have hsumpos : 0 < ∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i :=
    Finset.sum_pos hf ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hKn1⟩⟩
  -- the Cauchy-Schwarz inequality with `a_i = √f_i` and `b_i = 1/√f_i`
  have hcs := h_cs ℕ (Finset.Icc 1 S.Kn) (fun i => Real.sqrt (S.f (S.Rfwd ord) i))
    (fun i => 1 / Real.sqrt (S.f (S.Rfwd ord) i))
  have e1 : ∑ i ∈ Finset.Icc 1 S.Kn,
      Real.sqrt (S.f (S.Rfwd ord) i) * (1 / Real.sqrt (S.f (S.Rfwd ord) i)) = S.Kn := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
    · simp
    · intro i hi
      have := Real.sqrt_pos.2 (hf i hi)
      field_simp
  have e2 : ∑ i ∈ Finset.Icc 1 S.Kn, Real.sqrt (S.f (S.Rfwd ord) i) ^ 2 =
      ∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i :=
    Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hf i hi).le)
  have e3 : ∑ i ∈ Finset.Icc 1 S.Kn, (1 / Real.sqrt (S.f (S.Rfwd ord) i)) ^ 2 = S.Φ (S.Rfwd ord) := by
    unfold thm_density.Setup.Φ
    apply Finset.sum_congr rfl
    intro i hi
    rw [div_pow, Real.sq_sqrt (hf i hi).le, one_pow]
  rw [e1, e2, e3] at hcs
  have hνK : S.ν * (S.Kn : ℝ) ^ 2 = 2 ^ 9 * (S.L : ℝ) ^ 2 := by
    rw [hKn, ← hKε]
    unfold thm_density.Setup.ν
    calc densNu S.w0 S.L S.δ * densK S.w0 S.L S.δ ^ 2
        = (densK S.w0 S.L S.δ * densNu S.w0 S.L S.δ) * densK S.w0 S.L S.δ := by ring
      _ = densK S.w0 S.L S.δ * densEps S.w0 S.L S.δ := by rw [hKν]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hsumpos]
    nlinarith
  · rw [hνK, lt_div_iff₀ hsumpos]
    nlinarith
  · linarith

/-- Proof of `thm:density`, lines 5057-5062. Tacit use of `thm_density.retained` (`𝓥' ⊆ 𝓥`: the pairs
of `Π(J_i)` in `R_i × 𝓥'` are pairs of rows and columns). -/
theorem thm_density.alpha (h_fc : Paper.Statements.thm_density.forward_count)
    (h_ret : Paper.Statements.thm_density.retained) :
    Paper.Statements.thm_density.alpha := by
  intro V _ S hS ord hEnum
  refine ⟨fun i _ p => ⟨?_, ?_⟩, ?_⟩
  · unfold thm_density.Setup.alpha; positivity
  · unfold thm_density.Setup.alpha
    exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)
  · -- the covered rows are rows
    have hRT : ∀ i, S.Rfwd ord i ⊆ S.T := by
      intro i
      unfold thm_density.Setup.Rfwd thm_density.Setup.cover
      apply greedyCover_fst_subset
      intro q _ a ha
      unfold WindowedWeb.pruned WindowedWeb.metLines at ha
      exact (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).1
    have hsubV := Vr_subset h_ret hS
    have hslot : ∀ i ∈ Finset.Icc 1 S.Kn, 3 / 4 * S.ν * S.h / S.f (S.Rfwd ord) i ≤
        ∑ p ∈ S.Vr, S.alpha (S.Rfwd ord) i p := by
      intro i hi
      obtain ⟨h1, h2, hf⟩ := h_fc V S hS ord hEnum i hi
      have hcount : 3 / 4 * S.ν * S.r * S.h ≤
          ((hitPairs (S.Rfwd ord i) S.Vr S.t (S.J i)).card : ℝ) := h2.trans h1
      have hr0 : 0 ≤ S.r := by unfold thm_density.Setup.r; positivity
      have hR0 : (0 : ℝ) ≤ (S.Rfwd ord i).card := Nat.cast_nonneg _
      have hr : 0 < S.r := by
        rcases eq_or_lt_of_le hr0 with h | h
        · unfold thm_density.Setup.f at hf; rw [← h, div_zero] at hf; exact absurd hf (lt_irrefl 0)
        · exact h
      have hR : (0 : ℝ) < (S.Rfwd ord i).card := by
        rcases eq_or_lt_of_le hR0 with h | h
        · unfold thm_density.Setup.f at hf; rw [← h, zero_div] at hf; exact absurd hf (lt_irrefl 0)
        · exact h
      -- `∑_p α_i(p) = |Π(J_i) ∩ (R_i × 𝓥')| / |R_i|`
      have hsum : ∑ p ∈ S.Vr, S.alpha (S.Rfwd ord) i p =
          ((hitPairs (S.Rfwd ord i) S.Vr S.t (S.J i)).card : ℝ) / (S.Rfwd ord i).card := by
        unfold thm_density.Setup.alpha
        rw [← Finset.sum_div]
        congr 1
        have hc := card_filter_product S.Vr (S.Rfwd ord i)
          (fun p R' => (R', p) ∈ hitPairs S.T S.C S.t (S.J i))
        have himg : (S.Vr ×ˢ S.Rfwd ord i).filter
            (fun pq => (pq.2, pq.1) ∈ hitPairs S.T S.C S.t (S.J i)) =
            (hitPairs (S.Rfwd ord i) S.Vr S.t (S.J i)).image Prod.swap := by
          ext ⟨p, R'⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists,
            Prod.swap_prod_mk, Prod.mk.injEq, mem_hitPairs]
          constructor
          · rintro ⟨⟨hp, hR'⟩, -, -, v, hv1, hv2, hv3⟩
            exact ⟨R', p, ⟨hR', hp, v, hv1, hv2, hv3⟩, rfl, rfl⟩
          · rintro ⟨R'', p', ⟨hR', hp, v, hv1, hv2, hv3⟩, rfl, rfl⟩
            exact ⟨⟨hp, hR'⟩, hRT i hR', hsubV hp, v, hv1, hv2, hv3⟩
        rw [himg, Finset.card_image_of_injective _ Prod.swap_injective] at hc
        exact_mod_cast hc.symm
      rw [hsum, le_div_iff₀ hR]
      unfold thm_density.Setup.f
      rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hR]
      nlinarith
    calc 3 / 4 * S.ν * S.h * S.Φ (S.Rfwd ord)
        = ∑ i ∈ Finset.Icc 1 S.Kn, 3 / 4 * S.ν * S.h / S.f (S.Rfwd ord) i := by
          unfold thm_density.Setup.Φ
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ ≤ ∑ i ∈ Finset.Icc 1 S.Kn, ∑ p ∈ S.Vr, S.alpha (S.Rfwd ord) i p := Finset.sum_le_sum hslot
      _ = ∑ p ∈ S.Vr, ∑ i ∈ Finset.Icc 1 S.Kn, S.alpha (S.Rfwd ord) i p := Finset.sum_comm

/-- Proof of `thm:density`, lines 5064-5066. -/
theorem thm_density.score_sum (h_al : Paper.Statements.thm_density.alpha)
    (h_br : Paper.Statements.thm_density.breaks) : Paper.Statements.thm_density.score_sum := by
  intro V _ S hS ord hEnum
  obtain ⟨hα, -⟩ := h_al V S hS ord hEnum
  obtain ⟨hb1, hb2, hb3⟩ := h_br V S hS false
  simp only [lines_false, rA_false] at hb1 hb2 hb3
  have hbrk : (∑ x ∈ S.Vr, ((S.brk false x).card : ℝ)) ≤ S.h / 80 := by
    have := hb1.trans (hb2.le.trans hb3)
    push_cast at this
    exact this
  -- the sum over all ranges, line by line
  have hsplit : ∑ xΛ ∈ S.allRanges false, S.score (S.Rfwd ord) xΛ =
      ∑ x ∈ S.Vr, ∑ Λ ∈ S.rangesOf false x, S.score (S.Rfwd ord) (x, Λ) := by
    unfold thm_density.Setup.allRanges
    rw [lines_false, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_image]
      intro Λ _ Λ' _ h
      exact (Prod.mk.inj h).2
    · intro x _ x' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha ha'
      obtain ⟨Λ, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨Λ', -, h⟩ := Finset.mem_image.1 ha'
      exact hne (Prod.mk.inj h).1.symm
  have hline : ∀ x ∈ S.Vr, ∑ i ∈ Finset.Icc 1 S.Kn, S.alpha (S.Rfwd ord) i x -
      ((S.brk false x).card : ℝ) ≤ ∑ Λ ∈ S.rangesOf false x, S.score (S.Rfwd ord) (x, Λ) := by
    intro x _
    -- the ranges of `x` partition its non-break slots
    have hpart : (S.rangesOf false x).biUnion (fun Λ => Finset.Icc Λ.1 Λ.2) =
        Finset.Icc 1 S.Kn \ S.brk false x := by
      ext i
      rw [Finset.mem_biUnion, Finset.mem_sdiff]
      constructor
      · rintro ⟨Λ, hΛ, hi⟩
        obtain ⟨a1, a2, a3, a4, -, -⟩ := mem_runRanges.1 hΛ
        have := Finset.mem_Icc.1 hi
        exact ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, a4 i hi⟩
      · rintro ⟨hi, hib⟩
        exact exists_runRanges hi hib
    have hdisj : ((S.rangesOf false x : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
        (fun Λ => Finset.Icc Λ.1 Λ.2) := by
      intro Λ hΛ Λ' hΛ' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi hi'
      exact hne (runRanges_eq_of_mem hΛ hΛ' hi hi')
    have e1 : ∑ Λ ∈ S.rangesOf false x, S.score (S.Rfwd ord) (x, Λ) =
        ∑ i ∈ Finset.Icc 1 S.Kn \ S.brk false x, S.alpha (S.Rfwd ord) i x := by
      rw [← hpart, Finset.sum_biUnion hdisj]
      rfl
    have e2 : ∑ i ∈ Finset.Icc 1 S.Kn, S.alpha (S.Rfwd ord) i x =
        ∑ i ∈ Finset.Icc 1 S.Kn \ S.brk false x, S.alpha (S.Rfwd ord) i x +
          ∑ i ∈ Finset.Icc 1 S.Kn ∩ S.brk false x, S.alpha (S.Rfwd ord) i x := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
    have e3 : ∑ i ∈ Finset.Icc 1 S.Kn ∩ S.brk false x, S.alpha (S.Rfwd ord) i x ≤
        ((S.brk false x).card : ℝ) := by
      calc ∑ i ∈ Finset.Icc 1 S.Kn ∩ S.brk false x, S.alpha (S.Rfwd ord) i x
          ≤ ∑ i ∈ Finset.Icc 1 S.Kn ∩ S.brk false x, (1 : ℝ) :=
            Finset.sum_le_sum (fun i hi => (hα i (Finset.mem_inter.1 hi).1 x).2)
        _ = ((Finset.Icc 1 S.Kn ∩ S.brk false x).card : ℝ) := by simp
        _ ≤ ((S.brk false x).card : ℝ) := by
            exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    rw [e1]
    linarith
  calc ∑ p ∈ S.Vr, ∑ i ∈ Finset.Icc 1 S.Kn, S.alpha (S.Rfwd ord) i p - S.h / 80
      ≤ ∑ p ∈ S.Vr, ∑ i ∈ Finset.Icc 1 S.Kn, S.alpha (S.Rfwd ord) i p -
          ∑ x ∈ S.Vr, ((S.brk false x).card : ℝ) := by linarith
    _ = ∑ x ∈ S.Vr, (∑ i ∈ Finset.Icc 1 S.Kn, S.alpha (S.Rfwd ord) i x -
          ((S.brk false x).card : ℝ)) := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ x ∈ S.Vr, ∑ Λ ∈ S.rangesOf false x, S.score (S.Rfwd ord) (x, Λ) :=
        Finset.sum_le_sum hline
    _ = ∑ xΛ ∈ S.allRanges false, S.score (S.Rfwd ord) xΛ := hsplit.symm


/-- `thm:density` (lines 4910-4925), assembled from the steps of its proof (lines 4945-5139): the
slots and the exceptional sets give the data of the proof (`Setup.Valid`); if the forward covering
has `∑ f_i ≥ 5L`, it is used; otherwise `h₁` ranges of largest score are chosen (there are at least
`h₁` ranges) and the second covering is used; in both cases `Σ ≥ 5L`, and the path of well-linked
sets of `lem:levels`/`lem:seqpath` in the web of pieces satisfies (D1)-(D3), so (O3) applies. -/
theorem thm_density (h_pp : Paper.Statements.sec_density.params_pos_int)
    (h_se : Paper.Statements.thm_density.slots_exist)
    (h_rc : Paper.Statements.thm_density.range_count)
    (h_sg : Paper.Statements.thm_density.sigma_ge)
    (h_path : Paper.Statements.thm_density.path)
    (h_pw : Paper.Statements.thm_density.pieces_web)
    (h_D1 : Paper.Statements.thm_density.D1) (h_D2 : Paper.Statements.thm_density.D2)
    (h_D3 : Paper.Statements.thm_density.D3) (h_O3 : Paper.Statements.thm_density.O3) :
    Paper.Statements.thm_density := by
  intro w0 L δ ξ hw0 hL hδ hξ V _ D T C t hT hC hG1 hG2 hG3 hG4 hG5
  classical
  have hyp : DensityHyp w0 L δ ξ D T C t := ⟨hw0, hL, hδ, hξ, hT, hC, hG1, hG2, hG3, hG4, hG5⟩
  obtain ⟨⟨nK, -, hK⟩, -, ⟨nh, -, hh1⟩, -⟩ := h_pp w0 L δ hw0 hL hδ
  obtain ⟨τ, hτ⟩ := h_se w0 L δ ξ V D T C t hyp nK hK.symm
  -- the exceptional sets of (G3)
  have hX : ∃ X : ℤ → Finset V, thm_density.G3With t ξ C X := by
    rcases hG3 with h | h
    · exact ⟨fun _ => ∅, Or.inl h⟩
    · choose X hX using h
      exact ⟨X, Or.inr hX⟩
  obtain ⟨X, hXw⟩ := hX
  let S : thm_density.Setup V := ⟨w0, L, δ, ξ, D, T, C, t, nK, τ, X⟩
  have hS : S.Valid := ⟨hyp, hK.symm, hτ, hXw⟩
  -- an order of examination of the crossers of every window
  have hEnum : ∀ fwd pc, ∃ ord, S.IsEnum fwd pc ord := fun fwd pc =>
    ⟨fun i => ((S.webOf fwd pc).Q (S.order fwd i)).toList,
      fun i _ => ⟨Finset.nodup_toList _, Finset.toList_toFinset _⟩⟩
  obtain ⟨ord, hord⟩ := hEnum true false
  have hsg := h_sg V S hS ord hord
  -- a covering with `Σ ≥ 5L` gives the path
  have finish : ∀ (fwd : Bool) (Ycal : Finset (List V)) (y : ℝ) (ord' : ℕ → List (List V)),
      S.IsCovering fwd Ycal y ord' → 5 * (S.L : ℝ) ≤ S.covSum fwd Ycal y ord' →
      HasEnteredEither (linkGraph (T ∪ C)) w0 (L - 2) T C := by
    intro fwd Ycal y ord' hcov hsig
    obtain ⟨s, U, hset, hwl⟩ := h_path V S hS fwd Ycal y ord' hcov hsig
    have hem : IsEnteredMissed (S.seqPath fwd s U) S.w0 1 (S.L - 1) (S.lines fwd) (S.cross fwd) :=
      ⟨(h_D1 V S hS fwd _ s U hset).1, h_D2 V S hS fwd _ s U hset, h_D3 V S hS fwd _ s U hset⟩
    exact h_O3 V S hS fwd _ _ (h_pw V S hS fwd).2.2.2.2 hwl hem
  by_cases hcase : 5 * (S.L : ℝ) ≤ ∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i
  · exact finish true S.T S.r ord (Or.inl ⟨rfl, rfl, rfl, hord⟩) (hsg.1 hcase).2
  · have hcase' := not_le.1 hcase
    -- there are at least `h₁` ranges in the second orientation; choose `h₁` of largest score
    obtain ⟨-, -, hr3, hr4, hr5⟩ := h_rc V S hS
    have hh1' : S.h1 = nh := hh1
    have hle : nh ≤ (S.allRanges false).card := by
      have : (nh : ℝ) ≤ (S.allRanges false).card := by linarith
      exact_mod_cast this
    obtain ⟨chosen, hcsub, hccard, hcmax⟩ :=
      exists_top (S.allRanges false) (S.score (S.Rfwd ord)) nh hle
    have hcard : (chosen.card : ℝ) = S.h1 := by rw [hccard, hh1']
    have hch : S.IsChosen (S.Rfwd ord) chosen := ⟨hcsub, hcard, hcmax⟩
    obtain ⟨ord2, hord2⟩ := hEnum false true
    exact finish false (S.chosenPieces chosen) S.h1 ord2
      (Or.inr ⟨rfl, rfl, ⟨chosen, hcsub, hcard, rfl⟩, hord2⟩) ((hsg.2 hcase' chosen hch ord2 hord2).2)

end Paper.Proofs
