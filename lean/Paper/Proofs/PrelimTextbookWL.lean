import Paper.Statements.PrelimTextbook
import Paper.Statements.PrelimDigraphs
import Paper.Cited.Textbook
import Paper.Lib.Walks
import Paper.Lib.PrelimTextbookWL
import Paper.Lib.PrelimDigraphs
import Mathlib.Combinatorics.Pigeonhole

/-!
# Proofs of the claims of Section 3.2 (`sec:prelim-textbook`)

The paper states these textbook results without proof, each with a reference. Where a source
statement is available in `Paper.Cited`, the proof derives the paper's form from it, as the paper's
remarks do (`prop:grv`, `obs:greedy`) or as the citation indicates; the elementary facts of lines
3439-3444 without a source statement in `Paper.Cited` are proved from Mathlib.
-/

namespace Paper.Proofs

open Paper.Defs MeasureTheory ProbabilityTheory Matrix Paper.Lib.PrelimTextbookWL


theorem sec_prelim_textbook.union_bound : Paper.Statements.sec_prelim_textbook.union_bound := by
  intro Ω _ μ _ ι s E
  exact measure_biUnion_finset_le s E

theorem sec_prelim_textbook.union_bound_card :
    Paper.Statements.sec_prelim_textbook.union_bound_card := by
  intro α ι _ s A
  exact Finset.card_biUnion_le

theorem sec_prelim_textbook.linearity_expectation :
    Paper.Statements.sec_prelim_textbook.linearity_expectation := by
  intro Ω _ μ _ ι s X hX
  exact integral_finsetSum s hX

theorem sec_prelim_textbook.cauchy_schwarz : Paper.Statements.sec_prelim_textbook.cauchy_schwarz := by
  intro ι s a b
  exact Finset.sum_mul_sq_le_sq_mul_sq s a b

theorem sec_prelim_textbook.binomial : Paper.Statements.sec_prelim_textbook.binomial := by
  intro x y n
  rw [add_pow]
  refine Finset.sum_congr rfl (fun k _ => by ring)

theorem sec_prelim_textbook.total_probability :
    Paper.Statements.sec_prelim_textbook.total_probability := by
  intro Ω _ μ _ ι s E B hE hB hdisj hcover
  classical
  have h1 : μ B = ∑ i ∈ s, μ (B ∩ E i) := by
    have hB' : B = ⋃ i ∈ s, (B ∩ E i) := by
      rw [← Set.inter_iUnion₂, hcover, Set.inter_univ]
    conv_lhs => rw [hB']
    refine measure_biUnion_finset ?_ (fun i hi => hB.inter (hE i hi))
    intro i hi j hj hij
    exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right (hdisj i hi j hj hij)
  refine ⟨h1, ?_⟩
  rw [h1]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [cond_mul_eq_inter (hE i hi), Set.inter_comm]

theorem prop_lll (h : Paper.Cited.AlonSpencer08_cor_5_1_2) : Paper.Statements.prop_lll := by
  intro m d p _ _ _ Ω _ μ _ E hmeas hE he
  exact h Ω μ m d p E hmeas (fun i hi => (hE i hi).2) (fun i hi => (hE i hi).1) he

theorem prop_pym (h : Paper.Cited.Schrijver03_cor_9_12a) : Paper.Statements.prop_pym := by
  intro V _ F X₁ Y₁ X₂ Y₂ h1 h2 h3 h4 hc1 hc2 hR1 hR2
  obtain ⟨X, Y, hX1, hX2, hY1, hY2, hXY, R, hR, hRc⟩ :=
    h V F X₁ Y₁ X₂ Y₂ h1 h2 h3 h4 ⟨hc1, hR1⟩ ⟨hc2, hR2⟩
  exact ⟨X, Y, hX1, hX2, hY1, hY2, hXY, R, hR, hRc⟩


/-- Remark after `prop:grv` (lines 3424-3425): a path with more than `L` vertices would have an initial
segment with `L + 1` vertices, which is a path. Tacit use of `sec_prelim_digraphs.subpath_wd`: that
initial segment is a subpath `Q[st(Q), v]` of the path `Q`, hence a path. -/
theorem prop_grv.step_bound (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.prop_grv.step_bound := by
  intro V _ H L _ hno Q hQ
  by_contra hlt
  push Not at hlt
  apply hno
  refine ⟨Q.take (L + 1), Paper.Lib.PrelimDigraphs.isPath_take hsw hQ (by omega), ?_⟩
  rw [List.length_take]
  omega

/-- `prop:grv` from the cited form and the step of the remark. Tacit use of
`sec_prelim_digraphs.trivial_path`: a single vertex is a path, so a non-empty `H` has a path and the
longest path of the remark exists. -/
theorem prop_grv (hBJG : Paper.Cited.BangJensenG02_thm_8_4_1)
    (hstep : Paper.Statements.prop_grv.step_bound)
    (htriv : Paper.Statements.sec_prelim_digraphs.trivial_path) : Paper.Statements.prop_grv := by
  intro V _ H L hL hno
  classical
  by_cases hne : H.verts.Nonempty
  · have hbound := hstep V H L hL hno
    obtain ⟨v, hv⟩ := hne
    let P : ℕ → Prop := fun n => ∃ Q, IsPath H Q ∧ Q.length = n
    have hP1 : P 1 := ⟨[v], Paper.Lib.isPath_singleton htriv hv, rfl⟩
    set n := Nat.findGreatest P L with hn
    have hPn : P n := Nat.findGreatest_spec hL hP1
    have hn1 : 1 ≤ n := Nat.le_findGreatest hL hP1
    have hnL : n ≤ L := Nat.findGreatest_le L
    have hmax : ∀ Q, IsPath H Q → Q.length ≤ n := fun Q hQ =>
      Nat.le_findGreatest (hbound Q hQ) ⟨Q, hQ, rfl⟩
    obtain ⟨Q₀, hQ₀, hQ₀l⟩ := hPn
    have hχ := hBJG V H ⟨v, hv⟩ (n - 1) ⟨Q₀, hQ₀, by omega⟩ (fun Q hQ => by
      have := hmax Q hQ; omega)
    have hcol : (underlying H).Colorable (n - 1 + 1) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.1 hχ
    obtain ⟨C⟩ := hcol
    refine ⟨fun u => if hu : u ∈ H.verts then ((C ⟨u, hu⟩ : Fin (n - 1 + 1)) : ℕ) + 1 else 1,
      ?_, ?_⟩
    · intro u hu
      simp only [hu, dite_true, Finset.mem_Icc]
      have := (C ⟨u, hu⟩).isLt
      omega
    · intro e he
      have h1 := (H.arcs_sub e he).1
      have h2 := (H.arcs_sub e he).2
      simp only [h1, h2, dite_true]
      intro heq
      have hadj : (underlying H).Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ := by
        rw [underlying, SimpleGraph.fromRel_adj]
        refine ⟨fun h => H.loopless e he (congrArg Subtype.val h), Or.inl he⟩
      exact C.valid hadj (Fin.ext (by omega))
  · refine ⟨fun _ => 1, fun u hu => absurd ⟨u, hu⟩ hne, fun e he => ?_⟩
    exact absurd ⟨e.1, (H.arcs_sub e he).1⟩ hne

theorem sec_prelim_textbook.topological_order (h : Paper.Cited.BangJensenG02_prop_1_4_3) :
    Paper.Statements.sec_prelim_textbook.topological_order := by
  intro V _ D hac
  by_cases hne : D.verts.Nonempty
  · obtain ⟨xs, -, hset, hord⟩ := h V D hne hac
    have hmem : ∀ v ∈ D.verts, v ∈ xs := fun v hv => by rw [← List.mem_toFinset, hset]; exact hv
    refine ⟨fun v => xs.idxOf v, ?_, ?_⟩
    · intro u hu v _ huv
      exact (List.idxOf_inj (hmem u hu)).1 huv
    · intro e he
      have h1 := List.idxOf_lt_length_of_mem (hmem e.1 (D.arcs_sub e he).1)
      have h2 := List.idxOf_lt_length_of_mem (hmem e.2 (D.arcs_sub e he).2)
      apply hord _ _ h1 h2
      rw [List.getElem_idxOf, List.getElem_idxOf]
      exact he
  · refine ⟨fun _ => 0, fun u hu => absurd ⟨u, hu⟩ hne, fun e he => ?_⟩
    exact absurd ⟨e.1, (D.arcs_sub e he).1⟩ hne

theorem sec_prelim_textbook.strong_component_order (h : Paper.Cited.BangJensenG02_sec_1_5)
    (hwalk : Paper.Statements.sec_prelim_digraphs.reach_iff_walk)
    (hself : Paper.Statements.sec_prelim_digraphs.reach_self) :
    Paper.Statements.sec_prelim_textbook.strong_component_order := by
  intro V _ D
  have hstrong : ∀ F : Digraph V, IsStrongBJG F ↔ IsStronglyConnected F := by
    intro F
    constructor
    · rintro ⟨hne, hall⟩
      refine ⟨hne, fun u hu v hv => ?_⟩
      by_cases huv : u = v
      · subst huv; exact hself V F u hu
      · exact (hwalk V F u v).2 (hall u hu v hv huv)
    · rintro ⟨hne, hall⟩
      exact ⟨hne, fun x hx y hy _ => (hwalk V F x y).1 (hall x hx y hy)⟩
  have hcomp : ∀ X, IsStrongComponentBJG D X ↔ IsStrongComponent D X := by
    intro X
    simp only [IsStrongComponentBJG, IsStrongComponent, hstrong]
  by_cases hne : D.verts.Nonempty
  · obtain ⟨Ds, hnd, hDs, hord⟩ := h V D hne
    refine ⟨Ds, hnd, fun X => (hDs X).trans (hcomp X), ?_⟩
    intro i j hi hj hij e he h1 h2
    exact hord j i hj hi (Ne.symm hij) ⟨e, he, h1, h2⟩
  · refine ⟨[], List.nodup_nil, fun X => ?_, fun i j hi => absurd hi (Nat.not_lt_zero _)⟩
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨hX, ⟨⟨v, hv⟩, -⟩, -⟩
    exact hne ⟨v, (Finset.mem_inter.1 hv).1⟩

theorem obs_greedy.step_indep : Paper.Statements.obs_greedy.step_indep := by
  intro W _ Γ k hk hcol
  classical
  obtain ⟨C⟩ := hcol
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset (Fin k))) (f := fun v => C v)
    (b := (Fintype.card W : ℝ) / k) (fun _ _ => Finset.mem_univ _) (Finset.univ_nonempty_iff.2
      ⟨⟨0, by omega⟩⟩) (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.card_univ]
        rw [mul_div_cancel₀ _ hkpos.ne'])
  refine ⟨Finset.univ.filter (fun v => C v = y), ?_, hy⟩
  intro a ha b hb hab hadj
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
  exact C.valid hadj (ha.trans hb.symm)

theorem obs_greedy (hD : Paper.Cited.Diestel17_prop_5_2_2)
    (hstep : Paper.Statements.obs_greedy.step_indep) : Paper.Statements.obs_greedy := by
  intro W _ Γ d hdeg
  classical
  have hcol : Γ.Colorable (d + 1) := by
    by_cases hW : Nonempty W
    · let P : ℕ → Prop := fun k =>
        ∀ S : Γ.Subgraph, S.verts.Nonempty → ∃ v ∈ S.verts, (S.neighborSet v).ncard ≤ k
      have hP : ∃ k, P k := ⟨d, hdeg⟩
      have hk : P (Nat.find hP) := Nat.find_spec hP
      have hkd : Nat.find hP ≤ d := Nat.find_min' hP hdeg
      have hwit : ∃ H : Γ.Subgraph, H.verts.Nonempty ∧
          (∃ v ∈ H.verts, (H.neighborSet v).ncard = Nat.find hP) ∧
          ∀ v ∈ H.verts, Nat.find hP ≤ (H.neighborSet v).ncard := by
        rcases Nat.eq_zero_or_pos (Nat.find hP) with h0 | hpos
        · obtain ⟨v⟩ := hW
          refine ⟨Γ.singletonSubgraph v, ⟨v, by simp⟩, ⟨v, by simp, ?_⟩, fun _ _ => by omega⟩
          rw [h0, Set.ncard_eq_zero]
          ext u
          simp [SimpleGraph.Subgraph.neighborSet]
        · have hnot : ¬ P (Nat.find hP - 1) := Nat.find_min hP (by omega)
          simp only [P, not_forall, not_exists, not_and, not_le] at hnot
          obtain ⟨S, hS, hall⟩ := hnot
          obtain ⟨v, hv, hvle⟩ := hk S hS
          refine ⟨S, hS, ⟨v, hv, le_antisymm hvle (by have := hall v hv; omega)⟩,
            fun u hu => by have := hall u hu; omega⟩
      have := hD W Γ (Nat.find hP) hwit hk
      exact (SimpleGraph.chromaticNumber_le_iff_colorable.1 this).mono (by omega)
    · rw [not_nonempty_iff] at hW
      exact SimpleGraph.Colorable.of_isEmpty _
  obtain ⟨I, hI, hcard⟩ := hstep W Γ (d + 1) (by omega) hcol
  refine ⟨hcol, I, hI, ?_⟩
  push_cast at hcard
  exact hcard


theorem sec_prelim_textbook.adjacent_transpositions.inv_le :
    Paper.Statements.sec_prelim_textbook.adjacent_transpositions.inv_le := by
  intro n _ π
  refine le_trans ?_ (card_lt_pairs_le n)
  rw [inversions_eq_card, invSet]
  refine Finset.card_le_card (fun p hp => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hp.1

theorem sec_prelim_textbook.adjacent_transpositions.length_eq_inv :
    Paper.Statements.sec_prelim_textbook.adjacent_transpositions.length_eq_inv := by
  intro n _ π
  constructor
  · -- existence, by induction on the number of inversions
    suffices h : ∀ k, ∀ π : Equiv.Perm (Fin n), inversions π = k →
        ∃ l : List (Equiv.Perm (Fin n)), (∀ σ ∈ l, IsAdjTransp σ) ∧ l.prod = π ∧
          l.length = inversions π from h _ π rfl
    intro k
    induction k with
    | zero =>
      intro π hπ
      refine ⟨[], by simp, ?_, by simp [hπ]⟩
      rw [List.prod_nil, eq_one_of_strictMono π (strictMono_of_inversions_eq_zero π hπ)]
    | succ k ih =>
      intro π hπ
      obtain ⟨i, j, hij, hlt⟩ := exists_descent π (by omega)
      have hdec := inversions_mul_swap_of_lt π hij hlt
      obtain ⟨l, hl, hprod, hlen⟩ := ih (π * Equiv.swap i j) (by omega)
      refine ⟨l ++ [Equiv.swap i j], ?_, ?_, ?_⟩
      · intro σ hσ
        rcases List.mem_append.1 hσ with h | h
        · exact hl σ h
        · rw [List.mem_singleton.1 h]; exact ⟨i, j, hij, rfl⟩
      · rw [List.prod_append, hprod, List.prod_singleton, mul_assoc, Equiv.swap_mul_self, mul_one]
      · rw [List.length_append, hlen, List.length_singleton]
        omega
  · -- lower bound, by induction on the list (from the right)
    intro l hl hprod
    subst hprod
    induction l using List.reverseRecOn with
    | nil => simp [inversions_one]
    | append_singleton l σ ih =>
      have hl' : ∀ τ ∈ l, IsAdjTransp τ := fun τ hτ => hl τ (List.mem_append_left _ hτ)
      obtain ⟨i, j, hij, rfl⟩ := hl σ (List.mem_append_right _ (List.mem_singleton_self _))
      rw [List.prod_append, List.prod_singleton, List.length_append, List.length_singleton]
      exact le_trans (inversions_mul_swap_le _ hij) (by have := ih hl'; omega)

theorem sec_prelim_textbook.adjacent_transpositions
    (hlen : Paper.Statements.sec_prelim_textbook.adjacent_transpositions.length_eq_inv)
    (hle : Paper.Statements.sec_prelim_textbook.adjacent_transpositions.inv_le) :
    Paper.Statements.sec_prelim_textbook.adjacent_transpositions := by
  intro n hn π
  obtain ⟨l, hl, hprod, hlength⟩ := (hlen n hn π).1
  exact ⟨l, hl, hlength ▸ hle n hn π, hprod⟩

theorem sec_prelim_textbook.independence_principle :
    Paper.Statements.sec_prelim_textbook.independence_principle := by
  intro Ω _ μ _ κ β _ X ι K A hX hmeas hdisj hA
  classical
  have hind : iIndep (fun k => MeasurableSpace.comap (X k) inferInstance) μ := hX.iIndep
  have hle : ∀ k, MeasurableSpace.comap (X k) inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    fun k => (hmeas k).comap_le
  rw [iIndepSet_iff_iIndep, iIndep_iff]
  intro s
  induction s using Finset.induction_on with
  | empty => intro f _; simp
  | insert j t hj ih =>
    intro f hf
    have hfj : MeasurableSet[⨆ k ∈ K j, MeasurableSpace.comap (X k) inferInstance] (f j) :=
      MeasurableSpace.generateFrom_le (fun u hu => by rw [Set.mem_singleton_iff.1 hu]; exact hA j)
        _ (hf j (Finset.mem_insert_self j t))
    have hft : MeasurableSet[⨆ k ∈ ⋃ i ∈ t, K i, MeasurableSpace.comap (X k) inferInstance]
        (⋂ i ∈ t, f i) := by
      refine Finset.measurableSet_biInter t (fun i hi => ?_)
      have hfi : MeasurableSet[⨆ k ∈ K i, MeasurableSpace.comap (X k) inferInstance] (f i) :=
        MeasurableSpace.generateFrom_le
          (fun u hu => by rw [Set.mem_singleton_iff.1 hu]; exact hA i) _
          (hf i (Finset.mem_insert_of_mem hi))
      have hmono : (⨆ k ∈ K i, MeasurableSpace.comap (X k) inferInstance) ≤
          ⨆ k ∈ ⋃ i ∈ t, K i, MeasurableSpace.comap (X k) inferInstance :=
        biSup_mono (fun k hk => Set.mem_biUnion (Finset.mem_coe.2 hi) hk)
      exact hmono _ hfi
    have hdisj' : Disjoint (K j) (⋃ i ∈ t, K i) := by
      rw [Set.disjoint_iUnion_right]
      intro i
      rw [Set.disjoint_iUnion_right]
      intro hi
      exact hdisj (fun h => hj (h ▸ hi))
    have hindep := indep_iSup_of_disjoint hle hind hdisj'
    rw [Finset.set_biInter_insert, Finset.prod_insert hj,
      (Indep_iff _ _ μ).1 hindep _ _ hfj hft, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]


theorem prop_lp (hBV : Paper.Cited.BoydVandenberghe04_sec_5_2_3) : Paper.Statements.prop_lp := by
  intro n m₁ m₂ _ _ _ c b h M N xs hopt
  obtain ⟨⟨hMx, hNx, hx0⟩, hmin⟩ := hopt
  -- the constraint matrix `F = [N; -I]` and the vector `e = [h; 0]`
  let F : Matrix (Fin (m₂ + n)) (Fin n) ℝ :=
    Matrix.of (Fin.append (fun k => N k) (fun k => (-1 : Matrix (Fin n) (Fin n) ℝ) k))
  let e : Fin (m₂ + n) → ℝ := Fin.append h 0
  have hFl : ∀ x k, (F *ᵥ x) (Fin.castAdd n k) = (N *ᵥ x) k := by
    intro x k; simp [F, Matrix.mulVec, Fin.append_left]
  have hFr : ∀ x k, (F *ᵥ x) (Fin.natAdd m₂ k) = -x k := by
    intro x k; simp [F, Matrix.mulVec, Fin.append_right, dotProduct, Matrix.one_apply]
  have hel : ∀ k, e (Fin.castAdd n k) = h k := fun k => by simp [e]
  have her : ∀ k, e (Fin.natAdd m₂ k) = 0 := fun k => by simp [e]
  have hfeas_iff : ∀ x, (F *ᵥ x - e ≤ 0 ∧ M *ᵥ x = b) ↔ LPFeasible M b N h x := by
    intro x
    simp only [LPFeasible, Pi.le_def, Pi.sub_apply, Pi.zero_apply]
    rw [Fin.forall_fin_add]
    simp only [hFl, hFr, hel, her]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h3, fun k => by linarith [h1 k], fun k => by linarith [h2 k]⟩
    · rintro ⟨h3, h1, h2⟩
      exact ⟨⟨fun k => by linarith [h1 k], fun k => by linarith [h2 k]⟩, h3⟩
  have hc := hBV n (m₂ + n) m₁ c F e M b ⟨xs, (hfeas_iff xs).2 ⟨hMx, hNx, hx0⟩⟩
  dsimp only at hc
  obtain ⟨hdual, hattain⟩ := hc
  have hp : (⨅ (x : Fin n → ℝ) (_ : F *ᵥ x - e ≤ 0 ∧ M *ᵥ x = b), ((c ⬝ᵥ x : ℝ) : EReal)) =
      ((c ⬝ᵥ xs : ℝ) : EReal) := by
    apply le_antisymm
    · exact iInf₂_le xs ((hfeas_iff xs).2 ⟨hMx, hNx, hx0⟩)
    · exact le_iInf₂ (fun x hx => EReal.coe_le_coe_iff.2 (hmin x ((hfeas_iff x).1 hx)))
  rw [hp] at hdual
  obtain ⟨lam, nu, hlam, hg⟩ := hattain (by rw [hdual]; exact EReal.bot_lt_coe _)
  rw [hdual] at hg
  have hlin : ∀ x, c ⬝ᵥ x + lam ⬝ᵥ (F *ᵥ x - e) + nu ⬝ᵥ (M *ᵥ x - b) =
      (c + lam ᵥ* F + nu ᵥ* M) ⬝ᵥ x + (-(lam ⬝ᵥ e) - nu ⬝ᵥ b) := by
    intro x
    rw [dotProduct_sub, dotProduct_sub, dotProduct_mulVec, dotProduct_mulVec, add_dotProduct,
      add_dotProduct]
    ring
  simp_rw [hlin] at hg
  have hbound : ∀ x, c ⬝ᵥ xs ≤ (c + lam ᵥ* F + nu ᵥ* M) ⬝ᵥ x + (-(lam ⬝ᵥ e) - nu ⬝ᵥ b) := by
    intro x
    have h1 := iInf_le (fun x => (((c + lam ᵥ* F + nu ᵥ* M) ⬝ᵥ x + (-(lam ⬝ᵥ e) - nu ⬝ᵥ b) : ℝ) :
      EReal)) x
    rw [hg] at h1
    exact EReal.coe_le_coe_iff.1 h1
  have hv0 := lin_bdd_below_eq_zero _ _ _ hbound
  rw [hv0] at hg
  simp only [zero_dotProduct, zero_add, iInf_const, EReal.coe_eq_coe_iff] at hg
  -- the dual solution
  set lamN : Fin m₂ → ℝ := fun k => lam (Fin.castAdd n k) with hlamN
  set mu : Fin n → ℝ := fun k => lam (Fin.natAdd m₂ k) with hmu
  have hvF : ∀ j, (lam ᵥ* F) j = (lamN ᵥ* N) j - mu j := by
    intro j
    simp [F, vecMul, dotProduct, Fin.sum_univ_add, Matrix.one_apply, lamN, mu]
    ring
  have hle : lam ⬝ᵥ e = lamN ⬝ᵥ h := by
    simp [dotProduct, Fin.sum_univ_add, hel, her, lamN]
  have hcoord : ∀ j, c j + ((lamN ᵥ* N) j - mu j) + (nu ᵥ* M) j = 0 := by
    intro j
    have := congrFun hv0 j
    simp only [Pi.add_apply, Pi.zero_apply] at this
    rw [hvF] at this
    exact this
  have hkey : ∀ j, (Mᵀ *ᵥ (-nu) - Nᵀ *ᵥ lamN) j = c j - mu j := by
    intro j
    rw [mulVec_transpose, mulVec_transpose, Pi.sub_apply, neg_vecMul, Pi.neg_apply]
    linarith [hcoord j]
  have hval : b ⬝ᵥ (-nu) - h ⬝ᵥ lamN = c ⬝ᵥ xs := by
    rw [← hg, hle, dotProduct_neg, dotProduct_comm lamN h, dotProduct_comm b nu]
    ring
  have hlamN0 : 0 ≤ lamN := fun k => hlam _
  have hmu0 : 0 ≤ mu := fun k => hlam _
  -- weak duality
  have hwd : ∀ (π' : Fin m₁ → ℝ) (lam' : Fin m₂ → ℝ), 0 ≤ lam' →
      b ⬝ᵥ π' - h ⬝ᵥ lam' ≤ (Mᵀ *ᵥ π' - Nᵀ *ᵥ lam') ⬝ᵥ xs := by
    intro π' lam' hlam'
    have h1 : b ⬝ᵥ π' = (Mᵀ *ᵥ π') ⬝ᵥ xs := by
      rw [← hMx, dotProduct_comm, dotProduct_mulVec, mulVec_transpose]
    have h2 : (Nᵀ *ᵥ lam') ⬝ᵥ xs ≤ h ⬝ᵥ lam' := by
      rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
      exact dotProduct_le_dotProduct_of_nonneg_right hNx hlam'
    rw [sub_dotProduct]
    linarith
  refine ⟨-nu, lamN, ⟨⟨fun j => ?_, hlamN0⟩, ?_⟩, hval, ?_⟩
  · rw [hkey j]
    have := hmu0 j
    simp only [Pi.zero_apply] at this
    linarith
  · rintro π' lam' ⟨hfeas', hlam'⟩
    rw [hval]
    exact le_trans (hwd π' lam' hlam') (dotProduct_le_dotProduct_of_nonneg_right hfeas' hx0)
  · intro j hj
    rw [hkey j]
    -- complementary slackness: `μ ⬝ᵥ x* = 0`
    have h1 := hwd (-nu) lamN hlamN0
    rw [hval] at h1
    have h2 : (Mᵀ *ᵥ (-nu) - Nᵀ *ᵥ lamN) ⬝ᵥ xs = c ⬝ᵥ xs - mu ⬝ᵥ xs := by
      have : Mᵀ *ᵥ (-nu) - Nᵀ *ᵥ lamN = c - mu := funext hkey
      rw [this, sub_dotProduct]
    have h3 : mu ⬝ᵥ xs = 0 := le_antisymm (by linarith) (dotProduct_nonneg_of_nonneg hmu0 hx0)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hmu0 i) (hx0 i))).1 h3 j
      (Finset.mem_univ j)
    have h5 : mu j = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · exact h
      · exact absurd h (ne_of_gt hj)
    rw [h5, sub_zero]

end Paper.Proofs
