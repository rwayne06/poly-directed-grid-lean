import Paper.Statements.PrelimTextbook
import Paper.Cited.Textbook
import Paper.Lib.Linkages
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Paper.Checks.LibCopy

/-!
# Checks for Section 3.2 (`sec:prelim-textbook`) and the cited textbook results

For each claim `X` of `Paper.Statements` (file `PrelimTextbook.lean`) and each cited statement of
`Paper.Cited` (file `Textbook.lean`) of the form `∀ args, H₁ → ⋯ → Hₙ → C`, the theorem `X_hyps`
proves `∃ args, H₁ ∧ ⋯ ∧ Hₙ` for an explicit instance (for the cited statements, the theorem is named
after the source, for instance `BangJensenG02_prop_1_4_1_hyps`). The source statement of
`obs:walk-path`, which is not an assumption of the validation, is shown equivalent to the
proved claim `obs_walk_path.source` (`BangJensenG02_prop_1_4_1_iff_source`).

Claims without hypotheses (only types, instances and universally quantified variables) need no witness:
`sec_prelim_textbook.union_bound`, `sec_prelim_textbook.union_bound_card`,
`sec_prelim_textbook.cauchy_schwarz`, `sec_prelim_textbook.binomial` and
`sec_prelim_textbook.strong_component_order`. The hypothesis `1 ≤ n` of the three claims on adjacent
transpositions is witnessed by `n = 3` (`sec_prelim_textbook_adjacent_transpositions_hyps`).

The probability spaces are `Bool` with the Bernoulli measure of parameter `1/4` (an event of positive
probability for the Local Lemma) or with a Dirac measure; the graphs are `⊤` on `Fin 2`; the digraphs
are small directed paths and a directed triangle on `ℕ`.

The last part evaluates the notions of Section 3.2 (`inversions`, `IsAdjTransp`, `IsTopologicalOrder`,
`IsLinkedTo`, `IsStrongComponent`, the linear programs of `prop:lp` and their duals) and the source
notion `IsStrongComponentBJG` on small inputs.
-/

namespace Paper.Checks

open Paper.Defs MeasureTheory ProbabilityTheory Matrix

namespace PrelimTextbookAux

/-! ### Helper facts -/

/-- A path has at most as many vertices as the digraph. -/
theorem length_le_of_isPath {V : Type} [DecidableEq V] {D : Digraph V} {P : List V}
    (h : IsPath D P) : P.length ≤ D.verts.card := by
  rw [← List.toFinset_card_of_nodup h.2]
  exact Finset.card_le_card (fun v hv => h.1.2.1 v (List.mem_toFinset.1 hv))

/-- The digraph with the single arc `0 → 1` is acyclic. -/
theorem isAcyclic_arc : IsAcyclic (listGraph [0, 1]) := by
  rintro C ⟨hlen, ⟨⟨-, -, hch⟩, -⟩, a, b, -, hb, hab⟩
  have harcs : (listGraph [0, 1]).arcs = {(0, 1)} := by decide
  rw [harcs, Finset.mem_singleton, Prod.mk.injEq] at hab
  obtain ⟨-, rfl⟩ := hab
  match C, hlen, hch, hb with
  | [], h, _, _ => simp at h
  | [_], h, _, _ => simp at h
  | x :: y :: _, _, hch, hb =>
    have hxy : (x, y) ∈ (listGraph [0, 1]).arcs := (List.isChain_cons_cons.1 hch).1
    simp only [List.head?_cons, Option.some.injEq] at hb
    rw [harcs, Finset.mem_singleton, Prod.mk.injEq] at hxy
    omega

/-- In the complete graph on two vertices, every vertex has exactly one neighbour. -/
theorem ncard_neighborSet_top (v : Fin 2) : ((⊤ : SimpleGraph (Fin 2)).neighborSet v).ncard = 1 := by
  rw [SimpleGraph.neighborSet_top]
  match v with
  | 0 =>
    have : ({(0 : Fin 2)}ᶜ : Set (Fin 2)) = {1} := by ext w; fin_cases w <;> simp
    rw [this, Set.ncard_singleton]
  | 1 =>
    have : ({(1 : Fin 2)}ᶜ : Set (Fin 2)) = {0} := by ext w; fin_cases w <;> simp
    rw [this, Set.ncard_singleton]

/-- Every non-empty subgraph of the complete graph on two vertices has a vertex of degree at most 1
in it. -/
theorem degenerate_top_two (S : (⊤ : SimpleGraph (Fin 2)).Subgraph) (hS : S.verts.Nonempty) :
    ∃ v ∈ S.verts, (S.neighborSet v).ncard ≤ 1 := by
  obtain ⟨v, hv⟩ := hS
  refine ⟨v, hv, ?_⟩
  rw [← ncard_neighborSet_top v]
  exact Set.ncard_le_ncard (S.neighborSet_subset v) (Set.toFinite _)

/-- The parameter `1/4` in the unit interval. -/
noncomputable def quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The Bernoulli measure on `Bool` giving mass `1/4` to `true` and `3/4` to `false`. -/
noncomputable def bern : Measure Bool := bernoulliMeasure true false quarter

instance : IsProbabilityMeasure bern := by unfold bern; infer_instance

theorem bern_real_true : bern.real {true} = 1 / 4 := by
  rw [bern, bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _)
    (Set.mem_singleton _) (by simp)]
  rfl

/-- The events of the Local Lemma instance: only `E 1 = {true}` is used (`m = 1`). -/
def lllE : ℕ → Set Bool := fun _ => {true}

/-- With `m = 1`, the family of the other events is empty. -/
theorem lll_others (Γ : Finset ℕ) :
    {s | ∃ j ∈ Finset.Icc 1 1, j ∉ Γ ∧ j ≠ 1 ∧ s = lllE j} = (∅ : Set (Set Bool)) := by
  ext s
  refine ⟨fun ⟨j, hj, _, h3, _⟩ => ?_, fun h => absurd h (Set.notMem_empty s)⟩
  rw [Finset.mem_Icc] at hj
  exact absurd (by omega : j = 1) h3

theorem lll_indep :
    Indep (MeasurableSpace.generateFrom {lllE 1})
      (MeasurableSpace.generateFrom {s | ∃ j ∈ Finset.Icc 1 1, j ∉ (∅ : Finset ℕ) ∧ j ≠ 1 ∧
        s = lllE j}) bern := by
  rw [lll_others, MeasurableSpace.generateFrom_empty]
  exact indep_bot_right _

theorem lll_bound : Real.exp 1 * (1 / 4) * ((0 : ℕ) + 1) ≤ 1 := by
  have := Real.exp_one_lt_d9
  push_cast
  linarith

/-- The events of the law of total probability: `E 0 = {false}`, `E 1 = {true}`. -/
def tpE : ℕ → Set Bool := fun i => if i = 0 then {false} else {true}

/-- The groups of independent choices of the independence principle: `K true = {()}`,
`K false = ∅`. -/
def ipK : Bool → Set Unit
  | true => Set.univ
  | false => ∅

/-- The events of the independence principle: `A true = {true}`, `A false = Ω`. -/
def ipA : Bool → Set Bool
  | true => {true}
  | false => Set.univ

/-- A path `[0, 1, 2]` of `listGraph [0, 1, 2]` is a `{0}`-`{2}`-linkage of order 1. -/
theorem isXYLinkage_path3 : IsXYLinkage (listGraph [0, 1, 2]) {0} {2} {[0, 1, 2]} :=
  ⟨Paper.Lib.isLinkage_singleton (by unfold IsPath IsWalk; decide),
    by unfold IsXYPath StartsAt EndsAt; decide⟩

/-- The trivial path `[1]` is a `{1}`-`{1}`-linkage of order 1 of `listGraph [0, 1, 2]`. -/
theorem isXYLinkage_path3_triv : IsXYLinkage (listGraph [0, 1, 2]) {1} {1} {[1]} :=
  ⟨Paper.Lib.isLinkage_singleton (by unfold IsPath IsWalk; decide),
    by unfold IsXYPath StartsAt EndsAt; decide⟩

/-- The linear program of the instance: minimize `x₀ + x₁` subject to `x₀ + x₁ = 1`, `x₀ ≤ 1`,
`x ≥ 0`; `x* = (1, 0)` is optimal (every feasible point has value 1). -/
theorem lpOptimal_example :
    LPOptimal (fun _ => 1) (Matrix.of fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) (fun _ => 1)
      (Matrix.of fun (_ : Fin 1) (j : Fin 2) => if j = 0 then (1 : ℝ) else 0) (fun _ => 1)
      ![1, 0] := by
  have hval : ∀ x : Fin 2 → ℝ, (fun _ => (1 : ℝ)) ⬝ᵥ x =
      ((Matrix.of fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) *ᵥ x) 0 := fun x => rfl
  refine ⟨⟨?_, ?_, ?_⟩, fun x' hx' => ?_⟩
  · funext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro i; simp [Matrix.mulVec, dotProduct]
  · intro i; fin_cases i <;> simp
  · rw [hval, hval, hx'.1]
    have : ((Matrix.of fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) *ᵥ ![1, 0]) 0 = 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [this]

end PrelimTextbookAux

open PrelimTextbookAux

/-! ### Statements of Section 3.2 -/

/-- An LP with `n = 2`, `m₁ = m₂ = 1` and an optimal solution. -/
theorem prop_lp_hyps :
    ∃ (n m₁ m₂ : ℕ) (c : Fin n → ℝ) (b : Fin m₁ → ℝ) (h : Fin m₂ → ℝ)
      (M : Matrix (Fin m₁) (Fin n) ℝ) (N : Matrix (Fin m₂) (Fin n) ℝ) (xs : Fin n → ℝ),
      1 ≤ n ∧ 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ LPOptimal c M b N h xs :=
  ⟨2, 1, 1, _, _, _, _, _, _, by norm_num, le_rfl, le_rfl, lpOptimal_example⟩

/-- One event (`m = 1`) of probability `p = 1/4 > 0` (Bernoulli measure on `Bool`), `d = 0`. -/
theorem prop_lll_hyps :
    ∃ (m d : ℕ) (p : ℝ) (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (E : ℕ → Set Bool),
      1 ≤ m ∧ 0 ≤ p ∧ p ≤ 1 ∧ (∀ i ∈ Finset.Icc 1 m, MeasurableSet (E i)) ∧
      (∀ i ∈ Finset.Icc 1 m, μ.real (E i) ≤ p ∧
        ∃ Γ : Finset ℕ, Γ ⊆ Finset.Icc 1 m \ {i} ∧ Γ.card ≤ d ∧
          Indep (MeasurableSpace.generateFrom {E i})
            (MeasurableSpace.generateFrom {s | ∃ j ∈ Finset.Icc 1 m, j ∉ Γ ∧ j ≠ i ∧ s = E j}) μ) ∧
      Real.exp 1 * p * (d + 1) ≤ 1 ∧ 0 < p := by
  refine ⟨1, 0, 1 / 4, bern, inferInstance, lllE, le_rfl, by norm_num, by norm_num,
    fun _ _ => measurableSet_singleton _, fun i hi => ?_, lll_bound, by norm_num⟩
  have hi1 : i = 1 := by simpa using hi
  subst hi1
  exact ⟨bern_real_true.le, ∅, Finset.empty_subset _, le_rfl, lll_indep⟩

/-- The triangle has no path with `L + 1 = 4` vertices. -/
theorem prop_grv_hyps :
    ∃ (H : Digraph ℕ) (L : ℕ), 1 ≤ L ∧ ¬ ∃ Q, IsPath H Q ∧ Q.length = L + 1 :=
  ⟨cycleGraph [0, 1, 2], 3, by norm_num, fun ⟨_, hQ, hl⟩ => by
    have := length_le_of_isPath hQ
    have hc : (cycleGraph [0, 1, 2]).verts.card = 3 := by decide
    omega⟩

theorem prop_grv_step_bound_hyps :
    ∃ (H : Digraph ℕ) (L : ℕ), 1 ≤ L ∧ ¬ ∃ Q, IsPath H Q ∧ Q.length = L + 1 :=
  prop_grv_hyps

theorem prop_pym_hyps :
    ∃ (F : Digraph ℕ) (X₁ Y₁ X₂ Y₂ : Finset ℕ),
      X₁ ⊆ F.verts ∧ Y₁ ⊆ F.verts ∧ X₂ ⊆ F.verts ∧ Y₂ ⊆ F.verts ∧
      X₁.card = Y₁.card ∧ X₂.card = Y₂.card ∧
      (∃ R, IsXYLinkage F X₁ Y₁ R ∧ R.card = X₁.card) ∧
      (∃ R, IsXYLinkage F X₂ Y₂ R ∧ R.card = X₂.card) :=
  ⟨listGraph [0, 1, 2], {0}, {2}, {1}, {1}, by decide, by decide, by decide, by decide, rfl, rfl,
    ⟨_, isXYLinkage_path3, rfl⟩, ⟨_, isXYLinkage_path3_triv, rfl⟩⟩

/-- A partition of `Bool` into two events, with the Bernoulli measure. -/
theorem sec_prelim_textbook_total_probability_hyps :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (s : Finset ℕ) (E : ℕ → Set Bool)
      (B : Set Bool),
      (∀ i ∈ s, MeasurableSet (E i)) ∧ MeasurableSet B ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (E i) (E j)) ∧ (⋃ i ∈ s, E i) = Set.univ := by
  refine ⟨bern, inferInstance, {0, 1}, tpE, {true}, fun _ _ => MeasurableSet.of_discrete,
    MeasurableSet.of_discrete, ?_, ?_⟩
  · intro i hi j hj hij
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp_all [tpE]
  · ext b; cases b <;> simp [tpE]

theorem sec_prelim_textbook_linearity_expectation_hyps :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (s : Finset ℕ) (X : ℕ → Bool → ℝ),
      ∀ i ∈ s, Integrable (X i) μ :=
  ⟨bern, inferInstance, {0, 1}, fun i _ => i, fun _ _ => integrable_const _⟩

/-- One random variable (`κ = Unit`, `X () = id` on `Bool`), two groups `K true = {()}`,
`K false = ∅`, and the events `A true = {true}`, `A false = Ω`. -/
theorem sec_prelim_textbook_independence_principle_hyps :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (X : Unit → Bool → Bool)
      (K : Bool → Set Unit) (A : Bool → Set Bool),
      iIndepFun X μ ∧ (∀ k, Measurable (X k)) ∧ Pairwise (fun i j => Disjoint (K i) (K j)) ∧
      ∀ i, MeasurableSet[⨆ k ∈ K i, MeasurableSpace.comap (X k) inferInstance] (A i) := by
  refine ⟨bern, inferInstance, fun _ => id, ipK, ipA, iIndepFun.of_subsingleton,
    fun _ => measurable_id, ?_, ?_⟩
  · intro i j hij
    cases i <;> cases j <;> simp_all [ipK]
  · rintro (_ | _)
    · exact @MeasurableSet.univ _ (⨆ k ∈ ipK false, MeasurableSpace.comap ((fun _ => id) k) _)
    · have hle : MeasurableSpace.comap (id : Bool → Bool) inferInstance ≤
          ⨆ k ∈ ipK true, MeasurableSpace.comap ((fun (_ : Unit) => (id : Bool → Bool)) k)
            inferInstance :=
        le_iSup₂ (f := fun k (_ : k ∈ ipK true) =>
          MeasurableSpace.comap ((fun (_ : Unit) => (id : Bool → Bool)) k) inferInstance) ()
          (Set.mem_univ _)
      exact hle _ (MeasurableSpace.measurableSet_comap.2 ⟨{true}, MeasurableSet.of_discrete, rfl⟩)

theorem sec_prelim_textbook_adjacent_transpositions_hyps : ∃ n : ℕ, 1 ≤ n :=
  ⟨3, by norm_num⟩

theorem sec_prelim_textbook_adjacent_transpositions_length_eq_inv_hyps : ∃ n : ℕ, 1 ≤ n :=
  sec_prelim_textbook_adjacent_transpositions_hyps

theorem sec_prelim_textbook_adjacent_transpositions_inv_le_hyps : ∃ n : ℕ, 1 ≤ n :=
  sec_prelim_textbook_adjacent_transpositions_hyps

/-- The single arc `0 → 1` is an acyclic digraph with an arc. -/
theorem sec_prelim_textbook_topological_order_hyps :
    ∃ D : Digraph ℕ, IsAcyclic D ∧ D.arcs.Nonempty :=
  ⟨listGraph [0, 1], isAcyclic_arc, ⟨(0, 1), by decide⟩⟩

/-- The complete graph on two vertices is `1`-degenerate. -/
theorem obs_greedy_hyps :
    ∃ (Γ : SimpleGraph (Fin 2)) (d : ℕ),
      ∀ S : Γ.Subgraph, S.verts.Nonempty → ∃ v ∈ S.verts, (S.neighborSet v).ncard ≤ d :=
  ⟨⊤, 1, degenerate_top_two⟩

theorem obs_greedy_step_indep_hyps :
    ∃ (Γ : SimpleGraph (Fin 2)) (k : ℕ), 1 ≤ k ∧ Γ.Colorable k ∧ Γ ≠ ⊥ :=
  ⟨⊤, 2, by norm_num, by simpa using SimpleGraph.colorable_of_fintype (⊤ : SimpleGraph (Fin 2)),
    by simp⟩

/-! ### Cited statements (file `Paper/Cited/Textbook.lean`) -/

/-- A walk `0, 1, 2, 0, 1` of the triangle from `0` to `1` that is not a path. -/
theorem BangJensenG02_prop_1_4_1_hyps :
    ∃ (D : Digraph ℕ) (x y : ℕ) (W : List ℕ), x ∈ D.verts ∧ y ∈ D.verts ∧ x ≠ y ∧
      IsWalk D W ∧ StartsAt W x ∧ EndsAt W y ∧ ¬ W.Nodup :=
  ⟨cycleGraph [0, 1, 2], 0, 1, [0, 1, 2, 0, 1], by decide, by decide, by decide,
    by unfold IsWalk; decide, rfl, rfl, by decide⟩

/-- The source statement of `obs:walk-path` ([BangJensenG02, Proposition 1.4.1], `Paper.Cited`) is
equivalent to the claim `Paper.Statements.obs_walk_path.source`, which is proved in `Paper.Proofs` by the
walk-to-path induction: the two differ only in the hypotheses `x, y ∈ V(D)`, which follow from the walk.
This checks the sentence of its docstring that the proposition is proved in Lean (the proofs use the claim
`obs_walk_path.source`; the cited statement is not an assumption). -/
theorem BangJensenG02_prop_1_4_1_iff_source :
    Paper.Cited.BangJensenG02_prop_1_4_1 ↔ Paper.Statements.obs_walk_path.source := by
  constructor
  · intro h V _ F W u v huv hW hu hv
    have hum : u ∈ W := List.mem_of_mem_head? hu
    have hvm : v ∈ W := List.mem_of_mem_getLast? hv
    exact h V F u v (hW.2.1 u hum) (hW.2.1 v hvm) huv W hW hu hv
  · intro h V _ D x y _ _ hxy W hW hx hy
    exact h V D W x y hxy hW hx hy

theorem BangJensenG02_prop_1_4_3_hyps :
    ∃ D : Digraph ℕ, D.verts.Nonempty ∧ IsAcyclic D :=
  ⟨listGraph [0, 1], ⟨0, by decide⟩, isAcyclic_arc⟩

theorem BangJensenG02_sec_1_5_hyps : ∃ D : Digraph ℕ, D.verts.Nonempty ∧ D.arcs.Nonempty :=
  ⟨cycleGraph [0, 1, 2], ⟨0, by decide⟩, ⟨(0, 1), by decide⟩⟩

/-- The single arc `0 → 1`: its longest paths have `ℓ + 1 = 2` vertices. -/
theorem BangJensenG02_thm_8_4_1_hyps :
    ∃ (D : Digraph ℕ) (ℓ : ℕ), D.verts.Nonempty ∧ (∃ P, IsPath D P ∧ P.length = ℓ + 1) ∧
      ∀ P, IsPath D P → P.length ≤ ℓ + 1 :=
  ⟨listGraph [0, 1], 1, ⟨0, by decide⟩, ⟨[0, 1], by unfold IsPath IsWalk; decide, rfl⟩,
    fun _ hP => by
      have := length_le_of_isPath hP
      have hc : (listGraph [0, 1]).verts.card = 2 := by decide
      omega⟩

theorem Schrijver03_thm_9_1_hyps :
    ∃ (D : Digraph ℕ) (S T : Finset ℕ), S ⊆ D.verts ∧ T ⊆ D.verts ∧ S.Nonempty ∧ T.Nonempty :=
  ⟨listGraph [0, 1, 2], {0}, {2}, by decide, by decide, ⟨0, by decide⟩, ⟨2, by decide⟩⟩

theorem Schrijver03_cor_9_12a_hyps :
    ∃ (D : Digraph ℕ) (X' Y' X'' Y'' : Finset ℕ),
      X' ⊆ D.verts ∧ Y' ⊆ D.verts ∧ X'' ⊆ D.verts ∧ Y'' ⊆ D.verts ∧
      IsLinkedTo D X' Y' ∧ IsLinkedTo D X'' Y'' :=
  ⟨listGraph [0, 1, 2], {0}, {2}, {1}, {1}, by decide, by decide, by decide, by decide,
    ⟨rfl, _, isXYLinkage_path3, rfl⟩, ⟨rfl, _, isXYLinkage_path3_triv, rfl⟩⟩

/-- A feasible point `x = 0` of the constraints `x ≤ 1` (`F = 1`, `e = 1`) and `0 = 0`. -/
theorem BoydVandenberghe04_sec_5_2_3_hyps :
    ∃ (n m p : ℕ) (F : Matrix (Fin m) (Fin n) ℝ) (e : Fin m → ℝ) (A : Matrix (Fin p) (Fin n) ℝ)
      (b : Fin p → ℝ), ∃ x : Fin n → ℝ, F *ᵥ x - e ≤ 0 ∧ A *ᵥ x = b :=
  ⟨1, 1, 1, 1, fun _ => 1, 0, 0, 0, by intro i; simp, by simp⟩

theorem AlonSpencer08_cor_5_1_2_hyps :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (n d : ℕ) (p : ℝ) (A : ℕ → Set Bool),
      (∀ i ∈ Finset.Icc 1 n, MeasurableSet (A i)) ∧
      (∀ i ∈ Finset.Icc 1 n, ∃ Γ : Finset ℕ, Γ ⊆ Finset.Icc 1 n \ {i} ∧ Γ.card ≤ d ∧
        Indep (MeasurableSpace.generateFrom {A i})
          (MeasurableSpace.generateFrom {s | ∃ j ∈ Finset.Icc 1 n, j ∉ Γ ∧ j ≠ i ∧ s = A j}) μ) ∧
      (∀ i ∈ Finset.Icc 1 n, μ.real (A i) ≤ p) ∧
      Real.exp 1 * p * (d + 1) ≤ 1 ∧ 1 ≤ n ∧ 0 < p := by
  refine ⟨bern, inferInstance, 1, 0, 1 / 4, lllE, fun _ _ => measurableSet_singleton _,
    fun i hi => ?_, fun i _ => bern_real_true.le, lll_bound, le_rfl, by norm_num⟩
  have hi1 : i = 1 := by simpa using hi
  subst hi1
  exact ⟨∅, Finset.empty_subset _, le_rfl, lll_indep⟩

/-- The complete graph on two vertices, `k = 1`: `⊤` itself is a subgraph of minimum degree 1. -/
theorem Diestel17_prop_5_2_2_hyps :
    ∃ (G : SimpleGraph (Fin 2)) (k : ℕ),
      (∃ H : G.Subgraph, H.verts.Nonempty ∧ (∃ v ∈ H.verts, (H.neighborSet v).ncard = k) ∧
        ∀ v ∈ H.verts, k ≤ (H.neighborSet v).ncard) ∧
      ∀ H : G.Subgraph, H.verts.Nonempty → ∃ v ∈ H.verts, (H.neighborSet v).ncard ≤ k :=
  ⟨⊤, 1, ⟨⊤, ⟨0, trivial⟩, ⟨0, trivial, by rw [SimpleGraph.Subgraph.neighborSet_top,
      ncard_neighborSet_top]⟩, fun v _ => by
        rw [SimpleGraph.Subgraph.neighborSet_top, ncard_neighborSet_top]⟩,
    degenerate_top_two⟩

/-! ### Evaluations of the notions of Section 3.2 -/

/-- Inversions: the identity has none, a transposition of `0` and `2` in `[3]` has three (the
maximum `3 · 2 / 2`), an adjacent transposition has one. -/
theorem eval_inversions :
    inversions (1 : Equiv.Perm (Fin 3)) = 0 ∧ inversions (Equiv.swap (0 : Fin 3) 2) = 3 ∧
      inversions (Equiv.swap (0 : Fin 3) 1) = 1 := by decide

/-- `(0 1)` is an adjacent transposition of `[3]`, `(0 2)` is not, and `(0 2) = (0 1)(1 2)(0 1)`
(three adjacent transpositions, as many as its inversions). -/
theorem eval_adjTransp :
    IsAdjTransp (Equiv.swap (0 : Fin 3) 1) ∧ ¬ IsAdjTransp (Equiv.swap (0 : Fin 3) 2) ∧
      Equiv.swap (0 : Fin 3) 2 = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by
  unfold IsAdjTransp; decide

/-- The identity numbering is a topological order of the path `0 → 1 → 2`, and no numbering is a
topological order of the triangle. -/
theorem eval_topologicalOrder :
    IsTopologicalOrder (listGraph [0, 1, 2]) id ∧
      ∀ t, ¬ IsTopologicalOrder (cycleGraph [0, 1, 2]) t := by
  refine ⟨⟨Set.injOn_id _, by decide⟩, fun t ⟨_, h⟩ => ?_⟩
  have h1 := h (0, 1) (by decide)
  have h2 := h (1, 2) (by decide)
  have h3 := h (2, 0) (by decide)
  simp only at h1 h2 h3
  omega

/-- In the path `0 → 1 → 2`, `{0}` is linked to `{2}`, `{2}` is not linked to `{0}`, and `{0, 1}` is
not linked to `{2}` (different sizes). -/
theorem eval_isLinkedTo :
    IsLinkedTo (listGraph [0, 1, 2]) {0} {2} ∧ ¬ IsLinkedTo (listGraph [0, 1, 2]) {0, 1} {2} := by
  refine ⟨⟨rfl, _, isXYLinkage_path3, rfl⟩, fun ⟨h, _⟩ => ?_⟩
  revert h; decide

/-- In the single arc `0 → 1`, `{0}` is a strong component and `{0, 1}` is not (no path from `1`
to `0`). -/
theorem eval_strongComponent :
    IsStrongComponent (listGraph [0, 1]) {0} ∧ ¬ IsStrongComponent (listGraph [0, 1]) {0, 1} := by
  have harcs : (listGraph [0, 1]).arcs = {(0, 1)} := by decide
  have hverts : (listGraph [0, 1]).verts = {0, 1} := by decide
  have h10 : ∀ Y : Finset ℕ, ¬ Reachable ((listGraph [0, 1]).induce Y) 1 0 := by
    rintro Y ⟨Q, ⟨⟨hne, -, hch⟩, -⟩, hs, he⟩
    match Q, hne, hch, hs, he with
    | [a], _, _, hs, he =>
      simp only [StartsAt, EndsAt, List.head?_cons, List.getLast?_singleton,
        Option.some.injEq] at hs he
      omega
    | a :: b :: _, _, hch, hs, _ =>
      have hab : (a, b) ∈ ((listGraph [0, 1]).induce Y).arcs := (List.isChain_cons_cons.1 hch).1
      simp only [StartsAt, List.head?_cons, Option.some.injEq] at hs
      subst hs
      have : (1, b) ∈ (listGraph [0, 1]).arcs := (Finset.mem_filter.1 hab).1
      rw [harcs, Finset.mem_singleton, Prod.mk.injEq] at this
      omega
  have hsc : ∀ Y : Finset ℕ, Y ⊆ (listGraph [0, 1]).verts → 0 ∈ Y → 1 ∈ Y →
      ¬ IsStronglyConnected ((listGraph [0, 1]).induce Y) := fun Y _ h0 h1 ⟨_, h⟩ =>
    h10 Y (h 1 (Finset.mem_inter.2 ⟨by decide, h1⟩) 0 (Finset.mem_inter.2 ⟨by decide, h0⟩))
  refine ⟨⟨by decide, ⟨⟨0, by decide⟩, fun u hu v hv => ?_⟩, fun Y hY hYD => ?_⟩, fun ⟨hX, h, _⟩ =>
    hsc _ hX (by decide) (by decide) h⟩
  · have h0 : ((listGraph [0, 1]).induce {0}).verts = {0} := by decide
    rw [h0, Finset.mem_singleton] at hu hv
    subst hu hv
    exact Paper.Checks.LibCopy.Reachable.refl (by decide)
  · have h0 : (0 : ℕ) ∈ Y := hY.1 (by decide)
    obtain ⟨w, hwY, hw⟩ := Finset.exists_of_ssubset hY
    have hw1 : w = 1 := by
      have := hYD hwY
      have hw0 : w ≠ 0 := fun h => hw (by simp [h])
      rw [hverts, Finset.mem_insert, Finset.mem_singleton] at this
      omega
    exact hsc Y hYD h0 (hw1 ▸ hwY)

/-- The dual of the linear program of `lpOptimal_example` (maximize `π - λ` subject to
`π - λ ≤ 1`, `π ≤ 1`, `λ ≥ 0`) has the optimal solution `(π*, λ*) = (1, 0)`, of value `1 = cᵀx*`, and
`(Mᵀπ* - Nᵀλ*)₀ = c₀` where `x*₀ > 0`, as `prop:lp` states. -/
theorem eval_lpDual :
    LPDualOptimal (fun _ => 1) (Matrix.of fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) (fun _ => 1)
      (Matrix.of fun (_ : Fin 1) (j : Fin 2) => if j = 0 then (1 : ℝ) else 0) (fun _ => 1)
      (fun _ => 1) (fun _ => 0) ∧
    (fun (_ : Fin 1) => (1 : ℝ)) ⬝ᵥ (fun _ => 1) - (fun (_ : Fin 1) => (1 : ℝ)) ⬝ᵥ (fun _ => 0) =
      (fun (_ : Fin 2) => (1 : ℝ)) ⬝ᵥ ![1, 0] ∧
    ((Matrix.of fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ))ᵀ *ᵥ (fun _ => 1) -
      (Matrix.of fun (_ : Fin 1) (j : Fin 2) => if j = 0 then (1 : ℝ) else 0)ᵀ *ᵥ (fun _ => 0)) 0
      = 1 := by
  refine ⟨⟨⟨fun j => ?_, fun _ => le_rfl⟩, fun π' lam' hf => ?_⟩, ?_, ?_⟩
  · fin_cases j <;> simp [Matrix.mulVec, dotProduct]
  · have := hf.1 0
    simp [Matrix.mulVec, dotProduct] at this ⊢
    linarith
  · simp [dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct]

/-- The source notion of strong components (Bang-Jensen and Gutin, walk-based) on the single arc
`0 → 1`: `{0}` and `{1}` are strong components, `{0, 1}` is not. -/
theorem eval_strongComponentBJG :
    IsStrongComponentBJG (listGraph [0, 1]) {0} ∧ IsStrongComponentBJG (listGraph [0, 1]) {1} ∧
      ¬ IsStrongComponentBJG (listGraph [0, 1]) {0, 1} := by
  have harcs : (listGraph [0, 1]).arcs = {(0, 1)} := by decide
  have hverts : (listGraph [0, 1]).verts = {0, 1} := by decide
  have h10 : ∀ Y : Finset ℕ, ¬ ∃ W, IsWalk ((listGraph [0, 1]).induce Y) W ∧ StartsAt W 1 ∧
      EndsAt W 0 := by
    rintro Y ⟨W, ⟨hne, -, hch⟩, hs, he⟩
    match W, hne, hch, hs, he with
    | [a], _, _, hs, he =>
      simp only [StartsAt, EndsAt, List.head?_cons, List.getLast?_singleton,
        Option.some.injEq] at hs he
      omega
    | a :: b :: _, _, hch, hs, _ =>
      have hab : (a, b) ∈ ((listGraph [0, 1]).induce Y).arcs := (List.isChain_cons_cons.1 hch).1
      simp only [StartsAt, List.head?_cons, Option.some.injEq] at hs
      subst hs
      have : (1, b) ∈ (listGraph [0, 1]).arcs := (Finset.mem_filter.1 hab).1
      rw [harcs, Finset.mem_singleton, Prod.mk.injEq] at this
      omega
  have hns : ∀ Y : Finset ℕ, 0 ∈ Y → 1 ∈ Y → ¬ IsStrongBJG ((listGraph [0, 1]).induce Y) :=
    fun Y h0 h1 ⟨_, h⟩ => h10 Y (h 1 (Finset.mem_inter.2 ⟨by decide, h1⟩) 0
      (Finset.mem_inter.2 ⟨by decide, h0⟩) (by decide))
  have hsing : ∀ a : ℕ, a ∈ (listGraph [0, 1]).verts →
      IsStrongBJG ((listGraph [0, 1]).induce {a}) := fun a ha => by
    refine ⟨⟨a, Finset.mem_inter.2 ⟨ha, Finset.mem_singleton_self a⟩⟩, fun x hx y hy hxy => ?_⟩
    have hx' := (Finset.mem_inter.1 hx).2
    have hy' := (Finset.mem_inter.1 hy).2
    rw [Finset.mem_singleton] at hx' hy'
    exact absurd (hx'.trans hy'.symm) hxy
  have hmax : ∀ a : ℕ, a ∈ (listGraph [0, 1]).verts → ∀ Y, {a} ⊂ Y → Y ⊆ (listGraph [0, 1]).verts →
      ¬ IsStrongBJG ((listGraph [0, 1]).induce Y) := by
    intro a ha Y hY hYD
    obtain ⟨w, hwY, hw⟩ := Finset.exists_of_ssubset hY
    have haY : a ∈ Y := hY.1 (Finset.mem_singleton_self a)
    have hw' := hYD hwY
    rw [hverts, Finset.mem_insert, Finset.mem_singleton] at hw' ha
    rw [Finset.mem_singleton] at hw
    rcases ha with rfl | rfl <;> rcases hw' with rfl | rfl
    · exact absurd rfl hw
    · exact hns Y haY hwY
    · exact hns Y hwY haY
    · exact absurd rfl hw
  refine ⟨⟨by decide, hsing 0 (by decide), hmax 0 (by decide)⟩,
    ⟨by decide, hsing 1 (by decide), hmax 1 (by decide)⟩, fun ⟨_, h, _⟩ =>
      hns _ (by decide) (by decide) h⟩

end Paper.Checks
