import Paper.Statements.Algorithms
import Paper.Checks.Main
import Paper.Checks.LibCopy

/-!
# Checks for Section 15 (`sec:algorithms`)

For every claim of `Paper.Statements.Algorithms` whose statement has hypotheses, a theorem `X_hyps`
(dots of the name replaced by `_`) shows that all its hypotheses can be satisfied at once by an
explicit instance, so that the claim does not hold vacuously; inner hypotheses (under an existential
answer function, or of a conjunct) are witnessed as well. After the witnesses, `example`s apply each
claim to its witness, so that Lean checks that the hypotheses written in `X_hyps` are exactly those of
the claim. Nothing here is a claim of the paper.

The instances:

* a width test (`IsWidthTestOutcome`): on the vertex type `Bool`, the test that never reports a haven,
  with the one-node decomposition, meets the specification, since every digraph on `Bool` has at most two
  vertices and its one-node decomposition has width at most `1 ≤ 3q - 2` (`isWidthTestOutcome_bool`);
* a linkage algorithm (`IsLinkageAnswer`): the answer function `decide` of the condition
  (`isLinkageAnswer_decide`), which meets the specification of `prop:jrst-linkage` for every `k`, `w`;
* the decision algorithm of `thm:long-cycle-algorithm` (`LongCycleDecision`) answers yes on the
  `2`-cycle on `Bool` for `k = 1`, `ℓ = 2`, through the family of the path `false → true` and the
  return path `true → false`;
* havens: a digraph in which any two distinct vertices are joined by an arc has a haven of order
  `|V(D)|` (`β(Z) = V(D) ∖ Z`, `isHaven_complete`); the hypothesis "a haven of order `p(r) + 1`" is met
  by the bidirected complete digraph on `p(2) + 2` vertices, without evaluating `p`;
* one iteration of the width test (`IsRefinement`): two isolated vertices `0, 1` with the trivial
  decomposition, refined at the root with `T = ∅` and `X = {0}`; the only new bag is `{1}`
  (`refinementBags_twoPoints`);
* the arc `0 → 1` with its two-node decomposition, for the paragraph `par:jrst-correctness`;
* an enumerated family with a deleted inner vertex: `G_2` together with the path `(0,0) → (0,1) → (0,2)`
  outside it, whose residual digraph is a proper subgraph that still contains `G_2`
  (`thm_long_cycle_algorithm_step_minor_of_subgraph_hyps`).

The evaluations at the end compute some of the section's definitions on small inputs.
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib Polynomial MainAux

namespace AlgAux

/-! ### Instances -/

/-- The `2`-cycle on `Bool`. -/
def twoCycleB : Digraph Bool := ⟨{false, true}, {(false, true), (true, false)}, by decide, by decide⟩

/-- The single vertex `false` on `Bool`. -/
def pointB : Digraph Bool := ⟨{false}, ∅, by simp, by simp⟩

/-- The one-node decomposition, produced by the width test on `Bool`. -/
def decompB : Digraph Bool → ℕ → Digraph ℕ × (ℕ × ℕ → Finset Bool) × (ℕ → Finset Bool) :=
  fun D _ => (pointD, fun _ => ∅, fun _ => D.verts)

/-- On `Bool`, the width test that never reports a haven and produces the one-node decomposition meets
the specification of `prop:clms-width-test`: every digraph on `Bool` has at most two vertices, and its
one-node arboreal decomposition has width at most `1 ≤ 3q - 2`. -/
theorem isWidthTestOutcome_bool :
    IsWidthTestOutcome (fun (_ : Digraph Bool) (_ : ℕ) => False) decompB := by
  intro D q hD hq
  refine ⟨fun h => h.elim, fun _ => ⟨isArborealDecomp_point D hD, ?_⟩⟩
  show decompWidth pointD (fun _ => ∅) (fun _ => D.verts) ≤ _
  rw [decompWidth_point]
  have : D.verts.card ≤ 2 := by simpa using Finset.card_le_univ D.verts
  omega

open scoped Classical in
/-- The answer function that decides the condition of `prop:jrst-linkage` (non-constructively). -/
noncomputable def ansDecide {V : Type} [DecidableEq V] (k : ℕ) :
    Digraph V → Digraph ℕ → (ℕ × ℕ → Finset V) → (ℕ → Finset V) → (Fin k → V) → (Fin k → V) → Bool :=
  fun D _ _ _ x y => decide (HasPrescribedLinkage D x y)

/-- `ansDecide` meets the specification of `prop:jrst-linkage` for every `k` and `w`. -/
theorem isLinkageAnswer_decide {V : Type} [DecidableEq V] (k w : ℕ) :
    IsLinkageAnswer k w (ansDecide (V := V) k) := by
  intro D Y Θ Ω x y _ _ _
  classical
  simp [ansDecide]

theorem isCycle_twoCycleB : IsCycle twoCycleB [false, true] :=
  ⟨by decide, by unfold IsPath IsWalk; decide, true, false, rfl, rfl, by decide⟩

theorem hasLongCyclePacking_twoCycleB : HasLongCyclePacking twoCycleB 1 2 :=
  hasLongCyclePacking_one isCycle_twoCycleB (by decide)

/-- The cycles of the `2`-cycle on `Bool` are `[false, true]` and `[true, false]`. -/
theorem eq_of_isCycle_twoCycleB {c : List Bool} (h : IsCycle twoCycleB c) :
    c = [false, true] ∨ c = [true, false] := by
  obtain ⟨hlen, ⟨-, hnd⟩, -⟩ := h
  have hle : c.length ≤ 2 := by simpa using hnd.length_le_card
  match c, hlen, hle, hnd with
  | [a, b], _, _, hnd =>
    cases a <;> cases b <;> simp_all

/-- The family of the single path `false → true`. -/
def pathB : Fin 1 → List Bool := fun _ => [false, true]

theorem isPath_false_true : IsPath twoCycleB [false, true] := by unfold IsPath IsWalk; decide

theorem isPath_true_false : IsPath twoCycleB [true, false] := by unfold IsPath IsWalk; decide

theorem isPathFamily_pathB : IsPathFamily twoCycleB 2 pathB :=
  ⟨fun _ => ⟨isPath_false_true, rfl⟩, fun i j h => absurd (Subsingleton.elim i j) h⟩

theorem innerVerts_pair {V : Type} [DecidableEq V] (a b : V) : innerVerts [a, b] = ∅ := by
  simp [innerVerts]

/-- Deleting the inner vertices of a family of paths with two vertices deletes nothing. -/
theorem familyResidual_pairs {V : Type} [DecidableEq V] {k : ℕ} (D : Digraph V) (a b : Fin k → V) :
    familyResidual D (fun i => [a i, b i]) = D := by
  have : (Finset.univ.biUnion fun i => innerVerts [a i, b i]) = ∅ := by
    ext x; simp [innerVerts]
  rw [familyResidual, this, Digraph.deleteVerts_empty]

theorem familyResidual_pathB : familyResidual twoCycleB pathB = twoCycleB :=
  familyResidual_pairs twoCycleB (fun _ => false) (fun _ => true)

theorem hasPrescribedLinkage_pathB :
    HasPrescribedLinkage (familyResidual twoCycleB pathB) (fun _ : Fin 1 => true) (fun _ => false) := by
  rw [familyResidual_pathB]
  exact ⟨fun _ => [true, false], fun _ => ⟨isPath_true_false, rfl, rfl⟩,
    fun i j h => absurd (Subsingleton.elim i j) h⟩

/-- The decision algorithm answers yes on the `2`-cycle on `Bool` for `k = 1`, `ℓ = 2` (and any `b`). -/
theorem longCycleDecision_twoCycleB (b : ℕ) :
    LongCycleDecision (fun (_ : Digraph Bool) (_ : ℕ) => False) decompB 1 (ansDecide 1) 2 b twoCycleB := by
  classical
  refine ⟨pathB, fun _ => false, fun _ => true, isPathFamily_pathB, fun _ => ⟨rfl, rfl⟩, Or.inr ?_⟩
  simpa [ansDecide] using hasPrescribedLinkage_pathB

/-- The arcs of the `2`-cycle on `Bool`, each once. -/
def esB : List (Bool × Bool) := [(false, true), (true, false)]

theorem esB_nodup : esB.Nodup := by decide

theorem esB_toFinset : esB.toFinset = twoCycleB.arcs := by decide

/-- A single vertex has no haven of order `2` (`D - V(D)` has no strong component). -/
theorem not_hasHaven_pointB : ¬ HasHaven pointB 2 := by
  rintro ⟨β, h₁, -⟩
  have := h₁ {false} (by simp [pointB]) (by simp)
  obtain ⟨v, hv⟩ := this.2.1.1
  simp [pointB] at hv

theorem longCycleR_one_two : longCycleR 1 2 = 2 := by decide

/-- In `completeD n` (`n ≥ 2`), the family of the single path `0 → 1`; its residual digraph is
`completeD n`, which has a haven of every order `q ≤ n`. -/
theorem exists_pathFamily_completeD {n : ℕ} (hn : 2 ≤ n) {q : ℕ} (hq : q ≤ n) :
    ∃ P : Fin 1 → List (Fin n), IsPathFamily (completeD n) 2 P ∧
      HasHaven (familyResidual (completeD n) P) q := by
  refine ⟨fun _ => [⟨0, by omega⟩, ⟨1, by omega⟩], ⟨fun _ => ⟨isPath_pair.2 (mem_completeD_arcs.2
    (by simp [Fin.ext_iff])), rfl⟩, fun i j h => absurd (Subsingleton.elim i j) h⟩, ?_⟩
  rw [familyResidual_pairs]
  exact hasHaven_completeD hq

/-! #### One refinement of the width test -/

theorem twoPoints_minus_zero_verts : (twoPoints.deleteVerts {0}).verts = {1} := by decide

theorem isStrongComponent_twoPoints_minus_zero : IsStrongComponent (twoPoints.deleteVerts {0}) {1} :=
  isStrongComponent_of_verts_eq_singleton twoPoints_minus_zero_verts

theorem isStrongComponent_twoPoints_B :
    IsStrongComponent (((twoPoints.deleteVerts {0}).induce {1}).deleteVerts ∅) {1} :=
  isStrongComponent_of_verts_eq_singleton (by decide)

/-- Refining the trivial decomposition of two isolated vertices with `T = ∅`, `X = {0}`: the only new
bag is `{1}`. -/
theorem refinementBags_twoPoints : refinementBags twoPoints ∅ {0} twoPoints.verts = {{1}} := by
  ext B
  simp only [refinementBags, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
  constructor
  · rintro ⟨-, C, hC, hB, -⟩
    rw [isStrongComponent_iff_of_verts_eq_singleton twoPoints_minus_zero_verts] at hC
    subst hC
    exact (isStrongComponent_iff_of_verts_eq_singleton (by decide) B).1 hB
  · rintro rfl
    exact ⟨by decide, {1}, isStrongComponent_twoPoints_minus_zero, isStrongComponent_twoPoints_B,
      by decide⟩

/-- The bags of the refined decomposition: `Ω'_0 = {0}`, `Ω'_1 = {1}`. -/
def refOmega : ℕ → Finset ℕ := fun u => if u = 0 then {0} else {1}

theorem isArborealDecomp_twoPoints :
    IsArborealDecomp twoPoints pointD (fun _ => ∅) (fun _ => twoPoints.verts) :=
  isArborealDecomp_point twoPoints ⟨0, by decide⟩

/-- One iteration of the width test on two isolated vertices: the root `0` is refined with `T = ∅`
and `X = {0}`; the new child `1` gets the bag `{1}` and the guard `Θ'_{01} = {0}`. -/
theorem isRefinement_twoPoints :
    IsRefinement twoPoints pointD (fun _ => ∅) (fun _ => twoPoints.verts) 0 ∅ {0} (fun _ => 1) arcD
      (fun _ => {0}) refOmega := by
  refine ⟨by simp, by simp, Or.inr ⟨fun x => by simp, rfl⟩, by decide, ⟨0, by decide⟩, by decide,
    ?_, ?_, ?_, ?_, ?_, by decide, ?_, by simp, ?_⟩ <;> try rw [refinementBags_twoPoints]
  · simp
  · simp
  · decide
  · decide
  · intro u hu hne
    simp only [pointD_verts, Finset.mem_singleton] at hu
    exact absurd hu hne
  · intro B hB
    rw [Finset.mem_singleton] at hB
    subst hB
    decide
  · intro B hB
    rw [Finset.mem_singleton] at hB
    subst hB
    exact ⟨{1}, isStrongComponent_twoPoints_minus_zero, subset_rfl, by decide⟩

/-! #### The arc `0 → 1` and its two-node decomposition -/

/-- In the single arc `0 → 1`, `{1}` is a strong component (no path from `1` to `0`). -/
theorem isStrongComponent_arcD_one : IsStrongComponent arcD {1} := by
  refine ⟨by decide, ⟨⟨1, by decide⟩, fun a ha b hb => ?_⟩, fun Y hY hYD hsc => ?_⟩
  · simp only [Digraph.induce_verts, Finset.mem_inter, Finset.mem_singleton] at ha hb
    rw [ha.2, hb.2]
    exact LibCopy.Reachable.refl (by decide)
  · obtain ⟨w, hwY, hw⟩ := Finset.exists_of_ssubset hY
    have hw0 : w = 0 := by
      have := hYD hwY
      simp only [arcD_verts, Finset.mem_insert, Finset.mem_singleton] at this hw
      omega
    subst hw0
    have h1 : (1 : ℕ) ∈ (arcD.induce Y).verts :=
      Finset.mem_inter.2 ⟨by decide, hY.1 (Finset.mem_singleton_self 1)⟩
    have h0 : (0 : ℕ) ∈ (arcD.induce Y).verts := Finset.mem_inter.2 ⟨by decide, hwY⟩
    obtain ⟨Q, hQ, hs, he⟩ := hsc.2 1 h1 0 h0
    rw [arcD_walk_from_one (IsWalk.mono (induce_isSubgraph _ _) hQ.1) hs] at he
    exact absurd (endsAt_singleton.1 he) (by decide)

theorem incidentGuards_arcD : incidentGuards arcD (fun _ => (∅ : Finset ℕ)) 0 = ∅ := by
  decide

/-- At the root of the two-node decomposition of `arcD`, the union below the only arc leaving it is
`{1}`, the vertex set of a strong component of `D - Θ^0 = D`. -/
theorem arcD_numbering_hyp :
    ∀ e ∈ arcD.arcs, e.1 = 0 → IsStrongComponent (arcD.deleteVerts (incidentGuards arcD (fun _ => ∅) 0))
      ((subtreeBelow arcD e).biUnion (fun y => {y})) := by
  intro e he _
  rw [arcD_arcs, Finset.mem_singleton] at he
  subst he
  rw [incidentGuards_arcD, Digraph.deleteVerts_empty, subtreeBelow_arcD, Finset.singleton_biUnion]
  exact isStrongComponent_arcD_one

/-- The cycle-free digraph `(cycleD 2) - (0,1)`. -/
theorem not_hasLongCyclePacking_cycleD_two_deleteArc :
    ¬ HasLongCyclePacking ((cycleD 2).deleteArc (0, 1)) 1 2 :=
  not_hasLongCyclePacking_of_isAcyclic (isAcyclic_of_no_two_arcs (by decide)) le_rfl

end AlgAux

open AlgAux

/-! ### Non-vacuity of the hypotheses: `Paper.Statements.Algorithms`

Claims without hypotheses (nothing to witness): `sec_algorithms.nonempty_components_required`,
`par_jrst_correctness.general_fail`, `par_jrst_correctness.predecomp_insufficient`,
`par_jrst_correctness.not_from_nice` (existential claims); `fig_jrst_example.decomp`,
`fig_jrst_example.nice`, `fig_jrst_example.no_numbering` (closed claims);
`prop_jrst_linkage.step_jrst_bound`, `prop_jrst_linkage.step_exponent`,
`thm_long_cycle_algorithm.step_remark_direct`, `thm_long_cycle_algorithm.step_cost_per_family`,
`par_jrst_correctness.exponent` (arithmetic identities for all values);
`thm_long_cycle_algorithm.step_enum_count`, `sec_algorithms.clms_havens` (binders only; an evaluation
of the reading of `sec_algorithms.clms_havens` is at the end). The first conjunct of
`sec_algorithms.cycle_packing_l2` has binders only. -/

/-- The `2`-cycle (bidirected complete digraph on `2` vertices) has a haven of order `2`. -/
theorem prop_haven_dtw_hyps : ∃ (q : ℕ) (D : Digraph (Fin 2)), HasHaven D q :=
  ⟨2, completeD 2, hasHaven_completeD le_rfl⟩

theorem prop_clms_width_test_hyps : ∃ (D : Digraph ℕ) (q : ℕ), D.verts.Nonempty ∧ 1 ≤ q :=
  ⟨pointD, 1, ⟨0, by simp⟩, le_rfl⟩

/-- A haven of order `p(2) + 1`: the bidirected complete digraph on `p(2) + 1` vertices. -/
theorem sec_algorithms_haven_gives_grid_hyps :
    ∃ (r n : ℕ) (D : Digraph (Fin n)), 2 ≤ r ∧ HasHaven D (pk r + 1) :=
  ⟨2, pk 2 + 1, completeD _, le_rfl, hasHaven_completeD le_rfl⟩

/-- `k = 1`, `w = 0`; the inner hypotheses (under the answer function): the arc `0 → 1` with its
two-node decomposition of width `0`, `x_1 = 0`, `y_1 = 1`. -/
theorem prop_jrst_linkage_hyps :
    ∃ (k w : ℕ), 1 ≤ k ∧ ∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ)
      (x y : Fin k → ℕ), IsArborealDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω ≤ (w : ℤ) ∧
        ∀ i, x i ∈ D.verts ∧ y i ∈ D.verts :=
  ⟨1, 0, le_rfl, arcD, arcD, _, _, fun _ => 0, fun _ => 1, isArborealDecomp_arcD, by decide,
    fun _ => ⟨show (0 : ℕ) ∈ arcD.verts by decide, show (1 : ℕ) ∈ arcD.verts by decide⟩⟩

theorem prop_jrst_linkage_step_problem_inclusion_hyps :
    ∃ (_D : Digraph ℕ) (k : ℕ) (_x _y : Fin k → ℕ), 1 ≤ k :=
  ⟨arcD, 1, fun _ => 0, fun _ => 1, le_rfl⟩

theorem prop_jrst_linkage_step_nonempty_hyps :
    ∃ (D : Digraph ℕ) (k : ℕ) (x : Fin k → ℕ), 1 ≤ k ∧ ∀ i, x i ∈ D.verts :=
  ⟨arcD, 1, fun _ => 0, le_rfl, fun _ => show (0 : ℕ) ∈ arcD.verts by decide⟩

theorem prop_jrst_linkage_step_no_haven_hyps :
    ∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ) (w : ℕ),
      IsArborealDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω ≤ (w : ℤ) :=
  ⟨arcD, arcD, _, _, 0, isArborealDecomp_arcD, by decide⟩

/-- The width test on `Bool`, the single vertex `false` (no haven of order `2`), `w = 0`. -/
theorem prop_jrst_linkage_step_width_hyps :
    ∃ (reportsHaven : Digraph Bool → ℕ → Prop)
      (decomp : Digraph Bool → ℕ → Digraph ℕ × (ℕ × ℕ → Finset Bool) × (ℕ → Finset Bool))
      (D : Digraph Bool) (w : ℕ),
      IsWidthTestOutcome reportsHaven decomp ∧ D.verts.Nonempty ∧ ¬ HasHaven D (w + 2) :=
  ⟨_, decompB, pointB, 0, isWidthTestOutcome_bool, ⟨false, by simp [pointB]⟩, not_hasHaven_pointB⟩

/-- `k = 1`, `ℓ = 2`; on `Bool`: the width test `isWidthTestOutcome_bool`, the linkage algorithm
`ansDecide`, the `2`-cycle, its two arcs, and a yes answer of the decision algorithm; for the second
conjunct, `c = 0`. -/
theorem thm_long_cycle_algorithm_hyps :
    (∃ k ℓ : ℕ, 1 ≤ k ∧ 2 ≤ ℓ ∧ ∃ (reportsHaven : Digraph Bool → ℕ → Prop)
      (decomp : Digraph Bool → ℕ → Digraph ℕ × (ℕ × ℕ → Finset Bool) × (ℕ → Finset Bool))
      (ans : Digraph Bool → Digraph ℕ → (ℕ × ℕ → Finset Bool) → (ℕ → Finset Bool) → (Fin k → Bool) →
        (Fin k → Bool) → Bool) (D : Digraph Bool) (es : List (Bool × Bool)),
      IsWidthTestOutcome reportsHaven decomp ∧ IsLinkageAnswer k (3 * pk (longCycleR k ℓ) + 1) ans ∧
        es.Nodup ∧ es.toFinset = D.arcs ∧
        LongCycleDecision reportsHaven decomp k ans ℓ (pk (longCycleR k ℓ)) D) ∧
    ∃ c : ℝ, 0 ≤ c ∧ ∃ k ℓ : ℕ, 1 ≤ k ∧ 2 ≤ ℓ :=
  ⟨⟨1, 2, le_rfl, le_rfl, _, decompB, ansDecide 1, twoCycleB, esB, isWidthTestOutcome_bool,
    isLinkageAnswer_decide _ _, esB_nodup, esB_toFinset, longCycleDecision_twoCycleB _⟩, 0, le_rfl, 1,
    2, le_rfl, le_rfl⟩

theorem thm_long_cycle_algorithm_step_b_pos_hyps : ∃ k ℓ : ℕ, 1 ≤ k ∧ 2 ≤ ℓ := ⟨1, 2, le_rfl, le_rfl⟩

/-- `k = 1`, `ℓ = 2`, the bidirected complete digraph on `p(2) + 2` vertices, the path `0 → 1`; the
residual digraph has a haven of order `p(r) + 1`. -/
theorem thm_long_cycle_algorithm_step_haven_branch_hyps :
    ∃ (k ℓ n : ℕ) (D : Digraph (Fin n)) (P : Fin k → List (Fin n)), 1 ≤ k ∧ 2 ≤ ℓ ∧
      IsPathFamily D ℓ P ∧ HasHaven (familyResidual D P) (pk (longCycleR k ℓ) + 1) := by
  have hq : pk (longCycleR 1 2) + 1 ≤ pk 2 + 2 := by
    rw [longCycleR_one_two]; exact Nat.add_le_add_left (by norm_num : 1 ≤ 2) (pk 2)
  obtain ⟨P, h₁, h₂⟩ := exists_pathFamily_completeD (Nat.le_add_left 2 (pk 2)) hq
  exact ⟨1, 2, pk 2 + 2, completeD _, P, le_rfl, le_rfl, h₁, h₂⟩

/-- `thm_long_cycle_algorithm.step_dtw_Dprime` has the hypotheses of `step_haven_branch`. -/
theorem thm_long_cycle_algorithm_step_dtw_Dprime_hyps :
    ∃ (k ℓ n : ℕ) (D : Digraph (Fin n)) (P : Fin k → List (Fin n)), 1 ≤ k ∧ 2 ≤ ℓ ∧
      IsPathFamily D ℓ P ∧ HasHaven (familyResidual D P) (pk (longCycleR k ℓ) + 1) :=
  thm_long_cycle_algorithm_step_haven_branch_hyps

/-- The path `(0,0) → (0,1) → (0,2)`, whose vertices are not vertices of a cylindrical grid `G_k`
(those have both coordinates at least `1`). -/
def pathOffGrid : Digraph (ℕ × ℕ) :=
  ⟨{(0, 0), (0, 1), (0, 2)}, {((0, 0), (0, 1)), ((0, 1), (0, 2))}, by decide, by decide⟩

/-- `thm_long_cycle_algorithm.step_minor_of_subgraph`, inner hypothesis, in the situation of the paper:
`k = 1`, `ℓ = 3` (`r = longCycleR 1 3 = 2`), `D = G_2 ∪ pathOffGrid`, and the family of the path
`(0,0), (0,1), (0,2)`, which has exactly `3` vertices (an enumerated family, `IsPathFamily D 3 P`). The
residual digraph `D' = D - {(0,1)}` is a proper subgraph of `D` (the inner vertex of the path is deleted),
and it contains `G_2` as a subgraph, hence as a butterfly minor. -/
theorem thm_long_cycle_algorithm_step_minor_of_subgraph_hyps :
    ∃ (k ℓ : ℕ) (D : Digraph (ℕ × ℕ)) (P : Fin k → List (ℕ × ℕ)),
      IsPathFamily D ℓ P ∧ familyResidual D P ≠ D ∧
      IsButterflyMinor (cylGrid (longCycleR k ℓ)) (familyResidual D P) := by
  refine ⟨1, 3, (cylGrid 2).union pathOffGrid, fun _ => [(0, 0), (0, 1), (0, 2)], ?_, ?_, ?_⟩
  · refine ⟨fun _ => ⟨?_, rfl⟩, fun i j h => absurd (Subsingleton.elim i j) h⟩
    show IsPath _ [(0, 0), (0, 1), (0, 2)]
    unfold IsPath IsWalk
    decide
  · intro h
    have := congrArg Digraph.verts h
    revert this
    decide
  · have hr : longCycleR 1 3 = 2 := by decide
    rw [hr]
    refine ⟨cylGrid 2, cylGrid 2, ?_, ButterflyContracts.refl _, id, Set.bijOn_id _,
      fun _ _ _ _ => Iff.rfl⟩
    unfold Digraph.IsSubgraph
    decide

theorem thm_long_cycle_algorithm_step_decision_correct_hyps :
    ∃ (k ℓ : ℕ) (reportsHaven : Digraph Bool → ℕ → Prop)
      (decomp : Digraph Bool → ℕ → Digraph ℕ × (ℕ × ℕ → Finset Bool) × (ℕ → Finset Bool))
      (ans : Digraph Bool → Digraph ℕ → (ℕ × ℕ → Finset Bool) → (ℕ → Finset Bool) → (Fin k → Bool) →
        (Fin k → Bool) → Bool), 1 ≤ k ∧ 2 ≤ ℓ ∧
      IsWidthTestOutcome reportsHaven decomp ∧ IsLinkageAnswer k (3 * pk (longCycleR k ℓ) + 1) ans :=
  ⟨1, 2, _, decompB, ansDecide 1, le_rfl, le_rfl, isWidthTestOutcome_bool, isLinkageAnswer_decide _ _⟩

/-- `k = 1`, `ℓ = 2`, and the polynomial `pPk`, which agrees with `p` at every integer `m ≥ 2`. -/
theorem thm_long_cycle_algorithm_step_poly_exponent_hyps :
    ∃ k ℓ : ℕ, 1 ≤ k ∧ 2 ≤ ℓ ∧ ∃ P : ℚ[X], ∀ m : ℕ, 2 ≤ m → P.eval (m : ℚ) = (pk m : ℚ) :=
  ⟨1, 2, le_rfl, le_rfl, pPk, fun _ hm => eval_pPk hm⟩

/-- The second conjunct: `c = 0`, `k = 1`. -/
theorem sec_algorithms_cycle_packing_l2_hyps : ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ, 1 ≤ k :=
  ⟨0, le_rfl, 1, le_rfl⟩

theorem thm_long_cycle_algorithm_step_ends_distinct_hyps :
    ∃ (D : Digraph ℕ) (ℓ : ℕ) (P : List ℕ) (s t : ℕ), 2 ≤ ℓ ∧ IsPath D P ∧ P.length = ℓ ∧
      StartsAt P s ∧ EndsAt P t :=
  ⟨arcD, 2, [0, 1], 0, 1, le_rfl, isPath_arcD, rfl, rfl, rfl⟩

theorem thm_long_cycle_algorithm_step_Dprime_verts_hyps :
    ∃ (D : Digraph Bool) (k ℓ : ℕ) (P : Fin k → List Bool) (s t : Fin k → Bool), 2 ≤ ℓ ∧
      IsPathFamily D ℓ P ∧ ∀ i, StartsAt (P i) (s i) ∧ EndsAt (P i) (t i) :=
  ⟨twoCycleB, 1, 2, pathB, fun _ => false, fun _ => true, le_rfl, isPathFamily_pathB,
    fun _ => ⟨rfl, rfl⟩⟩

theorem thm_long_cycle_algorithm_step_grid_cycles_hyps :
    ∃ r k ℓ : ℕ, 2 ≤ r ∧ k ≤ r ∧ ℓ ≤ 2 * r := ⟨2, 2, 4, le_rfl, le_rfl, le_rfl⟩

theorem thm_long_cycle_algorithm_step_decomp_width_hyps :
    ∃ (reportsHaven : Digraph Bool → ℕ → Prop)
      (decomp : Digraph Bool → ℕ → Digraph ℕ × (ℕ × ℕ → Finset Bool) × (ℕ → Finset Bool))
      (D' : Digraph Bool) (b : ℕ),
      IsWidthTestOutcome reportsHaven decomp ∧ D'.verts.Nonempty ∧ ¬ reportsHaven D' (b + 1) :=
  ⟨_, decompB, twoCycleB, 0, isWidthTestOutcome_bool, ⟨false, by decide⟩, id⟩

theorem thm_long_cycle_algorithm_step_yes_correct_hyps :
    ∃ (D : Digraph Bool) (k ℓ : ℕ) (P : Fin k → List Bool) (s t : Fin k → Bool), 1 ≤ k ∧ 2 ≤ ℓ ∧
      IsPathFamily D ℓ P ∧ (∀ i, StartsAt (P i) (s i) ∧ EndsAt (P i) (t i)) ∧
      HasPrescribedLinkage (familyResidual D P) t s :=
  ⟨twoCycleB, 1, 2, pathB, fun _ => false, fun _ => true, le_rfl, le_rfl, isPathFamily_pathB,
    fun _ => ⟨rfl, rfl⟩, hasPrescribedLinkage_pathB⟩

theorem thm_long_cycle_algorithm_step_no_correct_hyps :
    ∃ (D : Digraph Bool) (k ℓ : ℕ), 2 ≤ ℓ ∧ HasLongCyclePacking D k ℓ :=
  ⟨twoCycleB, 1, 2, le_rfl, hasLongCyclePacking_twoCycleB⟩

theorem thm_long_cycle_algorithm_step_decision_time_hyps :
    (∃ (n c₀ c₁ : ℝ) (_k _ℓ _b : ℕ), 1 ≤ n ∧ 0 ≤ c₁ ∧ c₀ ≤ c₁) ∧
      ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∃ k ℓ b : ℕ, 1 ≤ k ∧ 2 ≤ ℓ ∧ 1 ≤ b :=
  ⟨⟨1, 0, 0, 1, 2, 1, le_rfl, le_rfl, le_rfl⟩, 0, le_rfl, 1, 2, 1, le_rfl, le_rfl, le_rfl⟩

/-- `k = 1`, `ℓ = 2`: (1) the `2`-cycle in itself; (2) the `2`-cycle minus the arc `01`, which is
acyclic. -/
theorem thm_long_cycle_algorithm_step_monotone_hyps :
    ∃ k ℓ : ℕ, (∃ F F' : Digraph ℕ, F.IsSubgraph F' ∧ HasLongCyclePacking F k ℓ) ∧
      ∃ (F F' : Digraph ℕ) (e : ℕ × ℕ), F'.IsSubgraph F ∧ ¬ HasLongCyclePacking (F.deleteArc e) k ℓ :=
  ⟨1, 2, ⟨cycleD 2, cycleD 2, isSubgraph_refl _, hasLongCyclePacking_cycleD_two⟩, cycleD 2, cycleD 2,
    (0, 1), isSubgraph_refl _, not_hasLongCyclePacking_cycleD_two_deleteArc⟩

/-- `k = 1`, `ℓ = 2`, the exact decision, the `2`-cycle on `Bool` and its two arcs. -/
theorem thm_long_cycle_algorithm_step_minimal_hyps :
    ∃ (k ℓ : ℕ) (dec : Digraph Bool → Prop) (D : Digraph Bool) (es : List (Bool × Bool)),
      (∀ F, dec F ↔ HasLongCyclePacking F k ℓ) ∧ HasLongCyclePacking D k ℓ ∧ es.Nodup ∧
        es.toFinset = D.arcs :=
  ⟨1, 2, fun F => HasLongCyclePacking F 1 2, twoCycleB, esB, fun _ => Iff.rfl,
    hasLongCyclePacking_twoCycleB, esB_nodup, esB_toFinset⟩

/-- The `2`-cycle on `Bool` with its cycle (`k = 1`, `ℓ = 2`): every such family uses both arcs. -/
theorem thm_long_cycle_algorithm_step_read_cycles_hyps :
    ∃ (k ℓ : ℕ) (F : Digraph Bool) (C : Finset (List Bool)),
      IsCyclePacking F C ∧ C.card = k ∧ (∀ c ∈ C, ℓ ≤ c.length) ∧
      ∀ C' : Finset (List Bool), IsCyclePacking F C' → C'.card = k → (∀ c ∈ C', ℓ ≤ c.length) →
        ∀ e ∈ F.arcs, ∃ c ∈ C', e ∈ (cycleGraph c).arcs := by
  refine ⟨1, 2, twoCycleB, {[false, true]}, ⟨by simpa using isCycle_twoCycleB, by simp⟩, by simp,
    by simp, fun C' hC' hcard _ e he => ?_⟩
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hcard
  refine ⟨c, Finset.mem_singleton_self c, ?_⟩
  rcases eq_of_isCycle_twoCycleB (hC'.1 c (Finset.mem_singleton_self c)) with rfl | rfl <;>
    revert e he <;> decide

theorem thm_long_cycle_algorithm_step_calls_hyps : ∃ D : Digraph ℕ, 1 ≤ D.verts.card :=
  ⟨pointD, by simp⟩

theorem thm_long_cycle_algorithm_step_total_hyps :
    ∃ (n c₂ : ℝ) (m : ℕ), 1 ≤ n ∧ 0 ≤ c₂ ∧ 2 ≤ m := ⟨1, 0, 2, le_rfl, le_rfl, le_rfl⟩

/-- The arc `0 → 1` with its two-node decomposition, at the root `0`: the union below the arc `01` is
`{1}`, a strong component of `D - Θ^0`. -/
theorem par_jrst_correctness_numbering_exists_hyps :
    ∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ) (y : ℕ),
      IsArborealDecomp D Y Θ Ω ∧ y ∈ Y.verts ∧
      ∀ e ∈ Y.arcs, e.1 = y →
        IsStrongComponent (D.deleteVerts (incidentGuards Y Θ y)) ((subtreeBelow Y e).biUnion Ω) :=
  ⟨arcD, arcD, _, _, 0, isArborealDecomp_arcD, by decide, arcD_numbering_hyp⟩

theorem par_jrst_correctness_sc_normal_iff_component_hyps :
    ∃ (D : Digraph ℕ) (_Θ S : Finset ℕ), S ⊆ D.verts := ⟨arcD, ∅, {1}, by decide⟩

/-- (1) the single vertex with the trivial decomposition; (2) the refinement of two isolated
vertices. -/
theorem par_jrst_correctness_refinement_is_decomp_hyps :
    (∃ (D : Digraph ℕ) (Y : Digraph ℕ) (_Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ),
      D.verts.Nonempty ∧ IsTrivialDecomp D Y Ω) ∧
    ∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ) (y : ℕ)
      (T X : Finset ℕ) (z : Finset ℕ → ℕ) (Y' : Digraph ℕ) (Θ' : ℕ × ℕ → Finset ℕ) (Ω' : ℕ → Finset ℕ),
      IsArborealDecomp D Y Θ Ω ∧ IsRefinement D Y Θ Ω y T X z Y' Θ' Ω' :=
  ⟨⟨pointD, pointD, fun _ => ∅, fun _ => pointD.verts, ⟨0, by simp⟩, ⟨0, rfl, rfl, rfl⟩⟩,
    twoPoints, pointD, _, _, 0, ∅, {0}, _, arcD, _, _, isArborealDecomp_twoPoints, isRefinement_twoPoints⟩

/-- Two isolated vertices; the trivial decomposition, at which the width test with the threshold
`m = 3` stops (its only node has `|Ω_0 ∪ ⋃Θ_e| = 2 < 3`). -/
theorem par_jrst_correctness_width_test_property_hyps :
    ∃ (D : Digraph ℕ) (m : ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ),
      D.verts.Nonempty ∧ WidthTestBuilds D m Y Θ Ω ∧
      ∀ y ∈ Y.verts, (∀ e ∈ Y.arcs, e.1 ≠ y) → (nodeBag Y Θ Ω y).card < m := by
  refine ⟨twoPoints, 3, pointD, fun _ => ∅, fun _ => twoPoints.verts, ⟨0, by decide⟩,
    WidthTestBuilds.start _ _ _ ⟨0, rfl, rfl, rfl⟩, fun y hy _ => ?_⟩
  simp only [pointD_verts, Finset.mem_singleton] at hy
  subst hy
  decide

theorem par_jrst_correctness_step_B_disjoint_hyps :
    ∃ (D : Digraph ℕ) (X T C B : Finset ℕ), IsStrongComponent (D.deleteVerts X) C ∧
      IsStrongComponent (((D.deleteVerts X).induce C).deleteVerts T) B :=
  ⟨twoPoints, {0}, ∅, {1}, {1}, isStrongComponent_twoPoints_minus_zero, isStrongComponent_twoPoints_B⟩

theorem par_jrst_correctness_step_theta_y_hyps :
    ∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ) (y : ℕ)
      (T X : Finset ℕ) (z : Finset ℕ → ℕ) (Y' : Digraph ℕ) (Θ' : ℕ × ℕ → Finset ℕ) (Ω' : ℕ → Finset ℕ),
      IsArborealDecomp D Y Θ Ω ∧ IsRefinement D Y Θ Ω y T X z Y' Θ' Ω' :=
  par_jrst_correctness_refinement_is_decomp_hyps.2

theorem par_jrst_correctness_step_B_component_hyps :
    ∃ (D : Digraph ℕ) (X T C B : Finset ℕ), IsStrongComponent (D.deleteVerts X) C ∧
      IsStrongComponent (((D.deleteVerts X).induce C).deleteVerts T) B :=
  par_jrst_correctness_step_B_disjoint_hyps

theorem par_jrst_correctness_step_later_iterations_hyps :
    ∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ) (y : ℕ)
      (T X : Finset ℕ) (z : Finset ℕ → ℕ) (Y' : Digraph ℕ) (Θ' : ℕ × ℕ → Finset ℕ) (Ω' : ℕ → Finset ℕ),
      IsArborealDecomp D Y Θ Ω ∧ IsRefinement D Y Θ Ω y T X z Y' Θ' Ω' :=
  par_jrst_correctness_refinement_is_decomp_hyps.2

/-- `par_jrst_correctness.step_cover`: the refinement of two isolated vertices. -/
theorem par_jrst_correctness_step_cover_hyps :
    ∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ) (y : ℕ)
      (T X : Finset ℕ) (z : Finset ℕ → ℕ) (Y' : Digraph ℕ) (Θ' : ℕ × ℕ → Finset ℕ) (Ω' : ℕ → Finset ℕ),
      IsArborealDecomp D Y Θ Ω ∧ IsRefinement D Y Θ Ω y T X z Y' Θ' Ω' :=
  par_jrst_correctness_refinement_is_decomp_hyps.2

/-! ### The witnesses fit the claims -/

section Fit

example (h : Paper.Statements.prop_haven_dtw) : True := by
  obtain ⟨q, D, hD⟩ := prop_haven_dtw_hyps
  have _ := h q (Fin 2) D hD
  trivial

example (h : Paper.Statements.prop_clms_width_test) : True := by
  obtain ⟨D, q, hD, hq⟩ := prop_clms_width_test_hyps
  have _ := h ℕ D hD q hq
  trivial

example (h : Paper.Statements.sec_algorithms.haven_gives_grid) : True := by
  obtain ⟨r, n, D, hr, hD⟩ := sec_algorithms_haven_gives_grid_hyps
  have _ := h r hr (Fin n) D hD
  trivial

example (h : Paper.Statements.prop_jrst_linkage) : True := by
  obtain ⟨k, w, hk, D, Y, Θ, Ω, x, y, h₁, h₂, h₃⟩ := prop_jrst_linkage_hyps
  obtain ⟨ans, hans⟩ := h k w hk ℕ
  have _ := hans D Y Θ Ω x y h₁ h₂ h₃
  trivial

example (h : Paper.Statements.prop_jrst_linkage.step_problem_inclusion) : True := by
  obtain ⟨D, k, x, y, hk⟩ := prop_jrst_linkage_step_problem_inclusion_hyps
  have _ := h ℕ k D x y hk
  trivial

example (h : Paper.Statements.prop_jrst_linkage.step_nonempty) : True := by
  obtain ⟨D, k, x, hk, hx⟩ := prop_jrst_linkage_step_nonempty_hyps
  have _ := h ℕ k 0 D x hk hx
  trivial

example (h : Paper.Statements.prop_jrst_linkage.step_no_haven) : True := by
  obtain ⟨D, Y, Θ, Ω, w, h₁, h₂⟩ := prop_jrst_linkage_step_no_haven_hyps
  have _ := h ℕ D Y Θ Ω w h₁ h₂
  trivial

example (h : Paper.Statements.prop_jrst_linkage.step_width) : True := by
  obtain ⟨rh, dc, D, w, h₁, h₂, h₃⟩ := prop_jrst_linkage_step_width_hyps
  have _ := h Bool rh dc h₁ D w h₂ h₃
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm) : True := by
  obtain ⟨⟨k, ℓ, hk, hℓ, rh, dc, ans, D, es, h₁, h₂, h₃, h₄, h₅⟩, c, hc, k', ℓ', hk', hℓ'⟩ :=
    thm_long_cycle_algorithm_hyps
  have _ := ((h.1 k ℓ hk hℓ Bool).2.2 rh dc h₁ ans h₂).2 D es h₃ h₄ h₅
  obtain ⟨Q, hQ⟩ := h.2 c hc
  have _ := hQ k' ℓ' hk' hℓ'
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm.step_b_pos) : True := by
  obtain ⟨k, ℓ, hk, hℓ⟩ := thm_long_cycle_algorithm_step_b_pos_hyps
  have _ := h k ℓ hk hℓ
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm.step_haven_branch) : True := by
  obtain ⟨k, ℓ, n, D, P, hk, hℓ, h₁, h₂⟩ := thm_long_cycle_algorithm_step_haven_branch_hyps
  have _ := h k ℓ hk hℓ (Fin n) D P h₁ h₂
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm.step_dtw_Dprime) : True := by
  obtain ⟨k, ℓ, n, D, P, hk, hℓ, h₁, h₂⟩ := thm_long_cycle_algorithm_step_dtw_Dprime_hyps
  have _ := h k ℓ hk hℓ (Fin n) D P h₁ h₂
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm.step_minor_of_subgraph) : True := by
  obtain ⟨k, ℓ, D, P, -, -, h₁⟩ := thm_long_cycle_algorithm_step_minor_of_subgraph_hyps
  have _ := (h k ℓ (ℕ × ℕ) D P).2 h₁
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm.step_decision_correct) : True := by
  obtain ⟨k, ℓ, rh, dc, ans, hk, hℓ, h₁, h₂⟩ := thm_long_cycle_algorithm_step_decision_correct_hyps
  have _ := h k ℓ hk hℓ Bool rh dc h₁ ans h₂ twoCycleB
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm.step_poly_exponent) : True := by
  obtain ⟨k, ℓ, hk, hℓ, P, hP⟩ := thm_long_cycle_algorithm_step_poly_exponent_hyps
  have _ := (h k ℓ hk hℓ).2.2.2 P hP
  trivial

example (h : Paper.Statements.sec_algorithms.cycle_packing_l2) : True := by
  obtain ⟨c, hc, k, hk⟩ := sec_algorithms_cycle_packing_l2_hyps
  obtain ⟨Q, hQ⟩ := h.2 c hc
  have _ := hQ k hk
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm.step_ends_distinct) : True := by
  obtain ⟨D, ℓ, P, s, t, h₁, h₂, h₃, h₄, h₅⟩ := thm_long_cycle_algorithm_step_ends_distinct_hyps
  have _ := h ℕ D ℓ P s t h₁ h₂ h₃ h₄ h₅
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm.step_Dprime_verts) : True := by
  obtain ⟨D, k, ℓ, P, s, t, h₁, h₂, h₃⟩ := thm_long_cycle_algorithm_step_Dprime_verts_hyps
  have _ := h Bool D k ℓ P s t h₁ h₂ h₃
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm.step_grid_cycles) : True := by
  obtain ⟨r, k, ℓ, h₁, h₂, h₃⟩ := thm_long_cycle_algorithm_step_grid_cycles_hyps
  have _ := h r k ℓ h₁ h₂ h₃
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm.step_decomp_width) : True := by
  obtain ⟨rh, dc, D', b, h₁, h₂, h₃⟩ := thm_long_cycle_algorithm_step_decomp_width_hyps
  have _ := h Bool rh dc h₁ D' b h₂ h₃
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm.step_yes_correct) : True := by
  obtain ⟨D, k, ℓ, P, s, t, hk, hℓ, h₁, h₂, h₃⟩ := thm_long_cycle_algorithm_step_yes_correct_hyps
  have _ := h Bool D k ℓ P s t hk hℓ h₁ h₂ h₃
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm.step_no_correct) : True := by
  obtain ⟨D, k, ℓ, hℓ, h₁⟩ := thm_long_cycle_algorithm_step_no_correct_hyps
  have _ := h Bool D k ℓ hℓ h₁
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm.step_decision_time) : True := by
  obtain ⟨⟨n, c₀, c₁, k, ℓ, b, h₁, h₂, h₃⟩, c₁', hc₁', k', ℓ', b', hk', hℓ', hb'⟩ :=
    thm_long_cycle_algorithm_step_decision_time_hyps
  have _ := h.1 n c₀ c₁ k ℓ b h₁ h₂ h₃
  obtain ⟨c₂, hc₂⟩ := h.2 c₁' hc₁'
  have _ := hc₂ k' ℓ' b' hk' hℓ' hb'
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm.step_monotone) : True := by
  obtain ⟨k, ℓ, ⟨F, F', h₁, h₂⟩, G, G', e, h₃, h₄⟩ := thm_long_cycle_algorithm_step_monotone_hyps
  have _ := (h ℕ k ℓ).1 F F' h₁ h₂
  have _ := (h ℕ k ℓ).2 G G' e h₃ h₄
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm.step_minimal) : True := by
  obtain ⟨k, ℓ, dec, D, es, h₁, h₂, h₃, h₄⟩ := thm_long_cycle_algorithm_step_minimal_hyps
  have _ := h Bool k ℓ dec D es h₁ h₂ h₃ h₄
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm.step_read_cycles) : True := by
  obtain ⟨k, ℓ, F, C, h₁, h₂, h₃, h₄⟩ := thm_long_cycle_algorithm_step_read_cycles_hyps
  have _ := h Bool k ℓ F C h₁ h₂ h₃ h₄
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm.step_calls) : True := by
  obtain ⟨D, hD⟩ := thm_long_cycle_algorithm_step_calls_hyps
  have _ := h ℕ D hD
  trivial

example (h : Paper.Statements.thm_long_cycle_algorithm.step_total) : True := by
  obtain ⟨n, c₂, m, h₁, h₂, h₃⟩ := thm_long_cycle_algorithm_step_total_hyps
  have _ := h n c₂ m h₁ h₂ h₃
  trivial

example (h : Paper.Statements.par_jrst_correctness.numbering_exists) : True := by
  obtain ⟨D, Y, Θ, Ω, y, h₁, h₂, h₃⟩ := par_jrst_correctness_numbering_exists_hyps
  have _ := h ℕ D Y Θ Ω y h₁ h₂ h₃
  trivial

example (h : Paper.Statements.par_jrst_correctness.sc_normal_iff_component) : True := by
  obtain ⟨D, Θ, S, hS⟩ := par_jrst_correctness_sc_normal_iff_component_hyps
  have _ := h ℕ D Θ S hS
  trivial

example (h : Paper.Statements.par_jrst_correctness.refinement_is_decomp) : True := by
  obtain ⟨⟨D, Y, Θ, Ω, h₁, h₂⟩, D', Y', Θ', Ω', y, T, X, z, Y'', Θ'', Ω'', h₃, h₄⟩ :=
    par_jrst_correctness_refinement_is_decomp_hyps
  have _ := h.1 ℕ D Y Θ Ω h₁ h₂
  have _ := h.2 ℕ D' Y' Θ' Ω' y T X z Y'' Θ'' Ω'' h₃ h₄
  trivial

example (h : Paper.Statements.par_jrst_correctness.width_test_property) : True := by
  obtain ⟨D, m, Y, Θ, Ω, h₁, h₂, h₃⟩ := par_jrst_correctness_width_test_property_hyps
  have _ := h ℕ D m Y Θ Ω h₁ h₂ h₃
  trivial

example (h : Paper.Statements.par_jrst_correctness.step_B_disjoint) : True := by
  obtain ⟨D, X, T, C, B, h₁, h₂⟩ := par_jrst_correctness_step_B_disjoint_hyps
  have _ := h ℕ D X T C B h₁ h₂
  trivial

example (h : Paper.Statements.par_jrst_correctness.step_theta_y) : True := by
  obtain ⟨D, Y, Θ, Ω, y, T, X, z, Y', Θ', Ω', h₁, h₂⟩ := par_jrst_correctness_step_theta_y_hyps
  have _ := h ℕ D Y Θ Ω y T X z Y' Θ' Ω' h₁ h₂
  trivial

example (h : Paper.Statements.par_jrst_correctness.step_B_component) : True := by
  obtain ⟨D, X, T, C, B, h₁, h₂⟩ := par_jrst_correctness_step_B_component_hyps
  have _ := h ℕ D X T C B h₁ h₂
  trivial

example (h : Paper.Statements.par_jrst_correctness.step_later_iterations) : True := by
  obtain ⟨D, Y, Θ, Ω, y, T, X, z, Y', Θ', Ω', h₁, h₂⟩ := par_jrst_correctness_step_later_iterations_hyps
  have _ := h ℕ D Y Θ Ω y T X z Y' Θ' Ω' h₁ h₂
  trivial

example (h : Paper.Statements.par_jrst_correctness.step_cover) : True := by
  obtain ⟨D, Y, Θ, Ω, y, T, X, z, Y', Θ', Ω', h₁, h₂⟩ := par_jrst_correctness_step_cover_hyps
  have _ := h ℕ D Y Θ Ω y T X z Y' Θ' Ω' h₁ h₂
  trivial

/-- `prop_jrst_linkage` is the existence of an answer function meeting `IsLinkageAnswer` (as its docstring
and that of `IsLinkageAnswer` say). -/
example : Paper.Statements.prop_jrst_linkage ↔
    ∀ k w : ℕ, 1 ≤ k → ∀ (V : Type) [DecidableEq V], ∃ ans, IsLinkageAnswer (V := V) k w ans :=
  Iff.rfl

example (h : Paper.Statements.sec_algorithms.clms_havens) : True := by
  have _ := h ℕ pointD 1 (fun _ => {0})
  trivial

end Fit

/-! ### Evaluations of the definitions of Section 15 on small inputs

Computations with the definitions of `Paper.Defs.Main` used in Section 15 (nothing here is a claim of
the paper; the facts of `fig:jrst-example` that the paper states are the claims `fig_jrst_example.*`
and are not repeated). -/

namespace AlgAux

theorem arcD_walk_from_zero {W : List ℕ} (hW : IsWalk arcD W) (hs : StartsAt W 0) :
    W = [0] ∨ W = [0, 1] := by
  rw [StartsAt.eq_cons hs] at hW ⊢
  cases ht : W.tail with
  | nil => left; rfl
  | cons q rest =>
    rw [ht] at hW
    have hq := isWalk_cons_cons.1 hW
    have hq1 : q = 1 := by
      have := hq.1
      simp only [arcD_arcs, Finset.mem_singleton, Prod.mk.injEq, true_and] at this
      exact this
    subst hq1
    right
    rw [arcD_walk_from_one hq.2 (by simp)]

theorem isPath_triangle : IsPath (cycleD 3) [0, 1, 2] := by unfold IsPath IsWalk; decide

theorem isPath_triangle_return :
    IsPath (familyResidual (cycleD 3) (fun _ : Fin 1 => [0, 1, 2])) [2, 0] := by
  unfold IsPath IsWalk; decide

/-- The digraph with the arcs `0 → 1`, `1 → 0`, `1 → 2`. -/
def cyclePlusArc : Digraph ℕ := ⟨{0, 1, 2}, {(0, 1), (1, 0), (1, 2)}, by decide, by decide⟩

/-- The bags of the decomposition with an empty bag at `1`. -/
def emptyBagOmega : ℕ → Finset ℕ := fun y => if y = 0 then {0} else ∅

end AlgAux

section Eval

/-- `r = max{2, k, ⌈ℓ/2⌉}` (`longCycleR`): `r(1,2) = 2`, `r(3,2) = 3`, `r(1,5) = 3`, `r(1,8) = 4`,
`r(5,8) = 5`. -/
theorem eval_longCycleR : longCycleR 1 2 = 2 ∧ longCycleR 3 2 = 3 ∧ longCycleR 1 5 = 3 ∧
    longCycleR 1 8 = 4 ∧ longCycleR 5 8 = 5 := by decide

/-- `D'` (`familyResidual`) for the path `0 → 1 → 2` in the directed `4`-cycle: the inner vertex `1` is
deleted. -/
theorem eval_familyResidual :
    (familyResidual (cycleD 4) (fun _ : Fin 1 => [0, 1, 2])).verts = {0, 2, 3} := by decide

/-- On the directed triangle, the decision algorithm with the deciding answer function `ansDecide` answers
yes for `k = 1`, `ℓ = 3` (the path `0 → 1 → 2` and the return path `2 → 0` in `D - {1}`), whatever the
width test, and no for `ℓ = 4` (there is no path with four vertices). -/
theorem eval_longCycleDecision_triangle (rh : Digraph ℕ → ℕ → Prop)
    (dc : Digraph ℕ → ℕ → Digraph ℕ × (ℕ × ℕ → Finset ℕ) × (ℕ → Finset ℕ)) (b : ℕ) :
    LongCycleDecision rh dc 1 (ansDecide 1) 3 b (cycleD 3) ∧
      ¬ LongCycleDecision rh dc 1 (ansDecide 1) 4 b (cycleD 3) := by
  classical
  refine ⟨⟨fun _ => [0, 1, 2], fun _ => 0, fun _ => 2,
    ⟨fun _ => ⟨isPath_triangle, rfl⟩, fun i j h => absurd (Subsingleton.elim i j) h⟩,
    fun _ => ⟨rfl, rfl⟩, Or.inr ?_⟩, ?_⟩
  · simp only [ansDecide, decide_eq_true_eq]
    exact ⟨fun _ => [2, 0], fun _ => ⟨isPath_triangle_return, rfl, rfl⟩,
      fun i j h => absurd (Subsingleton.elim i j) h⟩
  rintro ⟨P, s, t, ⟨hP, -⟩, -⟩
  have h := IsPath.length_le (hP 0).1
  rw [(hP 0).2] at h
  simp at h

/-- The self-reduction (`selfReduce`) with the exact decision for `k = 1`, `ℓ = 2`, on the digraph with
the arcs `01`, `10`, `12`, processing `12`, `01`, `10` in this order: it deletes `12` and keeps the
`2`-cycle. -/
theorem eval_selfReduce :
    (selfReduce (fun F => HasLongCyclePacking F 1 2) cyclePlusArc [(1, 2), (0, 1), (1, 0)]).arcs =
      {(0, 1), (1, 0)} := by
  have h1 : HasLongCyclePacking (cyclePlusArc.deleteArc (1, 2)) 1 2 :=
    hasLongCyclePacking_one (c := [0, 1]) ⟨by decide, by unfold IsPath IsWalk; decide, 1, 0, rfl, rfl,
      by decide⟩ (by decide)
  have h2 : ¬ HasLongCyclePacking ((cyclePlusArc.deleteArc (1, 2)).deleteArc (0, 1)) 1 2 :=
    not_hasLongCyclePacking_of_isAcyclic (isAcyclic_of_no_two_arcs (by decide)) le_rfl
  have h3 : ¬ HasLongCyclePacking ((cyclePlusArc.deleteArc (1, 2)).deleteArc (1, 0)) 1 2 :=
    not_hasLongCyclePacking_of_isAcyclic (isAcyclic_of_no_two_arcs (by decide)) le_rfl
  simp only [selfReduce, h1, h2, h3, ↓reduceIte]
  decide

/-- The reading of `sec_algorithms.clms_havens`: on the digraph with one vertex `0`, the function with
`β(∅) = {0}` and `β({0}) = ∅` is a haven of order `2` of [CLMS22, Definition 2.9] read literally (the empty
set is the strong component, in the sense of CLMS22, of the digraph without vertices), but it is not a
haven of Section 15; so the non-emptiness of the values cannot be dropped from the identity. -/
theorem eval_clms_literal_haven :
    CLMS22.IsHaven pointD 2 (fun Z => if 0 ∈ Z then ∅ else {0}) ∧
      ¬ IsHaven pointD 2 (fun Z => if 0 ∈ Z then ∅ else {0}) := by
  classical
  refine ⟨⟨fun Z hZ _ => ?_, fun Z Z' hZ hZ' _ => ?_⟩, fun hH => ?_⟩
  · rcases Finset.subset_singleton_iff.1 hZ with rfl | rfl
    · simp only [Finset.notMem_empty, ite_false, Digraph.deleteVerts_empty]
      refine ⟨by simp, fun u hu v hv => ?_, fun Y hY hYD _ => ?_⟩
      · simp only [Digraph.induce_verts, pointD_verts, Finset.mem_inter, Finset.mem_singleton] at hu hv
        rw [hu.1, hv.1]
        exact ⟨[0], isWalk_singleton (by simp [Digraph.induce_verts]), rfl, rfl⟩
      · rw [pointD_verts] at hYD
        exact (Finset.ssubset_iff_subset_ne.1 hY).2
          (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.1 hY).1 hYD)
    · simp only [Finset.mem_singleton, ite_true]
      have hv : (pointD.deleteVerts {0}).verts = ∅ := by decide
      refine ⟨Finset.empty_subset _, fun u hu => ?_, fun Y hY hYD _ => ?_⟩
      · rw [Digraph.induce_verts, hv] at hu; simp at hu
      · rw [hv] at hYD
        exact absurd (Finset.subset_empty.1 hYD) (Finset.nonempty_iff_ne_empty.1
          (Finset.nonempty_of_ne_empty (Finset.ssubset_iff_subset_ne.1 hY).2.symm))
  · by_cases h0 : 0 ∈ Z
    · simp only [h0, ite_true]; exact Finset.empty_subset _
    · have hZe : Z = ∅ := by
        rcases Finset.subset_singleton_iff.1 hZ with h | h
        · exact h
        · rw [h] at h0; exact absurd (Finset.mem_singleton_self 0) h0
      subst hZe
      rw [Finset.subset_empty.1 hZ']
  · have := hH.1 {0} (by simp) (by simp)
    simp only [Finset.mem_singleton, ite_true] at this
    obtain ⟨v, hv⟩ := this.2.1.1
    simp [Digraph.induce_verts] at hv

/-- Arborescences of [Johnson2001] (`IsJRSTArborescence`, a unique walk from the root): the arc `0 → 1`
is one, with root `0`; the `2`-cycle is not (the walks `[0]` and `[0, 1, 0]` both go from `0` to `0`). -/
theorem eval_isJRSTArborescence : IsJRSTArborescence arcD 0 ∧ ¬ IsJRSTArborescence (cycleD 2) 0 := by
  refine ⟨⟨by decide, fun r hr => ?_⟩, ?_⟩
  · simp only [arcD_verts, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · refine ⟨[0], ⟨isWalk_singleton (by decide), rfl, rfl⟩, fun W ⟨hW, hs, he⟩ => ?_⟩
      rcases arcD_walk_from_zero hW hs with rfl | rfl
      · rfl
      · simp [EndsAt] at he
    · refine ⟨[0, 1], ⟨isWalk_pair.2 (by decide), rfl, rfl⟩, fun W ⟨hW, hs, he⟩ => ?_⟩
      rcases arcD_walk_from_zero hW hs with rfl | rfl
      · simp [EndsAt] at he
      · rfl
  · rintro ⟨-, h⟩
    obtain ⟨W, -, hW⟩ := h 0 (by simp)
    have e1 := hW [0] ⟨isWalk_singleton (by simp), rfl, rfl⟩
    have e2 := hW [0, 1, 0] ⟨by unfold IsWalk; decide, rfl, rfl⟩
    exact absurd (e2.trans e1.symm) (by decide)

/-- A decomposition with an empty bag: the single vertex `0`, the arborescence `0 → 1`, the bags
`Ω_0 = {0}` and `Ω_1 = ∅`, no guards. It is a directed tree-decomposition of [HKMM26b] (empty bags are
allowed there) and an arboreal predecomposition (`IsArborealPredecomp`), but not an arboreal
decomposition of `def:dtw` (whose bags are non-empty). -/
theorem eval_emptyBag :
    IsHKMMDecomp pointD arcD (fun _ => ∅) emptyBagOmega ∧
    IsArborealPredecomp pointD arcD (fun _ => ∅) emptyBagOmega ∧
    ¬ IsArborealDecomp pointD arcD (fun _ => ∅) emptyBagOmega := by
  have hsub : ∀ e ∈ arcD.arcs, (subtreeBelow arcD e).biUnion emptyBagOmega = ∅ := by
    intro e he
    rw [arcD_arcs, Finset.mem_singleton] at he
    subst he
    rw [subtreeBelow_arcD, Finset.singleton_biUnion]
    rfl
  have hΩ : ∀ y ∈ arcD.verts, emptyBagOmega y ⊆ pointD.verts := by
    intro y hy
    simp only [arcD_verts, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> decide
  have hdisj : ∀ y ∈ arcD.verts, ∀ y' ∈ arcD.verts, y ≠ y' →
      Disjoint (emptyBagOmega y) (emptyBagOmega y') := by
    intro y hy y' hy' hne
    simp only [arcD_verts, Finset.mem_insert, Finset.mem_singleton] at hy hy'
    rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl <;> first | exact absurd rfl hne | decide
  have hcov : ∀ v ∈ pointD.verts, ∃ y ∈ arcD.verts, v ∈ emptyBagOmega y := by
    intro v hv
    simp only [pointD_verts, Finset.mem_singleton] at hv
    subst hv
    exact ⟨0, by decide, by decide⟩
  refine ⟨⟨⟨0, isArborescence_arcD⟩, by simp, hΩ, hdisj, hcov, ?_⟩,
    ⟨⟨0, isArborescence_arcD⟩, by simp, hΩ, hdisj, hcov, ?_⟩, fun h => ?_⟩
  · intro e he W _ _ ⟨a, _, ha⟩
    rw [hsub e he] at ha
    simp at ha
  · intro e he
    rw [hsub e he]
    exact ⟨by simp, fun W _ ⟨x, hx, _⟩ => by simp at hx⟩
  · have := (h.2.2.1 1 (by decide)).1
    simp [emptyBagOmega] at this

/-- The width test with the threshold `m = 2` (`WidthTestBuilds`) on two isolated vertices: one
iteration refines the trivial decomposition into the arborescence `0 → 1` with the bags `{0}`, `{1}`
and the guard `Θ_{01} = {0}`; the result is an arboreal decomposition with the required property
(`HasComponentProperty`). -/
theorem eval_widthTest_twoPoints :
    WidthTestBuilds twoPoints 2 arcD (fun _ => {0}) refOmega ∧
    IsArborealDecomp twoPoints arcD (fun _ => {0}) refOmega ∧
    HasComponentProperty twoPoints arcD (fun _ => {0}) refOmega := by
  have hsub : (subtreeBelow arcD (0, 1)).biUnion refOmega = {1} := by
    rw [subtreeBelow_arcD, Finset.singleton_biUnion]; rfl
  refine ⟨WidthTestBuilds.step _ _ _ _ _ _
    (WidthTestBuilds.start pointD (fun _ => ∅) (fun _ => twoPoints.verts) ⟨0, rfl, rfl, rfl⟩)
    ⟨0, ∅, {0}, fun _ => 1, isRefinement_twoPoints, by decide⟩, ?_, ?_⟩
  · refine ⟨⟨0, isArborescence_arcD⟩, fun _ _ => show ({0} : Finset ℕ) ⊆ twoPoints.verts by decide,
      fun y hy => ?_, fun y hy y' hy' hne => ?_,
      fun v hv => ?_, fun e he => ?_⟩
    · simp only [arcD_verts, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> exact ⟨by decide, by decide⟩
    · simp only [arcD_verts, Finset.mem_insert, Finset.mem_singleton] at hy hy'
      rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl <;> first | exact absurd rfl hne | decide
    · simp only [twoPoints, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
    · rw [arcD_arcs, Finset.mem_singleton] at he
      subst he
      rw [hsub]
      exact isNormal_of_verts_subset (by decide) (by decide)
  · intro e he
    rw [arcD_arcs, Finset.mem_singleton] at he
    subst he
    rw [hsub, show incidentGuards arcD (fun _ => ({0} : Finset ℕ)) (0, 1).1 = {0} by decide]
    exact isStrongComponent_twoPoints_minus_zero

/-- A `σ`-linkage of [Johnson2001] (`IsSigmaLinkage`): in the arc `0 → 1`, the path `[0, 1]` is a
`σ`-linkage for `σ = (0, 1)`. -/
theorem eval_isSigmaLinkage :
    IsSigmaLinkage arcD (listGraph [0, 1]) (fun _ : Fin 1 => 0) (fun _ => 1) :=
  ⟨fun _ => [0, 1], ⟨fun _ => ⟨isPath_arcD, rfl, rfl⟩, fun i j h => absurd (Subsingleton.elim i j) h⟩,
    Digraph.ext' (by decide) (by decide)⟩

/-- The numbering of the arcs leaving a vertex (`HasOutArcNumbering`) exists trivially when only one
arc leaves it: the root of the two-node decomposition of `arcD`. -/
theorem eval_hasOutArcNumbering_arcD : HasOutArcNumbering arcD arcD (fun y => {y}) 0 := by
  refine ⟨fun _ => 0, fun a ha b hb _ => ?_, fun e _ e' _ _ _ h => absurd h (lt_irrefl 0)⟩
  have ha' := ha.1
  have hb' := hb.1
  rw [arcD_arcs, Finset.mem_singleton] at ha' hb'
  rw [ha', hb']

/-- `fig:jrst-example`: the sets `Γ_y = Ω_y ∪ ⋃_{e∼y} Θ_e` (`nodeBag`) at the five vertices of the
arborescence (encoding `a' = 0`, `a = 1`, `b = 2`, `b' = 3`, `v = 4`), of sizes `3, 2, 3, 2, 3`, and
`Θ^0 = Θ_{01} ∪ Θ_{03} = {a, b}` at the root. -/
theorem eval_jrst_example_nodeBag :
    nodeBag jrstExY jrstExTheta jrstExOmega 0 = {4, 2, 1} ∧
    nodeBag jrstExY jrstExTheta jrstExOmega 1 = {0, 2} ∧
    nodeBag jrstExY jrstExTheta jrstExOmega 2 = {1, 0, 2} ∧
    nodeBag jrstExY jrstExTheta jrstExOmega 3 = {3, 1} ∧
    nodeBag jrstExY jrstExTheta jrstExOmega 4 = {2, 1, 3} ∧
    incidentGuards jrstExY jrstExTheta 0 = {1, 2} := by decide

end Eval

end Paper.Checks
