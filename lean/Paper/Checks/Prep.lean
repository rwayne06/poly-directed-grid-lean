import Paper.Defs.Prep
import Paper.Checks.Anchor
import Paper.Checks.LibCopy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Non-vacuity checks for Section 8 (`sec:prep`) and the cited results of Mader and Diestel

For the statements of `Paper.Statements.Prep` and `Paper.Cited.Mader` of the form
`∀ args, H₁ → … → Hₙ → C`, the theorem `Paper.Checks.<name>_hyps` proves `∃ args, H₁ ∧ … ∧ Hₙ` with an
explicit instance.

* The parameter facts (`eq_prep_*`, `lem_prep_size` and its steps, the `…_param` statements): their
  hypotheses are the ranges `n ≥ 2`, `g, w, ℓ ≥ 1`; witness `(n,g,w,ℓ) = (2,1,1,1)`.
* `prop_mader`, `Diestel17_thm_1_4_3`: the complete graph `K₅` (average degree `4`, `q = k = 1`);
  `Mader72_kor_1`: `K₃` with `n = 2`.
* `sec_prep.node_system_examples`: two carriers, a path and a `2`-cycle.
* `thm_pair_preparation`, `sec_prep.carriers_remark`: the complete digraph on `0, …, N-1` with
  `N = N_p(2,1,1,1) + 1`, `P = 0, 1, …, N-1` and `A` all vertices (a linked set, by single arcs). The
  threshold `N_p` is not evaluated.
* `prep_standing_without_goodpath`: the same instance satisfies all the standing assumptions of
  Sections 8.1-8.4 (`IsPrepStanding`) except the last one, `¬ HasGoodWLPath D w ℓ`. No witness of the
  full standing assumptions is given: it would need a digraph with a linked set of at least
  `N_p(n,g,w,ℓ)` vertices (astronomically large: `N_p = n_gΣ` with `Σ ≥ 2F`, `F = w²γ₁²`, and
  `γ₁ = ⌊γ(4w,δ₁)⌋` with `γ = 2^{23}(ℓ+4)^4 a^3`, `a ≥ 2^{13}w(ℓ+4)`) and no good path of well-linked sets
  of width `w` and length `ℓ`. `Paper.Checks.PrepConstruction` checks the rest of the construction of
  Section 8.1, and the other hypotheses of the statements of Sections 8.1, 8.2 and 8.4, in this
  instance. The open setting of Section 8.3 (a `q₀`-connected subgraph of the ear graph `Ξ`) cannot hold
  in it, since there the ears of distinct segments are disjoint and `Ξ` has no edge;
  `Paper.Checks.PrepOpen` witnesses the hypotheses of the statements of Section 8.3, again except
  "no good path", in an enlarged instance in which the ears of four chosen segments pairwise meet, so that
  `Ξ` contains a complete graph on four vertices, which is `3`-connected (`q₀ = 3`).

The end of the file evaluates the definitions of Section 8 on small inputs, including the situation of
`fig:prep-cut-cycle`.
-/

namespace Paper.Checks

open Paper.Defs AnchorPrep

/-! ### Parameter facts: the ranges `n ≥ 2`, `g, w, ℓ ≥ 1` -/

/-- Hypotheses of `Paper.Statements.eq_prep_density_identity`: `w = ℓ = 1`, `δ = 1/2` (`1/δ = 2`). -/
theorem eq_prep_density_identity_hyps :
    ∃ (w ℓ : ℕ) (δ : ℝ), 1 ≤ w ∧ 1 ≤ ℓ ∧ IsDensDelta δ :=
  ⟨1, 1, 1 / 2, le_rfl, le_rfl, by norm_num, 2, by norm_num⟩

/-- The common hypotheses `n ≥ 2`, `g, w, ℓ ≥ 1` of the parameter facts of Section 8, at `(2,1,1,1)`. -/
theorem AnchorPrep.prep_ranges_hyps : ∃ n g w ℓ : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ :=
  ⟨2, 1, 1, 1, le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- Hypotheses of `Paper.Statements.eq_prep_thresholds`. -/
theorem eq_prep_thresholds_hyps : ∃ n g w ℓ : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ := prep_ranges_hyps

/-- Hypotheses of `Paper.Statements.eq_prep_size`. -/
theorem eq_prep_size_hyps : ∃ n g w ℓ : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ := prep_ranges_hyps

/-- Hypotheses of `Paper.Statements.lem_prep_size` (both parts quantify over the same ranges). -/
theorem lem_prep_size_hyps : ∃ n g w ℓ : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ := prep_ranges_hyps

/-- Hypotheses of `Paper.Statements.lem_prep_size.step_1`. -/
theorem lem_prep_size_step_1_hyps : ∃ n g w ℓ : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ := prep_ranges_hyps

/-- Hypotheses of `Paper.Statements.lem_prep_size.step_2`. -/
theorem lem_prep_size_step_2_hyps : ∃ n g w ℓ : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ := prep_ranges_hyps

/-- Hypotheses of `Paper.Statements.lem_prep_size.step_3`. -/
theorem lem_prep_size_step_3_hyps : ∃ n g w ℓ : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ := prep_ranges_hyps

/-- Hypotheses of `Paper.Statements.lem_prep_size.step_4`. -/
theorem lem_prep_size_step_4_hyps : ∃ n g w ℓ : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ := prep_ranges_hyps

/-- Hypotheses of `Paper.Statements.lem_prep_size.step_5`. -/
theorem lem_prep_size_step_5_hyps : ∃ n g w ℓ : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ := prep_ranges_hyps

/-- Hypotheses of `Paper.Statements.lem_prep_size.step_6`. -/
theorem lem_prep_size_step_6_hyps : ∃ n g w ℓ : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ := prep_ranges_hyps

/-- Hypotheses of `Paper.Statements.lem_prep_size.step_7`. -/
theorem lem_prep_size_step_7_hyps : ∃ n g w ℓ : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ := prep_ranges_hyps

/-- Hypotheses of `Paper.Statements.lem_prep_size.step_8`. -/
theorem lem_prep_size_step_8_hyps : ∃ n g w ℓ : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ := prep_ranges_hyps

/-- Hypotheses of `Paper.Statements.lem_prep_size.step_9` (the ranges inside its existential). -/
theorem lem_prep_size_step_9_hyps : ∃ n g w ℓ : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ := prep_ranges_hyps

/-- Hypotheses of `Paper.Statements.sec_prep_ears.few_heavy_params`. -/
theorem sec_prep_ears_few_heavy_params_hyps : ∃ n g w ℓ : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ :=
  prep_ranges_hyps

/-- Hypotheses of `Paper.Statements.lem_prep_conn.step_2_param`. -/
theorem lem_prep_conn_step_2_param_hyps : ∃ n g w ℓ : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ :=
  prep_ranges_hyps

/-- Hypotheses of `Paper.Statements.lem_prep_open_system.step_4_param`: `n = 2`, `g = 1`, `y = 0`. -/
theorem lem_prep_open_system_step_4_param_hyps : ∃ n g : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ ∃ y : ℕ, y < g :=
  ⟨2, 1, le_rfl, le_rfl, 0, Nat.one_pos⟩

/-- Hypotheses of `Paper.Statements.lem_prep_open_system.step_5_param`. -/
theorem lem_prep_open_system_step_5_param_hyps : ∃ n g w ℓ : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ :=
  prep_ranges_hyps

/-- Hypotheses of `Paper.Statements.lem_prep_cycles.step_1_param`. -/
theorem lem_prep_cycles_step_1_param_hyps : ∃ n g w ℓ : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ :=
  prep_ranges_hyps

/-- Hypotheses of `Paper.Statements.lem_prep_closed.step_10_param`: `n = 2`. -/
theorem lem_prep_closed_step_10_param_hyps : ∃ n : ℕ, 2 ≤ n := ⟨2, le_rfl⟩

/-- Hypotheses of `Paper.Statements.lem_prep_closed.step_12_param`. -/
theorem lem_prep_closed_step_12_param_hyps : ∃ n g w ℓ : ℕ, 2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ :=
  prep_ranges_hyps

/-! ### Mader's theorem (`prop:mader`) and its sources -/

theorem AnchorPrep.card_edgeFinset_top_fin5 : (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = 10 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; rfl

theorem AnchorPrep.card_edgeFinset_top_fin3 : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; rfl

/-- Hypotheses of `Paper.Statements.prop_mader`: the complete graph `K₅` (`W = Fin 5`) has `5` vertices and
`10` edges, so average degree `4 = 4q` for `q = 1`. -/
theorem prop_mader_hyps :
    ∃ q : ℕ, 1 ≤ q ∧ 0 < Fintype.card (Fin 5) ∧
      4 * q * Fintype.card (Fin 5) ≤ 2 * (⊤ : SimpleGraph (Fin 5)).edgeFinset.card :=
  ⟨1, le_rfl, by decide, by rw [card_edgeFinset_top_fin5]; decide⟩

/-- Hypotheses of `Paper.Cited.Diestel17_thm_1_4_3`: `K₅` with `k = 1` (average degree `4 = 4k`). -/
theorem Diestel17_thm_1_4_3_hyps :
    ∃ k : ℕ, k ≠ 0 ∧ 0 < Fintype.card (Fin 5) ∧
      (4 * k : ℚ) ≤ (∑ v, ((⊤ : SimpleGraph (Fin 5)).degree v : ℚ)) / Fintype.card (Fin 5) :=
  ⟨1, one_ne_zero, by decide, by simp [SimpleGraph.complete_graph_degree]⟩

/-- Hypotheses of `Paper.Cited.Mader72_kor_1`: `K₃` with `n = 2` (`|G| = 3 ≥ 2n - 1`, and
`κ(G) = 3 > (2n-3)(|G|-(n-1)) = 2`). -/
theorem Mader72_kor_1_hyps :
    ∃ n : ℕ, 2 ≤ n ∧ 2 * n - 1 ≤ Fintype.card (Fin 3) ∧
      (2 * (n : ℤ) - 3) * ((Fintype.card (Fin 3) : ℤ) - ((n : ℤ) - 1)) <
        ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℤ) :=
  ⟨2, le_rfl, by decide, by rw [card_edgeFinset_top_fin3]; simp⟩

/-! ### Node systems (`def:node-system`, line 5453) -/

namespace AnchorPrep

/-- Two carriers in the complete digraph on `{0,1,2,3}`: the path `[0,1]` (root `0`, arrivals `{0}`,
departures `{0,1}`) and the `2`-cycle on `{2,3}` (root `2`, `Arr = Dep = {2,3}`). -/
def exNodeSystem : NodeSystem ℕ 2 where
  carrier := ![listGraph [0, 1], cycleGraph [2, 3]]
  root := ![0, 2]
  arr := ![{0}, {2, 3}]
  dep := ![{0, 1}, {2, 3}]

theorem exNodeSystem_isNodeSystem : IsNodeSystem smallD exNodeSystem := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (unfold VDisjoint; decide)
  · intro i
    fin_cases i <;> exact ⟨by decide, by decide, by decide⟩
  · intro i v hv
    fin_cases i
    · simp only [exNodeSystem, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Finset.mem_singleton] at hv ⊢
      subst hv
      exact Paper.Checks.LibCopy.Reachable.refl (by decide)
    · simp only [exNodeSystem, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl
      · exact Paper.Checks.LibCopy.Reachable.refl (by decide)
      · exact Paper.Lib.Reachable.of_arc (by decide)
  · intro i v hv
    fin_cases i
    · simp only [exNodeSystem, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl
      · exact Paper.Checks.LibCopy.Reachable.refl (by decide)
      · exact Paper.Lib.Reachable.of_arc (by decide)
    · simp only [exNodeSystem, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl
      · exact Paper.Checks.LibCopy.Reachable.refl (by decide)
      · exact Paper.Lib.Reachable.of_arc (by decide)

end AnchorPrep

/-- Hypotheses of `Paper.Statements.sec_prep.node_system_examples` (`V = ℕ`, `n = 2`): node `0` has the path
carrier `[0,1]` (root `0`, arrivals `{0}`, departures `{0,1}`), node `1` the cycle carrier on `{2,3}` (root
`2`, `Arr = Dep = {2,3}`), in the complete digraph on `{0,1,2,3}`. (The conclusion also holds:
`AnchorPrep.exNodeSystem_isNodeSystem`.) -/
theorem sec_prep_node_system_examples_hyps :
    ∃ (D : Digraph ℕ) (n : ℕ) (N : NodeSystem ℕ n), 1 ≤ n ∧
      (∀ i j, i ≠ j → VDisjoint (N.carrier i) (N.carrier j)) ∧
      (∀ i, (∃ Q, IsPath D Q ∧ N.carrier i = listGraph Q ∧ N.root i ∈ Q ∧
              (∀ v ∈ N.arr i, v ∈ Q ∧ (v = N.root i ∨ Precedes Q v (N.root i))) ∧
              (∀ v ∈ N.dep i, v ∈ Q ∧ (v = N.root i ∨ Precedes Q (N.root i) v))) ∨
            (IsCycleSubgraph D (N.carrier i) ∧ N.root i ∈ (N.carrier i).verts ∧
              N.arr i = (N.carrier i).verts ∧ N.dep i = (N.carrier i).verts)) := by
  refine ⟨smallD, 2, exNodeSystem, by norm_num, exNodeSystem_isNodeSystem.2.2.1, ?_⟩
  intro i
  fin_cases i
  · refine Or.inl ⟨[0, 1], small_isPath_pair (by norm_num) (by norm_num) (by norm_num), rfl,
      by simp [exNodeSystem], ?_, ?_⟩
    · intro v hv
      simp only [exNodeSystem, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Finset.mem_singleton] at hv ⊢
      subst hv; simp
    · intro v hv
      simp only [exNodeSystem, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl
      · simp
      · exact ⟨by simp, Or.inr ⟨by norm_num, 0, 1, by norm_num, rfl, rfl⟩⟩
  · refine Or.inr ⟨⟨[2, 3], ⟨le_rfl, small_isPath_pair (by norm_num) (by norm_num) (by norm_num),
      3, 2, rfl, rfl, by decide⟩, rfl⟩, by decide, by decide, by decide⟩

/-! ### `thm:pair-preparation`: the hypotheses, and the standing assumptions without "no good path" -/

namespace AnchorPrep

/-- `0, 1, …, N-1` is a path of the complete digraph on `{0, …, N-1}` (for `N ≥ 1`). -/
theorem range_isPath {N : ℕ} (hN : 1 ≤ N) : IsPath (completeOn (Finset.range N)) (List.range N) := by
  refine ⟨⟨?_, ?_, ?_⟩, List.nodup_range⟩
  · simp only [ne_eq, List.range_eq_nil]; omega
  · intro v hv; simpa using hv
  · rw [List.isChain_range]
    intro m hm
    simp only [mem_completeOn_arcs, Finset.mem_range]
    omega

/-- The number of vertices `N = N_p(2,1,1,1) + 1` (not evaluated). -/
noncomputable def prepN : ℕ := prepNp 2 1 1 1 + 1

/-- The inputs `P = 0, …, N-1`, `A = {0, …, N-1}`, `n = 2`, `g = w = ℓ = 1`. -/
noncomputable def prepI : PrepInput ℕ := ⟨List.range prepN, Finset.range prepN, 2, 1, 1, 1⟩

/-- The digraph: complete on `{0, …, N-1}`. -/
noncomputable def prepD : Digraph ℕ := completeOn (Finset.range prepN)

end AnchorPrep

/-- Hypotheses of `Paper.Statements.thm_pair_preparation` (`V = ℕ`): `n = 2`, `g = w = ℓ = 1`,
`𝒥 = {(0,1)}`; the complete digraph on `{0, …, N-1}` with `N = N_p(2,1,1,1) + 1`, the path
`P = 0, 1, …, N-1` and `A = V(P)`, a linked set (single arcs) with `|A| = N ≥ N_p(2,1,1,1)`. -/
theorem thm_pair_preparation_hyps :
    ∃ (D : Digraph ℕ) (n g w ℓ : ℕ) (J : Finset (Fin n × Fin n)),
      2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ ∧ IsPrepPairSet n J ∧
      ∃ (P : List ℕ) (A : Finset ℕ), IsPath D P ∧ A ⊆ P.toFinset ∧ IsLinkedSet D A ∧
        prepNp n g w ℓ ≤ A.card :=
  ⟨prepD, 2, 1, 1, 1, {(0, 1)}, le_rfl, le_rfl, le_rfl, le_rfl, by unfold IsPrepPairSet; decide,
    List.range prepN, Finset.range prepN, range_isPath (by unfold prepN; omega),
    by intro x hx; simpa using hx, isLinkedSet_completeOn subset_rfl,
    by rw [Finset.card_range]; unfold prepN; omega⟩

/-- Hypotheses of `Paper.Statements.sec_prep.carriers_remark` (the same as those of
`thm_pair_preparation`; same instance). -/
theorem sec_prep_carriers_remark_hyps :
    ∃ (D : Digraph ℕ) (n g w ℓ : ℕ) (J : Finset (Fin n × Fin n)),
      2 ≤ n ∧ 1 ≤ g ∧ 1 ≤ w ∧ 1 ≤ ℓ ∧ IsPrepPairSet n J ∧
      ∃ (P : List ℕ) (A : Finset ℕ), IsPath D P ∧ A ⊆ P.toFinset ∧ IsLinkedSet D A ∧
        prepNp n g w ℓ ≤ A.card :=
  thm_pair_preparation_hyps

/-- The standing assumptions of Sections 8.1-8.4 (`IsPrepStanding`) without the last one,
`¬ HasGoodWLPath D w ℓ`, are jointly satisfiable (same instance as `thm_pair_preparation_hyps`, written
with `PrepInput`). This is a partial check only: the instance has a good path of well-linked sets, and no
witness of the full standing assumptions is known. -/
theorem prep_standing_without_goodpath :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)),
      2 ≤ I.n ∧ 1 ≤ I.g ∧ 1 ≤ I.w ∧ 1 ≤ I.ℓ ∧ IsPrepPairSet I.n J ∧
      IsPath D I.P ∧ I.A ⊆ I.P.toFinset ∧ IsLinkedSet D I.A ∧ I.Np ≤ I.A.card :=
  ⟨prepD, prepI, ({(0, 1)} : Finset (Fin 2 × Fin 2)), le_rfl, le_rfl, le_rfl, le_rfl,
    by unfold IsPrepPairSet; decide, range_isPath (by unfold prepN; omega),
    by intro x hx; simpa [prepI] using hx, isLinkedSet_completeOn subset_rfl,
    by simp only [prepI, PrepInput.Np, Finset.card_range]; unfold prepN; omega⟩

/-! ### Evaluations of the definitions of Section 8 on small inputs -/

/-- The vertices of `A` along `P` (line 5554). -/
example : aAlong [0, 1, 2, 3, 4] ({1, 3} : Finset ℕ) = [1, 3] := by decide

/-- The subpath of `P` from the `0`-th to the `2`-nd vertex of `A` along `P`. -/
example : spanA [0, 1, 2, 3, 4, 5] ({1, 3, 4} : Finset ℕ) 0 2 = [1, 2, 3, 4] := by decide

/-- A missing index gives the unused value `[]`. -/
example : spanA [0, 1, 2, 3, 4, 5] ({1, 3, 4} : Finset ℕ) 0 3 = [] := by decide

/-- `W⁻` and `W⁺`: the parts strictly before and after a subpath (line 5586). -/
example : partBefore [0, 1, 2, 3, 4] [2, 3] = [0, 1] ∧ partAfter [0, 1, 2, 3, 4] [2, 3] = [4] := by
  decide

/-- If the subpath starts at the first vertex, the part before it is empty. -/
example : partBefore [0, 1, 2, 3, 4] [0, 1] = [] ∧ partAfter [0, 1, 2, 3, 4] [3, 4] = [] := by decide

/-- Segments and blocks on a toy input: `Σ` and `F` are astronomically large for every admissible input, so
the segments are evaluated through `spanA` with small group sizes: with `A = V(P)`, `P = 0, …, 11`, groups of
`Σ = 6` vertices and blocks of `2F = 2` vertices, the segment `W_1` is `6, …, 11` and its blocks are
`[6,7]`, `[8,9]`, `[10,11]`. -/
example : spanA (List.range 12) (Finset.range 12) 6 11 = [6, 7, 8, 9, 10, 11] ∧
    spanA (List.range 12) (Finset.range 12) 6 7 = [6, 7] ∧
    spanA (List.range 12) (Finset.range 12) 8 9 = [8, 9] ∧
    spanA (List.range 12) (Finset.range 12) 10 11 = [10, 11] := by decide

/-- The situation of `fig:prep-cut-cycle`, on `P = 0, …, 19` (one segment `W_b = P`): the ear
`e_b = [14, 100, 4]` from `s_b = 14` back to `en(e_b) = 4` (through a vertex `100` outside `P`). The path
`X'_b = C_b[s_b, s_b^-]` runs along `e_b` and then along `P` from `4` to the predecessor `13` of `s_b`. -/
example : cutCycle (List.range 20) [14, 100, 4] = [14, 100, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := by decide

/-- In this situation `C_b` (the union of `P[4,14]` and the ear) is the cycle `4, 5, …, 14, 100`. -/
example : (earCycleGraph (List.range 20) [14, 100, 4]).verts =
      (cycleGraph [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 100]).verts ∧
    (earCycleGraph (List.range 20) [14, 100, 4]).arcs =
      (cycleGraph [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 100]).arcs := by decide

/-- ... and the cycle `4, 5, …, 14, 100` is a cycle of the digraph formed by `P` and the ear. -/
example : IsCycleSubgraph ((listGraph (List.range 20)).union (listGraph [14, 100, 4]))
    (earCycleGraph (List.range 20) [14, 100, 4]) := by
  refine ⟨[4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 100], ⟨by decide, ⟨⟨by decide, ?_, ?_⟩, by decide⟩,
    100, 4, rfl, rfl, by decide⟩, Paper.Lib.Digraph.ext' (by decide) (by decide)⟩
  · intro v hv; revert v; decide
  · decide

/-- The head `P[st(W_b), s_b] = 0, …, 14` and the tail `P[s_b^-, en(W_b)] = 13, …, 19` of `X'_b` in the
figure, and the light block `X_b = 6, …, 11` is a subpath of `X'_b`. -/
example : densPrefixTo (List.range 20) 14 = List.range 15 ∧
    densSuffixFrom (List.range 20) 13 = [13, 14, 15, 16, 17, 18, 19] ∧
    [6, 7, 8, 9, 10, 11] <:+: cutCycle (List.range 20) [14, 100, 4] := by decide

/-- The events of the proof of `lem:prep-closed` for `n = 3`, `𝒥 = {(0,1)}`: the three collisions and the
heavy event of `(0,1)` and `2`. -/
example : prepEventLabels 3 {((0 : Fin 3), (1 : Fin 3))} =
    {(0, 1, none), (0, 2, none), (1, 2, none), (0, 1, some 2)} := by decide

/-- Every event is determined by at most three variables (line 5839). -/
example : prepEventVars ((0 : Fin 3), (1 : Fin 3), some (2 : Fin 3)) = {0, 1, 2} ∧
    prepEventVars ((0 : Fin 3), (2 : Fin 3), (none : Option (Fin 3))) = {0, 2} := by decide

/-- A set of pairs in which every index occurs in at most three pairs, and one in which it does not. -/
example : IsPrepPairSet 3 {((0 : Fin 3), (1 : Fin 3)), (1, 2), (2, 0)} := by
  unfold IsPrepPairSet; decide

example : ¬ IsPrepPairSet 5 {((0 : Fin 5), (1 : Fin 5)), (0, 2), (3, 0), (0, 4)} := by
  unfold IsPrepPairSet; decide

/-- Pairs with equal entries are excluded. -/
example : ¬ IsPrepPairSet 2 {((0 : Fin 2), (0 : Fin 2))} := by
  unfold IsPrepPairSet; decide

/-- `meetCount` and `meetSetCount` (lines 5355, 5412): `[0,1,2]` meets two of the paths `[1]`, `[2,5]`,
`[3]`, and two of them meet the set `{2,3}`. -/
example : meetCount [0, 1, 2] {[1], [2, 5], [3]} = 2 ∧ meetSetCount {2, 3} {[1], [2, 5], [3]} = 2 := by
  decide

/-- `q`-connectedness (line 5613) on a small graph: the triangle `K₃` is `1`-connected (more than one
vertex, and connected after deleting no vertex). (A graph without edges has no `q`-connected subgraph for
`q ≥ 1`: `AnchorPrep.not_isQConnected_of_no_adj` in `Paper.Checks.PrepConstruction`.) -/
example : IsQConnected (⊤ : (⊤ : SimpleGraph (Fin 3)).Subgraph) 1 := by
  refine ⟨?_, fun X _ hXc => ?_⟩
  · simp [Set.ncard_univ]
  · have hX : X = ∅ := (Set.ncard_eq_zero (Set.toFinite X)).1 (by omega)
    subst hX
    rw [SimpleGraph.Subgraph.deleteVerts_empty, SimpleGraph.Subgraph.connected_iff]
    refine ⟨⟨fun u v => ?_⟩, ⟨0, trivial⟩⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.Subgraph.coe_adj]
      simpa [Subtype.ext_iff] using huv

/-- The parameter `q₀ = n + g` of row (R3) at `(2,1)`. -/
example : prepQ0 2 1 = 3 := rfl

end Paper.Checks
