import Paper.Statements.Stage3b
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Non-vacuity checks for Section 13, second part (`Paper.Statements.Stage3b`): numeric hypotheses and
small explicit objects

For every statement of `Paper.Statements.Stage3b` of the form `∀ args, H₁ → ⋯ → Hₙ → C` whose
hypotheses are numeric ranges or concern small explicit objects (permutation patterns, the indices of the
construction of `lem:close-grid`), the theorem `X_hyps` (for the statement `X`, dots replaced by `_`)
shows that the hypotheses `H₁, …, Hₙ` can all be satisfied, by an explicit instance. The statements that
quantify over a setting of `def:s3-oneshift-refs` or over a path or cycle of well-linked sets are treated
in `Paper.Checks.Stage3bRefs` (on the settings built in `Paper.Checks.Stage3bSetting`), with the
exceptions listed there (witnessed in `Paper.Checks.Stage3bGrowth`, `Paper.Checks.Stage3bAssemble` and
`Paper.Checks.Stage3bCycleGrid`); those about acyclic grids (`lem:close-grid`) in
`Paper.Checks.Stage3bGrid`.

The statements without hypotheses (closed propositions such as the figures, the degree claims, and the
existential statements `sec_s3_pairing.inverse_not_realized` and `sec_s3_growth.bounds_polynomial`) need no
witness.

The last two sections evaluate definitions rather than witness hypotheses: the definitions of the section
on small inputs and edge cases (a staircase, adjacent transpositions and their junk value, a small
ordinary grid, order paths and segments, token moves, the return rows of `lem:close-grid`, the layout of
the proof of `thm:s3-extraction` for `p = 2`), and `IsSubdivisionOf` (line 9865) on small digraphs. For
`IsSubdivisionOf` there are a positive example (an arc subdivided once) and two negative ones, each of
which satisfies the core `HasSubdivision` and one of the two equations of `IsSubdivisionOf` but not the
other: an extra arc breaks the arc equation, an extra isolated vertex breaks the vertex equation.
-/

namespace Paper.Checks

open Paper.Defs

/-! ### Permutation patterns (`def:s3-patterns`, (P1)) -/

/-- The bijection `1 ↦ 7`, `2 ↦ 2`, `3 ↦ 5` of line 8907. -/
def s3bPatternExampleF : ↥({1, 2, 3} : Finset ℕ) ≃ ↥({2, 5, 7} : Finset ℕ) where
  toFun x := ⟨if (x : ℕ) = 1 then 7 else if (x : ℕ) = 2 then 2 else 5, by
    split_ifs <;> simp⟩
  invFun y := ⟨if (y : ℕ) = 7 then 1 else if (y : ℕ) = 2 then 2 else 3, by
    split_ifs <;> simp⟩
  left_inv := by
    rintro ⟨x, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> rfl
  right_inv := by
    rintro ⟨y, hy⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> rfl

/-- The listing `0, 1, 2 ↦ 1, 2, 3` of `X = {1,2,3}` in the natural order. -/
def s3bPatternExampleEx : Fin 3 ≃ ↥({1, 2, 3} : Finset ℕ) where
  toFun c := ⟨(c : ℕ) + 1, by fin_cases c <;> simp⟩
  invFun x := ⟨(x : ℕ) - 1, by
    obtain ⟨x, hx⟩ := x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp⟩
  left_inv c := by ext; simp
  right_inv := by
    rintro ⟨x, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> rfl

/-- The listing `0, 1, 2 ↦ 2, 5, 7` of `Y = {2,5,7}` in the natural order. -/
def s3bPatternExampleEy : Fin 3 ≃ ↥({2, 5, 7} : Finset ℕ) where
  toFun c := ⟨![2, 5, 7] c, by fin_cases c <;> simp⟩
  invFun y := ⟨if (y : ℕ) = 2 then 0 else if (y : ℕ) = 5 then 1 else 2, by split_ifs <;> simp⟩
  left_inv c := by fin_cases c <;> rfl
  right_inv := by
    rintro ⟨y, hy⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> rfl

/-- `sec_s3_pairing.pattern_example`: the bijection of line 8907 and the listings of `X` and `Y` in the
natural order exist. -/
theorem sec_s3_pairing_pattern_example_hyps :
    ∃ (f : ↥({1, 2, 3} : Finset ℕ) ≃ ↥({2, 5, 7} : Finset ℕ))
      (ex : Fin 3 ≃ ↥({1, 2, 3} : Finset ℕ)) (ey : Fin 3 ≃ ↥({2, 5, 7} : Finset ℕ)),
      (∀ x, (f x : ℕ) = if (x : ℕ) = 1 then 7 else if (x : ℕ) = 2 then 2 else 5) ∧
      IsListingBy id ex ∧ IsListingBy id ey := by
  refine ⟨s3bPatternExampleF, s3bPatternExampleEx, s3bPatternExampleEy, fun x => rfl, ?_, ?_⟩
  · intro a b h
    simp only [id, s3bPatternExampleEx, Equiv.coe_fn_mk]
    exact Nat.add_lt_add_right h 1
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [s3bPatternExampleEy]

/-- `item_s3_P1.comp`: ordered sets of size `r = 2` (listings of `Fin 2`). -/
theorem item_s3_P1_comp_hyps :
    ∃ (α β γ : Type) (r : ℕ) (_ : Fin r ≃ α) (_ : Fin r ≃ β) (_ : Fin r ≃ γ) (_ : α ≃ β) (_ : β ≃ γ),
      1 ≤ r :=
  ⟨Fin 2, Fin 2, Fin 2, 2, Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.swap 0 1, Equiv.refl _,
    by norm_num⟩

/-- `item_s3_P1.inv`. -/
theorem item_s3_P1_inv_hyps :
    ∃ (α β : Type) (r : ℕ) (_ : Fin r ≃ α) (_ : Fin r ≃ β) (_ : α ≃ β), 1 ≤ r :=
  ⟨Fin 2, Fin 2, 2, Equiv.refl _, Equiv.refl _, Equiv.swap 0 1, by norm_num⟩

/-- `item_s3_P1.id`. -/
theorem item_s3_P1_id_hyps : ∃ (α : Type) (r : ℕ) (_ : Fin r ≃ α), 1 ≤ r :=
  ⟨Fin 2, 2, Equiv.refl _, by norm_num⟩

/-- `item_s3_P1.incr`: the identity of `Fin 2` is increasing. -/
theorem item_s3_P1_incr_hyps :
    ∃ (α β : Type) (r : ℕ) (ex : Fin r ≃ α) (ey : Fin r ≃ β) (f : α ≃ β), 1 ≤ r ∧ IsIncrList ex ey f :=
  ⟨Fin 2, Fin 2, 2, Equiv.refl _, Equiv.refl _, Equiv.refl _, by norm_num, fun c c' h => by simpa using h⟩

/-- `item_s3_P1.unique`. -/
theorem item_s3_P1_unique_hyps :
    ∃ (α β : Type) (r : ℕ) (_ : Fin r ≃ α) (_ : Fin r ≃ β) (_ : Equiv.Perm (Fin r)), 1 ≤ r :=
  ⟨Fin 2, Fin 2, 2, Equiv.refl _, Equiv.refl _, Equiv.swap 0 1, by norm_num⟩

/-! ### Arithmetic steps of `lem:s3-window`, `lem:s3-short-words`, `lem:s3-growth` -/

/-- `lem_s3_window.step_segment_count`: `p = w = 3`, `N = 4(4p-7)(w-1) = 40`. -/
theorem lem_s3_window_step_segment_count_hyps :
    ∃ N p w : ℕ, 2 ≤ p ∧ p ≤ w ∧ 4 * (4 * p - 7) * (w - 1) ≤ N :=
  ⟨40, 3, 3, by norm_num, le_refl _, by norm_num⟩

/-- `lem_s3_window.step_edge_in_segments`. -/
theorem lem_s3_window_step_edge_in_segments_hyps : ∃ (_ : ℕ) (w : ℕ) (_ : ℕ), 1 ≤ w :=
  ⟨16, 4, 6, by norm_num⟩

/-- `lem_s3_window.step_failing_bound`: `p = w = 4`, `N = 108` (the values of `fig:s3-window`). -/
theorem lem_s3_window_step_failing_bound_hyps :
    ∃ N p w : ℕ, 2 ≤ p ∧ p ≤ w ∧ 4 * (4 * p - 7) * (w - 1) ≤ N :=
  ⟨108, 4, 4, by norm_num, le_refl _, by norm_num⟩

/-- `lem_s3_short_words.step_factor`: `p = 3` and any permutation. -/
theorem lem_s3_short_words_step_factor_hyps : ∃ (p : ℕ) (_ : Equiv.Perm (Fin p)), 2 ≤ p :=
  ⟨3, Equiv.swap 0 2, by norm_num⟩

/-- `lem_s3_short_words.step_length`: `p = 3`, `l = p(p-1)/2 = 3` (the boundary case). -/
theorem lem_s3_short_words_step_length_hyps : ∃ p l : ℕ, 2 ≤ p ∧ 2 * l ≤ p * (p - 1) :=
  ⟨3, 3, by norm_num, by norm_num⟩

/-- `lem_s3_growth.step_average`: `X = Y = {1,2}`, `p = 2`, `𝓑 = {id}`. -/
theorem lem_s3_growth_step_average_hyps :
    ∃ (X Y : Finset ℕ) (p : ℕ) (_ : Finset (↥X ≃ ↥Y)), X.card = p ∧ Y.card = p :=
  ⟨{1, 2}, {1, 2}, 2, {Equiv.refl _}, rfl, rfl⟩

/-- `lem_s3_growth.step_expectation_lower`: `c = 1`, `p = 2` (the boundary case `c = p!/2`). -/
theorem lem_s3_growth_step_expectation_lower_hyps :
    ∃ c p : ℕ, (c : ℝ) ≤ (p.factorial : ℝ) / 2 :=
  ⟨1, 2, by norm_num [Nat.factorial]⟩

/-- `lem_s3_growth.step_conclude`: `a = 1`, `b = 2`, `L = 1`. -/
theorem lem_s3_growth_step_conclude_hyps : ∃ (a b : ℝ) (L : ℕ), 1 ≤ L ∧ a ≤ 2 * L * (b - a) :=
  ⟨1, 2, 1, le_refl _, by norm_num⟩

/-! ### Arithmetic steps of `thm:s3-extraction` -/

/-- `thm_s3_extraction.step_N`. -/
theorem thm_s3_extraction_step_N_hyps : ∃ w p : ℕ, 2 ≤ p ∧ p ≤ w := ⟨2, 2, le_refl _, le_refl _⟩

/-- `thm_s3_extraction.step_layout`, first half (`g = 1`). -/
theorem thm_s3_extraction_step_layout_hyps : ∃ p g : ℕ, 2 ≤ p ∧ (g = 1 ∨ g = bufferQ p + 1) :=
  ⟨2, 1, le_refl _, Or.inl rfl⟩

/-- `thm_s3_extraction.step_layout`, second half (`g = Q + 1`). -/
theorem thm_s3_extraction_step_layout_hyps' : ∃ p g : ℕ, 2 ≤ p ∧ (g = 1 ∨ g = bufferQ p + 1) :=
  ⟨2, bufferQ 2 + 1, le_refl _, Or.inr rfl⟩

/-- `thm_s3_extraction.step_binomial`. -/
theorem thm_s3_extraction_step_binomial_hyps : ∃ L : ℕ, 1 ≤ L := ⟨1, le_refl _⟩

/-- `thm_s3_extraction.step_contradiction`: `p = 2`, `L = 1`, and the geometric sequence
`m_i = (1 + 1/(2L))^i`, which satisfies the hypotheses with equality. -/
theorem thm_s3_extraction_step_contradiction_hyps :
    ∃ (p L : ℕ) (m : ℕ → ℝ), 2 ≤ p ∧ 1 ≤ L ∧ 1 ≤ m 0 ∧
      ∀ i ∈ Finset.Icc 1 (2 * L * p ^ 2), (1 + 1 / (2 * (L : ℝ))) * m (i - 1) ≤ m i := by
  refine ⟨2, 1, fun i => (1 + 1 / (2 * ((1 : ℕ) : ℝ))) ^ i, le_refl _, le_refl _, by simp, ?_⟩
  intro i hi
  have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  rw [mul_comm]

/-- `thm_s3_extraction.step_fibers`. -/
theorem thm_s3_extraction_step_fibers_hyps : ∃ p : ℕ, 2 ≤ p := ⟨2, le_refl _⟩

/-! ### Parameters of `lem:anchored-grid` and of the proof of `thm:stage3` -/

/-- `lem_anchored_grid.positive`. -/
theorem lem_anchored_grid_positive_hyps : ∃ K : ℕ, 2 ≤ K := ⟨2, le_refl _⟩

/-- `lem_anchored_grid.C_ge_K`. -/
theorem lem_anchored_grid_C_ge_K_hyps : ∃ K : ℕ, 2 ≤ K := ⟨2, le_refl _⟩

/-- `lem_anchored_grid.step_param_bounds`. -/
theorem lem_anchored_grid_step_param_bounds_hyps : ∃ K : ℕ, 2 ≤ K := ⟨2, le_refl _⟩

/-- `lem_anchored_grid.step_params_positive`. -/
theorem lem_anchored_grid_step_params_positive_hyps : ∃ K : ℕ, 2 ≤ K := ⟨2, le_refl _⟩

/-- `lem_anchored_grid.step_C_bound`. -/
theorem lem_anchored_grid_step_C_bound_hyps : ∃ K : ℕ, 2 ≤ K := ⟨2, le_refl _⟩

/-- `lem_anchored_grid.step_partition`: `K = 2` and `ℓ = C(2)` (no value is computed). -/
theorem lem_anchored_grid_step_partition_hyps : ∃ K ℓ : ℕ, 2 ≤ K ∧ anchorC K ≤ ℓ + 1 :=
  ⟨2, anchorC 2, le_refl _, Nat.le_succ _⟩

/-- `lem_anchored_grid.step_buffer_params`. -/
theorem lem_anchored_grid_step_buffer_params_hyps : ∃ K : ℕ, 2 ≤ K := ⟨2, le_refl _⟩

/-- `lem_anchored_grid.step_active_params`. -/
theorem lem_anchored_grid_step_active_params_hyps : ∃ K : ℕ, 2 ≤ K := ⟨2, le_refl _⟩

/-- `fig_s3_scales`. -/
theorem fig_s3_scales_hyps : ∃ K : ℕ, 2 ≤ K := ⟨2, le_refl _⟩

/-- `thm_stage3.step_params`. -/
theorem thm_stage3_step_params_hyps : ∃ k : ℕ, 2 ≤ k := ⟨2, le_refl _⟩

/-! ### The construction of `lem:close-grid` (`k = 2`, `q = 16`, `K = 2q + k² + k = 38`) -/

/-- `K = 38 = 2q + k² + k` for `k = 2`, `q = 4k² = 16`: the smallest admissible value. -/
theorem s3bCloseGrid_K_bound : 2 * (4 * 2 ^ 2) + 2 ^ 2 + 2 ≤ 38 := by norm_num

/-- `lem_close_grid.step_es_count` (with the inner hypothesis on `K`). -/
theorem lem_close_grid_step_es_count_hyps :
    ∃ k K : ℕ, 1 ≤ k ∧ 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K :=
  ⟨2, 38, by norm_num, s3bCloseGrid_K_bound⟩

/-- `lem_close_grid.step_staircase_is_path`: the staircase from `v_{1,1}` that jumps at column `2` to
row `2` in a grid of size `3`. -/
theorem lem_close_grid_step_staircase_is_path_hyps :
    ∃ (K _q : ℕ) (_ : ℕ → ℕ) (r c : ℕ) (rows jumps : List ℕ), 1 ≤ r ∧ r ≤ K ∧ 1 ≤ c ∧ c ≤ K ∧
      List.Pairwise (· < ·) (r :: rows) ∧ (∀ t ∈ rows, t ≤ K) ∧ List.Pairwise (· < ·) jumps ∧
      (∀ j ∈ jumps, c ≤ j ∧ j ≤ K) ∧ rows.length = jumps.length :=
  ⟨3, 1, id, 1, 1, [2], [2], by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, rfl⟩

/-- `lem_close_grid.step_params`. -/
theorem lem_close_grid_step_params_hyps : ∃ k K : ℕ, 2 ≤ k ∧ 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K :=
  ⟨2, 38, le_refl _, s3bCloseGrid_K_bound⟩

/-- `lem_close_grid.step_P_disjoint`. -/
theorem lem_close_grid_step_P_disjoint_hyps :
    ∃ (k K : ℕ) (_ : ℕ → ℕ), 2 ≤ k ∧ 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K :=
  ⟨2, 38, id, le_refl _, s3bCloseGrid_K_bound⟩

/-- `lem_close_grid.step_P_avoid_returns` (with `j ∈ [2k]` and a vertex `v` of `P_j`). -/
theorem lem_close_grid_step_P_avoid_returns_hyps :
    ∃ (k K j : ℕ) (v : ℕ × ℕ), 2 ≤ k ∧ 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      j ∈ Finset.Icc 1 (2 * k) ∧ v ∈ cgP (4 * k ^ 2) k j :=
  ⟨2, 38, 1, (17, 5), le_refl _, s3bCloseGrid_K_bound, by decide, by decide⟩

/-- The pairing `x' ↦ x' - 22` of the last `16` rows of a grid of size `38` onto `[16]`. -/
def s3bCloseGridPi : ℕ → ℕ := fun x => x - 22

/-- `s3bCloseGridPi` is a bijection from the last `16` rows onto `[16]`. -/
theorem s3bCloseGridPi_bijOn :
    Set.BijOn s3bCloseGridPi (retRows 38 (4 * 2 ^ 2) : Set ℕ) (Finset.Icc 1 (4 * 2 ^ 2) : Set ℕ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [retRows, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx
    simp only [s3bCloseGridPi, Finset.coe_Icc, Set.mem_Icc]
    omega
  · intro x hx y hy hxy
    simp only [retRows, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx hy
    simp only [s3bCloseGridPi] at hxy
    omega
  · intro y hy
    simp only [Finset.coe_Icc, Set.mem_Icc] at hy
    refine ⟨y + 22, ?_, ?_⟩
    · simp only [retRows, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
      omega
    · simp [s3bCloseGridPi]

/-- `lem_close_grid.step_monotone_returns`. -/
theorem lem_close_grid_step_monotone_returns_hyps :
    ∃ (k K : ℕ) (π : ℕ → ℕ), 2 ≤ k ∧ 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      Set.BijOn π (retRows K (4 * k ^ 2) : Set ℕ) (Finset.Icc 1 (4 * k ^ 2) : Set ℕ) :=
  ⟨2, 38, s3bCloseGridPi, le_refl _, s3bCloseGrid_K_bound, s3bCloseGridPi_bijOn⟩

/-- Monotone return arcs for `k = 2`, `q = 16`, `K = 38` (increasing case): `x_s = s`,
`x'_s = 22 + s`, `π (x'_s) = x_s`. -/
theorem s3bCloseGrid_isMonotoneReturns :
    IsMonotoneReturns 38 (4 * 2 ^ 2) 2 s3bCloseGridPi id (fun s => 22 + s) true := by
  refine ⟨strictMono_id.strictMonoOn _, fun a _ b _ h => by simp only; omega, by norm_num, ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    simp only [id]
    omega
  · intro s hs
    simp only [s3bCloseGridPi, id, ite_true]
    omega

/-- Monotone return arcs for `k = 2`, `q = 16`, `K = 38` (decreasing case): `x_s = s`,
`x'_s = 22 + s`, `π (x'_s) = x_{2k+1-s} = 5 - s`. -/
theorem s3bCloseGrid_isMonotoneReturns_decr :
    IsMonotoneReturns 38 (4 * 2 ^ 2) 2 (fun x => 27 - x) id (fun s => 22 + s) false := by
  refine ⟨strictMono_id.strictMonoOn _, fun a _ b _ h => by simp only; omega, by norm_num, ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    simp only [id]
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    simp only [id, Bool.false_eq_true, ite_false]
    omega

/-- The hypotheses shared by the steps of `lem:close-grid` that use monotone return arcs. -/
theorem s3bCloseGrid_monotone_hyps :
    ∃ (k K : ℕ) (π x x' : ℕ → ℕ) (incr : Bool), 2 ≤ k ∧ 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      IsMonotoneReturns K (4 * k ^ 2) k π x x' incr :=
  ⟨2, 38, s3bCloseGridPi, id, fun s => 22 + s, true, le_refl _, s3bCloseGrid_K_bound,
    s3bCloseGrid_isMonotoneReturns⟩

/-- `lem_close_grid.step_staircases`. -/
theorem lem_close_grid_step_staircases_hyps :
    ∃ (k K : ℕ) (π x x' : ℕ → ℕ) (incr : Bool), 2 ≤ k ∧ 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      IsMonotoneReturns K (4 * k ^ 2) k π x x' incr := s3bCloseGrid_monotone_hyps

/-- `lem_close_grid.step_staircases_disjoint` (with `s ≠ t` in `[2k]`). -/
theorem lem_close_grid_step_staircases_disjoint_hyps :
    ∃ (k K : ℕ) (π x x' : ℕ → ℕ) (incr : Bool) (s t : ℕ), 2 ≤ k ∧ 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      IsMonotoneReturns K (4 * k ^ 2) k π x x' incr ∧ s ∈ Finset.Icc 1 (2 * k) ∧
      t ∈ Finset.Icc 1 (2 * k) ∧ s ≠ t :=
  ⟨2, 38, s3bCloseGridPi, id, fun s => 22 + s, true, 1, 2, le_refl _, s3bCloseGrid_K_bound,
    s3bCloseGrid_isMonotoneReturns, by decide, by decide, by decide⟩

/-- `lem_close_grid.step_P_meets` (with `s ∈ [k]`, `j ∈ [2k]`). -/
theorem lem_close_grid_step_P_meets_hyps :
    ∃ (k K : ℕ) (π x x' : ℕ → ℕ) (incr : Bool) (s j : ℕ), 2 ≤ k ∧ 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      IsMonotoneReturns K (4 * k ^ 2) k π x x' incr ∧ s ∈ Finset.Icc 1 k ∧ j ∈ Finset.Icc 1 (2 * k) :=
  ⟨2, 38, s3bCloseGridPi, id, fun s => 22 + s, true, 1, 2, le_refl _, s3bCloseGrid_K_bound,
    s3bCloseGrid_isMonotoneReturns, by decide, by decide⟩

/-- `lem_close_grid.step_P_misses` (with `k < s ≤ 2k`, `j ∈ [2k]`). -/
theorem lem_close_grid_step_P_misses_hyps :
    ∃ (k K : ℕ) (π x x' : ℕ → ℕ) (incr : Bool) (s j : ℕ), 2 ≤ k ∧ 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      IsMonotoneReturns K (4 * k ^ 2) k π x x' incr ∧ k < s ∧ s ≤ 2 * k ∧ j ∈ Finset.Icc 1 (2 * k) :=
  ⟨2, 38, s3bCloseGridPi, id, fun s => 22 + s, true, 3, 2, le_refl _, s3bCloseGrid_K_bound,
    s3bCloseGrid_isMonotoneReturns, by decide, by decide, by decide⟩

/-- `lem_close_grid.step_cycles` (decreasing case). -/
theorem lem_close_grid_step_cycles_hyps :
    ∃ (k K : ℕ) (π x x' : ℕ → ℕ) (incr : Bool), 2 ≤ k ∧ 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      IsMonotoneReturns K (4 * k ^ 2) k π x x' incr :=
  ⟨2, 38, fun x => 27 - x, id, fun s => 22 + s, false, le_refl _, s3bCloseGrid_K_bound,
    s3bCloseGrid_isMonotoneReturns_decr⟩

/-- `lem_close_grid.step_cycle_order`. -/
theorem lem_close_grid_step_cycle_order_hyps :
    ∃ (k K : ℕ) (π x x' : ℕ → ℕ) (incr : Bool), 2 ≤ k ∧ 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      IsMonotoneReturns K (4 * k ^ 2) k π x x' incr := s3bCloseGrid_monotone_hyps

/-- `lem_close_grid.step_subdivision`. -/
theorem lem_close_grid_step_subdivision_hyps :
    ∃ (k K : ℕ) (π x x' : ℕ → ℕ) (incr : Bool), 2 ≤ k ∧ 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      IsMonotoneReturns K (4 * k ^ 2) k π x x' incr := s3bCloseGrid_monotone_hyps

/-- `lem_close_grid.step_gk_minor`. -/
theorem lem_close_grid_step_gk_minor_hyps :
    ∃ (k K : ℕ) (π x x' : ℕ → ℕ) (incr : Bool), 2 ≤ k ∧ 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      IsMonotoneReturns K (4 * k ^ 2) k π x x' incr := s3bCloseGrid_monotone_hyps

/-! ### Witnesses for the steps of lines 9812, 9827-9834, 9842 and 9849, and applications of
`step_subdivision`, `step_suppress` -/

/-- `lem_close_grid.step_staircase_monotone`: the staircase from `v_{1,1}` that jumps at column `2` to
row `2` in a grid of size `3`. -/
theorem lem_close_grid_step_staircase_monotone_hyps :
    ∃ (K r c : ℕ) (rows jumps : List ℕ), 1 ≤ r ∧ r ≤ K ∧ 1 ≤ c ∧ c ≤ K ∧
      List.Pairwise (· < ·) (r :: rows) ∧ (∀ t ∈ rows, t ≤ K) ∧ List.Pairwise (· < ·) jumps ∧
      (∀ j ∈ jumps, c ≤ j ∧ j ≤ K) ∧ rows.length = jumps.length :=
  ⟨3, 1, 1, [2], [2], by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, rfl⟩

example (h : Paper.Statements.lem_close_grid.step_staircase_monotone) :
    (stair 3 1 1 [2] [2]).Pairwise (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2) :=
  (h 3 1 1 [2] [2] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl).1

example (h : Paper.Statements.lem_close_grid.step_staircase_is_path) : IsPath (ordGrid 3 1 id) (stair 3 1 1 [2] [2]) :=
  h 3 1 id 1 1 [2] [2] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl

/-- `lem_close_grid.step_rows_distinct` (with `s ≠ t` in `[2k]`). -/
theorem lem_close_grid_step_rows_distinct_hyps :
    ∃ (k K : ℕ) (π x x' : ℕ → ℕ) (incr : Bool) (s t : ℕ), 2 ≤ k ∧ 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      IsMonotoneReturns K (4 * k ^ 2) k π x x' incr ∧ s ∈ Finset.Icc 1 (2 * k) ∧
      t ∈ Finset.Icc 1 (2 * k) ∧ s ≠ t :=
  lem_close_grid_step_staircases_disjoint_hyps

example (h : Paper.Statements.lem_close_grid.step_rows_distinct) :
    Disjoint (stairJumps 2 1).toFinset (stairJumps 2 3).toFinset :=
  ((h 2 le_rfl 38 s3bCloseGrid_K_bound s3bCloseGridPi id (fun s => 22 + s) true
    s3bCloseGrid_isMonotoneReturns).2 1 (by decide) 3 (by decide) (by decide)).2

/-- `lem_close_grid.step_phase_order`. -/
theorem lem_close_grid_step_phase_order_hyps :
    ∃ (k K : ℕ) (π x x' : ℕ → ℕ) (incr : Bool), 2 ≤ k ∧ 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      IsMonotoneReturns K (4 * k ^ 2) k π x x' incr := s3bCloseGrid_monotone_hyps

example (h : Paper.Statements.lem_close_grid.step_phase_order) :
    (stairJumps 2 2).getD 0 0 < (stairJumps 2 1).getD 0 0 :=
  ((h 2 le_rfl 38 s3bCloseGrid_K_bound s3bCloseGridPi id (fun s => 22 + s) true
    s3bCloseGrid_isMonotoneReturns).2.2.1 1 (by decide) 2 (by decide) (by decide)).1

/-- `lem_close_grid.step_jump_position`: the jump of `Q_1` in the first phase is at column `4`, where
`Q_2` (`s = 2 > t = 1`) is on the row `c_0 + 2 = 18`, below the destination `c_0 + 1 = 17` of that jump. -/
theorem lem_close_grid_step_jump_position_hyps :
    ∃ (k K : ℕ) (π x x' : ℕ → ℕ) (incr : Bool) (t m s : ℕ) (v : ℕ × ℕ), 2 ≤ k ∧
      2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧ IsMonotoneReturns K (4 * k ^ 2) k π x x' incr ∧
      t ∈ Finset.Icc 1 (2 * k) ∧ (m = 0 ∨ (1 ≤ m ∧ m ≤ k ∧ t ≤ k)) ∧ s ∈ Finset.Icc 1 (2 * k) ∧
      (m = 0 ∨ s ≤ k) ∧ v ∈ cgQ K (4 * k ^ 2) k x x' s ∧ v.2 = (stairJumps k t).getD m 0 :=
  ⟨2, 38, s3bCloseGridPi, id, fun s => 22 + s, true, 1, 0, 2, (18, 4), le_rfl, s3bCloseGrid_K_bound,
    s3bCloseGrid_isMonotoneReturns, by decide, Or.inl rfl, by decide, Or.inl rfl, by decide, by decide⟩

example (h : Paper.Statements.lem_close_grid.step_jump_position) :
    (id 1 :: stairRows (4 * 2 ^ 2) 2 (fun s => 22 + s) 1).getD 1 0 < (18, 4).1 :=
  (h 2 le_rfl 38 s3bCloseGrid_K_bound s3bCloseGridPi id (fun s => 22 + s) true
    s3bCloseGrid_isMonotoneReturns 1 (by decide) 0 (Or.inl rfl) 2 (by decide) (Or.inl rfl) (18, 4)
    (by decide) (by decide)).2 (by decide)

/-- `lem_close_grid.step_vertical_horizontal`: `k = 2`, `K = 38`, the first jump (`m = 0`) of `Q_1`, at the
column `4` from the row `x_1 = 1` down to the row `c_0 + 1 = 17`, its vertex `v_{2,4}`, and the first
horizontal piece (`m' = 0`) of `Q_2`. -/
theorem lem_close_grid_step_vertical_horizontal_hyps :
    ∃ (k K : ℕ) (π x x' : ℕ → ℕ) (incr : Bool) (s t m m' : ℕ) (v : ℕ × ℕ), 2 ≤ k ∧
      2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧ IsMonotoneReturns K (4 * k ^ 2) k π x x' incr ∧
      s ∈ Finset.Icc 1 (2 * k) ∧ t ∈ Finset.Icc 1 (2 * k) ∧ s ≠ t ∧ m < (stairJumps k s).length ∧
      m' ≤ (stairJumps k t).length ∧
      v ∈ vPiece ((stairJumps k s).getD m 0) ((x s :: stairRows (4 * k ^ 2) k x' s).getD m 0)
        ((x s :: stairRows (4 * k ^ 2) k x' s).getD (m + 1) 0) :=
  ⟨2, 38, s3bCloseGridPi, id, fun s => 22 + s, true, 1, 2, 0, 0, (2, 4), le_rfl, s3bCloseGrid_K_bound,
    s3bCloseGrid_isMonotoneReturns, by decide, by decide, by decide, by decide, by decide, by decide⟩

example (h : Paper.Statements.lem_close_grid.step_vertical_horizontal) :
    (2, 4) ∉ hPiece ((id 2 :: stairRows (4 * 2 ^ 2) 2 (fun s => 22 + s) 2).getD 0 0) 1
      ((stairJumps 2 2).getD 0 0) :=
  h 2 le_rfl 38 s3bCloseGrid_K_bound s3bCloseGridPi id (fun s => 22 + s) true
    s3bCloseGrid_isMonotoneReturns 1 (by decide) 2 (by decide) (by decide) 0 (by decide) 0 (by decide)
    (2, 4) (by decide)

/-- `lem_close_grid.step_later_phases` (with `k < s ≤ 2k`). -/
theorem lem_close_grid_step_later_phases_hyps :
    ∃ (k K : ℕ) (π x x' : ℕ → ℕ) (incr : Bool) (s : ℕ), 2 ≤ k ∧ 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      IsMonotoneReturns K (4 * k ^ 2) k π x x' incr ∧ k < s ∧ s ≤ 2 * k :=
  ⟨2, 38, s3bCloseGridPi, id, fun s => 22 + s, true, 3, le_rfl, s3bCloseGrid_K_bound,
    s3bCloseGrid_isMonotoneReturns, by decide, by decide⟩

example (h : Paper.Statements.lem_close_grid.step_later_phases) : stairRows (4 * 2 ^ 2) 2 (fun s => 22 + s) 3 = [22 + 3] :=
  (h 2 le_rfl 38 s3bCloseGrid_K_bound s3bCloseGridPi id (fun s => 22 + s) true
    s3bCloseGrid_isMonotoneReturns 3 (by decide) (by decide)).2.1

/-- `lem_close_grid.step_P_rows`. -/
theorem lem_close_grid_step_P_rows_hyps : ∃ k : ℕ, 2 ≤ k := ⟨2, le_rfl⟩

example (h : Paper.Statements.lem_close_grid.step_P_rows) : cgY 2 0 ≠ cgY 2 1 := (h 2 le_rfl).1 0 (by decide) 1 (by decide) (by decide)

/-- `lem_close_grid.step_high_staircases` (with `k < s ≤ 2k`). -/
theorem lem_close_grid_step_high_staircases_hyps :
    ∃ (k K : ℕ) (π x x' : ℕ → ℕ) (incr : Bool) (s : ℕ), 2 ≤ k ∧ 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      IsMonotoneReturns K (4 * k ^ 2) k π x x' incr ∧ k < s ∧ s ≤ 2 * k :=
  lem_close_grid_step_later_phases_hyps

example (h : Paper.Statements.lem_close_grid.step_high_staircases) : 2 * 2 + 1 - 3 ≤ 2 :=
  (h 2 le_rfl 38 s3bCloseGrid_K_bound s3bCloseGridPi id (fun s => 22 + s) true
    s3bCloseGrid_isMonotoneReturns 3 (by decide) (by decide)).2.2.1

/-- Application of the strengthened `lem_close_grid.step_subdivision` to the witness of its hypotheses:
the union of the cycles and paths for `k = 2`, `K = 38` is a subdivision of `G_2`. -/
example (h : Paper.Statements.lem_close_grid.step_subdivision) :
    IsSubdivisionOf (cylGrid 2) (cgUnion 38 (4 * 2 ^ 2) 2 id (fun s => 22 + s) true) :=
  (h 2 le_rfl 38 s3bCloseGrid_K_bound s3bCloseGridPi id (fun s => 22 + s) true
    s3bCloseGrid_isMonotoneReturns).2.1

/-- `fig_s3_staircase` (`i < 3`, any `x'`). -/
theorem fig_s3_staircase_hyps : ∃ (_ : ℕ → ℕ) (i : ℕ), i < 3 := ⟨id, 0, by norm_num⟩

/-! ### Evaluations of the definitions on small inputs and edge cases -/

/-- A staircase of `lem:close-grid`: from `v_{1,1}` along row `1` to column `2`, down to row `2`, and
along row `2` to column `K = 3`. -/
example : stair 3 1 1 [2] [2] = [(1, 1), (1, 2), (2, 2), (2, 3)] := by decide

/-- The adjacent transpositions of `𝔖_3`, and the junk value `ι` outside `1 ≤ s ≤ p - 1`. -/
example : adjTransp 3 1 = Equiv.swap 0 1 ∧ adjTransp 3 2 = Equiv.swap 1 2 ∧ adjTransp 3 3 = 1 ∧
    adjTransp 3 0 = 1 := by decide

/-- The ordinary grid of size `2` with one return arc `v_{2,2} v_{1,1}`: `4` vertices, `2` horizontal,
`2` vertical and `1` return arc. -/
example : (ordGrid 2 1 (fun _ => 1)).verts.card = 4 ∧ (ordGrid 2 1 (fun _ => 1)).arcs.card = 5 := by
  decide

/-- The path of the natural order of `[3]`, and the segment `{2,3,4}` (`c = 2`, `w = 2`) of the natural
order of `[5]`. -/
example : orderPathEdges 3 id = {s(1, 2), s(2, 3)} ∧ segEdges 5 id 2 2 = {s(2, 3), s(3, 4)} := by
  decide

/-- Free and non-free token moves: `1 ↦ 2` in `{1,3}` is free; `1 ↦ 4` in `{1,3}` crosses the token `3`. -/
example : IsFreeMove {1, 3} 1 2 {2, 3} ∧ ¬ IsFreeMove {1, 3} 1 4 {3, 4} := by
  unfold IsFreeMove
  decide

/-- The last `q = 2` rows of a grid of size `5`, and the row ends and starts used by `lem:close-grid`. -/
example : retRows 5 2 = {4, 5} ∧
    lastRowEnds 2 1 (fun x => [(x, 1), (x, 2)]) = {(2, 2)} ∧
    firstRowStarts 1 (fun x => [(x, 1), (x, 2)]) = {(1, 1)} := by decide

/-- The layout of the proof of `thm:s3-extraction` for `p = 2`: `T = 5`, `M = 1600`, `Q = 9603`, and
`J_1 = [2, 8]` in the first half. -/
example : bufferT 2 = 5 ∧ bufferM 2 = 1600 ∧ bufferQ 2 = 9603 ∧ extJEnd 1 (bufferT 2) 1 = 8 := by
  norm_num [bufferT, bufferM, bufferL, bufferQ, extJEnd]

/-! ### Evaluation of `IsSubdivisionOf` on small digraphs

`IsSubdivisionOf F D` (line 9865) asks that `D` itself be a subdivision of `F`: besides the conditions of the
core `HasSubdivision F D`, the vertices and arcs of `D` must be exactly the images of the vertices of `F`
and the vertices and arcs of the subdivision paths. A positive example (an arc subdivided once), and two
negative ones: one that satisfies `HasSubdivision` and the vertex equation but not the arc equation (one
extra arc), and one that satisfies `HasSubdivision` and the arc equation but not the vertex equation (one
extra isolated vertex). -/

/-- `F`: two vertices and the arc `0 → 1`. -/
def s3bSubdivF : Digraph ℕ := listGraph [0, 1]
/-- The arc `0 → 1` subdivided once: `0 → 2 → 1`. -/
def s3bSubdivD : Digraph ℕ := listGraph [0, 2, 1]
/-- `0 → 2 → 1` together with the extra arc `0 → 1`. -/
def s3bSubdivD' : Digraph ℕ := (listGraph [0, 2, 1]).union (listGraph [0, 1])
/-- `0 → 2 → 1` together with the extra isolated vertex `3`. -/
def s3bSubdivD'' : Digraph ℕ := (listGraph [0, 2, 1]).union (listGraph [3])

theorem s3bSubdivF_arcs : s3bSubdivF.arcs = {(0, 1)} := by decide
theorem s3bSubdivF_verts : s3bSubdivF.verts = {0, 1} := by decide

/-- The subdivided arc is a subdivision of the arc (`φ = id`, the path `0, 2, 1` for the arc `01`). -/
example : IsSubdivisionOf s3bSubdivF s3bSubdivD := by
  refine ⟨id, fun _ => [0, 2, 1], Set.injOn_id _, fun x hx => ?_, fun e he => ?_, fun e he f hf hef => ?_,
    fun e he x hx => ?_, ?_, ?_⟩
  · rw [s3bSubdivF_verts] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  · rw [s3bSubdivF_arcs, Finset.mem_singleton] at he; subst he
    exact ⟨by unfold IsPath IsWalk; decide, rfl, rfl⟩
  · rw [s3bSubdivF_arcs, Finset.mem_singleton] at he hf; exact absurd (he.trans hf.symm) hef
  · rw [s3bSubdivF_arcs, Finset.mem_singleton] at he; subst he
    rw [s3bSubdivF_verts] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  · rw [s3bSubdivF_arcs, s3bSubdivF_verts]; decide
  · rw [s3bSubdivF_arcs]; decide

/-- With the extra arc, the digraph still contains a subdivision of the arc (core `HasSubdivision`, same
`φ` and path). -/
example : HasSubdivision s3bSubdivF s3bSubdivD' := by
  refine ⟨id, fun _ => [0, 2, 1], Set.injOn_id _, fun x hx => ?_, fun e he => ?_, fun e he f hf hef => ?_,
    fun e he x hx => ?_⟩
  · rw [s3bSubdivF_verts] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  · rw [s3bSubdivF_arcs, Finset.mem_singleton] at he; subst he
    exact ⟨by unfold IsPath IsWalk; decide, rfl, rfl⟩
  · rw [s3bSubdivF_arcs, Finset.mem_singleton] at he hf; exact absurd (he.trans hf.symm) hef
  · rw [s3bSubdivF_arcs, Finset.mem_singleton] at he; subst he
    rw [s3bSubdivF_verts] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide

/-- With the extra arc, the vertex equation of `IsSubdivisionOf` still holds for this `φ` and path. -/
example : s3bSubdivD'.verts =
    s3bSubdivF.verts.image id ∪ s3bSubdivF.arcs.biUnion (fun _ => ([0, 2, 1] : List ℕ).toFinset) := by
  decide

/-- With the extra arc, the digraph is not a subdivision of the arc: for any `φ` and any path `P` for the
arc `01`, the arc equation fails, since `P` is a path in a digraph with three vertices and so traverses at
most two arcs, while the digraph has three. -/
example : ¬ IsSubdivisionOf s3bSubdivF s3bSubdivD' := by
  rintro ⟨φ, P, -, -, hP, -, -, -, harcs⟩
  rw [s3bSubdivF_arcs, Finset.singleton_biUnion] at harcs
  obtain ⟨⟨⟨-, hsub, -⟩, hnd⟩, -, -⟩ :=
    hP (0, 1) (by rw [s3bSubdivF_arcs]; exact Finset.mem_singleton_self _)
  have hsub' : (P (0, 1)).toFinset ⊆ s3bSubdivD'.verts := fun v hv => hsub v (List.mem_toFinset.1 hv)
  have hV : s3bSubdivD'.verts.card = 3 := by decide
  have hlen : (P (0, 1)).length ≤ 3 := by
    rw [← List.toFinset_card_of_nodup hnd, ← hV]
    exact Finset.card_le_card hsub'
  have hcard : (listGraph (P (0, 1))).arcs.card ≤ 2 := by
    calc (listGraph (P (0, 1))).arcs.card
        ≤ ((listArcs (P (0, 1))).filter (fun e => e.1 ≠ e.2)).length := List.toFinset_card_le _
      _ ≤ (listArcs (P (0, 1))).length := List.length_filter_le _ _
      _ ≤ 2 := by simp only [listArcs, List.length_zip, List.length_tail]; omega
  have h3 : s3bSubdivD'.arcs.card = 3 := by decide
  rw [harcs] at h3
  omega

/-- With the extra isolated vertex, the digraph still contains a subdivision of the arc (core
`HasSubdivision`, same `φ` and path). -/
example : HasSubdivision s3bSubdivF s3bSubdivD'' := by
  refine ⟨id, fun _ => [0, 2, 1], Set.injOn_id _, fun x hx => ?_, fun e he => ?_, fun e he f hf hef => ?_,
    fun e he x hx => ?_⟩
  · rw [s3bSubdivF_verts] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  · rw [s3bSubdivF_arcs, Finset.mem_singleton] at he; subst he
    exact ⟨by unfold IsPath IsWalk; decide, rfl, rfl⟩
  · rw [s3bSubdivF_arcs, Finset.mem_singleton] at he hf; exact absurd (he.trans hf.symm) hef
  · rw [s3bSubdivF_arcs, Finset.mem_singleton] at he; subst he
    rw [s3bSubdivF_verts] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide

/-- With the extra isolated vertex, the arc equation of `IsSubdivisionOf` still holds for this `φ` and
path. -/
example :
    s3bSubdivD''.arcs = s3bSubdivF.arcs.biUnion (fun _ => (listGraph ([0, 2, 1] : List ℕ)).arcs) := by
  decide

/-- A walk (a chain of arcs) in a digraph whose arcs avoid the vertex `3` and which visits `3` is the
trivial walk `[3]`. -/
theorem s3bSubdiv_chain_eq_singleton {R : ℕ → ℕ → Prop} (hR : ∀ u v, R u v → u ≠ 3 ∧ v ≠ 3) :
    ∀ l : List ℕ, l.IsChain R → 3 ∈ l → l = [3]
  | [], _, h => by simp at h
  | [a], _, h => by simp only [List.mem_singleton] at h; rw [h]
  | a :: b :: t, hc, h => by
    rw [List.isChain_cons_cons] at hc
    have hab := hR a b hc.1
    have h' : 3 ∈ b :: t := by
      rcases List.mem_cons.1 h with h | h
      · exact absurd h.symm hab.1
      · exact h
    have hbt := s3bSubdiv_chain_eq_singleton hR (b :: t) hc.2 h'
    rw [List.cons.injEq] at hbt
    exact absurd hbt.1 hab.2

/-- With the extra isolated vertex, the digraph is not a subdivision of the arc: for any `φ` and any path
`P` for the arc `01`, the vertex equation puts the vertex `3` on `P` (the vertices `φ 0`, `φ 1` lie on
`P`), but no arc of the digraph meets `3`, so `P = [3]` and `φ 0 = 3 = φ 1`, against the injectivity of
`φ`. -/
example : ¬ IsSubdivisionOf s3bSubdivF s3bSubdivD'' := by
  rintro ⟨φ, P, hinj, -, hP, -, -, hverts, -⟩
  obtain ⟨⟨⟨-, -, hchain⟩, -⟩, hst, hen⟩ :=
    hP (0, 1) (by rw [s3bSubdivF_arcs]; exact Finset.mem_singleton_self _)
  have hst' : (P (0, 1)).head? = some (φ 0) := hst
  have hen' : (P (0, 1)).getLast? = some (φ 1) := hen
  have hR : ∀ u v, (u, v) ∈ s3bSubdivD''.arcs → u ≠ 3 ∧ v ≠ 3 := by
    intro u v h
    have harcs : s3bSubdivD''.arcs = {(0, 2), (2, 1)} := by decide
    rw [harcs] at h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    omega
  have h3 : (3 : ℕ) ∈ s3bSubdivD''.verts := by decide
  rw [hverts, s3bSubdivF_verts, s3bSubdivF_arcs, Finset.singleton_biUnion] at h3
  have h3P : (3 : ℕ) ∈ P (0, 1) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
      List.mem_toFinset] at h3
    rcases h3 with ⟨x, rfl | rfl, hx⟩ | h
    · rw [← hx]; exact List.mem_of_mem_head? hst'
    · rw [← hx]; exact List.mem_of_mem_getLast? hen'
    · exact h
  have hP3 := s3bSubdiv_chain_eq_singleton hR _ hchain h3P
  rw [hP3] at hst' hen'
  simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hst' hen'
  have h01 := hinj (by rw [Finset.mem_coe, s3bSubdivF_verts]; simp)
    (by rw [Finset.mem_coe, s3bSubdivF_verts]; simp) (hst'.symm.trans hen')
  omega

end Paper.Checks
