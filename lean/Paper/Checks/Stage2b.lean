import Paper.Statements.Stage2b
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Checks for Section 12, second half (`sec:stage2-slab` to `sec:stage2-check`): numeric statements,
counting steps and evaluations

Non-vacuity witnesses for the statements of `Paper.Statements` (file `Statements/Stage2b.lean`) whose
hypotheses are numeric ranges (`1 ≤ w`, `2 ≤ ℓ`) or counting data, and evaluations of the definitions of
`Paper.Defs` (file `Defs/Stage2b.lean`) on small inputs and on the figures of the range.

For a statement `X` of the form `∀ args, H₁ → ⋯ → Hₙ → C`, the theorem `X_hyps` (dots replaced by `_`)
states `∃ args, H₁ ∧ ⋯ ∧ Hₙ` with an explicit witness. The statements whose hypotheses involve the
setting of the section (`Stage2Setting`, …, `Stage2Slab`) are witnessed in `Paper.Checks.Stage2bSetting`
and the files that follow it.

Statements without hypotheses (closed propositions), for which nothing is to be witnessed:
`fig_stage2_sweep.forward_type`, `fig_stage2_hole_web.sweeps`, `fig_stage2_hole_web.order`,
`fig_stage2_hole_web.pieces`, `fig_stage2_hole_web.misses`, `sec_stage2_check.polynomial_positive`,
`rem_closing_size.step_ell2_theta` (its hypotheses `1 ≤ w`, `2 ≤ ℓ` are under the existential and are
those of `stage2b_range`), and `rem_closing_size` (a conjunction of statements with the hypotheses
`1 ≤ w`, `2 ≤ ℓ`, witnessed by `stage2b_range`).
-/

namespace Paper.Checks

open Paper.Defs

/-! ## The numeric range `w ≥ 1`, `ℓ ≥ 2` -/

/-- The parameter range of `thm:closing` ("Let `w ≥ 1` and `ℓ ≥ 2` be integers") is non-empty:
`w = 1`, `ℓ = 2`. -/
theorem stage2b_range : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := ⟨1, 2, le_rfl, le_rfl⟩

/-- Hypotheses of `lem_ordered_middle.om_rows.step_union_arith`. -/
theorem lem_ordered_middle_om_rows_step_union_arith_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ :=
  stage2b_range

/-- Hypotheses of `thm_hole.step_types` (the type assignment `typ` is arbitrary). -/
theorem thm_hole_step_types_hyps : ∃ (w ℓ : ℕ) (typ : ℕ → ℕ → Bool), 1 ≤ w ∧ 2 ≤ ℓ ∧ typ = typ :=
  ⟨1, 2, fun _ _ => true, le_rfl, le_rfl, rfl⟩

/-- Hypotheses of `thm_hole.step_reserve_ineqs`. -/
theorem thm_hole_step_reserve_ineqs_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `sec_stage2_check.dense_params_valid`. -/
theorem sec_stage2_check_dense_params_valid_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `sec_stage2_check.a_value`. -/
theorem sec_stage2_check_a_value_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `sec_stage2_check.nstar_gamma_closed`. -/
theorem sec_stage2_check_nstar_gamma_closed_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `eq_stage2_closed`. -/
theorem eq_stage2_closed_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `sec_stage2_check.P_g_closed`. -/
theorem sec_stage2_check_P_g_closed_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `sec_stage2_check.r2_le_w2`. -/
theorem sec_stage2_check_r2_le_w2_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `rem_closing_size` (each of its universally quantified parts). -/
theorem rem_closing_size_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `rem_closing_size.step_r2_w2`. -/
theorem rem_closing_size_step_r2_w2_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `rem_closing_size.step_b`. -/
theorem rem_closing_size_step_b_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `rem_closing_size.step_P_g_s`. -/
theorem rem_closing_size_step_P_g_s_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `rem_closing_size.step_lower`. -/
theorem rem_closing_size_step_lower_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `eq_stage2_ell2bound`. -/
theorem eq_stage2_ell2bound_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `rem_closing_size.step_ell2_theta` (inside its existential). -/
theorem rem_closing_size_step_ell2_theta_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `sec_stage2_check.r_h`. -/
theorem sec_stage2_check_r_h_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `sec_stage2_check.nstar_reserve`. -/
theorem sec_stage2_check_nstar_reserve_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `sec_stage2_check.gamma_reserve`. -/
theorem sec_stage2_check_gamma_reserve_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `sec_stage2_check.more_small`. -/
theorem sec_stage2_check_more_small_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `sec_stage2_check.ell2_strict`. -/
theorem sec_stage2_check_ell2_strict_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `sec_stage2_check.hole_reserves`. -/
theorem sec_stage2_check_hole_reserves_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 2 ≤ ℓ := stage2b_range

/-- Hypotheses of `sec_stage2_check.ell_gt_2r`: an integer `ℓ' ≥ ℓ₂'` exists (`ℓ' = ⌈ℓ₂'(1,2)⌉`). -/
theorem sec_stage2_check_ell_gt_2r_hyps :
    ∃ w ℓ ℓ' : ℕ, 1 ≤ w ∧ 2 ≤ ℓ ∧ closingEll2 w ℓ ≤ (ℓ' : ℝ) :=
  ⟨1, 2, ⌈closingEll2 1 2⌉₊, le_rfl, le_rfl, Nat.le_ceil _⟩

/-! ## Counting steps of the proof of `thm:hole` -/

/-- The parameters at `w = 1`, `ℓ = 2` (`L = 3`): `h₀ = 9216`, `K₂ = 192`, `m₁ = 9437184`,
`n₁ = 110592`, `w₀ = 3`. -/
theorem stage2b_params_one_two :
    closingH0 1 2 = 9216 ∧ closingK2 1 2 = 192 ∧ closingM1 1 2 = 9437184 ∧
      closingN1 1 2 = 110592 ∧ closingW0 1 = 3 ∧ closingP 1 2 = 768 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [closingH0, closingK2, closingM1, closingN1, closingW0, closingP, closingL]

/-- A family of `n` distinct one-vertex lists. -/
def stage2b_singletons (n : ℕ) : Finset (List ℕ) := (Finset.range n).image (fun i => [i])

theorem stage2b_card_singletons (n : ℕ) : (stage2b_singletons n).card = n := by
  rw [stage2b_singletons, Finset.card_image_of_injective _ (fun a b h => by simpa using h),
    Finset.card_range]

/-- Hypotheses of `thm_hole.step_groups` (with `V = ℕ`): a family of `n₁` paths. -/
theorem thm_hole_step_groups_hyps :
    ∃ (w ℓ : ℕ) (Zs : Finset (List ℕ)), 1 ≤ w ∧ 2 ≤ ℓ ∧ Zs.card = closingN1 w ℓ :=
  ⟨1, 2, stage2b_singletons (closingN1 1 2), le_rfl, le_rfl, stage2b_card_singletons _⟩

/-- Hypotheses of `thm_hole.step_few_groups_met` (with `V = ℕ`): `2m₁` sweeps, each meeting fewer than
`h₀` paths of `𝓩^*` (here `𝓩^* = ∅`). -/
theorem thm_hole_step_few_groups_met_hyps :
    ∃ (w ℓ : ℕ) (S Zs : Finset (List ℕ)) (grp : List ℕ → ℕ), 1 ≤ w ∧ 2 ≤ ℓ ∧ grp = grp ∧
      S.card = 2 * closingM1 w ℓ ∧ ∀ q ∈ S, numMet Zs q < closingH0 w ℓ := by
  refine ⟨1, 2, stage2b_singletons (2 * closingM1 1 2), ∅, fun _ => 0, le_rfl, le_rfl, rfl,
    stage2b_card_singletons _, fun q _ => ?_⟩
  simp [numMet, stage2b_params_one_two.1]

/-- Hypotheses of `thm_hole.step_many_avoided` (with `V = ℕ`): `2m₁` sweeps and a grouping of `𝓩^* = ∅`
for which fewer than `2h₀` groups meet more than `m₁` sweeps (none does). -/
theorem thm_hole_step_many_avoided_hyps :
    ∃ (w ℓ : ℕ) (S Zs : Finset (List ℕ)) (grp : List ℕ → ℕ), 1 ≤ w ∧ 2 ≤ ℓ ∧
      S.card = 2 * closingM1 w ℓ ∧
      ((Finset.range (4 * closingH0 w ℓ)).filter (fun i => closingM1 w ℓ <
        (S.filter (fun q => ∃ z ∈ Zs, grp z = i ∧ ∃ v ∈ q, v ∈ z)).card)).card < 2 * closingH0 w ℓ := by
  refine ⟨1, 2, stage2b_singletons (2 * closingM1 1 2), ∅, fun _ => 0, le_rfl, le_rfl,
    stage2b_card_singletons _, ?_⟩
  simp [stage2b_params_one_two.1]

/-- Hypotheses of `thm_hole.step_group_Z`: `2K₂` stretches in each of which all `4h₀ > 2h₀` groups are
avoided. -/
theorem thm_hole_step_group_Z_hyps :
    ∃ (w ℓ : ℕ) (T : Finset ℕ) (avoid : ℕ → ℕ → Bool), 1 ≤ w ∧ 2 ≤ ℓ ∧
      T.card = 2 * closingK2 w ℓ ∧
      ∀ t ∈ T, 2 * closingH0 w ℓ <
        ((Finset.range (4 * closingH0 w ℓ)).filter (fun i => avoid t i)).card := by
  refine ⟨1, 2, Finset.range (2 * closingK2 1 2), fun _ _ => true, le_rfl, le_rfl,
    Finset.card_range _, fun t _ => ?_⟩
  simp [stage2b_params_one_two.1]

/-! ## Evaluations of the definitions -/

/-- The drawn example of `fig:stage2-layout` (`ℓ = 3`) with `h₀ = 3` bands per window, `b = 2` windows per
stretch, spacers of `s = 4` indices and `P = 2` middle stretches. -/
def figLayout : LayoutParams := ⟨3, 3, 2, 4, 2⟩

/-- `fig:stage2-layout`: the stretches `T₀, …, T₃` are `[1,24]`, `[29,52]`, `[57,80]`, `[85,108]`, the
spacers `J₀, J₁, J₂` are `[25,28]`, `[53,56]`, `[81,84]`, and they cover `[1,(P+2)bg+(P+1)s] = [1,108]`. -/
theorem figLayout_stretches_spacers :
    (List.range 4).map figLayout.stretch = [(1, 24), (29, 52), (57, 80), (85, 108)] ∧
    (List.range 3).map figLayout.spacer = [(25, 28), (53, 56), (81, 84)] ∧
    (Finset.range 4).biUnion (fun t => ivSet (figLayout.stretch t)) ∪
        (Finset.range 3).biUnion (fun t => ivSet (figLayout.spacer t)) = Finset.Icc 1 108 := by
  refine ⟨by decide, by decide, ?_⟩
  ext x
  simp only [figLayout, LayoutParams.stretch, LayoutParams.spacer, LayoutParams.period,
    LayoutParams.g, ivSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩) <;> interval_cases t <;> omega
  · intro h
    by_cases h1 : x ≤ 24
    · exact Or.inl ⟨0, by omega, by omega⟩
    by_cases h2 : x ≤ 28
    · exact Or.inr ⟨0, by omega, by omega⟩
    by_cases h3 : x ≤ 52
    · exact Or.inl ⟨1, by omega, by omega⟩
    by_cases h4 : x ≤ 56
    · exact Or.inr ⟨1, by omega, by omega⟩
    by_cases h5 : x ≤ 80
    · exact Or.inl ⟨2, by omega, by omega⟩
    by_cases h6 : x ≤ 84
    · exact Or.inr ⟨2, by omega, by omega⟩
    · exact Or.inl ⟨3, by omega, by omega⟩

/-- `fig:stage2-layout`, the enlarged window (the first window of `T₁`, `[29,40]`): bands `[29,31]`,
`[33,35]`, `[37,39]` (of `ℓ = 3` clusters each), each followed by its unused cluster `32`, `36`, `40`, and the
window is the union of its bands and unused clusters. -/
theorem figLayout_window :
    figLayout.window 1 0 = (29, 40) ∧
    (List.range' 1 3).map (figLayout.band 1 0) = [(29, 31), (33, 35), (37, 39)] ∧
    (List.range' 1 3).map (figLayout.unused 1 0) = [32, 36, 40] ∧
    ivSet (figLayout.window 1 0) = (Finset.Icc 1 3).biUnion
      (fun p => ivSet (figLayout.band 1 0 p) ∪ {figLayout.unused 1 0 p}) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- `IsWindow` on the example: the windows of `figLayout` are the `2 · 4 = 8` intervals
`[1,12], [13,24], [29,40], …`; `[29,40]` is one and `[25,36]` is not. -/
theorem figLayout_isWindow :
    figLayout.IsWindow (29, 40) ∧ ¬ figLayout.IsWindow (25, 36) := by
  constructor
  · exact ⟨1, by decide, 0, by decide, by decide⟩
  · rintro ⟨t, ht, k, hk, h⟩
    simp only [figLayout, LayoutParams.window, LayoutParams.period, LayoutParams.g,
      Prod.mk.injEq] at h ht hk
    omega

/-- Intervals below and above (line 7385): `[1,3]` lies below `[5,7]`, which lies above it; overlapping
intervals are neither. -/
theorem ivBelow_examples :
    IvBelow (1, 3) (5, 7) ∧ IvAbove (5, 7) (1, 3) ∧ ¬ IvBelow (1, 5) (5, 7) ∧ ¬ IvAbove (1, 5) (5, 7) := by
  simp [IvBelow, IvAbove]

/-- `fig:stage2-sweep`: the sweep of the drawn path stops at its last vertex `u₄` (position `8`); it meets
the four blue paths and three red paths; the red family alone never reaches `h₀ = 4`. -/
theorem figSweep_eval :
    sweepLen figSweep.L figSweep.R 4 figSweep.Q = 8 ∧ numMet figSweep.R figSweep.Q = 3 ∧
    numMet figSweep.L (figSweep.Q.take 7) = 3 ∧ IsForwardType figSweep.L 4 figSweep.Q ∧
    ¬ IsForwardType figSweep.R 4 figSweep.Q := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;> unfold IsForwardType <;> decide

/-- `sweep` on small inputs: with `h₀ = 2`, the path `[0,1,2,3]`, with the families `A = {[1],[2]}` and
`B = {[0],[3]}`, stops at `2`, the first vertex at which one family (`A`) has been met twice. With `h₀ = 0`
the sweep is empty; with `h₀ = 3` no family is met three times and the sweep is the whole path. -/
theorem sweep_examples :
    sweep {[1], [2]} {[0], [3]} 2 [0, 1, 2, 3] = [0, 1, 2] ∧
    sweep {[1], [2]} {[0], [3]} 0 [0, 1, 2, 3] = [] ∧
    sweep {[1], [2]} {[0], [3]} 3 [0, 1, 2, 3] = [0, 1, 2, 3] := by
  refine ⟨by decide, by decide, by decide⟩

/-- `holePiece` (proof of `thm:hole`, line 7720) on small inputs: the segment from the first to the last
vertex in `S`, including the vertices outside `S` between them; empty if no vertex lies in `S`. -/
theorem holePiece_examples :
    holePiece [0, 1, 2, 3, 4] {1, 3} = [1, 2, 3] ∧ holePiece [0, 1, 2, 3, 4] {5} = [] ∧
    holePiece [0, 1, 2, 3, 4] {2} = [2] := by
  refine ⟨by decide, by decide, by decide⟩

/-- `fig:stage2-hole-web`: the pieces of the top line in the three kept stretches: `x[1]` is the single
vertex `(995,300)`, `x[2]` is the detour from `(738,300)` to `(540,300)` (through `(905,410)`, outside the
stretch box), and `x[3]` is empty. -/
theorem figHoleWeb_pieces :
    holePiece figHoleWeb.lineTop (linkVerts (figHoleWeb.Q 1)) = [(995, 300)] ∧
    holePiece figHoleWeb.lineTop (linkVerts (figHoleWeb.Q 2)) =
      [(738, 300), (695, 300), (695, 370), (905, 370), (905, 408), (655, 408), (655, 300),
        (540, 300)] ∧
    holePiece figHoleWeb.lineTop (linkVerts (figHoleWeb.Q 3)) = [] := by
  refine ⟨by decide, by decide, by decide⟩

/-- `fig:stage2-hole-web`: the thin gray sweep meets three lines (at `(76,300)`, `(112,200)`, `(140,100)`)
and the upper path of `𝓩` (at `(95,250)`); every kept sweep meets no path of `𝓩`. -/
theorem figHoleWeb_meetings :
    numMet figHoleWeb.lines figHoleWeb.graySweep = 3 ∧ numMet figHoleWeb.Z figHoleWeb.graySweep = 1 ∧
    ∀ k ∈ Finset.Icc (1 : ℕ) 3, ∀ q ∈ figHoleWeb.Q k, numMet figHoleWeb.Z q = 0 := by
  refine ⟨by decide, by decide, by decide⟩

/-- `IsPosIntPoly` is not vacuous: the constant `1` is a polynomial with natural coefficients and value
`1`; and a function that takes a non-integer value is not of this form. -/
theorem isPosIntPoly_examples :
    IsPosIntPoly (fun _ _ => 1) ∧ ¬ IsPosIntPoly (fun _ _ => (1 : ℝ) / 2) := by
  constructor
  · exact ⟨1, fun w ℓ _ _ => by simp⟩
  · rintro ⟨p, hp⟩
    obtain ⟨h1, -⟩ := hp 1 2 le_rfl (by norm_num)
    set n := MvPolynomial.eval ![(1 : ℕ), 2] p
    have h2 : (2 : ℝ) * n = 1 := by rw [← h1]; norm_num
    have h3 : (2 * n : ℕ) = 1 := by exact_mod_cast h2
    omega

end Paper.Checks
