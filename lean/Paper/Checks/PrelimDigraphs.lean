import Paper.Statements.PrelimDigraphs
import Paper.Lib.Linkages
import Mathlib.Tactic.IntervalCases
import Paper.Checks.LibCopy

/-!
# Checks for Section 3.1 (`sec:prelim-digraphs`): the hypotheses of every claim can be satisfied

For each claim `X` of `Paper.Statements` (file `PrelimDigraphs.lean`) of the form
`∀ args, H₁ → ⋯ → Hₙ → C`, the theorem `X_hyps` (dots replaced by `_`) proves `∃ args, H₁ ∧ ⋯ ∧ Hₙ`
for an explicit instance, with vertex type `ℕ`. Hypotheses that sit inside the conclusion (premises of
the conjuncts, such as `∀ u ∈ Z, ∀ v ∈ Z, …` or `X ⊆ X' → …`) are witnessed as well. Where a claim
has several conjuncts with different premises on the same variable (for instance a non-decreasing
and a non-increasing function), each premise gets its own instance.

Claims without hypotheses (only type, instance and universally quantified variables) need no witness:
`sec_prelim_digraphs.reach_iff_walk`, `sec_prelim_digraphs.union_arcs`, and the closed claim
`fig_trim`.

The instances (vertex type `ℕ`):
* `listGraph [0, 1, 2]`, `listGraph (List.range 4)`: directed paths; `cycleGraph [0, 1, 2]`: a
  directed triangle;
* `twoPaths`: the two disjoint paths `0 → 1 → 2 → 3` and `10 → 11 → 12 → 13`;
* `concatL`: three linkages `{[0,1], [10,11]}`, `{[1,2], [11,12]}`, `{[2,3], [12,13]}` of `twoPaths`,
  whose concatenation is `twoPathsR = {[0,1,2,3], [10,11,12,13]}`;
* the path `[1, …, 8]` with `S = {2, 4, 7}`, `T = {6, 8}` of `fig:trim`.

The last part evaluates the definitions of `Paper.Defs.Prelim` on these instances.
-/

namespace Paper.Checks

open Paper.Defs

/-! ### Small instances and helper facts -/

namespace PrelimDigraphsAux

/-- On `List.range n`, a vertex that precedes another one is smaller. -/
theorem lt_of_precedes_range {n x y : ℕ} (h : Precedes (List.range n) x y) : x < y := by
  obtain ⟨-, i, j, hij, hi, hj⟩ := h
  obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  simpa using hij

/-- Two disjoint paths form a linkage. -/
theorem isLinkage_pair {D : Digraph ℕ} {Q Q' : List ℕ} (h : IsPath D Q) (h' : IsPath D Q')
    (hd : Disjoint Q.toFinset Q'.toFinset) : IsLinkage D {Q, Q'} :=
  Paper.Lib.IsLinkage.insert (Paper.Lib.isLinkage_singleton h') h
    (by rwa [Paper.Lib.linkVerts_singleton])

/-- The two paths `0 → 1 → 2 → 3` and `10 → 11 → 12 → 13`. -/
def twoPathsR : Finset (List ℕ) := {[0, 1, 2, 3], [10, 11, 12, 13]}

/-- The digraph formed by the two paths of `twoPathsR`. -/
def twoPaths : Digraph ℕ := linkGraph twoPathsR

theorem isPath_twoPaths_1 : IsPath twoPaths [0, 1, 2, 3] := by
  unfold IsPath IsWalk; decide

theorem isPath_twoPaths_2 : IsPath twoPaths [10, 11, 12, 13] := by
  unfold IsPath IsWalk; decide

theorem isLinkage_twoPathsR : IsLinkage twoPaths twoPathsR :=
  isLinkage_pair isPath_twoPaths_1 isPath_twoPaths_2 (by decide)

/-- Every subpath of a path of `twoPaths` (given by its two ends) is a path of `twoPaths`. -/
theorem isPath_twoPaths_sub {Q : List ℕ} (hQ : Q ∈ twoPathsR) {u v : ℕ} (hu : u ∈ Q)
    (h : u = v ∨ Precedes Q u v) : IsPath twoPaths (subpath Q u v) :=
  Paper.Checks.LibCopy.IsPath.subpath (Paper.Lib.IsLinkage.isPath isLinkage_twoPathsR hQ) hu h

/-- The three linkages of the concatenation instance (`obs:concat` with `r = 3`). -/
def concatL : ℕ → Finset (List ℕ)
  | 1 => {[0, 1], [10, 11]}
  | 2 => {[1, 2], [11, 12]}
  | 3 => {[2, 3], [12, 13]}
  | _ => ∅

/-- The first sequence of pieces: `[0,1]`, `[1,2]`, `[2,3]`. -/
def concatQ₁ : ℕ → List ℕ
  | 1 => [0, 1]
  | 2 => [1, 2]
  | _ => [2, 3]

/-- The second sequence of pieces: `[10,11]`, `[11,12]`, `[12,13]`. -/
def concatQ₂ : ℕ → List ℕ
  | 1 => [10, 11]
  | 2 => [11, 12]
  | _ => [12, 13]

theorem isLinkage_concatL {c : ℕ} (h1 : 1 ≤ c) (h3 : c ≤ 3) : IsLinkage twoPaths (concatL c) := by
  interval_cases c
  · exact isLinkage_pair (by unfold IsPath IsWalk; decide) (by unfold IsPath IsWalk; decide)
      (by decide)
  · exact isLinkage_pair (by unfold IsPath IsWalk; decide) (by unfold IsPath IsWalk; decide)
      (by decide)
  · exact isLinkage_pair (by unfold IsPath IsWalk; decide) (by unfold IsPath IsWalk; decide)
      (by decide)

theorem isConcatenable_concatL : IsConcatenable twoPaths concatL 3 := by
  refine ⟨by norm_num, fun c h1 h3 => ⟨isLinkage_concatL h1 h3, ?_⟩, fun c h1 h3 => ?_,
    fun c c' h1 h3 h1' h3' h2 => ?_⟩
  · interval_cases c <;> decide
  · interval_cases c <;> decide
  · interval_cases c <;> interval_cases c' <;> first | omega | decide

theorem isPieceSeq_concatQ₁ : IsPieceSeq concatL 3 concatQ₁ := by
  refine ⟨by decide, fun c h1 h3 => ?_⟩
  interval_cases c
  · exact ⟨by decide, 1, rfl, rfl⟩
  · exact ⟨by decide, 2, rfl, rfl⟩

theorem isPieceSeq_concatQ₂ : IsPieceSeq concatL 3 concatQ₂ := by
  refine ⟨by decide, fun c h1 h3 => ?_⟩
  interval_cases c
  · exact ⟨by decide, 11, rfl, rfl⟩
  · exact ⟨by decide, 12, rfl, rfl⟩

/-- The sequences of pieces of `concatL` are the two sequences `concatQ₁`, `concatQ₂` (on `[1,3]`). -/
theorem isPieceSeq_concatL {q : ℕ → List ℕ} (hq : IsPieceSeq concatL 3 q) :
    (q 1 = [0, 1] ∧ q 2 = [1, 2] ∧ q 3 = [2, 3]) ∨
      (q 1 = [10, 11] ∧ q 2 = [11, 12] ∧ q 3 = [12, 13]) := by
  obtain ⟨h1, hs⟩ := hq
  obtain ⟨h2, v, hv1, hv2⟩ := hs 1 le_rfl (by norm_num)
  obtain ⟨h3, w, hw2, hw3⟩ := hs 2 (by norm_num) (by norm_num)
  change q 2 ∈ concatL 2 at h2
  change q 3 ∈ concatL 3 at h3
  change StartsAt (q 2) v at hv2
  change StartsAt (q 3) w at hw3
  simp only [concatL, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rw [h1] at hv1 <;> rw [h2] at hv2 hw2 <;> rw [h3] at hw3 <;>
    simp only [EndsAt, StartsAt, List.getLast?_cons_cons, List.getLast?_singleton,
      List.head?_cons, Option.some.injEq] at hv1 hv2 hw2 hw3 <;>
    first | exact Or.inl ⟨h1, h2, h3⟩ | exact Or.inr ⟨h1, h2, h3⟩ | omega

/-- The concatenation of `concatL` is `twoPathsR`, in the form of the hypothesis of `obs:concat`. -/
theorem mem_twoPathsR_iff (P : List ℕ) :
    P ∈ twoPathsR ↔ ∃ q, IsPieceSeq concatL 3 q ∧ P = concatPieces q 3 := by
  constructor
  · intro hP
    simp only [twoPathsR, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · exact ⟨concatQ₁, isPieceSeq_concatQ₁, by decide⟩
    · exact ⟨concatQ₂, isPieceSeq_concatQ₂, by decide⟩
  · rintro ⟨q, hq, rfl⟩
    have e : concatPieces q 3 = concat (concat (q 1) (q 2)) (q 3) := rfl
    rcases isPieceSeq_concatL hq with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [e, h1, h2, h3] <;> decide

/-- The path `[1, …, 8]` of `fig:trim`. -/
def figQ : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8]

/-- The set `S = {2, 4, 7}` of `fig:trim`. -/
def figS : Finset ℕ := {2, 4, 7}

/-- The set `T = {6, 8}` of `fig:trim`. -/
def figT : Finset ℕ := {6, 8}

theorem isPath_figQ : IsPath (listGraph figQ) figQ := by unfold IsPath IsWalk; decide

/-- The hypotheses of `def:trim` hold for the path of `fig:trim`. -/
theorem trimHyp_fig : TrimHyp figQ figS figT := by
  refine ⟨by decide, ⟨6, by decide, by decide⟩, fun a y _ hy => ?_⟩
  have hyT : y ∈ figT := hy.2.1
  simp only [figT, Finset.mem_insert, Finset.mem_singleton] at hyT
  have ha : a = 1 := by
    rename_i h; simpa [StartsAt, figQ] using h.symm
  subst ha
  rcases hyT with rfl | rfl
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩

end PrelimDigraphsAux

open PrelimDigraphsAux

/-! ### Subgraphs, intersections, paths and cycles -/

theorem sec_prelim_digraphs_inter_is_subgraph_hyps :
    ∃ D F₁ F₂ : Digraph ℕ, F₁.IsSubgraph D ∧ F₂.IsSubgraph D :=
  ⟨cycleGraph [0, 1, 2], listGraph [0, 1], listGraph [1, 2],
    by unfold Digraph.IsSubgraph; decide, by unfold Digraph.IsSubgraph; decide⟩

theorem sec_prelim_digraphs_meet_iff_inter_hyps :
    ∃ D F₁ F₂ : Digraph ℕ, F₁.IsSubgraph D ∧ F₂.IsSubgraph D :=
  sec_prelim_digraphs_inter_is_subgraph_hyps

theorem sec_prelim_digraphs_trivial_path_hyps : ∃ (D : Digraph ℕ) (v : ℕ), v ∈ D.verts :=
  ⟨listGraph [0], 0, by decide⟩

theorem sec_prelim_digraphs_path_subgraph_hyps : ∃ (D : Digraph ℕ) (Q : List ℕ), IsPath D Q :=
  ⟨cycleGraph [0, 1, 2], [0, 1, 2], by unfold IsPath IsWalk; decide⟩

/-- The directed triangle `[0, 1, 2]` is a cycle. -/
theorem isCycle_triangle : IsCycle (cycleGraph [0, 1, 2]) [0, 1, 2] :=
  ⟨by decide, by unfold IsPath IsWalk; decide, 2, 0, rfl, rfl, by decide⟩

/-- The two vertices `[0, 1]` with both arcs form a cycle of length 2. -/
theorem isCycle_two : IsCycle (cycleGraph [0, 1]) [0, 1] :=
  ⟨by decide, by unfold IsPath IsWalk; decide, 1, 0, rfl, rfl, by decide⟩

theorem sec_prelim_digraphs_cycle_subgraph_hyps : ∃ (D : Digraph ℕ) (C : List ℕ), IsCycle D C :=
  ⟨_, _, isCycle_triangle⟩

theorem sec_prelim_digraphs_cycle_length_hyps : ∃ (D : Digraph ℕ) (C : List ℕ), IsCycle D C :=
  ⟨_, _, isCycle_triangle⟩

theorem sec_prelim_digraphs_cycle_outdeg_hyps :
    ∃ (D : Digraph ℕ) (Z : List ℕ) (v : ℕ), IsCycle D Z ∧ v ∈ Z :=
  ⟨_, _, 0, isCycle_triangle, by decide⟩

theorem sec_prelim_digraphs_cycle_segment_hyps :
    ∃ (D : Digraph ℕ) (Z : List ℕ) (u v : ℕ), IsCycle D Z ∧ u ∈ Z ∧ v ∈ Z ∧ u ≠ v :=
  ⟨_, _, 2, 1, isCycle_triangle, by decide, by decide, by decide⟩

theorem sec_prelim_digraphs_subpath_wd_hyps :
    ∃ (D : Digraph ℕ) (Q : List ℕ) (u v : ℕ), IsPath D Q ∧ u ∈ Q ∧ (u = v ∨ Precedes Q u v) :=
  ⟨listGraph [0, 1, 2, 3], [0, 1, 2, 3], 1, 2, by unfold IsPath IsWalk; decide, by decide,
    Or.inr ⟨by decide, 1, 2, by decide, rfl, rfl⟩⟩

theorem sec_prelim_digraphs_concat_wd_hyps :
    ∃ (D : Digraph ℕ) (Q₁ Q₂ : List ℕ) (x : ℕ),
      IsWalk D Q₁ ∧ IsWalk D Q₂ ∧ EndsAt Q₁ x ∧ StartsAt Q₂ x :=
  ⟨cycleGraph [0, 1, 2], [0, 1, 2], [2, 0, 1], 2, by unfold IsWalk; decide,
    by unfold IsWalk; decide, rfl, rfl⟩

/-! ### `obs:subpath` -/

theorem obs_subpath_i_hyps :
    ∃ (D : Digraph ℕ) (Q Y : List ℕ) (a b : ℕ), IsPath D Q ∧ IsPath D Y ∧
      (listGraph Y).IsSubgraph (listGraph Q) ∧ StartsAt Y a ∧ EndsAt Y b :=
  ⟨listGraph [0, 1, 2, 3], [0, 1, 2, 3], [1, 2], 1, 2, by unfold IsPath IsWalk; decide,
    by unfold IsPath IsWalk; decide, by unfold Digraph.IsSubgraph; decide, rfl, rfl⟩

theorem obs_subpath_i_order_hyps :
    ∃ (D : Digraph ℕ) (Q Y : List ℕ) (x y : ℕ), IsPath D Q ∧ IsPath D Y ∧
      (listGraph Y).IsSubgraph (listGraph Q) ∧ x ∈ Y ∧ y ∈ Y ∧ x ≠ y :=
  ⟨listGraph [0, 1, 2, 3], [0, 1, 2, 3], [1, 2], 1, 2, by unfold IsPath IsWalk; decide,
    by unfold IsPath IsWalk; decide, by unfold Digraph.IsSubgraph; decide, by decide, by decide,
    by decide⟩

theorem obs_subpath_i_arcs_hyps :
    ∃ (D : Digraph ℕ) (Q Y : List ℕ) (e : ℕ × ℕ), IsPath D Q ∧ IsPath D Y ∧
      (listGraph Y).IsSubgraph (listGraph Q) ∧ e ∈ (listGraph Q).arcs ∧ e.1 ∈ Y ∧ e.2 ∈ Y :=
  ⟨listGraph [0, 1, 2, 3], [0, 1, 2, 3], [1, 2], (1, 2), by unfold IsPath IsWalk; decide,
    by unfold IsPath IsWalk; decide, by unfold Digraph.IsSubgraph; decide, by decide, by decide,
    by decide⟩

/-- The instance has a subgraph `F` with a vertex (`5`) and arcs outside `Q`. -/
theorem obs_subpath_i_inter_hyps :
    ∃ (D : Digraph ℕ) (Q Y : List ℕ) (F : Digraph ℕ), IsPath D Q ∧ IsPath D Y ∧
      (listGraph Y).IsSubgraph (listGraph Q) ∧ F.IsSubgraph D ∧ Q.toFinset ∩ F.verts ⊆ Y.toFinset ∧
      (listGraph Y).IsSubgraph F :=
  ⟨(listGraph [0, 1, 2, 3]).union (listGraph [1, 5, 2]), [0, 1, 2, 3], [1, 2],
    (listGraph [1, 2]).union (listGraph [1, 5, 2]),
    by unfold IsPath IsWalk; decide, by unfold IsPath IsWalk; decide,
    by unfold Digraph.IsSubgraph; decide, by unfold Digraph.IsSubgraph; decide, by decide,
    by unfold Digraph.IsSubgraph; decide⟩

theorem obs_subpath_ii_hyps :
    ∃ (D : Digraph ℕ) (Q Y₁ Y₂ : List ℕ), IsPath D Q ∧ IsSubpath Q Y₁ ∧ IsSubpath Q Y₂ ∧
      Disjoint Y₁.toFinset Y₂.toFinset :=
  ⟨listGraph [0, 1, 2, 3], [0, 1, 2, 3], [0, 1], [2, 3], by unfold IsPath IsWalk; decide,
    ⟨0, 1, by decide, Or.inr ⟨by decide, 0, 1, by decide, rfl, rfl⟩, by decide⟩,
    ⟨2, 3, by decide, Or.inr ⟨by decide, 2, 3, by decide, rfl, rfl⟩, by decide⟩, by decide⟩

/-! ### Reversal, prefixes and suffixes -/

theorem sec_prelim_digraphs_rev_subgraph_hyps : ∃ D F : Digraph ℕ, F.IsSubgraph D :=
  ⟨cycleGraph [0, 1, 2], listGraph [0, 1], by unfold Digraph.IsSubgraph; decide⟩

theorem sec_prelim_digraphs_rev_walk_hyps : ∃ (D : Digraph ℕ) (Q : List ℕ), IsWalk D Q :=
  ⟨cycleGraph [0, 1, 2], [0, 1, 2, 0, 1], by unfold IsWalk; decide⟩

theorem sec_prelim_digraphs_rev_path_hyps : ∃ (D : Digraph ℕ) (Q : List ℕ), IsPath D Q :=
  ⟨listGraph [0, 1, 2], [0, 1, 2], by unfold IsPath IsWalk; decide⟩

theorem sec_prelim_digraphs_suffix_eq_prefix_rev_hyps :
    ∃ (D : Digraph ℕ) (Q : List ℕ), IsPath D Q :=
  sec_prelim_digraphs_rev_path_hyps

/-- The two conjuncts of the claim have different premises on `t`; each one is satisfied by a
strictly monotone function (`t = id` and `t x = 3 - x` on the path `0 → 1 → 2 → 3`). -/
theorem sec_prelim_digraphs_monotone_on_arcs_hyps :
    (∃ (D : Digraph ℕ) (Q : List ℕ) (t : ℕ → ℕ), IsPath D Q ∧ (∀ e ∈ listArcs Q, t e.1 ≤ t e.2) ∧
      ∀ e ∈ listArcs Q, t e.1 < t e.2) ∧
    (∃ (D : Digraph ℕ) (Q : List ℕ) (t : ℕ → ℕ), IsPath D Q ∧ (∀ e ∈ listArcs Q, t e.2 ≤ t e.1) ∧
      ∀ e ∈ listArcs Q, t e.2 < t e.1) :=
  ⟨⟨listGraph [0, 1, 2, 3], [0, 1, 2, 3], id, by unfold IsPath IsWalk; decide, by decide,
      by decide⟩,
    ⟨listGraph [0, 1, 2, 3], [0, 1, 2, 3], fun x => 3 - x, by unfold IsPath IsWalk; decide,
      by decide, by decide⟩⟩

theorem sec_prelim_digraphs_nonincr_iff_rev_hyps : ∃ (D : Digraph ℕ) (Q : List ℕ), IsPath D Q :=
  sec_prelim_digraphs_rev_path_hyps

theorem obs_prefix_i_hyps : ∃ (D : Digraph ℕ) (Q : List ℕ), IsPath D Q :=
  sec_prelim_digraphs_rev_path_hyps

/-- Premises of the four conjuncts: two nested prefixes `{0} ⊆ {0,1,2}` and two nested suffixes
`{3} ⊆ {1,2,3}` of the path `0 → 1 → 2 → 3`. -/
theorem obs_prefix_ii_hyps :
    ∃ (D : Digraph ℕ) (Q : List ℕ) (X X' Y Y' : Finset ℕ), IsPath D Q ∧
      IsPrefixSet Q X ∧ IsPrefixSet Q X' ∧ X ⊆ X' ∧ X ≠ X' ∧
      IsSuffixSet Q Y ∧ IsSuffixSet Q Y' ∧ Y ⊆ Y' ∧ Y ≠ Y' :=
  ⟨listGraph [0, 1, 2, 3], [0, 1, 2, 3], {0}, {0, 1, 2}, {3}, {1, 2, 3},
    by unfold IsPath IsWalk; decide, ⟨1, by decide, by decide⟩, ⟨3, by decide, by decide⟩,
    by decide, by decide, ⟨3, by decide, by decide⟩, ⟨1, by decide, by decide⟩, by decide,
    by decide⟩

/-- `t = id` is non-decreasing and `t x = 3 - x` is non-increasing along `0 → 1 → 2 → 3`. -/
theorem obs_prefix_iii_hyps :
    (∃ (D : Digraph ℕ) (Q : List ℕ) (t : ℕ → ℕ), IsPath D Q ∧ NondecAlong t Q) ∧
    (∃ (D : Digraph ℕ) (Q : List ℕ) (t : ℕ → ℕ), IsPath D Q ∧ NonincAlong t Q) :=
  ⟨⟨listGraph (List.range 4), List.range 4, id, by unfold IsPath IsWalk; decide,
      fun _ _ h => (lt_of_precedes_range h).le⟩,
    ⟨listGraph (List.range 4), List.range 4, fun x => 3 - x, by unfold IsPath IsWalk; decide,
      fun _ _ h => by have := lt_of_precedes_range h; dsimp only; omega⟩⟩

/-- `t x = x / 2` (levels `{0,1}` and `{2,3}`) is non-decreasing along `0 → 1 → 2 → 3`. -/
theorem obs_prefix_iii_levels_hyps :
    ∃ (D : Digraph ℕ) (Q : List ℕ) (t : ℕ → ℕ), IsPath D Q ∧ (NondecAlong t Q ∨ NonincAlong t Q) :=
  ⟨listGraph (List.range 4), List.range 4, fun x => x / 2, by unfold IsPath IsWalk; decide,
    Or.inl fun _ _ h => Nat.div_le_div_right (lt_of_precedes_range h).le⟩

/-! ### Walks and reachability -/

/-- The walk `0, 1, 2, 0, 1` of the triangle repeats vertices. -/
theorem obs_walk_path_hyps :
    ∃ (F : Digraph ℕ) (W : List ℕ) (u v : ℕ), IsWalk F W ∧ StartsAt W u ∧ EndsAt W v ∧ ¬ W.Nodup :=
  ⟨cycleGraph [0, 1, 2], [0, 1, 2, 0, 1], 0, 1, by unfold IsWalk; decide, rfl, rfl, by decide⟩

theorem obs_walk_path_step_vertices_hyps :
    ∃ (F : Digraph ℕ) (W P : List ℕ) (u v : ℕ), u ≠ v ∧ IsPath F P ∧ StartsAt P u ∧ EndsAt P v ∧
      ∀ e ∈ listArcs P, e ∈ listArcs W :=
  ⟨cycleGraph [0, 1, 2], [0, 1, 2, 0, 1], [1, 2, 0], 1, 0, by decide,
    by unfold IsPath IsWalk; decide, rfl, rfl, by decide⟩

/-- The walk `0, 1, 2, 0, 1` of the triangle, from `0` to `1 ≠ 0`, repeats vertices. -/
theorem obs_walk_path_source_hyps :
    ∃ (F : Digraph ℕ) (W : List ℕ) (u v : ℕ), u ≠ v ∧ IsWalk F W ∧ StartsAt W u ∧ EndsAt W v ∧
      ¬ W.Nodup :=
  ⟨cycleGraph [0, 1, 2], [0, 1, 2, 0, 1], 0, 1, by decide, by unfold IsWalk; decide, rfl, rfl,
    by decide⟩

example (h : Paper.Statements.obs_walk_path.source) : True := by
  obtain ⟨F, W, u, v, h1, h2, h3, h4, -⟩ := obs_walk_path_source_hyps
  exact (fun _ => trivial) (h ℕ F W u v h1 h2 h3 h4)

theorem sec_prelim_digraphs_reach_self_hyps : ∃ (D : Digraph ℕ) (u : ℕ), u ∈ D.verts :=
  ⟨listGraph [0], 0, by decide⟩

/-! ### Linkages -/

theorem sec_prelim_digraphs_linkage_distinct_ends_hyps :
    ∃ (D : Digraph ℕ) (R : Finset (List ℕ)) (Q Q' : List ℕ), IsLinkage D R ∧ Q ∈ R ∧ Q' ∈ R ∧
      Q ≠ Q' :=
  ⟨twoPaths, twoPathsR, [0, 1, 2, 3], [10, 11, 12, 13], isLinkage_twoPathsR, by decide, by decide,
    by decide⟩

theorem sec_prelim_digraphs_linkage_card_hyps :
    ∃ (D : Digraph ℕ) (R : Finset (List ℕ)), IsLinkage D R ∧ R.card = 2 :=
  ⟨twoPaths, twoPathsR, isLinkage_twoPathsR, by decide⟩

/-- `twoPathsR` is a `{0,10}`-`{3,13}`-linkage of `twoPaths`. -/
theorem isXYLinkage_twoPathsR : IsXYLinkage twoPaths {0, 10} {3, 13} twoPathsR :=
  ⟨isLinkage_twoPathsR, by unfold IsXYPath StartsAt EndsAt; decide⟩

theorem sec_prelim_digraphs_linkage_rev_hyps :
    ∃ (D : Digraph ℕ) (X Y : Finset ℕ) (R : Finset (List ℕ)), IsXYLinkage D X Y R ∧ R.card = 2 :=
  ⟨_, _, _, _, isXYLinkage_twoPathsR, by decide⟩

theorem obs_full_linkage_hyps :
    ∃ (D : Digraph ℕ) (X Y : Finset ℕ) (s : ℕ) (R : Finset (List ℕ)),
      X.card = s ∧ Y.card = s ∧ IsXYLinkage D X Y R ∧ R.card = s :=
  ⟨_, _, _, 2, _, by decide, by decide, isXYLinkage_twoPathsR, by decide⟩

theorem obs_full_linkage_unique_hyps :
    ∃ (D : Digraph ℕ) (X Y : Finset ℕ) (s : ℕ) (R : Finset (List ℕ)),
      X.card = s ∧ Y.card = s ∧ IsXYLinkage D X Y R ∧ R.card = s :=
  obs_full_linkage_hyps

/-! ### The trim (`def:trim`) -/

theorem def_trim_starts_in_hyps :
    ∃ (D : Digraph ℕ) (Q : List ℕ) (S T : Finset ℕ), IsPath D Q ∧ Disjoint S T ∧
      (∃ s ∈ S, StartsAt Q s) ∧ ∃ v ∈ Q, v ∈ T :=
  ⟨listGraph [0, 1, 2, 3], [0, 1, 2, 3], {0, 2}, {1, 3}, by unfold IsPath IsWalk; decide, by decide,
    ⟨0, by decide, rfl⟩, ⟨1, by decide, by decide⟩⟩

/-- The instance of `fig:trim`. -/
theorem def_trim_wd_hyps :
    ∃ (D : Digraph ℕ) (Q : List ℕ) (S T : Finset ℕ) (a : ℕ), IsPath D Q ∧ TrimHyp Q S T ∧
      StartsAt Q a :=
  ⟨_, figQ, figS, figT, 1, isPath_figQ, trimHyp_fig, rfl⟩

theorem sec_prelim_digraphs_trim_meets_hyps :
    ∃ (D : Digraph ℕ) (Q : List ℕ) (S T : Finset ℕ), IsPath D Q ∧ TrimHyp Q S T :=
  ⟨_, figQ, figS, figT, isPath_figQ, trimHyp_fig⟩

/-- The trims of the two paths are proper subpaths: `[1, 2]` and `[11, 12]`. -/
theorem sec_prelim_digraphs_trim_linkage_hyps :
    ∃ (D : Digraph ℕ) (S T : Finset ℕ) (R : Finset (List ℕ)), Disjoint S T ∧ IsXYLinkage D S T R ∧
      linkTrim R S T = {[1, 2], [11, 12]} :=
  ⟨twoPaths, {0, 1, 10, 11}, {2, 3, 12, 13}, twoPathsR, by decide,
    ⟨isLinkage_twoPathsR, by unfold IsXYPath StartsAt EndsAt; decide⟩, by decide⟩

theorem sec_prelim_digraphs_trim_linkage_step_disjoint_hyps :
    ∃ (Q Q' : List ℕ) (S T : Finset ℕ), Disjoint Q.toFinset Q'.toFinset ∧
      trim Q S T ≠ [] ∧ trim Q' S T ≠ [] :=
  ⟨[0, 1, 2, 3], [10, 11, 12, 13], {0, 1, 10, 11}, {2, 3, 12, 13}, by decide, by decide, by decide⟩

/-! ### Separators and Menger's Theorem -/

/-- In the path `0 → 1 → 2`, `{1}` separates `{0, 1}` from `{1, 2}`. -/
theorem isSeparator_path3 : IsSeparator (listGraph [0, 1, 2]) {0, 1} {1, 2} {1} := by
  intro Q hQ hXY
  have harcs : ((listGraph [0, 1, 2]).deleteVerts {1}).arcs = ∅ := by decide
  have hverts : ((listGraph [0, 1, 2]).deleteVerts {1}).verts = {0, 2} := by decide
  obtain ⟨⟨hne, hv, hch⟩, -⟩ := hQ
  match Q, hne, hv, hch, hXY with
  | [a], _, hv, _, hXY =>
    have ha := hv a (List.mem_singleton_self a)
    rw [hverts] at ha
    rw [Paper.Lib.isXYPath_singleton_iff] at hXY
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hXY
    omega
  | a :: b :: _, _, _, hch, _ =>
    have hab := (List.isChain_cons_cons.1 hch).1
    rw [harcs] at hab
    exact absurd hab (Finset.notMem_empty _)

theorem sec_prelim_digraphs_separator_contains_inter_hyps :
    ∃ (D : Digraph ℕ) (X Y Z : Finset ℕ), X ⊆ D.verts ∧ Y ⊆ D.verts ∧ IsSeparator D X Y Z ∧
      (X ∩ Y).Nonempty :=
  ⟨listGraph [0, 1, 2], {0, 1}, {1, 2}, {1}, by decide, by decide, isSeparator_path3, by decide⟩

theorem prop_menger_hyps : ∃ (F : Digraph ℕ) (X Y : Finset ℕ), X ⊆ F.verts ∧ Y ⊆ F.verts :=
  ⟨twoPaths, {0, 10}, {3, 13}, by decide, by decide⟩

/-! ### Concatenation of linkages (`obs:concat`) -/

/-- Three linkages of order 2 (`r = 3`, so that the condition for `|c - c'| ≥ 2` is not empty), and
their concatenation. -/
theorem obs_concat_hyps :
    ∃ (D : Digraph ℕ) (L : ℕ → Finset (List ℕ)) (r : ℕ) (K : Finset (List ℕ)),
      IsConcatenable D L r ∧ ∀ P, P ∈ K ↔ ∃ q, IsPieceSeq L r q ∧ P = concatPieces q r :=
  ⟨twoPaths, concatL, 3, twoPathsR, isConcatenable_concatL, mem_twoPathsR_iff⟩

theorem obs_concat_step_bijection_hyps :
    ∃ (D : Digraph ℕ) (A B : Finset (List ℕ)), IsLinkage D A ∧ IsLinkage D B ∧ ends A = starts B ∧
      A.card = 2 :=
  ⟨twoPaths, concatL 1, concatL 2, isLinkage_concatL le_rfl (by norm_num),
    isLinkage_concatL (by norm_num) (by norm_num), by decide, by decide⟩

theorem obs_concat_step_partition_hyps :
    ∃ (D : Digraph ℕ) (L : ℕ → Finset (List ℕ)) (r : ℕ), IsConcatenable D L r :=
  ⟨twoPaths, concatL, 3, isConcatenable_concatL⟩

theorem obs_concat_step_meet_consecutive_hyps :
    ∃ (D : Digraph ℕ) (L : ℕ → Finset (List ℕ)) (r c c' : ℕ) (R R' : List ℕ) (x : ℕ),
      IsConcatenable D L r ∧ 1 ≤ c ∧ c ≤ c' ∧ c' ≤ r ∧ R ∈ L c ∧ R' ∈ L c' ∧ (c ≠ c' ∨ R ≠ R') ∧
      x ∈ R ∧ x ∈ R' :=
  ⟨twoPaths, concatL, 3, 1, 2, [0, 1], [1, 2], 1, isConcatenable_concatL, le_rfl, by norm_num,
    by norm_num, by decide, by decide, Or.inl (by norm_num), by decide, by decide⟩

theorem obs_concat_step_unique_common_hyps :
    ∃ (D : Digraph ℕ) (L : ℕ → Finset (List ℕ)) (r : ℕ) (q : ℕ → List ℕ) (c : ℕ),
      IsConcatenable D L r ∧ IsPieceSeq L r q ∧ 1 ≤ c ∧ c < r :=
  ⟨twoPaths, concatL, 3, concatQ₁, 2, isConcatenable_concatL, isPieceSeq_concatQ₁, by norm_num,
    by norm_num⟩

theorem obs_concat_step_paths_hyps :
    ∃ (D : Digraph ℕ) (L : ℕ → Finset (List ℕ)) (r : ℕ) (q q' : ℕ → List ℕ),
      IsConcatenable D L r ∧ IsPieceSeq L r q ∧ IsPieceSeq L r q' ∧ q 1 ≠ q' 1 :=
  ⟨twoPaths, concatL, 3, concatQ₁, concatQ₂, isConcatenable_concatL, isPieceSeq_concatQ₁,
    isPieceSeq_concatQ₂, by decide⟩

/-! ### Evaluations of the definitions of `Paper.Defs.Prelim` and of the core on small inputs -/

/-- `Z[u,v]` in the triangle `0 → 1 → 2 → 0`: from `1` to `0` it goes through `2`; `Z[2,2] = [2]`;
from `0` to `2` it goes through `1`. -/
theorem eval_cycleSeg :
    cycleSeg [0, 1, 2] 1 0 = [1, 2, 0] ∧ cycleSeg [0, 1, 2] 2 2 = [2] ∧
      cycleSeg [0, 1, 2] 0 2 = [0, 1, 2] ∧ cycleSeg [0, 1, 2] 2 1 = [2, 0, 1] := by decide

/-- Subpaths, concatenation, reversal and length on small lists. -/
theorem eval_subpath_concat :
    subpath [0, 1, 2, 3] 1 2 = [1, 2] ∧ subpath [0, 1, 2, 3] 2 2 = [2] ∧
      concat [0, 1, 2] [2, 0, 1] = [0, 1, 2, 0, 1] ∧ walkLength [0, 1, 2, 0, 1] = 4 ∧
      walkLength [5] = 0 ∧ walkRev [0, 1, 2] = [2, 1, 0] ∧ innerVerts [0, 1, 2, 3] = {1, 2} ∧
      innerVerts [0, 1] = ∅ := by decide

/-- The first and last entries in a set, as used by the trim, on the path of `fig:trim`: the first
vertex in `T` is `y = v₆`, the last vertex of `Q[v₁, v₆]` in `S` is `x = v₄`, and the trim is
`Q[v₄, v₆]`; with a set `{9}` that `Q` misses, the trim is the junk value `[]`. -/
theorem eval_firstIn_lastIn :
    firstIn figQ figT = some 6 ∧ lastIn (figQ.take 6) figS = some 4 ∧
      trim figQ figS figT = [4, 5, 6] ∧ firstIn figQ {9} = none ∧ trim figQ figS {9} = [] := by
  decide

/-- The trim of the path `0 → 1 → 2 → 3` from `{0, 2}` to `{1, 3}` is `[0, 1]`; the trims of the
paths of `twoPathsR` are `[1, 2]` and `[11, 12]`. -/
theorem eval_trim :
    trim [0, 1, 2, 3] {0, 2} {1, 3} = [0, 1] ∧
      linkTrim twoPathsR {0, 1, 10, 11} {2, 3, 12, 13} = {[1, 2], [11, 12]} := by decide

/-- The concatenation of `concatL` (computed by `linkConcat`) is `twoPathsR`, and so are the walks
`concatPieces q 3` of the two sequences of pieces. -/
theorem eval_linkConcat :
    linkConcat concatL 3 = twoPathsR ∧ concatPieces concatQ₁ 3 = [0, 1, 2, 3] ∧
      concatPieces concatQ₂ 3 = [10, 11, 12, 13] ∧ linkConcat concatL 1 = concatL 1 := by decide

/-- `starts`, `ends`, `linkVerts`, `linkRev` on `twoPathsR`. -/
theorem eval_linkage :
    starts twoPathsR = {0, 10} ∧ ends twoPathsR = {3, 13} ∧
      linkVerts twoPathsR = {0, 1, 2, 3, 10, 11, 12, 13} ∧
      linkRev twoPathsR = {[3, 2, 1, 0], [13, 12, 11, 10]} := by decide

/-- The arcs of a path and of a cycle as subgraphs. -/
theorem eval_listGraph :
    (listGraph [0, 1, 2]).arcs = {(0, 1), (1, 2)} ∧
      (cycleGraph [0, 1, 2]).arcs = {(0, 1), (1, 2), (2, 0)} ∧
      (cycleGraph [0, 1]).arcs = {(0, 1), (1, 0)} ∧ (cycleGraph [0, 1, 2]).outDeg 0 = 1 ∧
      (cycleGraph [0, 1, 2]).inDeg 0 = 1 := by decide

/-- `Precedes` on a path: `1` precedes `3` on `0 → 1 → 2 → 3`, but not conversely, and no vertex
precedes itself. -/
theorem eval_precedes :
    Precedes [0, 1, 2, 3] 1 3 ∧ ¬ Precedes [0, 1, 2, 3] 3 1 ∧ ¬ Precedes [0, 1, 2, 3] 2 2 := by
  refine ⟨⟨by decide, 1, 3, by decide, rfl, rfl⟩, fun h => ?_, fun h => h.1 rfl⟩
  have := (Paper.Lib.precedes_iff_idxOf (by decide)).1 h
  revert this; decide

/-- Prefixes of `0 → 1 → 2`: `{0, 1}` is a prefix, `{1, 2}` is not (it is a suffix), `∅` is both. -/
theorem eval_prefix :
    IsPrefixSet [0, 1, 2] {0, 1} ∧ ¬ IsPrefixSet [0, 1, 2] {1, 2} ∧ IsSuffixSet [0, 1, 2] {1, 2} ∧
      IsPrefixSet [0, 1, 2] ∅ ∧ IsSuffixSet [0, 1, 2] ∅ := by
  refine ⟨⟨2, by decide, by decide⟩, ?_, ⟨1, by decide, by decide⟩, ⟨0, by decide, by decide⟩,
    ⟨3, by decide, by decide⟩⟩
  rintro ⟨i, hi, h⟩
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i <;> revert h <;> decide

/-- Integer intervals: `[1,3]` is one, `∅ = [3,1]` is not. -/
theorem eval_integerInterval :
    IsIntegerInterval (Finset.Icc 1 3) ∧ ¬ IsIntegerInterval (Finset.Icc 3 1) := by
  refine ⟨⟨1, 3, by norm_num, rfl⟩, ?_⟩
  rintro ⟨i, j, hij, h⟩
  have : (Finset.Icc (3 : ℤ) 1) = ∅ := by decide
  rw [this] at h
  exact absurd h.symm (Finset.nonempty_iff_ne_empty.1 (Finset.nonempty_Icc.2 hij))

/-- `Meets`, `MeetsSet`, `IsHit` on small instances. -/
theorem eval_meets :
    Meets (listGraph [0, 1]) (listGraph [1, 2]) ∧ ¬ Meets (listGraph [0, 1]) (listGraph [2, 3]) ∧
      MeetsSet (listGraph [0, 1]) {1, 5} ∧ IsHit [0, 1, 2] [5, 1] 1 := by
  refine ⟨⟨1, by decide, by decide⟩, ?_, ⟨1, by decide, by decide⟩, by decide, by decide⟩
  rintro ⟨v, h1, h2⟩
  revert h1 h2; simp [listGraph]; omega

/-- Reachability from a set, and the union `D(𝓡 ∪ G)`. -/
theorem eval_reach_union :
    ReachableFrom (listGraph [0, 1, 2]) {0} 2 ∧
      (linkUnion {[0, 1]} (listGraph [1, 2])).arcs = {(0, 1), (1, 2)} := by
  refine ⟨⟨0, by decide, [0, 1, 2], by unfold IsPath IsWalk; decide, rfl, rfl⟩, by decide⟩

end Paper.Checks
