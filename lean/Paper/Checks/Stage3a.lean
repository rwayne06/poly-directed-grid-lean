import Paper.Checks.Stage3aInst
import Paper.Checks.Instances
import Paper.Checks.LibCopy

/-!
# Non-vacuity witnesses and evaluations for Section 13, first part (`sec:stage3` to `sec:s3-assembly`)

For every claim `X` of `Paper.Statements` in `Statements/Stage3a.lean` and every cited result of
`Cited/Stage3.lean` whose statement has hypotheses, the theorem `X_hyps` (dots replaced by `_`) proves
that all its hypotheses can be satisfied at once by an explicit instance; the section `ApplyChecks`
applies each claim to its witness, which checks that the witnessed hypotheses are exactly those of the
claim. The instances are small explicit digraphs on `ℕ`, the cycle of well-linked sets of
`Paper.Checks.Instances` (for `thm:stage3`), and the layered instance of `Paper.Checks.Stage3aInst` on
`ℕ × ℕ`, which is built for every width and length, so that the thresholds of the statements are met
exactly: width `P = 10` with `m = b = 81` clusters for `lem:s3-column` (`h = 4`), width `10` with
`163` clusters for `lem:s3-clean-columns`, the full setting of the proof of `lem:s3-assembly` at `K = 2`
(width `w_2 = 10`, `9` clusters) and at `K = 3` for `fig:s3-column` (width `w_3 = 65`, `25` clusters).
For `def_s3_grid.union_acyclic`, two rows and the spines of two clusters of the layered instance of width
`2` form an acyclic grid of size `2` (`lyGrid`) whose cells are paths with two vertices and one arc; its
union is also checked to be acyclic directly (`lyGrid_union_acyclic`).

Claims without hypotheses (beyond the type of the digraph) need no witness: `thm_stage3.degrees`,
`def_s3_grid.w1_w2_not_w3`, `fig_s3_web`, `fig_s3_hops`, `fig_s3_marks`, `sec_s3_prep.rrst_acyclic`,
`lem_s3_column.param_b`, `lem_s3_assembly.param_degrees`.

Partial witnesses: `lem_s3_lift.acyclic_step_4`, `.acyclic_step_6`, `.acyclic_step_7` and
`.acyclic_step_8` assume a cycle `C` of the union `F` of the references and a lift; these are the steps
of the paper's proof by contradiction of `lem:s3-lift`(iii) (`F` is acyclic), so this hypothesis cannot
be satisfied if `lem:s3-lift`(iii) holds. Their other hypotheses are witnessed.

The section `Stage3aEval` evaluates the definitions on small inputs: the parameters at `K = 2, 3` and
`p = 2`, the block intervals of `lem:s3-clean-columns`, the list helpers, `MeetsBefore` in both
directions, matchings, a digraph without one-shift routing, monotone subsequences, the references and
auxiliary digraphs of the layered instance, and the lift of the walk of `fig:s3-temporal`
(`eval_lift_figTemporal`), which meets `R'` in `R'[u, v]` and whose union with the references is
acyclic, as the caption says.
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib

open Stage3aAux Stage3aLy

/-! ### `thm:stage3` -/

/-- `thm_stage3.values`: its hypothesis `2 ≤ k` is satisfiable. (`thm_stage3.degrees` is an existence
claim without hypotheses.) -/
theorem thm_stage3_values_hyps : ∃ k : ℕ, 2 ≤ k := ⟨2, le_rfl⟩

/-! ### `sec:s3-grids` -/

theorem sec_s3_grids_meets_subpaths_hyps :
    ∃ (D : Digraph ℕ) (Q : List ℕ) (X : Digraph ℕ),
      IsPath D Q ∧ IsPathDigraph (X.inter (listGraph Q)) :=
  ⟨listGraph [0, 1, 2], [0, 1, 2], listGraph [1, 2], ⟨⟨by simp, by decide, by decide⟩, by decide⟩,
    isPathDigraph_inter_of_infix (by decide) (by simp) (by decide)⟩

theorem sec_s3_grids_meets_dichotomy_hyps :
    ∃ (D : Digraph ℕ) (Q : List ℕ) (X X' : Digraph ℕ),
      IsPath D Q ∧ IsPathDigraph (X.inter (listGraph Q)) ∧ IsPathDigraph (X'.inter (listGraph Q)) ∧
      Disjoint (X.verts ∩ Q.toFinset) (X'.verts ∩ Q.toFinset) :=
  ⟨listGraph [0, 1, 2, 3], [0, 1, 2, 3], listGraph [2, 3], listGraph [0, 1],
    ⟨⟨by simp, by decide, by decide⟩, by decide⟩,
    isPathDigraph_inter_of_infix (by decide) (by simp) (by decide),
    isPathDigraph_inter_of_infix (by decide) (by simp) (by decide), by decide⟩

namespace Stage3aAux

/-- The rows of the two-row example: `X 1 = [0, 1]`, `X 2 = [2, 3]` on the path `[0, 1, 2, 3]`. -/
def twoBlocks : ℕ → Digraph ℕ := fun c => listGraph [2 * c - 2, 2 * c - 1]

end Stage3aAux

namespace Stage3aAux

theorem twoBlocks_meetsInOrder : MeetsInOrder [0, 1, 2, 3] twoBlocks 2 := by
  intro c c' h1 h2 h3
  obtain rfl : c = 1 := by omega
  obtain rfl : c' = 2 := by omega
  exact meetsBefore_of (by decide) (isPathDigraph_inter_of_infix (by decide) (by simp) (by decide))
    (isPathDigraph_inter_of_infix (by decide) (by simp) (by decide)) (by decide) (by decide)

end Stage3aAux

theorem par_s3_between_hyps :
    ∃ (D : Digraph ℕ) (Q : List ℕ) (X : ℕ → Digraph ℕ) (r c d : ℕ) (u v : ℕ),
      IsPath D Q ∧ MeetsInOrder Q X r ∧ 1 ≤ c ∧ c < d ∧ d ≤ r ∧
      IsLastAlong Q (X c).verts u ∧ IsFirstAlong Q (X d).verts v :=
  ⟨listGraph [0, 1, 2, 3], [0, 1, 2, 3], twoBlocks, 2, 1, 2, 1, 2,
    ⟨⟨by simp, by decide, by decide⟩, by decide⟩, twoBlocks_meetsInOrder, le_rfl, by omega, le_rfl,
    isLastAlong_of (by decide) (by decide) (by decide) (by decide),
    isFirstAlong_of (by decide) (by decide) (by decide) (by decide)⟩

/-! ### `def:s3-grid` -/

namespace Stage3aLy

/-- The rows of index `0` and `1` of the layered instance through the clusters `S_1, S_2`:
`U_x = a_{1,x-1} b_{1,x-1} a_{2,x-1} b_{2,x-1}`. -/
def lyGridU : ℕ → List (ℕ × ℕ) := fun x => lrow (x - 1) 1 2

/-- The spines of the clusters `S_1, S_2` of the layered instance of width `2`:
`Z_y = (y,0) (y,1) (y,2) (y,3)`. -/
def lyGridZ : ℕ → List (ℕ × ℕ) := fun y => spine y 0 4

/-- A digraph with the vertices and arcs of a non-empty list without repetitions is a path digraph. -/
theorem isPathDigraph_of_eq {V : Type} [DecidableEq V] {H : Digraph V} (Y : List V) (hne : Y ≠ [])
    (hnd : Y.Nodup) (hv : H.verts = Y.toFinset) (ha : H.arcs = (listGraph Y).arcs) : IsPathDigraph H :=
  ⟨Y, hne, hnd, Digraph.ext' hv.symm ha.symm⟩

/-- The rows `lyGridU` and the spines `lyGridZ` form an acyclic grid of size `2` in the part `D_{1,2}` of the
layered instance of width `2`. Its cells are paths with two vertices and one arc:
`U_x ∩ Z_y = a_{y,x-1} b_{y,x-1}` (a spine arc, which is also an arc of the row). -/
theorem lyGrid : IsAcyclicGrid ((lyp 2).part 1 2) 2 lyGridU lyGridZ := by
  have w1 : ∀ x ∈ Finset.Icc 1 2, ∀ y ∈ Finset.Icc 1 2,
      IsPathDigraph ((listGraph (lyGridU x)).inter (listGraph (lyGridZ y))) := by
    intro x hx y hy
    simp only [Finset.mem_Icc] at hx hy
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine isPathDigraph_of_eq [(y, 2 * (x - 1)), (y, 2 * (x - 1) + 1)] (by simp) ?_ ?_ ?_ <;>
      interval_cases x <;> interval_cases y <;> decide
  refine ⟨by norm_num, ⟨fun x hx => ?_, by decide, fun y hy => ?_, by decide⟩, w1, ?_, ?_⟩
  · simp only [Finset.mem_Icc] at hx
    exact isPath_lrow (by omega) (by norm_num) le_rfl (by norm_num)
  · simp only [Finset.mem_Icc] at hy
    exact IsPath.mono (lyS_isSubgraph_part (by omega) (by omega))
      (isPath_spine (by norm_num) (by norm_num))
  · intro x hx y y' hy hyy' hy'
    obtain rfl : y' = 2 := by omega
    obtain rfl : y = 1 := by omega
    simp only [Finset.mem_Icc] at hx
    obtain ⟨hx1, hx2⟩ := hx
    interval_cases x <;>
      exact meetsBefore_of (by decide)
        (by rw [inter_comm']; exact w1 _ (by decide) _ (by decide))
        (by rw [inter_comm']; exact w1 _ (by decide) _ (by decide)) (by decide) (by decide)
  · intro y hy x x' hx hxx' hx'
    obtain rfl : x' = 2 := by omega
    obtain rfl : x = 1 := by omega
    simp only [Finset.mem_Icc] at hy
    obtain ⟨hy1, hy2⟩ := hy
    interval_cases y <;>
      exact meetsBefore_of (by decide) (w1 _ (by decide) _ (by decide)) (w1 _ (by decide) _ (by decide))
        (by decide) (by decide)

/-- Evaluation: the union of the grid `lyGrid` is acyclic, checked directly (the potential `10g + k` of the
vertex `(g, k)` increases along every arc of the union), as `def_s3_grid.union_acyclic` says. -/
theorem lyGrid_union_acyclic : IsAcyclic (gridUnion 2 lyGridU lyGridZ) :=
  isAcyclic_of_potential (fun v => 10 * v.1 + v.2) (by decide)

end Stage3aLy

/-- `def_s3_grid.union_acyclic`: an acyclic grid of size `2` (`lyGrid`: two rows of the layered instance
through the clusters `S_1, S_2` and the spines of these clusters, in `D_{1,2}`), whose cells are paths with
two vertices and one arc. -/
theorem def_s3_grid_union_acyclic_hyps :
    ∃ (F : Digraph (ℕ × ℕ)) (K : ℕ) (U Z : ℕ → List (ℕ × ℕ)), IsAcyclicGrid F K U Z :=
  ⟨_, 2, _, _, lyGrid⟩

theorem def_s3_grid_cell_subpath_hyps :
    ∃ (D : Digraph ℕ) (U Z : List ℕ), IsPath D U ∧ IsPath D Z ∧
      IsPathDigraph ((listGraph U).inter (listGraph Z)) :=
  ⟨listGraph [0, 1, 2], [0, 1, 2], [1, 2], ⟨⟨by simp, by decide, by decide⟩, by decide⟩,
    ⟨⟨by simp, by decide, by decide⟩, by decide⟩,
    isPathDigraph_inter_of_infix' (by decide) (by simp) (by decide)⟩

/-! ### `def:s3-ordered` and the text after it -/

theorem def_s3_ordered_identity_required_hyps :
    ∃ (F : Digraph ℕ) (a b : List ℕ), HasOneShiftRouting F a b :=
  ⟨bip 3, List.range 3, List.range' 3 3,
    hasOneShiftRouting_of_complete (bip_orderedPair 3) (by simp) (bip_arcs 3)⟩

/-- `def_s3_ordered.identity_outside_shift`: `A = [0, 1, 2]`, `B = [3, 4, 5]`, the matching
`{(a_1, b_2), (a_3, b_3)}` with the forward shift `(a_1, b_2)`. -/
theorem def_s3_ordered_identity_outside_shift_hyps :
    ∃ (F : Digraph ℕ) (a b : List ℕ) (M : Finset (ℕ × ℕ)) (e₀ : ℕ × ℕ),
      IsOrderedPair F a b ∧ IsPartialMatching a b M ∧ IsIncreasingMatching a b M ∧ e₀ ∈ M ∧
      IsForwardShift a b e₀ ∧ (∀ e ∈ M, e ≠ e₀ → IsIdentityPair a b e) :=
  ⟨bip 3, [0, 1, 2], [3, 4, 5], {(0, 4), (2, 5)}, (0, 4), bip_orderedPair 3,
    ⟨by decide, by decide, by decide⟩, by unfold IsIncreasingMatching; decide, by decide,
    by unfold IsForwardShift; decide, by unfold IsIdentityPair; decide⟩

/-- `fig_s3_oneshift`: twelve distinct vertices, and a digraph in which `A` and `B` have one-shift
routing (the hypothesis of the last conjunct). -/
theorem fig_s3_oneshift_hyps :
    ∃ (a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ : ℕ),
      [a₁, a₂, a₃, a₄, a₅, a₆, b₁, b₂, b₃, b₄, b₅, b₆].Nodup ∧
      ∃ F : Digraph ℕ, HasOneShiftRouting F [a₁, a₂, a₃, a₄, a₅, a₆] [b₁, b₂, b₃, b₄, b₅, b₆] :=
  ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, by decide, bip 6,
    hasOneShiftRouting_of_complete (bip_orderedPair 6) (by simp) (bip_arcs 6)⟩

theorem par_s3_reverse_orders_hyps :
    ∃ (F : Digraph ℕ) (a b : List ℕ) (p : ℕ), HasIncrLinkageThrough F a b p :=
  ⟨bip 3, List.range 3, List.range' 3 3, 2,
    hasIncrLinkageThrough_of_complete (bip_orderedPair 3) (bip_arcs 3) 2⟩

/-- `par_s3_reverse_orders.step_char`: disjoint ordered sets and a partial matching. -/
theorem par_s3_reverse_orders_step_char_hyps :
    ∃ (F : Digraph ℕ) (a b : List ℕ) (M : Finset (ℕ × ℕ)), IsOrderedPair F a b ∧ IsPartialMatching a b M :=
  ⟨bip 3, [0, 1, 2], [3, 4, 5], {(0, 4), (2, 5)}, bip_orderedPair 3,
    ⟨by decide, by decide, by decide⟩⟩

/-- `par_s3_reverse_orders.step_reverse`: as for `step_char`, with two pairs that compare in the same way
in both entries. -/
theorem par_s3_reverse_orders_step_reverse_hyps :
    ∃ (F : Digraph ℕ) (a b : List ℕ) (M : Finset (ℕ × ℕ)), IsOrderedPair F a b ∧ IsPartialMatching a b M ∧
      ∀ e ∈ M, ∀ e' ∈ M, (a.idxOf e.1 < a.idxOf e'.1 ↔ b.idxOf e.2 < b.idxOf e'.2) :=
  ⟨bip 3, [0, 1, 2], [3, 4, 5], {(0, 4), (2, 5)}, bip_orderedPair 3,
    ⟨by decide, by decide, by decide⟩, by decide⟩

theorem lem_erdos_szekeres_hyps :
    ∃ (r r' n : ℕ) (x : Fin n → ℝ), 1 ≤ r ∧ 1 ≤ r' ∧ Function.Injective x ∧ (r - 1) * (r' - 1) < n :=
  ⟨3, 3, 5, fun i => (i.val : ℝ), by norm_num, by norm_num,
    fun i j h => Fin.ext (by simpa using h), by norm_num⟩

/-- `Paper.Cited.ErdosSzekeres35_eq_8`: the hypotheses `1 ≤ i`, `1 ≤ k`, and a sequence of
`(i-1)(k-1)+1` positive ordinates (the hypothesis of the first part). -/
theorem ErdosSzekeres35_eq_8_hyps :
    ∃ i k : ℕ, 1 ≤ i ∧ 1 ≤ k ∧ ∃ y : Fin ((i - 1) * (k - 1) + 1) → ℝ, ∀ c, 0 < y c :=
  ⟨3, 3, by norm_num, by norm_num, fun c => (c.val : ℝ) + 1, fun c => by
    have : (0 : ℝ) ≤ c.val := Nat.cast_nonneg _
    linarith⟩

/-! ### `prop:rrst-column` -/

/-- `prop_rrst_column` with `r = 2`: three disjoint single-vertex paths on the acyclic path
`0 → 1 → 2`, met by that path. -/
theorem prop_rrst_column_hyps :
    ∃ (r : ℕ) (F : Digraph ℕ) (U : ℕ → List ℕ), 1 ≤ r ∧ IsAcyclic F ∧
      (∀ c ∈ Finset.Icc 1 (r * (r + 1) / 2), IsPath F (U c)) ∧
      (∀ c ∈ Finset.Icc 1 (r * (r + 1) / 2), ∀ c' ∈ Finset.Icc 1 (r * (r + 1) / 2), c ≠ c' →
        Disjoint (U c).toFinset (U c').toFinset) ∧
      (∃ Q, IsPath F Q ∧ ∀ c ∈ Finset.Icc 1 (r * (r + 1) / 2), ∃ v ∈ Q, v ∈ U c) := by
  refine ⟨2, listGraph [0, 1, 2], fun c => [c - 1], by norm_num,
    isAcyclic_of_potential id (by decide), ?_, ?_, ⟨[0, 1, 2], ⟨⟨by simp, by decide, by decide⟩,
      by decide⟩, by decide⟩⟩
  · intro c hc
    exact Paper.Checks.LibCopy.isPath_singleton (by revert c; decide)
  · decide

namespace Stage3aAux

/-- `Paper.Cited.ReedRST96_4_6` with `r = 1`: one vertex, no edge. -/
def rrstPoint : RRSTDigraph ℕ ℕ := ⟨{0}, ∅, id, id, by simp⟩

end Stage3aAux

theorem ReedRST96_4_6_hyps :
    ∃ (G : RRSTDigraph ℕ ℕ) (r : ℕ) (P : ℕ → RRSTSub ℕ ℕ) (Q : RRSTSub ℕ ℕ),
      1 ≤ r ∧ ¬ G.HasDirectedCircuit ∧
      (∀ i ∈ Finset.Icc 1 (r * (r + 1) / 2), G.IsPath (P i)) ∧
      (∀ i ∈ Finset.Icc 1 (r * (r + 1) / 2), ∀ j ∈ Finset.Icc 1 (r * (r + 1) / 2), i ≠ j →
        Disjoint (P i).verts (P j).verts) ∧
      G.IsPath Q ∧ (∀ i ∈ Finset.Icc 1 (r * (r + 1) / 2), ¬ Disjoint Q.verts (P i).verts) := by
  have hP : rrstPoint.IsPath ⟨{0}, ∅⟩ :=
    ⟨⟨by simp [rrstPoint], by simp, by simp⟩, [0], [], by simp, by simp, by simp, by simp, by simp,
      by simp⟩
  refine ⟨rrstPoint, 1, fun _ => ⟨{0}, ∅⟩, ⟨{0}, ∅⟩, le_rfl, ?_, fun _ _ => hP, ?_, hP, ?_⟩
  · rintro ⟨vs, es, hvs, -, hlen, hes, -⟩
    obtain ⟨e, he⟩ : ∃ e, e ∈ es := by
      rcases es with _ | ⟨e, _⟩
      · simp at hlen; exact absurd (List.eq_nil_of_length_eq_zero hlen.symm) hvs
      · exact ⟨e, by simp⟩
    simpa [rrstPoint] using hes e he
  · intro i hi j hj hij; simp at hi hj; omega
  · intro i _; simp

/-- `sec_s3_prep.rrst_paths`: the hypotheses of its first two parts (a path of the paper and a path in
the sense of [ReedRST96]). (`sec_s3_prep.rrst_acyclic` has no hypothesis beyond the digraph.) -/
theorem sec_s3_prep_rrst_paths_hyps :
    ∃ (D : Digraph ℕ) (Q : List ℕ) (H : RRSTSub ℕ (ℕ × ℕ)), IsPath D Q ∧ D.toRRST.IsPath H :=
  ⟨listGraph [0, 1], [0, 1], ⟨{0, 1}, {(0, 1)}⟩, ⟨⟨by simp, by decide, by decide⟩, by decide⟩,
    ⟨⟨by decide, by decide, by decide⟩, [0, 1], [(0, 1)], by simp, by simp, by simp,
      fun i e he => by
        rcases i with _ | i
        · simp at he; subst he; simp [Digraph.toRRST]
        · simp at he, by decide, by decide⟩⟩

/-- `sec_s3_prep.rrst_meets`. -/
theorem sec_s3_prep_rrst_meets_hyps :
    ∃ Z U : List ℕ, IsPathDigraph ((listGraph Z).inter (listGraph U)) :=
  ⟨[0, 1], [1, 2], ⟨[1], by simp, by simp, Digraph.ext' (by decide) (by decide)⟩⟩

/-! ### `lem:s3-column` (small steps) -/

theorem lem_s3_column_param_rrst_hyps : ∃ h : ℕ, 4 ≤ h := ⟨4, le_rfl⟩

theorem lem_s3_column_step_order_hyps :
    ∃ (D : Digraph ℕ) (Z : List ℕ) (Ys : Finset (List ℕ)) (h : ℕ),
      IsPath D Z ∧ (∀ Y ∈ Ys, ∀ Y' ∈ Ys, Y ≠ Y' → Disjoint Y.toFinset Y'.toFinset) ∧
      (∀ Y ∈ Ys, IsPathDigraph ((listGraph Y).inter (listGraph Z))) ∧ h ≤ Ys.card := by
  refine ⟨listGraph [0, 1, 2, 3], [0, 1, 2, 3], {[2, 3], [0, 1]}, 2,
    ⟨⟨by simp, by decide, by decide⟩, by decide⟩, by decide, ?_, by decide⟩
  intro Y hY
  simp only [Finset.mem_insert, Finset.mem_singleton] at hY
  rcases hY with rfl | rfl <;>
    exact isPathDigraph_inter_of_infix (by decide) (by simp) (by decide)

/-! ### `lem:s3-clean-columns` (small steps) and `fig:s3-shift-route` -/

namespace Stage3aAux

/-- Six single-vertex references `Y_x = [x]` on the column `Z = [1, …, 6]`. -/
def sixPath : List ℕ := [1, 2, 3, 4, 5, 6]

end Stage3aAux

namespace Stage3aAux

theorem sixPath_isPath : IsPath (listGraph sixPath) sixPath :=
  ⟨⟨by simp [sixPath], by decide, by decide⟩, by decide⟩

end Stage3aAux

namespace Stage3aAux

theorem sixPath_meets : ∀ x ∈ Finset.Icc 1 6,
    IsPathDigraph ((listGraph ((fun y : ℕ => [y]) x)).inter (listGraph sixPath)) := by
  intro x hx
  refine isPathDigraph_inter_of_infix (singleton_infix ?_) (by simp) (by simp)
  simp only [Finset.mem_Icc] at hx
  simp only [sixPath, List.mem_cons, List.not_mem_nil]; omega

end Stage3aAux

namespace Stage3aAux

theorem sixPath_meetsInOrder : MeetsInOrder sixPath (fun x => listGraph [x]) 6 := by
  intro c c' h1 h2 h3
  have hc : c ∈ Finset.Icc 1 6 := Finset.mem_Icc.2 ⟨h1, by omega⟩
  have hc' : c' ∈ Finset.Icc 1 6 := Finset.mem_Icc.2 ⟨by omega, h3⟩
  refine meetsBefore_of (by decide) (sixPath_meets c hc) (sixPath_meets c' hc') ?_ ?_
  · rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_inter, mem_listGraph_verts, List.mem_singleton] at hx hx'; omega
  · intro u hu v hv _ _
    simp only [mem_listGraph_verts, List.mem_singleton] at hu hv
    subst hu hv
    have hu6 : u ≤ 6 := by omega
    interval_cases u <;> interval_cases v <;> first | omega | decide

end Stage3aAux

namespace Stage3aAux

theorem sixPath_hyps :
    (∀ x ∈ Finset.Icc 1 6, IsPath (listGraph sixPath) ((fun y : ℕ => [y]) x)) ∧
    (∀ x ∈ Finset.Icc 1 6, ∀ x' ∈ Finset.Icc 1 6, x ≠ x' →
      Disjoint ((fun y : ℕ => [y]) x).toFinset ((fun y : ℕ => [y]) x').toFinset) ∧
    IsPath (listGraph sixPath) sixPath ∧
    (∀ x ∈ Finset.Icc 1 6, IsPathDigraph ((listGraph ((fun y : ℕ => [y]) x)).inter
      (listGraph sixPath))) ∧
    MeetsInOrder sixPath (fun x => listGraph ((fun y : ℕ => [y]) x)) 6 ∧
    IsLastAlong sixPath ((fun y : ℕ => [y]) 2).toFinset 2 ∧
    IsFirstAlong sixPath ((fun y : ℕ => [y]) 5).toFinset 5 := by
  refine ⟨?_, by decide, sixPath_isPath, sixPath_meets, sixPath_meetsInOrder,
    isLastAlong_of (by decide) (by decide) (by decide) (by decide),
    isFirstAlong_of (by decide) (by decide) (by decide) (by decide)⟩
  intro x hx
  refine Paper.Checks.LibCopy.isPath_singleton ?_
  simp only [Finset.mem_Icc] at hx
  simp only [mem_listGraph_verts, sixPath, List.mem_cons, List.not_mem_nil]; omega

end Stage3aAux

theorem fig_s3_shift_route_hyps :
    ∃ (F : Digraph ℕ) (Y : ℕ → List ℕ) (Z : List ℕ) (u v : ℕ),
      (∀ x ∈ Finset.Icc 1 6, IsPath F (Y x)) ∧
      (∀ x ∈ Finset.Icc 1 6, ∀ x' ∈ Finset.Icc 1 6, x ≠ x' → Disjoint (Y x).toFinset (Y x').toFinset) ∧
      IsPath F Z ∧ (∀ x ∈ Finset.Icc 1 6, IsPathDigraph ((listGraph (Y x)).inter (listGraph Z))) ∧
      MeetsInOrder Z (fun x => listGraph (Y x)) 6 ∧
      IsLastAlong Z (Y 2).toFinset u ∧ IsFirstAlong Z (Y 5).toFinset v :=
  ⟨listGraph sixPath, fun y => [y], sixPath, 2, 5, sixPath_hyps⟩

theorem lem_s3_clean_columns_step_shift_path_hyps :
    ∃ (F : Digraph ℕ) (h : ℕ) (Y : ℕ → List ℕ) (Z : List ℕ) (c d : ℕ) (u v : ℕ),
      (∀ x ∈ Finset.Icc 1 h, IsPath F (Y x)) ∧
      (∀ x ∈ Finset.Icc 1 h, ∀ x' ∈ Finset.Icc 1 h, x ≠ x' → Disjoint (Y x).toFinset (Y x').toFinset) ∧
      IsPath F Z ∧ (∀ x ∈ Finset.Icc 1 h, IsPathDigraph ((listGraph (Y x)).inter (listGraph Z))) ∧
      MeetsInOrder Z (fun x => listGraph (Y x)) h ∧ 1 ≤ c ∧ c < d ∧ d ≤ h ∧
      IsLastAlong Z (Y c).toFinset u ∧ IsFirstAlong Z (Y d).toFinset v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := sixPath_hyps
  exact ⟨listGraph sixPath, 6, fun y => [y], sixPath, 2, 5, 2, 5, h1, h2, h3, h4, h5, by norm_num,
    by norm_num, by norm_num, h6, h7⟩

/-- `lem_s3_clean_columns.step_disjoint`: the hypotheses, with an index `e` outside `[c, d]`. -/
theorem lem_s3_clean_columns_step_disjoint_hyps :
    ∃ (F : Digraph ℕ) (h : ℕ) (Y : ℕ → List ℕ) (Z : List ℕ) (c d : ℕ) (u v : ℕ) (e : ℕ),
      (∀ x ∈ Finset.Icc 1 h, IsPath F (Y x)) ∧
      (∀ x ∈ Finset.Icc 1 h, ∀ x' ∈ Finset.Icc 1 h, x ≠ x' → Disjoint (Y x).toFinset (Y x').toFinset) ∧
      IsPath F Z ∧ (∀ x ∈ Finset.Icc 1 h, IsPathDigraph ((listGraph (Y x)).inter (listGraph Z))) ∧
      MeetsInOrder Z (fun x => listGraph (Y x)) h ∧ 1 ≤ c ∧ c < d ∧ d ≤ h ∧
      IsLastAlong Z (Y c).toFinset u ∧ IsFirstAlong Z (Y d).toFinset v ∧
      e ∈ Finset.Icc 1 h ∧ (e < c ∨ d < e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := sixPath_hyps
  exact ⟨listGraph sixPath, 6, fun y => [y], sixPath, 2, 5, 2, 5, 6, h1, h2, h3, h4, h5, by norm_num,
    by norm_num, by norm_num, h6, h7, by decide, by norm_num⟩

namespace Stage3aAux

/-- A digraph for `step_oneshift`: references `Y_1 = [0, 1]`, `Y_2 = [2, 3]`, column `Z = [0, 2]`. -/
def oneShiftF : Digraph ℕ := ⟨{0, 1, 2, 3}, {(0, 1), (2, 3), (0, 2)}, by decide, by decide⟩

end Stage3aAux

theorem lem_s3_clean_columns_step_oneshift_hyps :
    ∃ (F : Digraph ℕ) (h : ℕ) (Y : ℕ → List ℕ) (Z : List ℕ), 1 ≤ h ∧
      (∀ x ∈ Finset.Icc 1 h, IsPath F (Y x)) ∧
      (∀ x ∈ Finset.Icc 1 h, ∀ x' ∈ Finset.Icc 1 h, x ≠ x' → Disjoint (Y x).toFinset (Y x').toFinset) ∧
      Disjoint (pathStartsList Y h).toFinset (pathEndsList Y h).toFinset ∧
      IsPath F Z ∧ (∀ x ∈ Finset.Icc 1 h, IsPathDigraph ((listGraph (Y x)).inter (listGraph Z))) ∧
      MeetsInOrder Z (fun x => listGraph (Y x)) h := by
  have hp1 : IsPathDigraph ((listGraph [0, 1]).inter (listGraph [0, 2])) :=
    ⟨[0], by simp, by simp, Digraph.ext' (by decide) (by decide)⟩
  have hp2 : IsPathDigraph ((listGraph [2, 3]).inter (listGraph [0, 2])) :=
    ⟨[2], by simp, by simp, Digraph.ext' (by decide) (by decide)⟩
  refine ⟨oneShiftF, 2, fun x => [2 * x - 2, 2 * x - 1], [0, 2], by norm_num, ?_, by decide, by decide,
    ⟨⟨by simp, by decide, by decide⟩, by decide⟩, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    obtain rfl | rfl : x = 1 ∨ x = 2 := by omega
    · exact ⟨⟨by simp, by decide, by decide⟩, by decide⟩
    · exact ⟨⟨by simp, by decide, by decide⟩, by decide⟩
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    obtain rfl | rfl : x = 1 ∨ x = 2 := by omega
    · exact hp1
    · exact hp2
  · intro c c' h1 h2 h3
    obtain rfl : c = 1 := by omega
    obtain rfl : c' = 2 := by omega
    exact meetsBefore_of (by decide) hp1 hp2 (by decide) (by decide)

/-! ### `lem:s3-assembly` (small steps and parameters) -/

theorem lem_s3_assembly_param_bounds_hyps : ∃ K : ℕ, 2 ≤ K := ⟨2, le_rfl⟩

theorem lem_s3_assembly_param_es_hyps : ∃ K : ℕ, 2 ≤ K := ⟨2, le_rfl⟩

/-- `lem_s3_assembly.step_direction`: `2 ≤ K` (the direction map is arbitrary). -/
theorem lem_s3_assembly_step_direction_hyps : ∃ K : ℕ, 2 ≤ K := ⟨2, le_rfl⟩

theorem lem_s3_assembly_step_select_hyps :
    ∃ (K : ℕ) (I : Finset ℕ), 2 ≤ K ∧ I ⊆ Finset.Icc 1 (assemblyQ K) ∧ K * (K - 1) ≤ I.card :=
  ⟨2, Finset.Icc 1 (assemblyQ 2), le_rfl, subset_rfl, by decide⟩

theorem lem_s3_assembly_step_marks_hyps :
    ∃ (F : Digraph ℕ) (T : List ℕ) (Fs : Finset (List ℕ)) (ord : List ℕ → ℕ) (K : ℕ),
      2 ≤ K ∧ IsPath F T ∧ (∀ ρ ∈ Fs, IsPath F ρ) ∧
      (∀ ρ ∈ Fs, ∀ ρ' ∈ Fs, ρ ≠ ρ' → Disjoint ρ.toFinset ρ'.toFinset) ∧
      (∀ ρ ∈ Fs, IsPathDigraph ((listGraph ρ).inter (listGraph T))) ∧
      Set.InjOn ord (Fs : Set (List ℕ)) ∧ (K - 1) ^ 2 < Fs.card := by
  refine ⟨listGraph [0, 1, 2, 3], [0, 1, 2, 3], {[0, 1], [2, 3]}, fun ρ => ρ.headD 0, 2, le_rfl,
    ⟨⟨by simp, by decide, by decide⟩, by decide⟩, ?_, by decide, ?_, ?_, by decide⟩
  · intro ρ hρ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
    rcases hρ with rfl | rfl <;> exact ⟨⟨by simp, by decide, by decide⟩, by decide⟩
  · intro ρ hρ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
    rcases hρ with rfl | rfl <;> exact isPathDigraph_inter_of_infix (by decide) (by simp) (by decide)
  · intro ρ hρ ρ' hρ' h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hρ hρ'
    rcases hρ with rfl | rfl <;> rcases hρ' with rfl | rfl <;> simp_all

theorem lem_s3_assembly_step_connections_hyps :
    ∃ (D : Digraph ℕ) (Q : List ℕ) (X : ℕ → Digraph ℕ) (r c : ℕ) (u v : ℕ),
      IsPath D Q ∧ MeetsInOrder Q X r ∧ 1 ≤ c ∧ c < r ∧
      IsLastAlong Q (X c).verts u ∧ IsFirstAlong Q (X (c + 1)).verts v :=
  ⟨listGraph [0, 1, 2, 3], [0, 1, 2, 3], twoBlocks, 2, 1, 1, 2,
    ⟨⟨by simp, by decide, by decide⟩, by decide⟩, twoBlocks_meetsInOrder, le_rfl, by omega,
    isLastAlong_of (by decide) (by decide) (by decide) (by decide),
    isFirstAlong_of (by decide) (by decide) (by decide) (by decide)⟩

theorem lem_s3_assembly_step_reverse_hyps :
    ∃ (a b : List ℕ) (Fs : Finset (List ℕ)) (f g : List ℕ → ℕ),
      a.Nodup ∧ b.Nodup ∧ (∀ ρ ∈ Fs, f ρ ∈ a ∧ g ρ ∈ b) ∧
      (∀ ρ ∈ Fs, ∀ ρ' ∈ Fs, (a.idxOf (f ρ) < a.idxOf (f ρ') ↔ b.idxOf (g ρ) < b.idxOf (g ρ'))) :=
  ⟨[0, 1], [2, 3], {[0], [1]}, fun ρ => ρ.headD 0, fun ρ => ρ.headD 0 + 2, by decide, by decide,
    by decide, by decide⟩

theorem lem_s3_assembly_step_buffer_matching_hyps :
    ∃ (F : Digraph ℕ) (a b : List ℕ) (K : ℕ) (xs ys : ℕ → ℕ),
      HasIncrLinkageThrough F a b K ∧ (∀ z ∈ Finset.Icc 1 K, xs z ∈ a ∧ ys z ∈ b) ∧
      (∀ z z', 1 ≤ z → z < z' → z' ≤ K → a.idxOf (xs z) < a.idxOf (xs z')) ∧
      (∀ z z', 1 ≤ z → z < z' → z' ≤ K → b.idxOf (ys z) < b.idxOf (ys z')) := by
  refine ⟨bip 2, List.range 2, List.range' 2 2, 2, fun z => z - 1, fun z => z + 1,
    hasIncrLinkageThrough_of_complete (bip_orderedPair 2) (bip_arcs 2) 2, by decide, ?_, ?_⟩ <;>
  · intro z z' h1 h2 h3
    obtain rfl : z = 1 := by omega
    obtain rfl : z' = 2 := by omega
    decide

/-! ### Parameter facts of `lem:s3-column` and `lem:s3-clean-columns` -/

theorem lem_s3_clean_columns_step_intervals_hyps :
    ∃ h m ℓ : ℕ, 4 ≤ h ∧ 1 ≤ m ∧ m * ((h - 1) ^ 4 + 1) - 1 ≤ ℓ + 1 :=
  ⟨4, 2, 162, by norm_num, by norm_num, by norm_num⟩

theorem lem_s3_clean_columns_param_block_size_hyps :
    ∃ h m ℓ ν : ℕ, 4 ≤ h ∧ 1 ≤ m ∧ m * ((h - 1) ^ 4 + 1) - 1 ≤ ℓ + 1 ∧ ν ∈ Finset.Icc 1 m :=
  ⟨4, 2, 162, 2, by norm_num, by norm_num, by norm_num, by decide⟩


/-! ### Witnesses: `def:s3-temporal`, `lem:s3-lift`, `lem:s3-walks` -/

namespace Stage3aAux

/-- The walk `(R^0, R^1, R^1, R^2)` of `fig:s3-temporal` (rows `0, 1, 1, 2` at the clusters `1..4`). -/
def figTemporalIdx : ℕ → ℕ := fun g => [0, 0, 1, 1, 2].getD g 0

end Stage3aAux

namespace Stage3aAux

theorem figTemporalIdx_lt (g : ℕ) : figTemporalIdx g < 3 := by
  unfold figTemporalIdx
  rcases g with _ | _ | _ | _ | _ | g <;> simp

end Stage3aAux

namespace Stage3aAux

theorem figTemporal_liftSetting :
    LiftSetting ((lyp 3).part 1 3) (lyp 3) 3 3 (lyL 3) 1 3 (lyWalk 3 figTemporalIdx)
      (lyHops figTemporalIdx) :=
  liftSetting_ly figTemporalIdx figTemporalIdx_lt (by norm_num) le_rfl (by norm_num) le_rfl

end Stage3aAux

theorem def_s3_temporal_refs_exist_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ), 1 ≤ m ∧ IsWLPath D p w 1 m :=
  ⟨_, lyp 2, 2, 2, by norm_num, isWLPath_ly (by norm_num) (by norm_num)⟩

theorem def_s3_temporal_refs_linkage_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))),
      TemporalSetting D p w m L :=
  ⟨_, _, 2, 2, _, temporalSetting_ly (by norm_num) (by norm_num)⟩

theorem def_s3_temporal_segment_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i : ℕ)
      (R : List (ℕ × ℕ)), TemporalSetting D p w m L ∧ i ∈ Finset.Icc 1 m ∧ R ∈ references p L 1 m :=
  ⟨_, _, 2, 2, _, 2, lrow 0 1 2, temporalSetting_ly (by norm_num) (by norm_num), by decide,
    (mem_references_ly (by norm_num)).2 ⟨0, by norm_num, rfl⟩⟩

theorem def_s3_temporal_joins_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ)))
      (R : List (ℕ × ℕ)) (g : ℕ),
      TemporalSetting D p w m L ∧ R ∈ references p L 1 m ∧ 1 ≤ g ∧ g < m :=
  ⟨_, _, 2, 2, _, lrow 0 1 2, 1, temporalSetting_ly (by norm_num) (by norm_num),
    (mem_references_ly (by norm_num)).2 ⟨0, by norm_num, rfl⟩, le_rfl, by norm_num⟩

theorem def_s3_temporal_lift_exists_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i j : ℕ)
      (X : ℕ → List (ℕ × ℕ)), TemporalSetting D p w m L ∧ 1 ≤ i ∧ i ≤ j ∧ j ≤ m ∧
      IsTemporalWalk p (references p L 1 m) i j X := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := figTemporal_liftSetting
  exact ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, h5⟩

/-- `fig_s3_temporal`: the walk `(R^0, R^1, R^1, R^2)` through `S_1, S_2, S_3` with its hops. -/
theorem fig_s3_temporal_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w : ℕ) (L : ℕ → Finset (List (ℕ × ℕ)))
      (X J : ℕ → List (ℕ × ℕ)),
      LiftSetting D p w 3 L 1 3 X J ∧ X 2 ≠ X 1 ∧ X 3 = X 2 ∧ X 4 ≠ X 3 := by
  refine ⟨_, _, _, _, _, _, figTemporal_liftSetting, fun h => ?_, rfl, fun h => ?_⟩ <;>
  · have := lrow_inj (by norm_num) h
    simp [figTemporalIdx] at this

theorem lem_s3_lift_item_s3_lift_strong_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i : ℕ),
      TemporalSetting D p w m L ∧ i ∈ Finset.Icc 1 m :=
  ⟨_, _, 3, 3, _, 2, temporalSetting_ly (by norm_num) (by norm_num), by decide⟩

theorem lem_s3_lift_item_s3_lift_path_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i j : ℕ)
      (X : ℕ → List (ℕ × ℕ)) (T : List (ℕ × ℕ)), TemporalSetting D p w m L ∧ 1 ≤ i ∧ i ≤ j ∧ j ≤ m ∧
      IsTemporalWalk p (references p L 1 m) i j X ∧ IsLift p (references p L 1 m) i j X T := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := figTemporal_liftSetting
  exact ⟨_, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, _, h6, rfl⟩

/-- Same hypotheses as `lem_s3_lift.item_s3_lift_path`. -/
theorem lem_s3_lift_item_s3_lift_acyclic_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i j : ℕ)
      (X : ℕ → List (ℕ × ℕ)) (T : List (ℕ × ℕ)), TemporalSetting D p w m L ∧ 1 ≤ i ∧ i ≤ j ∧ j ≤ m ∧
      IsTemporalWalk p (references p L 1 m) i j X ∧ IsLift p (references p L 1 m) i j X T :=
  lem_s3_lift_item_s3_lift_path_hyps

theorem lem_s3_lift_strong_step_1_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i : ℕ),
      TemporalSetting D p w m L ∧ i ∈ Finset.Icc 1 m :=
  lem_s3_lift_item_s3_lift_strong_hyps

theorem lem_s3_lift_strong_step_2_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i : ℕ)
      (R R' : List (ℕ × ℕ)), TemporalSetting D p w m L ∧ i ∈ Finset.Icc 1 m ∧
      R ∈ references p L 1 m ∧ R' ∈ references p L 1 m ∧ R ≠ R' :=
  ⟨_, _, 3, 3, _, 2, lrow 0 1 3, lrow 1 1 3, temporalSetting_ly (by norm_num) (by norm_num), by decide,
    (mem_references_ly (by norm_num)).2 ⟨0, by norm_num, rfl⟩,
    (mem_references_ly (by norm_num)).2 ⟨1, by norm_num, rfl⟩,
    fun h => absurd (lrow_inj (by norm_num) h) (by norm_num)⟩

theorem lem_s3_lift_strong_step_3_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i : ℕ)
      (R R' Q : List (ℕ × ℕ)) (x y : ℕ × ℕ), TemporalSetting D p w m L ∧ i ∈ Finset.Icc 1 m ∧
      R ∈ references p L 1 m ∧ R' ∈ references p L 1 m ∧ IsPath (p.S i) Q ∧ StartsAt Q x ∧
      EndsAt Q y ∧ x ∈ R ∧ y ∈ R' := by
  have hJ := isHop_ly (w := 3) (m := 3) (g := 2) (c := 0) (d := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_, _, 3, 3, _, 2, lrow 0 1 3, lrow 1 1 3, _, (2, 0), (2, 3),
    temporalSetting_ly (by norm_num) (by norm_num), by decide, hJ.1, hJ.2.1, hJ.2.2.2.1, rfl, rfl,
    by rw [mem_lrow]; norm_num, by rw [mem_lrow]; norm_num⟩

theorem lem_s3_lift_path_step_1_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i j : ℕ)
      (X J : ℕ → List (ℕ × ℕ)) (g : ℕ), LiftSetting D p w m L i j X J ∧ g ∈ Finset.Icc i j :=
  ⟨_, _, _, _, _, _, _, _, _, 2, figTemporal_liftSetting, by decide⟩

theorem lem_s3_lift_path_step_2_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i j : ℕ)
      (X J : ℕ → List (ℕ × ℕ)) (g : ℕ), LiftSetting D p w m L i j X J ∧ i ≤ g ∧ g < j :=
  ⟨_, _, _, _, _, _, _, _, _, 2, figTemporal_liftSetting, by norm_num, by norm_num⟩

theorem lem_s3_lift_path_step_3_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i j : ℕ)
      (X J : ℕ → List (ℕ × ℕ)), LiftSetting D p w m L i j X J :=
  ⟨_, _, _, _, _, _, _, _, _, figTemporal_liftSetting⟩

theorem lem_s3_lift_path_step_4_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i j : ℕ)
      (X J : ℕ → List (ℕ × ℕ)) (g : ℕ), LiftSetting D p w m L i j X J ∧ g ∈ Finset.Icc i (j + 1) :=
  ⟨_, _, _, _, _, _, _, _, _, 4, figTemporal_liftSetting, by decide⟩

theorem lem_s3_lift_acyclic_step_1_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i j : ℕ)
      (X J : ℕ → List (ℕ × ℕ)), LiftSetting D p w m L i j X J :=
  lem_s3_lift_path_step_3_hyps

theorem lem_s3_lift_acyclic_step_2_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i j : ℕ)
      (X J : ℕ → List (ℕ × ℕ)) (v : ℕ × ℕ),
      LiftSetting D p w m L i j X J ∧ v ∈ (liftUnion p L m X J i j).verts := by
  refine ⟨_, _, _, _, _, _, _, _, _, (1, 0), figTemporal_liftSetting, ?_⟩
  simp only [liftUnion, Digraph.union, linkGraph, Digraph.biUnion, Finset.mem_union,
    Finset.mem_biUnion]
  exact Or.inl ⟨lrow 0 1 3, (mem_references_ly (by norm_num)).2 ⟨0, by norm_num, rfl⟩,
    mem_listGraph_verts.2 (by rw [mem_lrow]; norm_num)⟩

theorem lem_s3_lift_acyclic_step_3_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i j : ℕ)
      (X J : ℕ → List (ℕ × ℕ)), LiftSetting D p w m L i j X J :=
  lem_s3_lift_path_step_3_hyps

/-- `lem_s3_lift.acyclic_step_4` (partial): the setting; the remaining hypothesis, a cycle of the union
`F` of the references and the lift, is the assumption of the paper's proof by contradiction and cannot
be satisfied if `lem:s3-lift`(iii) holds. -/
theorem lem_s3_lift_acyclic_step_4_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i j : ℕ)
      (X J : ℕ → List (ℕ × ℕ)), LiftSetting D p w m L i j X J :=
  lem_s3_lift_path_step_3_hyps

theorem lem_s3_lift_acyclic_step_5_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i j : ℕ)
      (X J : ℕ → List (ℕ × ℕ)), LiftSetting D p w m L i j X J :=
  lem_s3_lift_path_step_3_hyps

/-- `lem_s3_lift.acyclic_step_6` and `.acyclic_step_7` (partial): the setting and a cluster index; the
cycle hypothesis is that of the proof by contradiction (see `lem_s3_lift_acyclic_step_4_hyps`). -/
theorem lem_s3_lift_acyclic_step_6_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i j : ℕ)
      (X J : ℕ → List (ℕ × ℕ)) (g : ℕ), LiftSetting D p w m L i j X J ∧ g ∈ Finset.Icc 1 m :=
  ⟨_, _, _, _, _, _, _, _, _, 1, figTemporal_liftSetting, by decide⟩

theorem lem_s3_lift_acyclic_step_7_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i j : ℕ)
      (X J : ℕ → List (ℕ × ℕ)) (g : ℕ), LiftSetting D p w m L i j X J ∧ g ∈ Finset.Icc 1 m :=
  lem_s3_lift_acyclic_step_6_hyps

/-- `lem_s3_lift.acyclic_step_8` (partial): the setting and a move in `S_g`; the cycle hypothesis is
that of the proof by contradiction (see `lem_s3_lift_acyclic_step_4_hyps`). -/
theorem lem_s3_lift_acyclic_step_8_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i j : ℕ)
      (X J : ℕ → List (ℕ × ℕ)) (g : ℕ), LiftSetting D p w m L i j X J ∧ g ∈ Finset.Icc 1 m ∧
      g ∈ Finset.Icc i j ∧ X (g + 1) ≠ X g := by
  refine ⟨_, _, _, _, _, _, _, _, _, 1, figTemporal_liftSetting, by decide, by decide, fun h => ?_⟩
  have := lrow_inj (by norm_num) h
  simp [figTemporalIdx] at this

theorem lem_s3_walks_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i j : ℕ)
      (R R' : List (ℕ × ℕ)), TemporalSetting D p w m L ∧ 1 ≤ i ∧ i ≤ j ∧ j ≤ m ∧
      (w : ℤ) - 1 ≤ (j : ℤ) - i + 1 ∧ R ∈ references p L 1 m ∧ R' ∈ references p L 1 m :=
  ⟨_, _, 3, 3, _, 1, 3, lrow 0 1 3, lrow 2 1 3, temporalSetting_ly (by norm_num) (by norm_num),
    le_rfl, by norm_num, le_rfl, by norm_num, (mem_references_ly (by norm_num)).2 ⟨0, by norm_num, rfl⟩,
    (mem_references_ly (by norm_num)).2 ⟨2, by norm_num, rfl⟩⟩

theorem lem_s3_walks_step_monotone_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i n : ℕ)
      (R : List (ℕ × ℕ)), TemporalSetting D p w m L ∧ 1 ≤ i ∧ i + n ≤ m ∧ R ∈ references p L 1 m :=
  ⟨_, _, 3, 3, _, 1, 2, lrow 0 1 3, temporalSetting_ly (by norm_num) (by norm_num), le_rfl,
    by norm_num, (mem_references_ly (by norm_num)).2 ⟨0, by norm_num, rfl⟩⟩

theorem lem_s3_walks_step_grow_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i n : ℕ)
      (R : List (ℕ × ℕ)), TemporalSetting D p w m L ∧ 1 ≤ i ∧ i + n ≤ m ∧ R ∈ references p L 1 m ∧
      walkReach p (references p L 1 m) i R n ≠ references p L 1 m := by
  refine ⟨_, _, 3, 3, _, 1, 0, lrow 0 1 3, temporalSetting_ly (by norm_num) (by norm_num), le_rfl,
    by norm_num, (mem_references_ly (by norm_num)).2 ⟨0, by norm_num, rfl⟩, fun h => ?_⟩
  have h' := congrArg Finset.card h
  rw [card_references_ly (by norm_num)] at h'
  simp [walkReach] at h'

theorem lem_s3_walks_step_count_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))) (i j : ℕ)
      (R : List (ℕ × ℕ)), TemporalSetting D p w m L ∧ 1 ≤ i ∧ i ≤ j ∧ j ≤ m ∧
      (w : ℤ) - 1 ≤ (j : ℤ) - i + 1 ∧ R ∈ references p L 1 m :=
  ⟨_, _, 3, 3, _, 1, 3, lrow 0 1 3, temporalSetting_ly (by norm_num) (by norm_num),
    le_rfl, by norm_num, le_rfl, by norm_num, (mem_references_ly (by norm_num)).2 ⟨0, by norm_num, rfl⟩⟩

/-! ### Witnesses: `lem:s3-column` (with `h = 4`: width `P = 10`, `m = b = 81` clusters) -/

namespace Stage3aAux

theorem column_base :
    IsWLPath ((lyp 10).part 1 81) (lyp 10) ((4 - 1) ^ 2 + 1) 1 81 ∧
    IsRefChoice (lyp 10) ((4 - 1) ^ 2 + 1) 1 81 (lyL 10) :=
  ⟨isWLPath_ly (by norm_num) (by norm_num), fun i _ => ⟨lyL_isXYLinkage 10 i, card_lyL 10 i⟩⟩

end Stage3aAux

theorem lem_s3_column_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (h m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))),
      4 ≤ h ∧ (h - 1) ^ 4 ≤ m ∧ IsWLPath D p ((h - 1) ^ 2 + 1) 1 m ∧
      IsRefChoice p ((h - 1) ^ 2 + 1) 1 m L :=
  ⟨_, _, 4, 81, _, le_rfl, by norm_num, column_base⟩

theorem lem_s3_column_step_walk_all_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (h m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ))),
      4 ≤ h ∧ (h - 1) ^ 4 ≤ m ∧ IsWLPath D p ((h - 1) ^ 2 + 1) 1 m ∧
      IsRefChoice p ((h - 1) ^ 2 + 1) 1 m L :=
  lem_s3_column_hyps

theorem lem_s3_column_step_walks_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (h m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ)))
      (ord : ℕ → List (ℕ × ℕ)) (c : ℕ),
      4 ≤ h ∧ (h - 1) ^ 4 ≤ m ∧ IsWLPath D p ((h - 1) ^ 2 + 1) 1 m ∧
      IsRefChoice p ((h - 1) ^ 2 + 1) 1 m L ∧
      Set.BijOn ord (Finset.Icc 1 ((h - 1) ^ 2 + 1) : Set ℕ) (references p L 1 m : Set (List (ℕ × ℕ))) ∧
      c ∈ Finset.Icc 1 ((h - 1) ^ 2) := by
  refine ⟨_, _, 4, 81, _, fun c => lrow (c - 1) 1 81, 1, le_rfl, by norm_num, column_base.1,
    column_base.2, ⟨fun c hc => ?_, fun c hc c' hc' h => ?_, fun R hR => ?_⟩, by decide⟩
  · simp only [Finset.coe_Icc, Set.mem_Icc] at hc
    exact Finset.mem_coe.2 ((mem_references_ly (by norm_num)).2 ⟨c - 1, by omega, rfl⟩)
  · simp only [Finset.coe_Icc, Set.mem_Icc] at hc hc'
    have := lrow_inj (by norm_num) h
    omega
  · obtain ⟨c, hc, rfl⟩ := (mem_references_ly (by norm_num)).1 (Finset.mem_coe.1 hR)
    exact ⟨c + 1, by simp only [Finset.coe_Icc, Set.mem_Icc]; omega, by simp⟩

namespace Stage3aAux

/-- The walk of the proof of `lem:s3-column`: `R^1, …, R^10` in the clusters `1, …, 10`, then waits. -/
def columnIdx : ℕ → ℕ := fun g => min (g - 1) 9

end Stage3aAux

theorem lem_s3_column_step_lift_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (h m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ)))
      (X : ℕ → List (ℕ × ℕ)),
      4 ≤ h ∧ (h - 1) ^ 4 ≤ m ∧ IsWLPath D p ((h - 1) ^ 2 + 1) 1 m ∧
      IsRefChoice p ((h - 1) ^ 2 + 1) 1 m L ∧ IsTemporalWalk p (references p L 1 m) 1 m X ∧
      (∀ R ∈ references p L 1 m, VisitsRef 1 m X R) := by
  refine ⟨_, _, 4, 81, _, lyWalk 81 columnIdx, le_rfl, by norm_num, column_base.1, column_base.2,
    (lyWalk_temporal (w := 10) columnIdx (fun g => by simp only [columnIdx]; omega) (by norm_num)
      le_rfl le_rfl).1, fun R hR => ?_⟩
  obtain ⟨c, hc, rfl⟩ := (mem_references_ly (by norm_num)).1 hR
  exact ⟨c + 1, by simp only [Finset.mem_Icc]; omega, by
    simp only [lyWalk, columnIdx]; congr 1; omega⟩

set_option linter.constructorNameAsVariable false in
theorem lem_s3_column_step_rrst_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (h m : ℕ) (L : ℕ → Finset (List (ℕ × ℕ)))
      (T : List (ℕ × ℕ)),
      4 ≤ h ∧ (h - 1) ^ 4 ≤ m ∧ IsWLPath D p ((h - 1) ^ 2 + 1) 1 m ∧
      IsRefChoice p ((h - 1) ^ 2 + 1) 1 m L ∧ IsPath (p.part 1 m) T ∧
      (∀ R ∈ references p L 1 m, ∃ v ∈ T, v ∈ R) ∧
      IsAcyclic ((linkGraph (references p L 1 m)).union (listGraph T)) := by
  refine ⟨_, _, 4, 81, _, spine 1 0 20, le_rfl, by norm_num, column_base.1, column_base.2,
    Paper.Lib.IsPath.mono (lyS_isSubgraph_part (w := 10) le_rfl (by norm_num))
      (isPath_spine (by norm_num) (by norm_num)), fun R hR => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := (mem_references_ly (by norm_num)).1 hR
    exact ⟨(1, 2 * c), by rw [mem_spine]; simp; omega, by rw [mem_lrow]; simp⟩
  · refine isAcyclic_of_potential (fun v => v.1 * 20 + v.2) (fun e he => ?_)
    simp only [Digraph.union, Finset.mem_union, linkGraph, Digraph.biUnion, Finset.mem_biUnion] at he
    rcases he with ⟨R, hR, he⟩ | he
    · obtain ⟨c, hc, rfl⟩ := (mem_references_ly (by norm_num)).1 hR
      rw [mem_listGraph_arcs, mem_listArcs_lrow] at he
      omega
    · rw [mem_listGraph_arcs, mem_listArcs_spine] at he
      omega

/-! ### Witnesses: `lem:s3-clean-columns` (`h = 4`, width `10`, `m = 2` blocks, `ℓ = 162`) -/

theorem lem_s3_clean_columns_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (h m ℓ : ℕ),
      4 ≤ h ∧ 1 ≤ m ∧ IsWLPath D p ((h - 1) ^ 2 + 1) 0 ℓ ∧ m * ((h - 1) ^ 4 + 1) - 1 ≤ ℓ + 1 :=
  ⟨_, lyp 10, 4, 2, 162, le_rfl, by norm_num, isWLPath_ly (w := 10) (by norm_num) (by norm_num),
    by norm_num⟩

theorem lem_s3_clean_columns_step_columns_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (h m ℓ : ℕ),
      4 ≤ h ∧ 1 ≤ m ∧ IsWLPath D p ((h - 1) ^ 2 + 1) 0 ℓ ∧ m * ((h - 1) ^ 4 + 1) - 1 ≤ ℓ + 1 :=
  lem_s3_clean_columns_hyps

/-! ### Witnesses: `obs:s3-blocks` and `fig:s3-blocks` -/

namespace Stage3aAux

/-- Two blocks `[0, 1]`, `[3, 4]` of a path with clusters `S_0, …, S_4` (joint `S_2`). -/
def blkα : ℕ → ℕ := fun ν => [0, 0, 3].getD ν 0
/-- See `blkα`. -/
def blkβ : ℕ → ℕ := fun ν => [0, 1, 4].getD ν 0

end Stage3aAux

namespace Stage3aAux

theorem blk_intervals : IsBlockIntervals 4 2 blkα blkβ := by
  refine ⟨by norm_num, by decide, rfl, rfl, fun ν h1 h2 => ?_⟩
  obtain rfl : ν = 1 := by omega
  rfl

end Stage3aAux

namespace Stage3aAux

theorem blk_joint (s : Finset ℕ) (hs : s ⊆ Finset.range 2) :
    IsJointLinkage (lyp 2) blkα blkβ 1 (s.image (fun c => (1, 2 * c + 1)))
      (s.image (fun c => (1 + 2, 2 * c))) (jlk 1 s) :=
  isJointLinkage_ly hs rfl rfl

end Stage3aAux

theorem obs_s3_blocks_joint_linkage_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w ℓ τ : ℕ) (α β : ℕ → ℕ) (ν : ℕ) (X Y : Finset (ℕ × ℕ)),
      IsWLPath D p w 0 ℓ ∧ IsBlockIntervals ℓ τ α β ∧ 1 ≤ ν ∧ ν < τ ∧ X ⊆ p.B (β ν) ∧
      Y ⊆ p.A (α (ν + 1)) ∧ X.card = Y.card := by
  obtain ⟨h1, h2, h3, -⟩ := blk_joint (Finset.range 2) subset_rfl
  exact ⟨_, lyp 2, 2, 4, 2, blkα, blkβ, 1, _, _, isWLPath_ly (by norm_num) (by norm_num),
    blk_intervals, le_rfl, by norm_num, h1, h2, h3⟩

theorem obs_s3_blocks_step_link_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w ℓ τ : ℕ) (α β : ℕ → ℕ) (ν : ℕ) (X Y : Finset (ℕ × ℕ)),
      IsWLPath D p w 0 ℓ ∧ IsBlockIntervals ℓ τ α β ∧ 1 ≤ ν ∧ ν < τ ∧ X ⊆ p.B (β ν) ∧
      Y ⊆ p.A (α (ν + 1)) ∧ X.card = Y.card :=
  obs_s3_blocks_joint_linkage_hyps

theorem obs_s3_blocks_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w ℓ τ s : ℕ) (α β : ℕ → ℕ) (A' B' : ℕ → Finset (ℕ × ℕ))
      (C : ℕ → Finset (List (ℕ × ℕ))),
      IsWLPath D p w 0 ℓ ∧ IsBlockIntervals ℓ τ α β ∧ 1 ≤ s ∧
      (∀ ν ∈ Finset.Icc 1 τ, A' ν ⊆ p.A (α ν) ∧ (A' ν).card = s ∧ B' ν ⊆ p.B (β ν) ∧ (B' ν).card = s) ∧
      (∀ ν, 1 ≤ ν → ν < τ → IsJointLinkage p α β ν (B' ν) (A' (ν + 1)) (C ν)) := by
  refine ⟨_, lyp 2, 2, 4, 2, 2, blkα, blkβ, fun ν => lyA 2 (blkα ν), fun ν => lyB 2 (blkβ ν),
    fun ν => jlk (blkβ ν) (Finset.range 2), isWLPath_ly (by norm_num) (by norm_num), blk_intervals,
    by norm_num, fun ν _ => ⟨subset_rfl, card_lyA 2 _, subset_rfl, card_lyB 2 _⟩, fun ν h1 h2 => ?_⟩
  obtain rfl : ν = 1 := by omega
  exact blk_joint (Finset.range 2) subset_rfl

theorem obs_s3_blocks_step_disjoint_blocks_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w ℓ τ : ℕ) (α β : ℕ → ℕ) (ν ν' : ℕ),
      IsWLPath D p w 0 ℓ ∧ IsBlockIntervals ℓ τ α β ∧ ν ∈ Finset.Icc 1 τ ∧ ν' ∈ Finset.Icc 1 τ ∧ ν ≠ ν' :=
  ⟨_, lyp 2, 2, 4, 2, blkα, blkβ, 1, 2, isWLPath_ly (by norm_num) (by norm_num), blk_intervals,
    by decide, by decide, by norm_num⟩

theorem obs_s3_blocks_step_interfaces_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w ℓ τ : ℕ) (α β : ℕ → ℕ) (ν : ℕ) (A'' B'' : Finset (ℕ × ℕ)),
      IsWLPath D p w 0 ℓ ∧ IsBlockIntervals ℓ τ α β ∧ ν ∈ Finset.Icc 1 τ ∧ A'' ⊆ p.A (α ν) ∧
      B'' ⊆ p.B (β ν) :=
  ⟨_, lyp 2, 2, 4, 2, blkα, blkβ, 2, lyA 2 3, lyB 2 4, isWLPath_ly (by norm_num) (by norm_num),
    blk_intervals, by decide, subset_rfl, subset_rfl⟩

theorem obs_s3_blocks_step_avoid_other_blocks_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w ℓ τ : ℕ) (α β : ℕ → ℕ) (ν : ℕ) (X Y : Finset (ℕ × ℕ))
      (C : Finset (List (ℕ × ℕ))) (Q : List (ℕ × ℕ)),
      IsWLPath D p w 0 ℓ ∧ IsBlockIntervals ℓ τ α β ∧ 1 ≤ ν ∧ ν < τ ∧ IsJointLinkage p α β ν X Y C ∧
      Q ∈ C :=
  ⟨_, lyp 2, 2, 4, 2, blkα, blkβ, 1, _, _, _, _, isWLPath_ly (by norm_num) (by norm_num),
    blk_intervals, le_rfl, by norm_num, blk_joint (Finset.range 2) subset_rfl,
    Finset.mem_image_of_mem _ (Finset.mem_range.2 (by norm_num : 0 < 2))⟩

namespace Stage3aAux

/-- Three single-cluster blocks `[0,0]`, `[2,2]`, `[4,4]` (joints `S_1`, `S_3`). -/
def blk3 : ℕ → ℕ := fun ν => 2 * ν - 2

end Stage3aAux

theorem obs_s3_blocks_step_linkages_disjoint_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w ℓ τ : ℕ) (α β : ℕ → ℕ) (ν ν' : ℕ)
      (X Y X' Y' : Finset (ℕ × ℕ)) (C C' : Finset (List (ℕ × ℕ))),
      IsWLPath D p w 0 ℓ ∧ IsBlockIntervals ℓ τ α β ∧ 1 ≤ ν ∧ ν < τ ∧ 1 ≤ ν' ∧ ν' < τ ∧ ν ≠ ν' ∧
      IsJointLinkage p α β ν X Y C ∧ IsJointLinkage p α β ν' X' Y' C' := by
  refine ⟨_, lyp 2, 2, 4, 3, blk3, blk3, 1, 2, _, _, _, _, _, _, isWLPath_ly (by norm_num) (by norm_num),
    ⟨by norm_num, fun ν _ => le_rfl, rfl, rfl, fun ν h1 _ => by simp only [blk3]; omega⟩, le_rfl,
    by norm_num, by norm_num, by norm_num, by norm_num,
    isJointLinkage_ly (s := Finset.range 2) subset_rfl (g := 0) rfl rfl,
    isJointLinkage_ly (s := Finset.range 2) subset_rfl (g := 2) rfl rfl⟩

/-- `obs_s3_blocks.step_joint_parts`: three single-cluster blocks, `ν = 1`; also the premise `ν + 1 < τ` of
its second part. -/
theorem obs_s3_blocks_step_joint_parts_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w ℓ τ : ℕ) (α β : ℕ → ℕ) (ν : ℕ),
      IsWLPath D p w 0 ℓ ∧ IsBlockIntervals ℓ τ α β ∧ 1 ≤ ν ∧ ν < τ ∧ ν + 1 < τ :=
  ⟨_, lyp 2, 2, 4, 3, blk3, blk3, 1, isWLPath_ly (by norm_num) (by norm_num),
    ⟨by norm_num, fun ν _ => le_rfl, rfl, rfl, fun ν h1 _ => by simp only [blk3]; omega⟩, le_rfl,
    by norm_num, by norm_num⟩

/-- `obs_s3_blocks.step_joint_parts` with four single-cluster blocks `[0,0]`, `[2,2]`, `[4,4]`, `[6,6]`
(`τ = 4`, joints `S_1`, `S_3`, `S_5`), `ν = 1` and `μ = 3 = ν + 2 < τ`, so that the range of the first part
("disjoint from `D_{β_μ,α_{μ+1}}` for `μ ≥ ν+2`") is not empty. -/
theorem obs_s3_blocks_step_joint_parts_hyps_four :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w ℓ τ : ℕ) (α β : ℕ → ℕ) (ν μ : ℕ),
      IsWLPath D p w 0 ℓ ∧ IsBlockIntervals ℓ τ α β ∧ 1 ≤ ν ∧ ν < τ ∧ ν + 2 ≤ μ ∧ μ < τ :=
  ⟨_, lyp 2, 2, 6, 4, blk3, blk3, 1, 3, isWLPath_ly (by norm_num) (by norm_num),
    ⟨by norm_num, fun ν _ => le_rfl, rfl, rfl, fun ν h1 _ => by simp only [blk3]; omega⟩, le_rfl,
    by norm_num, by norm_num, by norm_num⟩

/-- The first part of `obs_s3_blocks.step_joint_parts`, applied to the four-block witness: the joint part
`D_{β_1,α_2} = D_{0,2}` and the joint part `D_{β_3,α_4} = D_{4,6}` have no common vertex. -/
example (h : Paper.Statements.obs_s3_blocks.step_joint_parts) :
    VDisjoint ((lyp 2).part (blk3 1) (blk3 2)) ((lyp 2).part (blk3 3) (blk3 4)) :=
  (h _ _ (lyp 2) 2 6 4 blk3 blk3 (isWLPath_ly (by norm_num) (by norm_num))
    ⟨by norm_num, fun ν _ => le_rfl, rfl, rfl, fun ν h1 _ => by simp only [blk3]; omega⟩ 1 le_rfl
    (by norm_num)).1 3 (by norm_num) (by norm_num)

/-- `obs_s3_blocks.step_meet_blocks`: a joint linkage and one of its paths (as for
`obs_s3_blocks.step_avoid_other_blocks`). -/
theorem obs_s3_blocks_step_meet_blocks_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w ℓ τ : ℕ) (α β : ℕ → ℕ) (ν : ℕ) (X Y : Finset (ℕ × ℕ))
      (C : Finset (List (ℕ × ℕ))) (Q : List (ℕ × ℕ)),
      IsWLPath D p w 0 ℓ ∧ IsBlockIntervals ℓ τ α β ∧ 1 ≤ ν ∧ ν < τ ∧ IsJointLinkage p α β ν X Y C ∧
      Q ∈ C :=
  obs_s3_blocks_step_avoid_other_blocks_hyps

/-- `fig_s3_blocks`: the hypotheses of its last part, for a path of width `3` with clusters
`S_0, …, S_6`, `A'_ν`, `B'_ν` of size `2` and the joint linkages `𝓒^1`, `𝓒^2`. -/
theorem fig_s3_blocks_hyps :
    let α : ℕ → ℕ := fun ν => [0, 0, 3, 5].getD ν 0
    let β : ℕ → ℕ := fun ν => [0, 1, 3, 6].getD ν 0
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (A' B' : ℕ → Finset (ℕ × ℕ))
      (C : ℕ → Finset (List (ℕ × ℕ))), IsWLPath D p 3 0 6 ∧
      (∀ ν ∈ Finset.Icc 1 3, A' ν ⊆ p.A (α ν) ∧ (A' ν).card = 2 ∧ B' ν ⊆ p.B (β ν) ∧ (B' ν).card = 2) ∧
      IsJointLinkage p α β 1 (B' 1) (A' 2) (C 1) ∧ IsJointLinkage p α β 2 (B' 2) (A' 3) (C 2) := by
  intro α β
  have hinjA : ∀ g : ℕ, Function.Injective (fun c : ℕ => (g, 2 * c)) :=
    fun g c d h => by simp at h; omega
  have hinjB : ∀ g : ℕ, Function.Injective (fun c : ℕ => (g, 2 * c + 1)) :=
    fun g c d h => by simp at h; omega
  refine ⟨_, lyp 3, fun ν => (Finset.range 2).image (fun c => (α ν, 2 * c)),
    fun ν => (Finset.range 2).image (fun c => (β ν, 2 * c + 1)), fun ν => jlk (β ν) (Finset.range 2),
    isWLPath_ly (by norm_num) (by norm_num), fun ν _ => ⟨fun x hx => ?_, ?_, fun x hx => ?_, ?_⟩,
    isJointLinkage_ly (w := 3) (s := Finset.range 2) (by intro c; simp; omega) rfl rfl,
    isJointLinkage_ly (w := 3) (s := Finset.range 2) (by intro c; simp; omega) rfl rfl⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    simp only [Finset.mem_range] at hc
    show _ ∈ lyA 3 (α ν); rw [mem_lyA]; simp; omega
  · rw [Finset.card_image_of_injective _ (hinjA _), Finset.card_range]
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    simp only [Finset.mem_range] at hc
    show _ ∈ lyB 3 (β ν); rw [mem_lyB]; simp; omega
  · rw [Finset.card_image_of_injective _ (hinjB _), Finset.card_range]

/-! ### Witnesses: `lem:s3-assembly` and its steps (`K = 2`: `w_2 = 10`, `q_2 = 4`, clusters
`S_0, …, S_8`), and `fig:s3-column` (`K = 3`: `w_3 = 65`, `q_3 = 12`, clusters `S_0, …, S_24`) -/

theorem lem_s3_assembly_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (K : ℕ), 2 ≤ K ∧
      IsWLPath D p (assemblyW K) 0 (2 * assemblyQ K) ∧
      (∀ i ∈ Finset.Icc 1 (assemblyQ K), ∃ Lk : Finset (List (ℕ × ℕ)),
        IsXYLinkage (p.S (2 * i - 1)) (p.A (2 * i - 1)) (p.B (2 * i - 1)) Lk ∧ Lk.card = assemblyW K ∧
        ∃ T, IsCleanColumn (p.S (2 * i - 1)) Lk T) ∧
      (∀ i ∈ Finset.Icc 0 (assemblyQ K), ClusterHasIncrLinkage p (2 * i) K) := by
  obtain ⟨hK, hW, hC⟩ := asSetting (K := 2) le_rfl
  refine ⟨_, _, 2, hK, hW, fun i hi => ⟨_, (hC i hi).1, (hC i hi).2.1, _, (hC i hi).2.2⟩,
    fun i hi => ?_⟩
  obtain ⟨h1, h2, h3⟩ := asBufferOrders (assemblyW 2) 2 i hi
  exact ⟨_, _, h1, h2, h3⟩

theorem lem_s3_assembly_step_ends_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (K : ℕ) (Lk : ℕ → Finset (List (ℕ × ℕ)))
      (T : ℕ → List (ℕ × ℕ)) (i : ℕ), AssemblySetting D p K Lk T ∧ i ∈ Finset.Icc 1 (assemblyQ K) :=
  ⟨_, _, 2, _, _, 1, asSetting le_rfl, by decide⟩

theorem lem_s3_assembly_step_align_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (K : ℕ) (Lk : ℕ → Finset (List (ℕ × ℕ)))
      (T : ℕ → List (ℕ × ℕ)) (aa bb : ℕ → List (ℕ × ℕ)) (em ep : ℕ → List (ℕ × ℕ) → ℕ × ℕ),
      AssemblySetting D p K Lk T ∧ BufferOrders p K aa bb ∧
      (∀ i ∈ Finset.Icc 1 (assemblyQ K), IsEndMaps p i (Lk i) (em i) (ep i)) :=
  ⟨_, _, 2, _, _, _, _, asEm, asEp, asSetting le_rfl, asBufferOrders _ 2,
    fun _ hi => asEndMaps (Finset.mem_Icc.1 hi).1⟩

theorem lem_s3_assembly_step_outer_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (K : ℕ) (Lk : ℕ → Finset (List (ℕ × ℕ)))
      (T : ℕ → List (ℕ × ℕ)), AssemblySetting D p K Lk T :=
  ⟨_, _, 2, _, _, asSetting le_rfl⟩

theorem lem_s3_assembly_step_rows_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (K : ℕ) (Lk : ℕ → Finset (List (ℕ × ℕ)))
      (T : ℕ → List (ℕ × ℕ)) (em ep : ℕ → List (ℕ × ℕ) → ℕ × ℕ) (μ Bp : ℕ → ℕ → List (ℕ × ℕ)),
      AssemblySetting D p K Lk T ∧ (∀ i ∈ Finset.Icc 1 (assemblyQ K), IsEndMaps p i (Lk i) (em i) (ep i)) ∧
      AssemblyMarks K Lk μ ∧ AssemblyBufferPaths p K em ep μ Bp :=
  ⟨_, _, 2, _, _, asEm, asEp, asMu, asBp, asSetting le_rfl,
    fun _ hi => asEndMaps (Finset.mem_Icc.1 hi).1, asMarks le_rfl, asBufferPaths le_rfl⟩

namespace Stage3aAux

/-- The hypotheses of `lem_s3_assembly.step_columns` and `.step_grid`, for every `K ≥ 2`. -/
theorem asGridSetting {K : ℕ} (hK : 2 ≤ K) :
    AssemblySetting ((lyp (assemblyW K)).part 0 (2 * assemblyQ K)) (lyp (assemblyW K)) K
      (asLk (assemblyW K)) (asT (assemblyW K)) ∧
    AssemblyMarks K (asLk (assemblyW K)) asMu ∧
    AssemblyRows (lyp (assemblyW K)) K (asT (assemblyW K)) asMu (asU (assemblyQ K)) ∧
    AssemblySelection K (asSel K) ∧
    (∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1),
      MeetsInOrder (asT (assemblyW K) (asSel K y x)) (fun z => listGraph (asMu (asSel K y x) z)) K) ∧
    AssemblyConnections (asT (assemblyW K)) asMu (asSel K) (asJ (assemblyW K) K) K :=
  ⟨asSetting hK, asMarks hK, asRows hK, asSelection hK,
    fun _ _ _ _ => asMeetsInOrder (le_assemblyW hK), asConnections hK⟩

end Stage3aAux

theorem lem_s3_assembly_step_columns_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (K : ℕ) (Lk : ℕ → Finset (List (ℕ × ℕ)))
      (T : ℕ → List (ℕ × ℕ)) (μ : ℕ → ℕ → List (ℕ × ℕ)) (U : ℕ → List (ℕ × ℕ)) (sel : ℕ → ℕ → ℕ)
      (J : ℕ → ℕ → List (ℕ × ℕ)),
      AssemblySetting D p K Lk T ∧ AssemblyMarks K Lk μ ∧ AssemblyRows p K T μ U ∧
      AssemblySelection K sel ∧
      (∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1),
        MeetsInOrder (T (sel y x)) (fun z => listGraph (μ (sel y x) z)) K) ∧
      AssemblyConnections T μ sel J K :=
  ⟨_, _, 2, _, _, _, _, _, _, asGridSetting le_rfl⟩

theorem lem_s3_assembly_step_grid_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (K : ℕ) (Lk : ℕ → Finset (List (ℕ × ℕ)))
      (T : ℕ → List (ℕ × ℕ)) (μ : ℕ → ℕ → List (ℕ × ℕ)) (U : ℕ → List (ℕ × ℕ)) (sel : ℕ → ℕ → ℕ)
      (J : ℕ → ℕ → List (ℕ × ℕ)),
      AssemblySetting D p K Lk T ∧ AssemblyMarks K Lk μ ∧ AssemblyRows p K T μ U ∧
      AssemblySelection K sel ∧
      (∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1),
        MeetsInOrder (T (sel y x)) (fun z => listGraph (μ (sel y x) z)) K) ∧
      AssemblyConnections T μ sel J K :=
  lem_s3_assembly_step_columns_hyps

/-- `fig_s3_column`: the setting of the proof of `lem:s3-assembly` at `K = 3`. -/
theorem fig_s3_column_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (Lk : ℕ → Finset (List (ℕ × ℕ)))
      (T : ℕ → List (ℕ × ℕ)) (μ : ℕ → ℕ → List (ℕ × ℕ)) (U : ℕ → List (ℕ × ℕ)) (sel : ℕ → ℕ → ℕ)
      (J : ℕ → ℕ → List (ℕ × ℕ)),
      AssemblySetting D p 3 Lk T ∧ AssemblyMarks 3 Lk μ ∧ AssemblyRows p 3 T μ U ∧
      AssemblySelection 3 sel ∧
      (∀ y ∈ Finset.Icc 1 3, ∀ x ∈ Finset.Icc 1 2,
        MeetsInOrder (T (sel y x)) (fun z => listGraph (μ (sel y x) z)) 3) ∧
      AssemblyConnections T μ sel J 3 :=
  ⟨_, _, _, _, _, _, _, _, asGridSetting (K := 3) (by norm_num)⟩

/-! ### Witness: `thm:stage3` (a cycle of well-linked sets of width `w₃(2)` and length `ℓ₃(2)`, from
`Paper.Checks.Instances`) -/

theorem thm_stage3_hyps :
    ∃ (k : ℕ) (D : Digraph WV) (p : WLData WV) (w ℓ : ℕ),
      2 ≤ k ∧ w₃ k ≤ w ∧ ℓ₃ k ≤ ℓ ∧ IsWLCycle D p w ℓ :=
  ⟨2, _, _, w₃ 2, ℓ₃ 2, le_rfl, le_rfl, le_rfl,
    isWLCycle_wlCycleD (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)⟩

/-! ### Witness: `obs_s3_blocks.step_concat` (one path from `b_{1,0}` to `a_{3,0}`) -/

open scoped Classical in
theorem obs_s3_blocks_step_concat_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (p : WLData (ℕ × ℕ)) (w ℓ τ : ℕ) (α β : ℕ → ℕ) (ν : ℕ)
      (X Y : Finset (ℕ × ℕ)) (Lj : Finset (List (ℕ × ℕ))),
      IsWLPath D p w 0 ℓ ∧ IsBlockIntervals ℓ τ α β ∧ 1 ≤ ν ∧ ν < τ ∧ X ⊆ p.B (β ν) ∧
      Y ⊆ p.A (α (ν + 1)) ∧ X.card = Y.card ∧
      IsXYLinkage (p.S (β ν + 1)) (ends ((p.P (β ν)).filter (fun Q => ∃ x ∈ X, StartsAt Q x)))
        (starts ((p.P (β ν + 1)).filter (fun Q => ∃ y ∈ Y, EndsAt Q y))) Lj ∧ Lj.card = X.card := by
  have hLj : IsXYLinkage (lyS 2 2) {(2, 0)} {(2, 1)} {[(2, 0), (2, 1)]} :=
    ⟨isLinkage_singleton (isPath_pair.2 (by rw [mem_lyS_arcs]; norm_num)),
      fun Q hQ => by
        rw [Finset.mem_singleton.1 hQ]
        exact ⟨⟨(2, 0), Finset.mem_singleton_self _, rfl⟩, ⟨(2, 1), Finset.mem_singleton_self _, rfl⟩⟩⟩
  refine ⟨_, lyp 2, 2, 4, 2, blkα, blkβ, 1, {(1, 1)}, {(3, 0)}, {[(2, 0), (2, 1)]},
    isWLPath_ly (by norm_num) (by norm_num), blk_intervals, le_rfl, by norm_num, ?_, ?_, rfl,
    IsXYLinkage.mono_sets ?_ ?_ hLj, rfl⟩
  · intro v hv; rw [Finset.mem_singleton.1 hv]
    show _ ∈ lyB 2 1; rw [mem_lyB]; norm_num
  · intro v hv; rw [Finset.mem_singleton.1 hv]
    show _ ∈ lyA 2 3; rw [mem_lyA]; norm_num
  · intro v hv; rw [Finset.mem_singleton.1 hv, mem_ends]
    refine ⟨[(1, 1), (2, 0)], ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨mem_lyP.2 ⟨0, by norm_num, rfl⟩, ⟨(1, 1), Finset.mem_singleton_self _, rfl⟩⟩
  · intro v hv; rw [Finset.mem_singleton.1 hv, mem_starts]
    refine ⟨[(2, 1), (3, 0)], ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨mem_lyP.2 ⟨0, by norm_num, rfl⟩, ⟨(3, 0), Finset.mem_singleton_self _, rfl⟩⟩


/-! ### Each witness matches its statement: applying the statement to the witness type-checks -/

section ApplyChecks

open Paper.Statements

example (h : thm_stage3) : True := by
  obtain ⟨k, D, p, w, ℓ, h1, h2, h3, h4⟩ := thm_stage3_hyps
  exact (fun _ => trivial) (h k h1 WV D p w ℓ h2 h3 h4)
example (h : thm_stage3.values) : True := by
  obtain ⟨k, h1⟩ := thm_stage3_values_hyps
  exact (fun _ => trivial) (h k h1)
example (h : sec_s3_grids.meets_subpaths) : True := by
  obtain ⟨D, Q, X, h1, h2⟩ := sec_s3_grids_meets_subpaths_hyps
  exact (fun _ => trivial) (h ℕ D Q X h1 h2)
example (h : sec_s3_grids.meets_dichotomy) : True := by
  obtain ⟨D, Q, X, X', h1, h2, h3, h4⟩ := sec_s3_grids_meets_dichotomy_hyps
  exact (fun _ => trivial) (h ℕ D Q X X' h1 h2 h3 h4)
example (h : par_s3_between) : True := by
  obtain ⟨D, Q, X, r, c, d, u, v, h1, h2, h3, h4, h5, h6, h7⟩ := par_s3_between_hyps
  exact (fun _ => trivial) (h ℕ D Q X r c d u v h1 h2 h3 h4 h5 h6 h7)
example (h : def_s3_grid.union_acyclic) : True := by
  obtain ⟨F, K, U, Z, h1⟩ := def_s3_grid_union_acyclic_hyps
  exact (fun _ => trivial) (h (ℕ × ℕ) F K U Z h1)
example (h : def_s3_grid.cell_subpath) : True := by
  obtain ⟨D, U, Z, h1, h2, h3⟩ := def_s3_grid_cell_subpath_hyps
  exact (fun _ => trivial) (h ℕ D U Z h1 h2 h3)
example (h : def_s3_ordered.identity_required) : True := by
  obtain ⟨F, a, b, h1⟩ := def_s3_ordered_identity_required_hyps
  exact (fun _ => trivial) (h ℕ F a b h1)
example (h : def_s3_ordered.identity_outside_shift) : True := by
  obtain ⟨F, a, b, M, e₀, h1, h2, h3, h4, h5, h6⟩ := def_s3_ordered_identity_outside_shift_hyps
  exact (fun _ => trivial) (h ℕ F a b M e₀ h1 h2 h3 h4 h5 h6)
example (h : fig_s3_oneshift) : True := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, b₁, b₂, b₃, b₄, b₅, b₆, h1, F, h2⟩ := fig_s3_oneshift_hyps
  exact (fun _ => trivial) ((h ℕ a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ h1).2.2.2.2.2.2.2 F h2)
example (h : par_s3_reverse_orders) : True := by
  obtain ⟨F, a, b, p, h1⟩ := par_s3_reverse_orders_hyps
  exact (fun _ => trivial) (h ℕ F a b p h1)
example (h : par_s3_reverse_orders.step_char) : True := by
  obtain ⟨F, a, b, M, h1, h2⟩ := par_s3_reverse_orders_step_char_hyps
  exact (fun _ => trivial) (h ℕ F a b M h1 h2)
example (h : par_s3_reverse_orders.step_reverse) : True := by
  obtain ⟨F, a, b, M, h1, h2, h3⟩ := par_s3_reverse_orders_step_reverse_hyps
  exact (fun _ => trivial) (h ℕ F a b M h1 h2 h3)
example (h : lem_erdos_szekeres) : True := by
  obtain ⟨r, r', n, x, h1, h2, h3, h4⟩ := lem_erdos_szekeres_hyps
  exact (fun _ => trivial) (h r r' h1 h2 n x h3 h4)
example (h : Paper.Cited.ErdosSzekeres35_eq_8) : True := by
  obtain ⟨i, k, h1, h2, y, hy⟩ := ErdosSzekeres35_eq_8_hyps
  exact (fun _ => trivial) ((h i k h1 h2).1 y hy)
example (h : def_s3_temporal.refs_exist) : True := by
  obtain ⟨D, p, w, m, h1, h2⟩ := def_s3_temporal_refs_exist_hyps
  exact (fun _ => trivial) (h _ D p w m h1 h2)
example (h : def_s3_temporal.refs_linkage) : True := by
  obtain ⟨D, p, w, m, L, h1⟩ := def_s3_temporal_refs_linkage_hyps
  exact (fun _ => trivial) (h _ D p w m L h1)
example (h : def_s3_temporal.segment) : True := by
  obtain ⟨D, p, w, m, L, i, R, h1, h2, h3⟩ := def_s3_temporal_segment_hyps
  exact (fun _ => trivial) ((h _ D p w m L h1 i h2).1 R h3)
example (h : def_s3_temporal.joins) : True := by
  obtain ⟨D, p, w, m, L, R, g, h1, h2, h3, h4⟩ := def_s3_temporal_joins_hyps
  exact (fun _ => trivial) (h _ D p w m L h1 R h2 g h3 h4)
example (h : def_s3_temporal.lift_exists) : True := by
  obtain ⟨D, p, w, m, L, i, j, X, h1, h2, h3, h4, h5⟩ := def_s3_temporal_lift_exists_hyps
  exact (fun _ => trivial) (h _ D p w m L h1 i j X h2 h3 h4 h5)
example (h : fig_s3_temporal) : True := by
  obtain ⟨D, p, w, L, X, J, h1, h2, h3, h4⟩ := fig_s3_temporal_hyps
  exact (fun _ => trivial) (h _ D p w L X J h1 h2 h3 h4)
example (h : lem_s3_lift.item_s3_lift_strong) : True := by
  obtain ⟨D, p, w, m, L, i, h1, h2⟩ := lem_s3_lift_item_s3_lift_strong_hyps
  exact (fun _ => trivial) (h _ D p w m L h1 i h2)
example (h : lem_s3_lift.item_s3_lift_path) : True := by
  obtain ⟨D, p, w, m, L, i, j, X, T, h1, h2, h3, h4, h5, h6⟩ := lem_s3_lift_item_s3_lift_path_hyps
  exact (fun _ => trivial) (h _ D p w m L h1 i j X T h2 h3 h4 h5 h6)
example (h : lem_s3_lift.item_s3_lift_acyclic) : True := by
  obtain ⟨D, p, w, m, L, i, j, X, T, h1, h2, h3, h4, h5, h6⟩ := lem_s3_lift_item_s3_lift_acyclic_hyps
  exact (fun _ => trivial) (h _ D p w m L h1 i j X T h2 h3 h4 h5 h6)
example (h : lem_s3_lift.strong_step_1) : True := by
  obtain ⟨D, p, w, m, L, i, h1, h2⟩ := lem_s3_lift_strong_step_1_hyps
  exact (fun _ => trivial) (h _ D p w m L h1 i h2)
example (h : lem_s3_lift.strong_step_2) : True := by
  obtain ⟨D, p, w, m, L, i, R, R', h1, h2, h3, h4, h5⟩ := lem_s3_lift_strong_step_2_hyps
  exact (fun _ => trivial) (h _ D p w m L h1 i h2 R h3 R' h4 h5)
example (h : lem_s3_lift.strong_step_3) : True := by
  obtain ⟨D, p, w, m, L, i, R, R', Q, x, y, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    lem_s3_lift_strong_step_3_hyps
  exact (fun _ => trivial) (h _ D p w m L h1 i h2 R h3 R' h4 Q x y h5 h6 h7 h8 h9)
example (h : lem_s3_lift.path_step_1) : True := by
  obtain ⟨D, p, w, m, L, i, j, X, J, g, h1, h2⟩ := lem_s3_lift_path_step_1_hyps
  exact (fun _ => trivial) (h _ D p w m L i j X J h1 g h2)
example (h : lem_s3_lift.path_step_2) : True := by
  obtain ⟨D, p, w, m, L, i, j, X, J, g, h1, h2, h3⟩ := lem_s3_lift_path_step_2_hyps
  exact (fun _ => trivial) (h _ D p w m L i j X J h1 g h2 h3)
example (h : lem_s3_lift.path_step_3) : True := by
  obtain ⟨D, p, w, m, L, i, j, X, J, h1⟩ := lem_s3_lift_path_step_3_hyps
  exact (fun _ => trivial) (h _ D p w m L i j X J h1)
example (h : lem_s3_lift.path_step_4) : True := by
  obtain ⟨D, p, w, m, L, i, j, X, J, g, h1, h2⟩ := lem_s3_lift_path_step_4_hyps
  exact (fun _ => trivial) (h _ D p w m L i j X J h1 g h2)
example (h : lem_s3_lift.acyclic_step_1) : True := by
  obtain ⟨D, p, w, m, L, i, j, X, J, h1⟩ := lem_s3_lift_acyclic_step_1_hyps
  exact (fun _ => trivial) (h _ D p w m L i j X J h1)
example (h : lem_s3_lift.acyclic_step_2) : True := by
  obtain ⟨D, p, w, m, L, i, j, X, J, v, h1, h2⟩ := lem_s3_lift_acyclic_step_2_hyps
  exact (fun _ => trivial) (h _ D p w m L i j X J h1 v h2)
example (h : lem_s3_lift.acyclic_step_3) : True := by
  obtain ⟨D, p, w, m, L, i, j, X, J, h1⟩ := lem_s3_lift_acyclic_step_3_hyps
  exact (fun _ => trivial) (h _ D p w m L i j X J h1)
example (h : lem_s3_lift.acyclic_step_4) : True := by
  obtain ⟨D, p, w, m, L, i, j, X, J, h1⟩ := lem_s3_lift_acyclic_step_4_hyps
  exact (fun _ => trivial) (h _ D p w m L i j X J h1)
example (h : lem_s3_lift.acyclic_step_5) : True := by
  obtain ⟨D, p, w, m, L, i, j, X, J, h1⟩ := lem_s3_lift_acyclic_step_5_hyps
  exact (fun _ => trivial) (h _ D p w m L i j X J h1)
example (h : lem_s3_lift.acyclic_step_6) : True := by
  obtain ⟨D, p, w, m, L, i, j, X, J, g, h1, -⟩ := lem_s3_lift_acyclic_step_6_hyps
  exact (fun _ => trivial) (h _ D p w m L i j X J h1)
example (h : lem_s3_lift.acyclic_step_7) : True := by
  obtain ⟨D, p, w, m, L, i, j, X, J, g, h1, -⟩ := lem_s3_lift_acyclic_step_7_hyps
  exact (fun _ => trivial) (h _ D p w m L i j X J h1)
example (h : lem_s3_lift.acyclic_step_8) : True := by
  obtain ⟨D, p, w, m, L, i, j, X, J, g, h1, -⟩ := lem_s3_lift_acyclic_step_8_hyps
  exact (fun _ => trivial) (h _ D p w m L i j X J h1)
example (h : lem_s3_walks) : True := by
  obtain ⟨D, p, w, m, L, i, j, R, R', h1, h2, h3, h4, h5, h6, h7⟩ := lem_s3_walks_hyps
  exact (fun _ => trivial) (h _ D p w m L h1 i j h2 h3 h4 h5 R h6 R' h7)
example (h : lem_s3_walks.step_monotone) : True := by
  obtain ⟨D, p, w, m, L, i, n, R, h1, h2, h3, h4⟩ := lem_s3_walks_step_monotone_hyps
  exact (fun _ => trivial) (h _ D p w m L h1 i n R h2 h3 h4)
example (h : lem_s3_walks.step_grow) : True := by
  obtain ⟨D, p, w, m, L, i, n, R, h1, h2, h3, h4, h5⟩ := lem_s3_walks_step_grow_hyps
  exact (fun _ => trivial) (h _ D p w m L h1 i n R h2 h3 h4 h5)
example (h : lem_s3_walks.step_count) : True := by
  obtain ⟨D, p, w, m, L, i, j, R, h1, h2, h3, h4, h5, h6⟩ := lem_s3_walks_step_count_hyps
  exact (fun _ => trivial) (h _ D p w m L h1 i j R h2 h3 h4 h5 h6)
example (h : prop_rrst_column) : True := by
  obtain ⟨r, F, U, h1, h2, h3, h4, h5⟩ := prop_rrst_column_hyps
  exact (fun _ => trivial) (h ℕ r h1 F U h2 h3 h4 h5)
example (h : Paper.Cited.ReedRST96_4_6) : True := by
  obtain ⟨G, r, P, Q, h1, h2, h3, h4, h5, h6⟩ := ReedRST96_4_6_hyps
  exact (fun _ => trivial) (h ℕ ℕ G r h1 h2 P h3 h4 Q h5 h6)
example (h : sec_s3_prep.rrst_paths) : True := by
  obtain ⟨D, Q, H, h1, h2⟩ := sec_s3_prep_rrst_paths_hyps
  exact (fun _ => trivial) (And.intro ((h ℕ D).1 Q h1) ((h ℕ D).2.1 H h2))
example (h : sec_s3_prep.rrst_meets) : True := by
  obtain ⟨Z, U, h1⟩ := sec_s3_prep_rrst_meets_hyps
  exact (fun _ => trivial) (h ℕ Z U h1)
example (h : lem_s3_column) : True := by
  obtain ⟨D, p, hh, m, L, h1, h2, h3, h4⟩ := lem_s3_column_hyps
  exact (fun _ => trivial) (h _ D p hh m L h1 h2 h3 h4)
example (h : lem_s3_column.step_walks) : True := by
  obtain ⟨D, p, hh, m, L, ord, c, h1, h2, h3, h4, h5, h6⟩ := lem_s3_column_step_walks_hyps
  exact (fun _ => trivial) (h _ D p hh m L h1 h2 h3 h4 ord h5 c h6)
example (h : lem_s3_column.step_walk_all) : True := by
  obtain ⟨D, p, hh, m, L, h1, h2, h3, h4⟩ := lem_s3_column_step_walk_all_hyps
  exact (fun _ => trivial) (h _ D p hh m L h1 h2 h3 h4)
example (h : lem_s3_column.step_lift) : True := by
  obtain ⟨D, p, hh, m, L, X, h1, h2, h3, h4, h5, h6⟩ := lem_s3_column_step_lift_hyps
  exact (fun _ => trivial) (h _ D p hh m L h1 h2 h3 h4 X h5 h6)
example (h : lem_s3_column.step_rrst) : True := by
  obtain ⟨D, p, hh, m, L, T, h1, h2, h3, h4, h5, h6, h7⟩ := lem_s3_column_step_rrst_hyps
  exact (fun _ => trivial) (h _ D p hh m L h1 h2 h3 h4 T h5 h6 h7)
example (h : lem_s3_column.param_rrst) : True := by
  obtain ⟨hh, h1⟩ := lem_s3_column_param_rrst_hyps
  exact (fun _ => trivial) (h hh h1)
example (h : lem_s3_column.step_order) : True := by
  obtain ⟨D, Z, Ys, hh, h1, h2, h3, h4⟩ := lem_s3_column_step_order_hyps
  exact (fun _ => trivial) (h ℕ D Z Ys hh h1 h2 h3 h4)
example (h : obs_s3_blocks.joint_linkage) : True := by
  obtain ⟨D, p, w, ℓ, τ, α, β, ν, X, Y, h1, h2, h3, h4, h5, h6, h7⟩ := obs_s3_blocks_joint_linkage_hyps
  exact (fun _ => trivial) (h _ D p w ℓ τ α β h1 h2 ν h3 h4 X Y h5 h6 h7)
example (h : obs_s3_blocks) : True := by
  obtain ⟨D, p, w, ℓ, τ, s, α, β, A', B', C, h1, h2, h3, h4, h5⟩ := obs_s3_blocks_hyps
  exact (fun _ => trivial) (h _ D p w ℓ τ s α β A' B' C h1 h2 h3 h4 h5)
example (h : obs_s3_blocks.step_link) : True := by
  obtain ⟨D, p, w, ℓ, τ, α, β, ν, X, Y, h1, h2, h3, h4, h5, h6, h7⟩ := obs_s3_blocks_step_link_hyps
  exact (fun _ => trivial) (h _ D p w ℓ τ α β h1 h2 ν h3 h4 X Y h5 h6 h7)
example (h : obs_s3_blocks.step_concat) : True := by
  obtain ⟨D, p, w, ℓ, τ, α, β, ν, X, Y, Lj, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    obs_s3_blocks_step_concat_hyps
  exact (fun _ => trivial) (h _ D p w ℓ τ α β h1 h2 ν h3 h4 X Y Lj h5 h6 h7 h8 h9)
example (h : obs_s3_blocks.step_disjoint_blocks) : True := by
  obtain ⟨D, p, w, ℓ, τ, α, β, ν, ν', h1, h2, h3, h4, h5⟩ := obs_s3_blocks_step_disjoint_blocks_hyps
  exact (fun _ => trivial) (h _ D p w ℓ τ α β h1 h2 ν h3 ν' h4 h5)
example (h : obs_s3_blocks.step_interfaces) : True := by
  obtain ⟨D, p, w, ℓ, τ, α, β, ν, A'', B'', h1, h2, h3, h4, h5⟩ := obs_s3_blocks_step_interfaces_hyps
  exact (fun _ => trivial) (h _ D p w ℓ τ α β h1 h2 ν h3 A'' B'' h4 h5)
example (h : obs_s3_blocks.step_avoid_other_blocks) : True := by
  obtain ⟨D, p, w, ℓ, τ, α, β, ν, X, Y, C, Q, h1, h2, h3, h4, h5, h6⟩ :=
    obs_s3_blocks_step_avoid_other_blocks_hyps
  exact (fun _ => trivial) (h _ D p w ℓ τ α β h1 h2 ν h3 h4 X Y C h5 Q h6)
example (h : obs_s3_blocks.step_linkages_disjoint) : True := by
  obtain ⟨D, p, w, ℓ, τ, α, β, ν, ν', X, Y, X', Y', C, C', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    obs_s3_blocks_step_linkages_disjoint_hyps
  exact (fun _ => trivial) (h _ D p w ℓ τ α β h1 h2 ν ν' h3 h4 h5 h6 h7 X Y X' Y' C C' h8 h9)
example (h : obs_s3_blocks.step_joint_parts) : True := by
  obtain ⟨D, p, w, ℓ, τ, α, β, ν, h1, h2, h3, h4, h5⟩ := obs_s3_blocks_step_joint_parts_hyps
  exact (fun _ => trivial) ((h _ D p w ℓ τ α β h1 h2 ν h3 h4).2 h5)
example (h : obs_s3_blocks.step_joint_parts) : True := by
  obtain ⟨D, p, w, ℓ, τ, α, β, ν, μ, h1, h2, h3, h4, h5, h6⟩ := obs_s3_blocks_step_joint_parts_hyps_four
  exact (fun _ => trivial) ((h _ D p w ℓ τ α β h1 h2 ν h3 h4).1 μ h5 h6)
example (h : obs_s3_blocks.step_meet_blocks) : True := by
  obtain ⟨D, p, w, ℓ, τ, α, β, ν, X, Y, C, Q, h1, h2, h3, h4, h5, h6⟩ :=
    obs_s3_blocks_step_meet_blocks_hyps
  exact (fun _ => trivial) (h _ D p w ℓ τ α β h1 h2 ν h3 h4 X Y C h5 Q h6)
example (h : fig_s3_blocks) : True := by
  obtain ⟨D, p, A', B', C, h1, h2, h3, h4⟩ := fig_s3_blocks_hyps
  exact (fun _ => trivial) ((h.2.2.2.2 _ D p h1).2 A' B' C h2 h3 h4)
example (h : fig_s3_shift_route) : True := by
  obtain ⟨F, Y, Z, u, v, h1, h2, h3, h4, h5, h6, h7⟩ := fig_s3_shift_route_hyps
  exact (fun _ => trivial) (h ℕ F Y Z u v h1 h2 h3 h4 h5 h6 h7)
example (h : lem_s3_clean_columns) : True := by
  obtain ⟨D, p, hh, m, ℓ, h1, h2, h3, h4⟩ := lem_s3_clean_columns_hyps
  exact (fun _ => trivial) (h _ D p hh m ℓ h1 h2 h3 h4)
example (h : lem_s3_clean_columns.step_intervals) : True := by
  obtain ⟨hh, m, ℓ, h1, h2, h3⟩ := lem_s3_clean_columns_step_intervals_hyps
  exact (fun _ => trivial) (h hh m ℓ h1 h2 h3)
example (h : lem_s3_clean_columns.param_block_size) : True := by
  obtain ⟨hh, m, ℓ, ν, h1, h2, h3, h4⟩ := lem_s3_clean_columns_param_block_size_hyps
  exact (fun _ => trivial) (h hh m ℓ h1 h2 h3 ν h4)
example (h : lem_s3_clean_columns.step_columns) : True := by
  obtain ⟨D, p, hh, m, ℓ, h1, h2, h3, h4⟩ := lem_s3_clean_columns_step_columns_hyps
  exact (fun _ => trivial) (h _ D p hh m ℓ h1 h2 h3 h4)
example (h : lem_s3_clean_columns.step_shift_path) : True := by
  obtain ⟨F, hh, Y, Z, c, d, u, v, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    lem_s3_clean_columns_step_shift_path_hyps
  exact (fun _ => trivial) (h ℕ F hh Y Z c d u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
example (h : lem_s3_clean_columns.step_disjoint) : True := by
  obtain ⟨F, hh, Y, Z, c, d, u, v, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    lem_s3_clean_columns_step_disjoint_hyps
  exact (fun _ => trivial) (h ℕ F hh Y Z c d u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 e h11 h12)
example (h : lem_s3_clean_columns.step_oneshift) : True := by
  obtain ⟨F, hh, Y, Z, h1, h2, h3, h4, h5, h6, h7⟩ := lem_s3_clean_columns_step_oneshift_hyps
  exact (fun _ => trivial) (h ℕ F hh Y Z h1 h2 h3 h4 h5 h6 h7)
example (h : lem_s3_assembly) : True := by
  obtain ⟨D, p, K, h1, h2, h3, h4⟩ := lem_s3_assembly_hyps
  exact (fun _ => trivial) (h _ D p K h1 h2 h3 h4)
example (h : lem_s3_assembly.param_bounds) : True := by
  obtain ⟨K, h1⟩ := lem_s3_assembly_param_bounds_hyps
  exact (fun _ => trivial) (h K h1)
example (h : lem_s3_assembly.param_es) : True := by
  obtain ⟨K, h1⟩ := lem_s3_assembly_param_es_hyps
  exact (fun _ => trivial) (h K h1)
example (h : lem_s3_assembly.step_ends) : True := by
  obtain ⟨D, p, K, Lk, T, i, h1, h2⟩ := lem_s3_assembly_step_ends_hyps
  exact (fun _ => trivial) (h _ D p K Lk T h1 i h2)
example (h : lem_s3_assembly.step_align) : True := by
  obtain ⟨D, p, K, Lk, T, aa, bb, em, ep, h1, h2, h3⟩ := lem_s3_assembly_step_align_hyps
  exact (fun _ => trivial) (h _ D p K Lk T aa bb em ep h1 h2 h3)
example (h : lem_s3_assembly.step_marks) : True := by
  obtain ⟨F, T, Fs, ord, K, h1, h2, h3, h4, h5, h6, h7⟩ := lem_s3_assembly_step_marks_hyps
  exact (fun _ => trivial) (h ℕ F T Fs ord K h1 h2 h3 h4 h5 h6 h7)
example (h : lem_s3_assembly.step_connections) : True := by
  obtain ⟨D, Q, X, r, c, u, v, h1, h2, h3, h4, h5, h6⟩ := lem_s3_assembly_step_connections_hyps
  exact (fun _ => trivial) (h ℕ D Q X r c u v h1 h2 h3 h4 h5 h6)
example (h : lem_s3_assembly.step_direction) : True := by
  obtain ⟨K, h1⟩ := lem_s3_assembly_step_direction_hyps
  exact (fun _ => trivial) (h K h1 (fun _ => true))
example (h : lem_s3_assembly.step_reverse) : True := by
  obtain ⟨a, b, Fs, f, g, h1, h2, h3, h4⟩ := lem_s3_assembly_step_reverse_hyps
  exact (fun _ => trivial) (h ℕ a b Fs f g h1 h2 h3 h4)
example (h : lem_s3_assembly.step_select) : True := by
  obtain ⟨K, I, h1, h2, h3⟩ := lem_s3_assembly_step_select_hyps
  exact (fun _ => trivial) (h K h1 I h2 h3)
example (h : lem_s3_assembly.step_buffer_matching) : True := by
  obtain ⟨F, a, b, K, xs, ys, h1, h2, h3, h4⟩ := lem_s3_assembly_step_buffer_matching_hyps
  exact (fun _ => trivial) (h ℕ F a b K xs ys h1 h2 h3 h4)
example (h : lem_s3_assembly.step_outer) : True := by
  obtain ⟨D, p, K, Lk, T, h1⟩ := lem_s3_assembly_step_outer_hyps
  exact (fun _ => trivial) (h _ D p K Lk T h1)
example (h : lem_s3_assembly.step_rows) : True := by
  obtain ⟨D, p, K, Lk, T, em, ep, μ, Bp, h1, h2, h3, h4⟩ := lem_s3_assembly_step_rows_hyps
  exact (fun _ => trivial) (h _ D p K Lk T em ep μ Bp h1 h2 h3 h4)
example (h : lem_s3_assembly.step_columns) : True := by
  obtain ⟨D, p, K, Lk, T, μ, U, sel, J, h1, h2, h3, h4, h5, h6⟩ := lem_s3_assembly_step_columns_hyps
  exact (fun _ => trivial) (h _ D p K Lk T μ U sel J h1 h2 h3 h4 h5 h6)
example (h : lem_s3_assembly.step_grid) : True := by
  obtain ⟨D, p, K, Lk, T, μ, U, sel, J, h1, h2, h3, h4, h5, h6⟩ := lem_s3_assembly_step_grid_hyps
  exact (fun _ => trivial) (h _ D p K Lk T μ U sel J h1 h2 h3 h4 h5 h6)
example (h : fig_s3_column) : True := by
  obtain ⟨D, p, Lk, T, μ, U, sel, J, h1, h2, h3, h4, h5, h6⟩ := fig_s3_column_hyps
  exact (fun _ => trivial) (h _ D p Lk T μ U sel J h1 h2 h3 h4 h5 h6)

end ApplyChecks


/-! ### Evaluations of the definitions of the section on small inputs -/

namespace Stage3aEval

/-- The parameters of `lem:s3-assembly` at `K = 2, 3` and the buffer parameters of
`thm:s3-extraction` at `p = 2`, `w = 10`. -/
theorem eval_parameters :
    assemblyW 2 = 10 ∧ assemblyQ 2 = 4 ∧ assemblyW 3 = 65 ∧ assemblyQ 3 = 12 ∧
    bufferN 2 10 = 36 ∧ bufferT 2 = 5 ∧ bufferL 2 = 200 ∧ bufferM 2 = 1600 ∧ bufferQ 2 = 9603 ∧
    anchorN 2 = 36 ∧ anchorLA 2 = 6561 ∧ anchorW 2 = 1226 ∧ anchorLB 2 = 28821022955 ∧
    anchorC 2 = 144105141027 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> decide

/-- The block intervals of the proof of `lem:s3-clean-columns` for `h = 4` (`b = 81`), `m = 2`,
`ℓ = 162`: `[0, 80]` and `[82, 162]`. -/
theorem eval_clean_intervals :
    cleanAlpha 81 1 = 0 ∧ cleanBeta 81 2 162 1 = 80 ∧ cleanAlpha 81 2 = 82 ∧ cleanBeta 81 2 162 2 = 162 ∧
    IsBlockIntervals 162 2 (cleanAlpha 81) (cleanBeta 81 2 162) := by
  refine ⟨rfl, rfl, rfl, rfl, by norm_num, by decide, rfl, rfl, fun ν h1 h2 => ?_⟩
  obtain rfl : ν = 1 := by omega
  rfl

/-- `pathStartsList`, `pathEndsList`, `listPrefixTo`, `listSuffixFrom` and the forward-shift walk
`shiftWalk` of `fig:s3-shift-route` on the six single-vertex references `Y_x = [x]` of the column
`[1, …, 6]`: the walk `Y_2[a_2,u] · Z[u,v] · Y_5[v,b_5]` is `[2, 3, 4, 5]`. -/
theorem eval_lists :
    pathStartsList (fun x => [2 * x - 2, 2 * x - 1]) 3 = [0, 2, 4] ∧
    pathEndsList (fun x => [2 * x - 2, 2 * x - 1]) 3 = [1, 3, 5] ∧
    listPrefixTo [1, 2, 3, 4] 3 = [1, 2, 3] ∧ listSuffixFrom [1, 2, 3, 4] 2 = [2, 3, 4] ∧
    shiftWalk [2] sixPath [5] 2 5 = [2, 3, 4, 5] := by
  refine ⟨rfl, rfl, rfl, rfl, by decide⟩

/-- `MeetsBefore` is directed: `[0, 1]` meets `{0}` before `{1}`, not `{1}` before `{0}`. -/
theorem eval_meetsBefore :
    MeetsBefore [0, 1] (listGraph [0]) (listGraph [1]) ∧
    ¬ MeetsBefore [0, 1] (listGraph [1]) (listGraph [0]) := by
  refine ⟨meetsBefore_of (by decide) (isPathDigraph_inter_of_infix (by decide) (by simp) (by simp))
    (isPathDigraph_inter_of_infix (by decide) (by simp) (by simp)) (by decide) (by decide), ?_⟩
  intro h
  have := h.2.2.2 1 (by simp) (by simp) 0 (by simp) (by simp)
  rw [precedes_iff_idxOf (by decide)] at this
  simp at this

/-- A crossing matching is not increasing; the pair `(a_1, b_2)` is a forward shift, `(a_2, b_2)` an
identity pair. -/
theorem eval_matchings :
    ¬ IsIncreasingMatching [0, 1] [2, 3] {(0, 3), (1, 2)} ∧ IsForwardShift [0, 1] [2, 3] (0, 3) ∧
    IsIdentityPair [0, 1] [2, 3] (1, 3) := by
  refine ⟨?_, by unfold IsForwardShift; decide, by unfold IsIdentityPair; decide⟩
  unfold IsIncreasingMatching; decide

/-- Two vertices without arcs do not have one-shift routing: the identity pair is not realized. -/
theorem eval_not_oneShift :
    ¬ HasOneShiftRouting (⟨{0, 1}, ∅, by simp, by simp⟩ : Digraph ℕ) [0] [1] := by
  rintro ⟨-, -, h⟩
  obtain ⟨P, hP, -⟩ := h {(0, 1)} ⟨by simp, by simp, by simp⟩ (by unfold IsIncreasingMatching; decide)
    (by intro e he; left; simp at he; subst he; unfold IsIdentityPair; decide)
    (by intro e he e' he' _ _; simp at he he'; rw [he, he'])
  obtain ⟨hpath, hs, he⟩ := hP (0, 1) (by simp)
  match hP' : P (0, 1), hpath, hs, he with
  | [], _, hs, _ => simp at hs
  | [a], _, hs, he => simp [StartsAt] at hs; simp [EndsAt] at he; omega
  | a :: b :: t, hpath, _, _ => exact absurd (List.isChain_cons_cons.1 hpath.1.2.2).1 (by simp)

/-- Monotone subsequences of `(3, 1, 2)`: increasing and decreasing ones of length `2`, no increasing
one of length `3`. -/
theorem eval_subseq :
    HasIncrSubseq (![3, 1, 2] : Fin 3 → ℝ) 2 ∧ HasDecrSubseq (![3, 1, 2] : Fin 3 → ℝ) 2 ∧
    ¬ HasIncrSubseq (![3, 1, 2] : Fin 3 → ℝ) 3 := by
  refine ⟨⟨![1, 2], ?_, ?_⟩, ⟨![0, 1], ?_, ?_⟩, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨c, hc, hx⟩
    have h01 : (c 0).val < (c 1).val := hc (show (0 : Fin 3) < 1 by decide)
    have h12 : (c 1).val < (c 2).val := hc (show (1 : Fin 3) < 2 by decide)
    have h2 : (c 2).val < 3 := (c 2).isLt
    have e0 : c 0 = 0 := Fin.ext (by simp; omega)
    have e1 : c 1 = 1 := Fin.ext (by simp; omega)
    have := hx (show (0 : Fin 3) < 1 by decide)
    simp [e0, e1] at this

/-- The segments of the references of the layered instance, and its auxiliary digraphs, which are
complete (every two distinct references are joined by a hop in every cluster). -/
theorem eval_references :
    references (lyp 3) (lyL 3) 1 3 = {lrow 0 1 3, lrow 1 1 3, lrow 2 1 3} ∧
    refSegment (lrow 0 1 3) (lyS 3 2) = [(2, 0), (2, 1)] ∧
    ∀ g ∈ Finset.Icc 1 3, ∀ R ∈ references (lyp 3) (lyL 3) 1 3,
      ∀ R' ∈ references (lyp 3) (lyL 3) 1 3, R ≠ R' →
        (R, R') ∈ (auxDigraph (lyS 3 g) (references (lyp 3) (lyL 3) 1 3)).arcs := by
  refine ⟨by rw [references_ly (by norm_num)]; decide, by decide, fun g hg R hR R' hR' hne => ?_⟩
  obtain ⟨c, hc, rfl⟩ := (mem_references_ly (by norm_num)).1 hR
  obtain ⟨d, hd, rfl⟩ := (mem_references_ly (by norm_num)).1 hR'
  simp only [Finset.mem_Icc] at hg
  exact auxArc_ly (by norm_num) hg.1 hg.2 hc hd (fun h => hne (by rw [h]))

/-- The lift of the temporal walk `(R^0, R^1, R^1, R^2)` of `fig:s3-temporal` in the layered instance
(width `3`, clusters `S_1, S_2, S_3`, hops `a_{1,0} b_{1,1}` and `a_{3,1} b_{3,2}`): it follows `R^0`
into `S_1`, hops to `R^1`, follows `R^1` through `S_2` and hops to `R^2` in `S_3`. It meets `R^1` in
the subpath `R^1[u, v]` from the end `u = b_{1,1}` of the first hop to the start `v = a_{3,1}` of the
second, and its union with the references is acyclic (as the caption says). -/
theorem eval_lift_figTemporal :
    liftOf (lyp 3) (lyWalk 3 figTemporalIdx) (lyHops figTemporalIdx) 1 3 =
      [(1, 0), (1, 3), (2, 2), (2, 3), (3, 2), (3, 5)] ∧
    (listGraph [(1, 0), (1, 3), (2, 2), (2, 3), (3, 2), (3, 5)]).inter (listGraph (lrow 1 1 3)) =
      listGraph (subpath (lrow 1 1 3) (1, 3) (3, 2)) ∧
    IsAcyclic ((linkGraph (references (lyp 3) (lyL 3) 1 3)).union
      (listGraph [(1, 0), (1, 3), (2, 2), (2, 3), (3, 2), (3, 5)])) := by
  have h1 : refPathOn ((lyp 3).P 1) (lyWalk 3 figTemporalIdx 2) = [(1, 3), (2, 2)] :=
    refPathOn_ly (w := 3) (c := 1) (m := 3) (g := 1) (by norm_num) le_rfl (by norm_num)
  have h2 : refPathOn ((lyp 3).P 2) (lyWalk 3 figTemporalIdx 3) = [(2, 3), (3, 2)] :=
    refPathOn_ly (w := 3) (c := 1) (m := 3) (g := 2) (by norm_num) (by norm_num) le_rfl
  refine ⟨?_, Digraph.ext' (by decide) (by decide), ?_⟩
  · show concat (concat (concat (concat (liftPiece (lyp 3) _ _ 1) (refPathOn ((lyp 3).P 1) _))
      (liftPiece (lyp 3) _ _ 2)) (refPathOn ((lyp 3).P 2) _)) (liftPiece (lyp 3) _ _ 3) = _
    rw [h1, h2]
    decide
  · refine isAcyclic_of_potential (fun v => v.1 * 6 + v.2) (fun e he => ?_)
    simp only [Digraph.union, Finset.mem_union, linkGraph, Digraph.biUnion, Finset.mem_biUnion] at he
    rcases he with ⟨R, hR, he⟩ | he
    · obtain ⟨c, hc, rfl⟩ := (mem_references_ly (by norm_num)).1 hR
      rw [mem_listGraph_arcs, mem_listArcs_lrow] at he
      omega
    · revert e; decide

end Stage3aEval

end Paper.Checks
