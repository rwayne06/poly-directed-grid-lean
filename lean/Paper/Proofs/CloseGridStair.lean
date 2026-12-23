import Paper.Statements.Stage3b
import Paper.Lib.CloseGridStair
import Paper.Lib.CloseGridContract

/-!
# Proofs of Section 13 (`lem:close-grid`): the staircases, the crossing paths and the subdivision

One theorem `Paper.Proofs.X` for each claim `Paper.Statements.X` among the steps of the proof of
`lem:close-grid` on the staircases `Q_s`, the paths `P_j` and the cycles `C_s` (lines 9830-9866),
whose hypotheses are the claims that the paper's proof of `X` uses.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib.Stage3b2 Paper.Lib.CloseGridStair

/-- Line 9834, first half: "Thus, no vertical piece of a staircase meets a horizontal piece of another one."
Hypotheses: three of the four sentences that "Thus" refers to, `step_phase_order` (line 9831: the later jumps
of `Q_s`, `s ≤ k`, lie in the later phases, at columns `> y_0`), `step_jump_position` (line 9832: when `Q_s`
jumps, the other staircases of the same phase are, in that column, above the source or below the
destination of the jump) and `step_later_phases` (line 9833: in the later phases, `Q_t` with `t > k` lies on
its terminal row, below every destination). Argument, as in the paper: a vertex `v` of the `m`-th vertical
piece of `Q_s` lies strictly below the source and at most at the destination of that jump; if `v` lay on a
horizontal piece of `Q_t`, it would be a vertex of `Q_t` in the jump column. If the jump is in the first
phase (`m = 0`) or `t ≤ k`, `step_jump_position` puts that vertex above the source (`t < s`) or below the
destination (`t > s`). Otherwise `m ≥ 1`, so `s ≤ k` and the jump is in a later phase, at a column
`> y_0` (`step_phase_order`), and `t > k`: then `step_later_phases` puts `v` on the terminal row of `Q_t`,
below the destination of the jump. The first sentence (line 9830, `step_rows_distinct`) is used in the
next step (`step_staircases_disjoint`), for the "and so". -/
theorem lem_close_grid.step_vertical_horizontal
    (hphase : Paper.Statements.lem_close_grid.step_phase_order)
    (hjump : Paper.Statements.lem_close_grid.step_jump_position)
    (hlater : Paper.Statements.lem_close_grid.step_later_phases) :
    Paper.Statements.lem_close_grid.step_vertical_horizontal := by
  intro k hk K hK π x x' incr hmr s hs t ht hst m hm m' hm' v hvV hvH
  have hvQ : v ∈ cgQ K (4 * k ^ 2) k x x' t := by
    rw [cgQ, mem_stair_pieces K _ _ _ _ v (stairRows_length _ _ _ _)]
    exact Or.inl ⟨m', hm', hvH⟩
  rw [mem_vPiece] at hvV
  obtain ⟨hv2, hv1, hv1'⟩ := hvV
  have hsI := Finset.mem_Icc.1 hs
  have htI := Finset.mem_Icc.1 ht
  rw [stairJumps_length] at hm
  -- a later jump (`m ≥ 1`) is a jump of a staircase `Q_s` with `s ≤ k`
  have hms : m = 0 ∨ (1 ≤ m ∧ m ≤ k ∧ s ≤ k) := by
    split_ifs at hm with h
    · omega
    · omega
  by_cases hcase : m = 0 ∨ t ≤ k
  · -- the same phase: `step_jump_position`
    have := hjump k hk K hK π x x' incr hmr s hs m hms t ht hcase v hvQ hv2
    rcases Nat.lt_or_gt_of_ne hst with h | h
    · have := this.2 h; omega
    · have := this.1 h; omega
  · -- a later phase and `t > k`: `step_later_phases`
    push Not at hcase
    obtain ⟨hm0, htk⟩ := hcase
    obtain ⟨hm1, hmk, hsk⟩ := hms.resolve_left hm0
    obtain ⟨-, -, hrow, hdest⟩ := hlater k hk K hK π x x' incr hmr t htk htI.2
    have hcol := ((hphase k hk K hK π x x' incr hmr).2.1 s (Finset.mem_Icc.2 ⟨hsI.1, hsk⟩) (m - 1)
      (by omega)).1
    rw [show m - 1 + 1 = m by omega] at hcol
    have hy : cgY k 0 ≤ cgY k (m - 1) := by unfold cgY; omega
    have hvrow := hrow v hvQ (by omega)
    have hd := hdest s (Finset.mem_Icc.2 ⟨hsI.1, hsk⟩) (m - 1) (by omega)
    rw [show m - 1 + 2 = m + 1 by omega] at hd
    omega

/-- Line 9834, second half: "Thus, no vertical piece of a staircase meets a horizontal piece of another one,
and so the staircases `Q_s` are pairwise disjoint." Hypotheses: the intermediate conclusion
`step_vertical_horizontal` and the first sentence of the paragraph, `step_rows_distinct` (line 9830: "The
horizontal pieces of distinct staircases use distinct rows, and all jump columns are distinct"). Argument,
as in the paper: every vertex of a staircase lies on one of its horizontal pieces or on one of its vertical
pieces (Lib `mem_stair_pieces`, read off the definition `stair`). A common vertex of `Q_s` and `Q_t`
(`s ≠ t`) would lie on two horizontal pieces (excluded by the distinct rows), on two vertical pieces
(excluded by the distinct jump columns), or on a vertical piece of one and a horizontal piece of the other
(excluded by `step_vertical_horizontal`). -/
theorem lem_close_grid.step_staircases_disjoint
    (hvh : Paper.Statements.lem_close_grid.step_vertical_horizontal)
    (hrows : Paper.Statements.lem_close_grid.step_rows_distinct) :
    Paper.Statements.lem_close_grid.step_staircases_disjoint := by
  intro k hk K hK π x x' incr hmr s hs t ht hst
  obtain ⟨-, hdis⟩ := hrows k hk K hK π x x' incr hmr
  obtain ⟨hdr, hdj⟩ := hdis s hs t ht hst
  rw [Finset.disjoint_left]
  intro v hvs hvt
  rw [List.mem_toFinset, cgQ, mem_stair_pieces K _ _ _ _ v (stairRows_length _ _ _ _)] at hvs hvt
  rcases hvs with ⟨m, hm, hH⟩ | ⟨m, hm, hV⟩ <;> rcases hvt with ⟨m', hm', hH'⟩ | ⟨m', hm', hV'⟩
  · -- two horizontal pieces: distinct rows
    rw [mem_hPiece] at hH hH'
    have h1 : (x s :: stairRows (4 * k ^ 2) k x' s).getD m 0 ∈ x s :: stairRows (4 * k ^ 2) k x' s :=
      getD_mem_of_lt (by simp [stairRows_length]; omega)
    have h2 : (x t :: stairRows (4 * k ^ 2) k x' t).getD m' 0 ∈ x t :: stairRows (4 * k ^ 2) k x' t :=
      getD_mem_of_lt (by simp [stairRows_length]; omega)
    rw [← hH.1] at h1; rw [← hH'.1] at h2
    exact Finset.disjoint_left.1 hdr (List.mem_toFinset.2 h1) (List.mem_toFinset.2 h2)
  · -- a horizontal piece of `Q_s` and a vertical piece of `Q_t`
    exact hvh k hk K hK π x x' incr hmr t ht s hs (Ne.symm hst) m' hm' m hm v hV' hH
  · -- a vertical piece of `Q_s` and a horizontal piece of `Q_t`
    exact hvh k hk K hK π x x' incr hmr s hs t ht hst m hm m' hm' v hV hH'
  · -- two vertical pieces: distinct jump columns
    rw [mem_vPiece] at hV hV'
    have h1 := getD_mem_of_lt hm
    have h2 := getD_mem_of_lt hm'
    rw [← hV.1] at h1; rw [← hV'.1] at h2
    exact Finset.disjoint_left.1 hdj (List.mem_toFinset.2 h1) (List.mem_toFinset.2 h2)

/-- Lines 9844-9848: "For `s ≤ k`, by considering the row of `Q_s` at the column `y_i` and its unique jump
across the row `c_{i+1}`, we obtain `V(P_{2i+1}) ∩ V(Q_s) = {v_{c_i+s,y_i}}`,
`V(P_{2i+2}) ∩ V(Q_s) = {v_{c_{i+1},y_i+k+1-s}}`." The sentence cites no claim; the argument reads the rows
and jumps of `Q_s` off its definition (Lib `mem_cgQ_low`, `mem_cgP_odd`, `mem_cgP_even`). Tacit use of
`lem_close_grid.step_params` (lines 9814-9816, "All rows and columns that we use below exist"): the bound
`c_k + q ≤ K` places the last row `x'_s` of `Q_s` (`x'_s > K - q ≥ c_k`) below the rows `c_i + 1, …, c_{i+1}`
of the paths `P_{2i+1}`, `P_{2i+2}`, so that the terminal horizontal piece of `Q_s` meets none of them. -/
theorem lem_close_grid.step_P_meets (hpar : Paper.Statements.lem_close_grid.step_params) :
    Paper.Statements.lem_close_grid.step_P_meets := by
  intro k hk K hK π x x' incr hmr s hs j hj
  obtain ⟨-, hck, -, -⟩ := hpar k hk K hK
  simp only [cgC] at hck
  clear hK
  have hkk := kk_fact k
  obtain ⟨-, -, h2q, hxs, -⟩ := hmr
  obtain ⟨hxs1, hxsq, hx's1, hx'sK⟩ := hxs s (by simp at hs ⊢; omega)
  simp only [Finset.mem_Icc] at hs hj
  obtain ⟨i, hi, rfl | rfl⟩ := odd_or_even_idx hj.1 hj.2
  · -- `P_{2i+1}` on the column `y_i`
    rw [cgV_odd]
    ext v
    rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset, Finset.mem_singleton, mem_cgP_odd,
      mem_cgQ_low (by omega) hs.2]
    have f1 := idx_facts i k
    constructor
    · rintro ⟨⟨g1, g2, g3⟩, ⟨h1, h2, h3⟩ | ⟨i', hi', h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
          ⟨i', hi', hi'', h1, h2, h3⟩ | ⟨i', hi', hi'', h1, h2, h3⟩⟩ <;>
        rw [Prod.ext_iff] <;>
        first
        | omega
        | (have f2 := idx_facts i' k; have f3 := pair_fact k i i'; omega)
    · rintro rfl
      refine ⟨⟨rfl, by simp only; omega, by simp only; omega⟩, Or.inr (Or.inl ⟨i, hi, rfl, ?_, ?_⟩)⟩ <;>
        simp only <;> omega
  · -- `P_{2i+2}` on the row `c_{i+1}`
    have hV := cgV_even (q := 4 * k ^ 2) (k := k) (s := s) i (by omega)
    ext v
    rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset, Finset.mem_singleton, mem_cgP_even,
      mem_cgQ_low (by omega) hs.2]
    have f1 := idx_facts i k
    constructor
    · rintro ⟨⟨g1, g2, g3⟩, ⟨h1, h2, h3⟩ | ⟨i', hi', h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
          ⟨i', hi', hi'', h1, h2, h3⟩ | ⟨i', hi', hi'', h1, h2, h3⟩⟩ <;>
        rw [Prod.ext_iff] <;>
        first
        | omega
        | (have f2 := idx_facts i' k; have f3 := pair_fact k i i'; omega)
    · rintro rfl
      refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
      by_cases hik : i + 1 < k
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, hik, by omega, by omega, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, by omega, by omega, by omega,
          by omega⟩))))

/-- Lines 9860-9864. Hypotheses: `step_P_meets` (the displayed intersections), `step_P_misses` (the
additional staircase of the decreasing case meets no path), `step_staircases` (the data of `Q_s` are those
of a staircase), and `step_staircase_monotone` (tacit use at lines 9862-9863: along the staircase `Q_s` both
coordinates are non-decreasing, so the common vertex with `P_{2i+1}` precedes the one with `P_{2i+2}`, which
lies further down and to the right). -/
theorem lem_close_grid.step_cycle_order (hmeet : Paper.Statements.lem_close_grid.step_P_meets)
    (hmiss : Paper.Statements.lem_close_grid.step_P_misses)
    (hst : Paper.Statements.lem_close_grid.step_staircases)
    (hmono : Paper.Statements.lem_close_grid.step_staircase_monotone) :
    Paper.Statements.lem_close_grid.step_cycle_order := by
  intro k hk K hK π x x' incr hmr
  -- the entries of the lists `P_j` (read off the definitions of `P_j` and `v_{s,j}`)
  have hlenO : ∀ i, (cgP (4 * k ^ 2) k (2 * i + 1)).length = k := by
    intro i
    have h1 : (2 * i + 1) % 2 = 1 := by omega
    rw [cgP, ite_t h1]; simp
  have hlenE : ∀ i, (cgP (4 * k ^ 2) k (2 * i + 2)).length = k := by
    intro i
    have h1 : (2 * i + 2) % 2 = 0 := by omega
    rw [cgP, ite_f (by omega)]; simp
  have hgetO : ∀ i s, 1 ≤ s → s ≤ k →
      (cgP (4 * k ^ 2) k (2 * i + 1))[s - 1]? = some (cgV (4 * k ^ 2) k s (2 * i + 1)) := by
    intro i s hs1 hs
    have h1 : (2 * i + 1) % 2 = 1 := by omega
    have h2 : (2 * i + 1) / 2 = i := by omega
    rw [cgV_odd, cgP, ite_t h1, h2, List.getElem?_map, List.getElem?_range' (by omega)]
    simp only [cgC, cgY, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    omega
  have hgetE : ∀ i s, 1 ≤ s → s ≤ k →
      (cgP (4 * k ^ 2) k (2 * i + 2))[k - s]? = some (cgV (4 * k ^ 2) k s (2 * i + 2)) := by
    intro i s hs1 hs
    have h2 : (2 * i + 2) / 2 = i + 1 := by omega
    have hV := cgV_even (q := 4 * k ^ 2) (k := k) (s := s) i (by omega)
    rw [cgP, ite_f (by omega), h2, List.getElem?_map, List.getElem?_range' (by omega)]
    simp only [Option.map_some, Option.some.injEq]
    refine Prod.ext ?_ ?_
    · simp only [cgC, succ_mul_succ]; omega
    · simp only [cgY, Nat.add_sub_cancel]; omega
  -- the staircase `Q_s` is a prefix of the cyclic list of `C_s`
  have hpre : ∀ s, cgQ K (4 * k ^ 2) k x x' s <+: cgCycle K (4 * k ^ 2) k x x' incr s := by
    intro s; cases incr
    · simp only [cgCycle, Bool.false_eq_true, ite_false]; exact List.prefix_append _ _
    · simp only [cgCycle, ite_true]; exact List.prefix_refl _
  -- the common vertex of `P_j` and `Q_s` lies on `Q_s`
  have hmemQ : ∀ s ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 (2 * k),
      cgV (4 * k ^ 2) k s j ∈ cgQ K (4 * k ^ 2) k x x' s := by
    intro s hs j hj
    have hm := hmeet k hk K hK π x x' incr hmr s hs j hj
    have h' : cgV (4 * k ^ 2) k s j ∈ ({cgV (4 * k ^ 2) k s j} : Finset (ℕ × ℕ)) :=
      Finset.mem_singleton_self _
    rw [← hm, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at h'
    exact h'.2
  -- the coordinates of the common vertices
  have hV : ∀ s, 1 ≤ s → s ≤ k → ∀ j, 1 ≤ j → j ≤ 2 * k → ∃ i < k,
      (j = 2 * i + 1 ∧ (cgV (4 * k ^ 2) k s j).1 = 4 * k ^ 2 + i * (k + 1) + s ∧
        (cgV (4 * k ^ 2) k s j).2 = 2 * k + 1 + i * (k + 1)) ∨
      (j = 2 * i + 2 ∧ (cgV (4 * k ^ 2) k s j).1 = 4 * k ^ 2 + i * (k + 1) + (k + 1) ∧
        (cgV (4 * k ^ 2) k s j).2 + s = 2 * k + 1 + i * (k + 1) + (k + 1)) := by
    intro s hs1 hs j hj1 hj
    obtain ⟨i, hi, rfl | rfl⟩ := odd_or_even_idx hj1 hj
    · exact ⟨i, hi, Or.inl ⟨rfl, by rw [cgV_odd], by rw [cgV_odd]⟩⟩
    · exact ⟨i, hi, Or.inr ⟨rfl, cgV_even i (by omega)⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the common vertex of `P_j` and `C_s`
    intro j hj s hs
    have hm := hmeet k hk K hK π x x' incr hmr s hs j hj
    cases incr
    · simp only [cgCycle, Bool.false_eq_true, ite_false, List.toFinset_append, Finset.inter_union_distrib_left]
      have hd := hmiss k hk K hK π x x' false hmr (2 * k + 1 - s) (by simp at hs; omega)
        (by simp at hs; omega) j hj
      rw [hm, Finset.disjoint_iff_inter_eq_empty.1 hd, Finset.union_empty]
    · simpa [cgCycle] using hm
  · -- odd paths meet `C_1, …, C_k` in this order
    intro j hj hodd s hs s' hs' hss'
    simp only [Finset.mem_Icc] at hj hs hs'
    obtain ⟨i, hi, rfl | rfl⟩ := odd_or_even_idx hj.1 hj.2
    · refine ⟨?_, s - 1, s' - 1, by omega, hgetO i s hs.1 hs.2, hgetO i s' hs'.1 hs'.2⟩
      rw [cgV_odd, cgV_odd]; intro h; simp only [Prod.mk.injEq] at h; omega
    · omega
  · -- even paths meet them in the reverse order
    intro j hj heven s hs s' hs' hss'
    simp only [Finset.mem_Icc] at hj hs hs'
    obtain ⟨i, hi, rfl | rfl⟩ := odd_or_even_idx hj.1 hj.2
    · omega
    · refine ⟨?_, k - s', k - s, by omega, hgetE i s' hs'.1 hs'.2, hgetE i s hs.1 hs.2⟩
      have h1 := cgV_even (q := 4 * k ^ 2) (k := k) (s := s) i (by omega)
      have h2 := cgV_even (q := 4 * k ^ 2) (k := k) (s := s') i (by omega)
      intro h; rw [h] at h2; omega
  · -- the endpoints of `P_j`
    intro j hj
    simp only [Finset.mem_Icc] at hj
    obtain ⟨i, hi, rfl | rfl⟩ := odd_or_even_idx hj.1 hj.2
    · have h1 : (2 * i + 1) % 2 = 1 := by omega
      simp only [h1, ite_true]
      refine ⟨?_, ?_⟩
      · rw [StartsAt, List.head?_eq_getElem?]
        exact hgetO i 1 le_rfl (by omega)
      · rw [EndsAt, List.getLast?_eq_getElem?, hlenO]
        exact hgetO i k (by omega) le_rfl
    · have h1 : (2 * i + 2) % 2 = 0 := by omega
      simp only [h1, zero_ne_one, ite_false]
      refine ⟨?_, ?_⟩
      · rw [StartsAt, List.head?_eq_getElem?]
        have := hgetE i k (by omega) le_rfl
        rwa [Nat.sub_self] at this
      · rw [EndsAt, List.getLast?_eq_getElem?, hlenE]
        exact hgetE i 1 le_rfl (by omega)
  · -- along `C_s`, the common vertices with `P_1, …, P_{2k}` occur in this order
    intro s hs j hj j' hj' hjj'
    have hs2 : s ∈ Finset.Icc 1 (2 * k) := by simp at hs ⊢; omega
    obtain ⟨hx1, hpr, hrK, hpj, hjK, hlen⟩ := hst k hk K hK π x x' incr hmr s hs2
    obtain ⟨-, -, -, hxs, -⟩ := hmr
    obtain ⟨-, hxq, -, -⟩ := hxs s hs2
    have hpw := (hmono K (x s) 1 _ _ hx1 (by omega) le_rfl (by omega) hpr hrK hpj hjK hlen).1
    have hu := hmemQ s hs j hj
    have hw := hmemQ s hs j' hj'
    simp only [Finset.mem_Icc] at hs hj hj'
    obtain ⟨i, hi, hvi⟩ := hV s hs.1 hs.2 j hj.1 hj.2
    obtain ⟨i', hi', hvi'⟩ := hV s hs.1 hs.2 j' hj'.1 hj'.2
    have f := pair_fact k i i'
    have hne : cgV (4 * k ^ 2) k s j ≠ cgV (4 * k ^ 2) k s j' := by
      intro h; rw [h] at hvi; omega
    have hle : (cgV (4 * k ^ 2) k s j).1 ≤ (cgV (4 * k ^ 2) k s j').1 ∧
        (cgV (4 * k ^ 2) k s j).2 ≤ (cgV (4 * k ^ 2) k s j').2 := by omega
    exact Paper.Lib.Precedes.of_infix (hpre s).isInfix (precedes_of_pairwise_le hpw hu hw hne hle)

/-- Lines 9865-9866: "Therefore, the union of the cycles `C_s` and of the paths `P_j` is a subdivision of
`G_k`. In this union, every vertex that is not a common vertex of a cycle `C_s` and a path `P_j` has in-degree
and out-degree one." Hypotheses: `step_cycles`, `step_cycle_order`, `step_P_disjoint`; tacit uses of Section
3.1: `sec_prelim_digraphs.cycle_subgraph` and `.path_subgraph` (the cycles and paths, as subgraphs, are
subgraphs of the ordinary grid), `.cycle_segment` (the segment `C_s[v_{s,j}, v_{s,j+1}]` of a cycle is a path
of it from `v_{s,j}` to `v_{s,j+1}`; its inner vertices are the vertices strictly between them), `.subpath_wd` (the segment `P_j[v, v']` is a path from `v` to `v'`) and `.cycle_outdeg` (out-degree
one on a cycle). The sentence of line 9851 ("The paths `P_j` use only rows with indices `q < r ≤ K - q`, so
they also avoid all endpoints of the return arcs", the claim `lem_close_grid.step_P_avoid_returns`) is not a
hypothesis: the argument does not need it. The return arcs in the union are the closing arcs of the cycles
`C_s`; they add no vertices to the cycles (their ends are the first and last vertices of the staircases), so
the displayed intersections `V(P_j) ∩ V(C_s) = {v_{s,j}}` (first conjunct of `step_cycle_order`) already say
where each `P_j` meets the cycles, return arcs included, and the paths `P_j` (pieces of rows and columns of
the grid) traverse no return arc. The subdivision and the degrees are derived from these intersections and
the cyclic orders; the other return arcs are not part of the union. The paper's "Therefore" at line 9865
rests on the paragraph of lines 9860-9864, which cites the intersections, not line 9851. -/
theorem lem_close_grid.step_subdivision (hcyc : Paper.Statements.lem_close_grid.step_cycles)
    (hord : Paper.Statements.lem_close_grid.step_cycle_order)
    (hPd : Paper.Statements.lem_close_grid.step_P_disjoint)
    (hcs : Paper.Statements.sec_prelim_digraphs.cycle_subgraph)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (hseg : Paper.Statements.sec_prelim_digraphs.cycle_segment)
    (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hout : Paper.Statements.sec_prelim_digraphs.cycle_outdeg) :
    Paper.Statements.lem_close_grid.step_subdivision := by
  intro k hk K hK π x x' incr hmr
  obtain ⟨hCyc, hCdisj⟩ := hcyc k hk K hK π x x' incr hmr
  obtain ⟨hA, hOdd, hEven, hEnds, hCord⟩ := hord k hk K hK π x x' incr hmr
  obtain ⟨hPpath, hPdisj⟩ := hPd k hk K hK π
  set q := 4 * k ^ 2 with hq
  set C : ℕ → List (ℕ × ℕ) := fun s => cgCycle K q k x x' incr s with hC
  set P : ℕ → List (ℕ × ℕ) := fun j => cgP q k j with hP
  set V : ℕ → ℕ → ℕ × ℕ := fun s j => cgV q k s j with hV
  set U := cgUnion K q k x x' incr with hU
  -- the pieces of the union
  have hUC : ∀ s ∈ Finset.Icc 1 k, (cycleGraph (C s)).IsSubgraph U := fun s hs =>
    Paper.Lib.IsSubgraph.trans (Paper.Lib.isSubgraph_biUnion (f := fun s => cycleGraph (C s)) hs)
      (Paper.Lib.isSubgraph_union_left _ _)
  have hUP : ∀ j ∈ Finset.Icc 1 (2 * k), (listGraph (P j)).IsSubgraph U := fun j hj =>
    Paper.Lib.IsSubgraph.trans (Paper.Lib.isSubgraph_biUnion (f := fun j => listGraph (P j)) hj)
      (Paper.Lib.isSubgraph_union_right _ _)
  have hUarcs : ∀ e ∈ U.arcs, (∃ s ∈ Finset.Icc 1 k, e ∈ (cycleGraph (C s)).arcs) ∨
      (∃ j ∈ Finset.Icc 1 (2 * k), e ∈ (listGraph (P j)).arcs) := by
    intro e he
    simp only [hU, cgUnion, Paper.Lib.Digraph.union_arcs, Paper.Lib.Digraph.biUnion_arcs,
      Finset.mem_union, Finset.mem_biUnion] at he
    exact he
  have hCnd : ∀ s ∈ Finset.Icc 1 k, (C s).Nodup := fun s hs => (hCyc s hs).2.1.2
  have hPnd : ∀ j ∈ Finset.Icc 1 (2 * k), (P j).Nodup := fun j hj => (hPpath j hj).2
  -- the common vertices
  have hmemV : ∀ s ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 (2 * k), V s j ∈ P j ∧ V s j ∈ C s := by
    intro s hs j hj
    have h' : V s j ∈ ({V s j} : Finset (ℕ × ℕ)) := Finset.mem_singleton_self _
    rw [← hA j hj s hs, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at h'
    exact h'
  have hPC : ∀ s ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 (2 * k), ∀ z, z ∈ P j → z ∈ C s → z = V s j := by
    intro s hs j hj z hzP hzC
    have h' : z ∈ (P j).toFinset ∩ (C s).toFinset := by
      rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset]; exact ⟨hzP, hzC⟩
    rw [hA j hj s hs, Finset.mem_singleton] at h'
    exact h'
  have hCdisj' : ∀ s ∈ Finset.Icc 1 k, ∀ t ∈ Finset.Icc 1 k, ∀ z, z ∈ C s → z ∈ C t → s = t := by
    intro s hs t ht z hzs hzt
    by_contra hst
    exact Finset.disjoint_left.1 (hCdisj s hs t ht hst) (List.mem_toFinset.2 hzs)
      (List.mem_toFinset.2 hzt)
  have hPdisj' : ∀ j ∈ Finset.Icc 1 (2 * k), ∀ j' ∈ Finset.Icc 1 (2 * k), ∀ z, z ∈ P j → z ∈ P j' →
      j = j' := by
    intro j hj j' hj' z hzj hzj'
    by_contra hjj
    exact Finset.disjoint_left.1 ((hPdisj j hj j' hj' hjj)) (List.mem_toFinset.2 hzj)
      (List.mem_toFinset.2 hzj')
  -- positions of the common vertices along the cycles and the paths
  set pc : ℕ → ℕ → ℕ := fun s j => (C s).idxOf (V s j) with hpc_def
  have hpc : ∀ s ∈ Finset.Icc 1 k, ∀ a b, 1 ≤ a → a < b → b ≤ 2 * k → pc s a < pc s b := by
    intro s hs a b ha hab hb
    exact Paper.Lib.Precedes.idxOf_lt (hCnd s hs)
      (hCord s hs a (Finset.mem_Icc.2 ⟨ha, by omega⟩) b (Finset.mem_Icc.2 ⟨by omega, hb⟩) hab)
  set pp : ℕ → ℕ → ℕ := fun j t => (P j).idxOf (V (sg k j t) j) with hpp_def
  have hprec : ∀ j ∈ Finset.Icc 1 (2 * k), ∀ a b, 1 ≤ a → a < b → b ≤ k →
      Precedes (P j) (V (sg k j a) j) (V (sg k j b) j) := by
    intro j hj a b ha hab hb
    by_cases hodd : j % 2 = 1
    · simp only [sg, hodd, ite_true]
      exact hOdd j hj hodd a (Finset.mem_Icc.2 ⟨ha, by omega⟩) b (Finset.mem_Icc.2 ⟨by omega, hb⟩) hab
    · have hev : j % 2 = 0 := by omega
      simp only [sg, hodd, ite_false]
      exact hEven j hj hev (k + 1 - b) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (k + 1 - a)
        (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (by omega)
  have hpp : ∀ j ∈ Finset.Icc 1 (2 * k), ∀ a b, 1 ≤ a → a < b → b ≤ k → pp j a < pp j b :=
    fun j hj a b ha hab hb => Paper.Lib.Precedes.idxOf_lt (hPnd j hj) (hprec j hj a b ha hab hb)
  have hppV : ∀ j, ∀ s, 1 ≤ s → s ≤ k → (P j).idxOf (V s j) = pp j (sg k j s) := by
    intro j s hs1 hs
    simp only [hpp_def, sg_sg hs1 hs]
  have hsg : ∀ j t, 1 ≤ t → t ≤ k → sg k j t ∈ Finset.Icc 1 k := fun j t h1 h2 =>
    Finset.mem_Icc.2 (sg_bounds h1 h2)
  have hnxt : ∀ j, 1 ≤ j → j ≤ 2 * k → 1 ≤ nxt (2 * k) j ∧ nxt (2 * k) j ≤ 2 * k := by
    intro j h1 h2; unfold nxt; split_ifs <;> omega
  -- the subdivision
  set φ : ℕ × ℕ → ℕ × ℕ := fun e => V e.1 e.2 with hφ
  set Pa : (ℕ × ℕ) × (ℕ × ℕ) → List (ℕ × ℕ) := fun e =>
    if e.1.1 = e.2.1 then cseg (C e.1.1) (pc e.1.1 e.1.2) (pc e.1.1 e.2.2)
    else subpath (P e.1.2) (V e.1.1 e.1.2) (V e.2.1 e.1.2) with hPa
  have hPa_cyc : ∀ i j, Pa ((i, j), (i, nxt (2 * k) j)) = cseg (C i) (pc i j) (pc i (nxt (2 * k) j)) := by
    intro i j; simp only [hPa, ite_true]
  have hPa_path : ∀ j t, 1 ≤ t → t + 1 ≤ k →
      Pa ((sg k j t, j), (sg k j (t + 1), j)) = subpath (P j) (V (sg k j t) j) (V (sg k j (t + 1)) j) := by
    intro j t h1 h2
    have hne : sg k j t ≠ sg k j (t + 1) := by unfold sg; split_ifs <;> omega
    simp only [hPa, hne, ite_false]
  -- the inner vertices of the subdivision paths
  have hinC : ∀ i ∈ Finset.Icc 1 k, ∀ j, 1 ≤ j → j ≤ 2 * k → ∀ z ∈ innerVerts (Pa ((i, j), (i, nxt (2 * k) j))),
      ∃ n, ∃ hn : n < (C i).length, (C i)[n] = z ∧ CycInt (pc i j) (pc i (nxt (2 * k) j)) n := by
    intro i hi j hj1 hj z hz
    rw [hPa_cyc] at hz
    have hmj := (hmemV i hi j (Finset.mem_Icc.2 ⟨hj1, hj⟩)).2
    have hmj' := (hmemV i hi (nxt (2 * k) j) (Finset.mem_Icc.2 (hnxt j hj1 hj))).2
    exact mem_innerVerts_cseg hseg (hCyc i hi) (List.idxOf_lt_length_of_mem hmj)
      (List.idxOf_lt_length_of_mem hmj') hz
  have hinP : ∀ j ∈ Finset.Icc 1 (2 * k), ∀ t, 1 ≤ t → t + 1 ≤ k →
      ∀ z ∈ innerVerts (Pa ((sg k j t, j), (sg k j (t + 1), j))),
      z ∈ P j ∧ pp j t < (P j).idxOf z ∧ (P j).idxOf z < pp j (t + 1) := by
    intro j hj t h1 h2 z hz
    rw [hPa_path j t h1 h2] at hz
    exact mem_innerVerts_subpath hsw (hPnd j hj) (hmemV _ (hsg j t h1 (by omega)) j hj).1
      (hprec j hj t (t + 1) h1 (by omega) h2) hz
  have hS0 : U.IsSubgraph (ordGrid K q π) := by
    -- the union is a subgraph of the ordinary grid with return arcs
    exact Paper.Lib.union_isSubgraph
      (Paper.Lib.biUnion_isSubgraph (fun s hs => Paper.Lib.IsCycle.cycleGraph_isSubgraph hcs (hCyc s hs)))
      (Paper.Lib.biUnion_isSubgraph (fun j hj => Paper.Lib.IsPath.listGraph_isSubgraph hps (hPpath j hj)))
  have hS1 : Set.InjOn φ (cylGrid k).verts := by
    -- the images of the vertices are distinct
    rintro ⟨s, j⟩ hsj ⟨s', j'⟩ hsj' hab
    simp only [cylGrid, Finset.mem_coe, Finset.mem_product] at hsj hsj'
    simp only [hφ] at hab
    obtain ⟨hP1, hC1⟩ := hmemV s hsj.1 j hsj.2
    obtain ⟨hP2, hC2⟩ := hmemV s' hsj'.1 j' hsj'.2
    rw [← hab] at hP2 hC2
    have e1 := hPdisj' j hsj.2 j' hsj'.2 _ hP1 hP2
    have e2 := hCdisj' s hsj.1 s' hsj'.1 _ hC1 hC2
    rw [e1, e2]
  have hS2 : ∀ y ∈ (cylGrid k).verts, φ y ∈ U.verts := by
    -- the images of the vertices lie in the union
    rintro ⟨s, j⟩ hsj
    simp only [cylGrid, Finset.mem_product] at hsj
    exact (hUP j hsj.2).1 (by rw [Paper.Lib.listGraph_verts]; exact List.mem_toFinset.2 (hmemV s hsj.1 j hsj.2).1)
  have hS3 : ∀ e ∈ (cylGrid k).arcs, IsPath U (Pa e) ∧ StartsAt (Pa e) (φ e.1) ∧
      EndsAt (Pa e) (φ e.2) := by
    -- the subdivision paths
    intro e he
    rcases cylGrid_arc_cases he with ⟨i, j, hi1, hi, hj1, hj, rfl⟩ | ⟨j, t, hj1, hj, ht1, ht, rfl⟩
    · have hiI : i ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨hi1, hi⟩
      have hmj := (hmemV i hiI j (Finset.mem_Icc.2 ⟨hj1, hj⟩)).2
      have hmj' := (hmemV i hiI (nxt (2 * k) j) (Finset.mem_Icc.2 (hnxt j hj1 hj))).2
      have h1 := List.idxOf_lt_length_of_mem hmj
      have h2 := List.idxOf_lt_length_of_mem hmj'
      rw [hPa_cyc]
      refine ⟨Paper.Lib.IsPath.mono (hUC i hiI) (cseg_isPath hseg (hCyc i hiI) h1 h2), ?_, ?_⟩
      · have := cseg_startsAt hseg (hCyc i hiI) h1 h2
        rwa [List.getElem_idxOf] at this
      · have := cseg_endsAt hseg (hCyc i hiI) h1 h2
        rwa [List.getElem_idxOf] at this
    · have hjI : j ∈ Finset.Icc 1 (2 * k) := Finset.mem_Icc.2 ⟨hj1, hj⟩
      have hm := (hmemV _ (hsg j t ht1 (by omega)) j hjI).1
      have hpr := hprec j hjI t (t + 1) ht1 (by omega) ht
      rw [hPa_path j t ht1 ht]
      have hLP : IsPath (listGraph (P j)) (P j) :=
        ⟨Paper.Lib.IsWalk.isWalk_listGraph (hPpath j hjI).1, (hPpath j hjI).2⟩
      exact ⟨Paper.Lib.IsPath.mono (hUP j hjI) (Paper.Lib.IsPath.subpath hsw hLP hm (Or.inr hpr)),
        Paper.Lib.startsAt_subpath' hsw (hPnd j hjI) hm (Or.inr hpr),
        Paper.Lib.endsAt_subpath' hsw (hPnd j hjI) hm (Or.inr hpr)⟩
  have hS4 : ∀ e ∈ (cylGrid k).arcs, ∀ f ∈ (cylGrid k).arcs, e ≠ f →
      Disjoint (innerVerts (Pa e)) (innerVerts (Pa f)) := by
    -- the inner vertices of distinct subdivision paths are disjoint
    intro e he f hf hef
    rw [Finset.disjoint_left]
    intro z hz hz'
    rcases cylGrid_arc_cases he with ⟨i, j, hi1, hi, hj1, hj, rfl⟩ | ⟨j, t, hj1, hj, ht1, ht, rfl⟩ <;>
      rcases cylGrid_arc_cases hf with ⟨i', j', hi1', hi', hj1', hj', rfl⟩ |
        ⟨j', t', hj1', hj', ht1', ht', rfl⟩
    · -- two arcs of cycles
      obtain ⟨n, hn, hzn, hint⟩ := hinC i (Finset.mem_Icc.2 ⟨hi1, hi⟩) j hj1 hj z hz
      obtain ⟨n', hn', hzn', hint'⟩ := hinC i' (Finset.mem_Icc.2 ⟨hi1', hi'⟩) j' hj1' hj' z hz'
      have hii := hCdisj' i (Finset.mem_Icc.2 ⟨hi1, hi⟩) i' (Finset.mem_Icc.2 ⟨hi1', hi'⟩) z
        (hzn ▸ List.getElem_mem hn) (hzn' ▸ List.getElem_mem hn')
      subst hii
      have hnn : n = n' := (List.Nodup.getElem_inj_iff (hCnd i (Finset.mem_Icc.2 ⟨hi1, hi⟩))).1
        (hzn.trans hzn'.symm)
      subst hnn
      have hjj : j ≠ j' := by rintro rfl; exact hef rfl
      exact cycInt_disjoint (hpc i (Finset.mem_Icc.2 ⟨hi1, hi⟩)) hj1 hj hj1' hj' hjj hint hint'
    · -- an arc of a cycle and an arc of a path
      obtain ⟨n, hn, hzn, -⟩ := hinC i (Finset.mem_Icc.2 ⟨hi1, hi⟩) j hj1 hj z hz
      have hj'I : j' ∈ Finset.Icc 1 (2 * k) := Finset.mem_Icc.2 ⟨hj1', hj'⟩
      obtain ⟨hzP, h1, h2⟩ := hinP j' hj'I t' ht1' ht' z hz'
      have hzV := hPC i (Finset.mem_Icc.2 ⟨hi1, hi⟩) j' hj'I z hzP (hzn ▸ List.getElem_mem hn)
      rw [hzV, hppV j' i hi1 hi] at h1 h2
      exact not_int (hpp j' hj'I) ht1' ht' (sg_bounds hi1 hi).1 (sg_bounds hi1 hi).2 ⟨h1, h2⟩
    · -- an arc of a path and an arc of a cycle
      obtain ⟨n, hn, hzn, -⟩ := hinC i' (Finset.mem_Icc.2 ⟨hi1', hi'⟩) j' hj1' hj' z hz'
      have hjI : j ∈ Finset.Icc 1 (2 * k) := Finset.mem_Icc.2 ⟨hj1, hj⟩
      obtain ⟨hzP, h1, h2⟩ := hinP j hjI t ht1 ht z hz
      have hzV := hPC i' (Finset.mem_Icc.2 ⟨hi1', hi'⟩) j hjI z hzP (hzn ▸ List.getElem_mem hn)
      rw [hzV, hppV j i' hi1' hi'] at h1 h2
      exact not_int (hpp j hjI) ht1 ht (sg_bounds hi1' hi').1 (sg_bounds hi1' hi').2 ⟨h1, h2⟩
    · -- two arcs of paths
      have hjI : j ∈ Finset.Icc 1 (2 * k) := Finset.mem_Icc.2 ⟨hj1, hj⟩
      have hj'I : j' ∈ Finset.Icc 1 (2 * k) := Finset.mem_Icc.2 ⟨hj1', hj'⟩
      obtain ⟨hzP, h1, h2⟩ := hinP j hjI t ht1 ht z hz
      obtain ⟨hzP', h1', h2'⟩ := hinP j' hj'I t' ht1' ht' z hz'
      have hjj := hPdisj' j hjI j' hj'I z hzP hzP'
      subst hjj
      have htt : t ≠ t' := by rintro rfl; exact hef rfl
      exact int_disjoint (hpp j hjI) ht1 ht ht1' ht' htt ⟨h1, h2⟩ ⟨h1', h2'⟩
  have hS5 : ∀ e ∈ (cylGrid k).arcs, ∀ y ∈ (cylGrid k).verts, φ y ∉ innerVerts (Pa e) := by
    -- no image of a vertex is an inner vertex of a subdivision path
    intro e he y hy hz
    obtain ⟨s, j''⟩ := y
    simp only [cylGrid, Finset.mem_product] at hy
    have hsI := hy.1
    have hj''I := hy.2
    obtain ⟨hVP, hVC⟩ := hmemV s hsI j'' hj''I
    simp only [hφ] at hz
    rcases cylGrid_arc_cases he with ⟨i, j, hi1, hi, hj1, hj, rfl⟩ | ⟨j, t, hj1, hj, ht1, ht, rfl⟩
    · obtain ⟨n, hn, hzn, hint⟩ := hinC i (Finset.mem_Icc.2 ⟨hi1, hi⟩) j hj1 hj _ hz
      have hsi := hCdisj' s hsI i (Finset.mem_Icc.2 ⟨hi1, hi⟩) _ hVC (hzn ▸ List.getElem_mem hn)
      subst hsi
      have hnp : n = pc s j'' := by
        rw [← List.Nodup.idxOf_getElem (hCnd s hsI) n hn, hzn]
      rw [hnp] at hint
      simp only [Finset.mem_Icc] at hj''I
      exact not_cycInt (hpc s hsI) hj1 hj hj''I.1 hj''I.2 hint
    · have hjI : j ∈ Finset.Icc 1 (2 * k) := Finset.mem_Icc.2 ⟨hj1, hj⟩
      obtain ⟨hzP, h1, h2⟩ := hinP j hjI t ht1 ht _ hz
      have hjj := hPdisj' j'' hj''I j hjI _ hVP hzP
      subst hjj
      simp only [Finset.mem_Icc] at hsI
      rw [hppV j'' s hsI.1 hsI.2] at h1 h2
      exact not_int (hpp j'' hjI) ht1 ht (sg_bounds hsI.1 hsI.2).1 (sg_bounds hsI.1 hsI.2).2 ⟨h1, h2⟩
  have hS6 : ∀ v ∈ U.verts, (∀ s ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 (2 * k), v ≠ V s j) →
      U.inDeg v = 1 ∧ U.outDeg v = 1 := by
    -- the vertices other than the common vertices have in-degree and out-degree one
    intro v hv hne
    have hnot : ∀ s ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 (2 * k), v ∈ C s → v ∈ P j → False :=
      fun s hs j hj hvC hvP => hne s hs j hj (hPC s hs j hj v hvP hvC)
    simp only [hU, cgUnion, Paper.Lib.Digraph.union_verts, Paper.Lib.Digraph.biUnion_verts,
      Finset.mem_union, Finset.mem_biUnion, Paper.Lib.cycleGraph_verts, Paper.Lib.listGraph_verts,
      List.mem_toFinset] at hv
    rcases hv with ⟨s, hs, hvC⟩ | ⟨j, hj, hvP⟩
    · -- on a cycle
      have hin : ∀ e ∈ U.arcs, (e.2 = v ∨ e.1 = v) → e ∈ (cycleGraph (C s)).arcs := by
        intro e he hev
        have hmv : ∀ (H : Digraph (ℕ × ℕ)), e ∈ H.arcs → v ∈ H.verts := by
          intro H heH
          rcases hev with h | h
          · rw [← h]; exact Paper.Lib.Digraph.snd_mem_verts heH
          · rw [← h]; exact Paper.Lib.Digraph.fst_mem_verts heH
        rcases hUarcs e he with ⟨s', hs', he'⟩ | ⟨j', hj', he'⟩
        · have hv' := hmv _ he'
          rw [Paper.Lib.cycleGraph_verts, List.mem_toFinset] at hv'
          have := hCdisj' s hs s' hs' v hvC hv'
          subst this; exact he'
        · have hv' := hmv _ he'
          rw [Paper.Lib.listGraph_verts, List.mem_toFinset] at hv'
          exact (hnot s hs j' hj' hvC hv').elim
      obtain ⟨h1, h2⟩ := IsCycle.inDeg_outDeg hout (hCyc s hs) hvC
      exact ⟨(inDeg_eq_of_subgraph (hUC s hs) (fun e he hev => hin e he (Or.inl hev))).trans h1,
        (outDeg_eq_of_subgraph (hUC s hs) (fun e he hev => hin e he (Or.inr hev))).trans h2⟩
    · -- on a path
      have hin : ∀ e ∈ U.arcs, (e.2 = v ∨ e.1 = v) → e ∈ (listGraph (P j)).arcs := by
        intro e he hev
        have hmv : ∀ (H : Digraph (ℕ × ℕ)), e ∈ H.arcs → v ∈ H.verts := by
          intro H heH
          rcases hev with h | h
          · rw [← h]; exact Paper.Lib.Digraph.snd_mem_verts heH
          · rw [← h]; exact Paper.Lib.Digraph.fst_mem_verts heH
        rcases hUarcs e he with ⟨s', hs', he'⟩ | ⟨j', hj', he'⟩
        · have hv' := hmv _ he'
          rw [Paper.Lib.cycleGraph_verts, List.mem_toFinset] at hv'
          exact (hnot s' hs' j hj hv' hvP).elim
        · have hv' := hmv _ he'
          rw [Paper.Lib.listGraph_verts, List.mem_toFinset] at hv'
          have := hPdisj' j hj j' hj' v hvP hv'
          subst this; exact he'
      obtain ⟨hst, hen⟩ := hEnds j hj
      have hb1 : (if j % 2 = 1 then 1 else k) ∈ Finset.Icc 1 k := by
        rw [Finset.mem_Icc]; split_ifs <;> omega
      have hb2 : (if j % 2 = 1 then k else 1) ∈ Finset.Icc 1 k := by
        rw [Finset.mem_Icc]; split_ifs <;> omega
      have hns : ¬ StartsAt (P j) v := fun h =>
        hne _ hb1 j hj (Paper.Lib.StartsAt.unique h hst)
      have hne' : ¬ EndsAt (P j) v := fun h =>
        hne _ hb2 j hj (Paper.Lib.EndsAt.unique h hen)
      obtain ⟨h1, h2⟩ := listGraph_inDeg_outDeg (hPnd j hj) hvP hns hne'
      exact ⟨(inDeg_eq_of_subgraph (hUP j hj) (fun e he hev => hin e he (Or.inl hev))).trans h1,
        (outDeg_eq_of_subgraph (hUP j hj) (fun e he hev => hin e he (Or.inr hev))).trans h2⟩

  -- the union consists exactly of the images of the vertices and of the subdivision paths
  have hk2 : 2 ≤ 2 * k := by omega
  have hcov_cyc : ∀ s ∈ Finset.Icc 1 k,
      (∀ n (hn : n < (C s).length), ∃ j, 1 ≤ j ∧ j ≤ 2 * k ∧
        (C s)[n] ∈ Pa ((s, j), (s, nxt (2 * k) j))) ∧
      (∀ e ∈ listArcs (C s ++ (C s).take 1), ∃ j, 1 ≤ j ∧ j ≤ 2 * k ∧
        e ∈ listArcs (Pa ((s, j), (s, nxt (2 * k) j)))) := by
    intro s hs
    have hmem2k := (hmemV s hs (2 * k) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)).2
    obtain ⟨h1, h2⟩ := cyc_seg_cover (L := C s) (m := 2 * k) hk2 (pc s) (hpc s hs)
      (List.idxOf_lt_length_of_mem hmem2k)
    refine ⟨fun n hn => ?_, fun e he => ?_⟩
    · obtain ⟨j, a, b, c⟩ := h1 n hn
      exact ⟨j, a, b, by rw [hPa_cyc]; exact c⟩
    · obtain ⟨j, a, b, c⟩ := h2 e he
      exact ⟨j, a, b, by rw [hPa_cyc]; exact c⟩
  have hcov_path : ∀ j ∈ Finset.Icc 1 (2 * k),
      (∀ w ∈ P j, ∃ t, 1 ≤ t ∧ t < k ∧ w ∈ Pa ((sg k j t, j), (sg k j (t + 1), j))) ∧
      (∀ e ∈ listArcs (P j), ∃ t, 1 ≤ t ∧ t < k ∧
        e ∈ listArcs (Pa ((sg k j t, j), (sg k j (t + 1), j)))) := by
    intro j hj
    obtain ⟨hst, hen⟩ := hEnds j hj
    have hs1 : StartsAt (P j) (V (sg k j 1) j) := by
      have : sg k j 1 = (if j % 2 = 1 then 1 else k) := by unfold sg; split_ifs <;> omega
      rw [this]; exact hst
    have hsk : EndsAt (P j) (V (sg k j k) j) := by
      have : sg k j k = (if j % 2 = 1 then k else 1) := by unfold sg; split_ifs <;> omega
      rw [this]; exact hen
    obtain ⟨h1, h2⟩ := Paper.Lib.CloseGridContract.list_seg_cover (hPnd j hj)
      (fun t => V (sg k j t) j) (by omega : 2 ≤ k) hs1 hsk
    refine ⟨fun w hw => ?_, fun e he => ?_⟩
    · obtain ⟨t, a, b, c⟩ := h1 w hw
      exact ⟨t, a, b, by rw [hPa_path j t a (by omega)]; exact c⟩
    · obtain ⟨t, a, b, c⟩ := h2 e he
      exact ⟨t, a, b, by rw [hPa_path j t a (by omega)]; exact c⟩
  have hE1 : U.verts = (cylGrid k).verts.image φ ∪
      (cylGrid k).arcs.biUnion (fun e => (Pa e).toFinset) := by
    ext v
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · intro hv
      right
      simp only [hU, cgUnion, Paper.Lib.Digraph.union_verts, Paper.Lib.Digraph.biUnion_verts,
        Finset.mem_union, Finset.mem_biUnion, Paper.Lib.cycleGraph_verts, Paper.Lib.listGraph_verts,
        List.mem_toFinset] at hv
      rcases hv with ⟨s, hs, hvC⟩ | ⟨j, hj, hvP⟩
      · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hvC
        obtain ⟨j, hj1, hj, hmem⟩ := (hcov_cyc s hs).1 n hn
        exact ⟨_, cylGrid_cyc_arc (Finset.mem_Icc.1 hs).1 (Finset.mem_Icc.1 hs).2 hj1 hj,
          List.mem_toFinset.2 hmem⟩
      · obtain ⟨t, ht1, htk, hmem⟩ := (hcov_path j hj).1 v hvP
        exact ⟨_, cylGrid_path_arc (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2 ht1 (by omega),
          List.mem_toFinset.2 hmem⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨e, he, hve⟩)
      · exact hS2 y hy
      · exact Paper.Lib.IsPath.mem_verts (hS3 e he).1 (List.mem_toFinset.1 hve)
  have hE2 : U.arcs = (cylGrid k).arcs.biUnion (fun e => (listGraph (Pa e)).arcs) := by
    ext f
    rw [Finset.mem_biUnion]
    constructor
    · intro hf
      have hne : f.1 ≠ f.2 := U.loopless f hf
      rcases hUarcs f hf with ⟨s, hs, hfC⟩ | ⟨j, hj, hfP⟩
      · obtain ⟨j, hj1, hj, hmem⟩ := (hcov_cyc s hs).2 f (Paper.Lib.mem_listGraph_arcs.1 hfC).1
        exact ⟨_, cylGrid_cyc_arc (Finset.mem_Icc.1 hs).1 (Finset.mem_Icc.1 hs).2 hj1 hj,
          Paper.Lib.mem_listGraph_arcs.2 ⟨hmem, hne⟩⟩
      · obtain ⟨t, ht1, htk, hmem⟩ := (hcov_path j hj).2 f (Paper.Lib.mem_listGraph_arcs.1 hfP).1
        exact ⟨_, cylGrid_path_arc (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2 ht1 (by omega),
          Paper.Lib.mem_listGraph_arcs.2 ⟨hmem, hne⟩⟩
    · rintro ⟨e, he, hfe⟩
      exact Paper.Lib.IsPath.mem_arcs (hS3 e he).1 (Paper.Lib.mem_listGraph_arcs.1 hfe).1
  exact ⟨hS0, ⟨φ, Pa, hS1, hS2, hS3, hS4, hS5, hE1, hE2⟩, hS6⟩


/-! ### The justification of line 9812 and the steps of lines 9827-9834, 9842 and 9849 -/

/-- Line 9812, the justification "both coordinates are non-decreasing along it and every arc increases one
of them", read off the definition of a staircase: its horizontal pieces increase the column and its
vertical pieces the row, and the pieces follow each other down and to the right (induction on the later
rows). An arc of the staircase joins two distinct vertices (a staircase is a walk of the grid, Lib
`stair_props`, and arcs are not loops) that are coordinatewise comparable, so it increases one of the two
coordinates. -/
theorem lem_close_grid.step_staircase_monotone : Paper.Statements.lem_close_grid.step_staircase_monotone := by
  have hpw : ∀ (K : ℕ) (rows jumps : List ℕ) (r c : ℕ), 1 ≤ r → r ≤ K →
      1 ≤ c → c ≤ K + 1 → List.Pairwise (· < ·) (r :: rows) → (∀ t ∈ rows, t ≤ K) →
      List.Pairwise (· < ·) jumps → (∀ j ∈ jumps, c ≤ j ∧ j ≤ K) → rows.length = jumps.length →
      (stair K r c rows jumps).Pairwise (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2) := by
    intro K
    have hP : ∀ r a b : ℕ, (hPiece r a b).Pairwise (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2) := by
      intro r a b
      unfold hPiece
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h => ⟨le_rfl, le_of_lt h⟩) List.pairwise_lt_range'
    have hV : ∀ h r r' : ℕ, (vPiece h r r').Pairwise (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2) := by
      intro h r r'
      unfold vPiece
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h => ⟨le_of_lt h, le_rfl⟩) List.pairwise_lt_range'
    intro rows
    induction rows with
    | nil =>
      intro jumps r c _ _ _ _ _ _ _ _ hlen
      have hj : jumps = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      subst hj
      simp only [stair]
      exact hP _ _ _
    | cons r' rs ih =>
      intro jumps r c h1 h2 h3 h4 hpr hrK hpj hjK hlen
      obtain ⟨j, js, rfl⟩ : ∃ j js, jumps = j :: js := by
        cases jumps with
        | nil => simp at hlen
        | cons j js => exact ⟨j, js, rfl⟩
      simp only [stair]
      have hrr' : r < r' := List.rel_of_pairwise_cons hpr (List.mem_cons_self)
      have hr'K : r' ≤ K := hrK r' List.mem_cons_self
      have hjc := hjK j List.mem_cons_self
      have hpr' : List.Pairwise (· < ·) (r' :: rs) := (List.pairwise_cons.1 hpr).2
      have hjs : ∀ j' ∈ js, j + 1 ≤ j' ∧ j' ≤ K := fun j' hj' =>
        ⟨List.rel_of_pairwise_cons hpj hj', (hjK j' (List.mem_cons_of_mem _ hj')).2⟩
      have ihp := ih js r' (j + 1) (by omega) hr'K (by omega) (by omega) hpr'
        (fun t ht => hrK t (List.mem_cons_of_mem _ ht)) (List.pairwise_cons.1 hpj).2 hjs
        (by simpa using hlen)
      have ihb := (stair_props (q := 0) (π := id) rs js r' (j + 1) (by omega) hr'K (by omega) (by omega)
        hpr' (fun t ht => hrK t (List.mem_cons_of_mem _ ht)) (List.pairwise_cons.1 hpj).2 hjs
        (by simpa using hlen)).2.1
      rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨hP _ _ _, hV _ _ _, ?_⟩, ihp, ?_⟩
      · intro a ha b hb
        rw [mem_hPiece] at ha; rw [mem_vPiece] at hb
        omega
      · intro a ha b hb
        have := ihb b hb
        rcases List.mem_append.1 ha with ha | ha
        · rw [mem_hPiece] at ha; omega
        · rw [mem_vPiece] at ha; omega
  intro K r c rows jumps h1 h2 h3 h4 hpr hrK hpj hjK hlen
  have hp := hpw K rows jumps r c h1 h2 h3 (by omega) hpr hrK hpj hjK hlen
  refine ⟨hp, fun e he => ?_⟩
  obtain ⟨e1, e2⟩ := e
  obtain ⟨i, hi, he1, he2⟩ := mem_listArcs_iff.1 he
  have hle := List.pairwise_iff_getElem.1 hp i (i + 1) (by omega) hi (by omega)
  have hchain := (stair_props (q := 0) (π := id) rows jumps r c h1 h2 h3 (by omega) hpr hrK hpj hjK
    hlen).1
  have harc := List.isChain_iff_getElem.1 hchain i hi
  have hne := (ordGrid K 0 id).loopless _ harc
  subst he1 he2
  simp only at hne ⊢
  by_contra hcon
  push Not at hcon
  exact hne (Prod.ext (by omega) (by omega))

/-- Line 9830: "The horizontal pieces of distinct staircases use distinct rows, and all jump columns are
distinct." Read off the definitions of the rows `x_s`, `c_i + s`, `x'_s` and of the jump columns
`2k+1-s`, `y_i+k+1-s`, with `x_s ≤ q < c_i + s < x'_t` ("All rows and columns that we use below exist",
`lem_close_grid.step_params`). -/
theorem lem_close_grid.step_rows_distinct (hpar : Paper.Statements.lem_close_grid.step_params) : Paper.Statements.lem_close_grid.step_rows_distinct := by
  intro k hk K hK π x x' incr hmr
  obtain ⟨-, hck, -, -⟩ := hpar k hk K hK
  simp only [cgC] at hck
  have hkk := kk_fact k
  obtain ⟨hxm, hx'm, h2q, hxs, -⟩ := hmr
  have memR : ∀ s, 1 ≤ s → s ≤ 2 * k → ∀ r, r ∈ (x s :: stairRows (4 * k ^ 2) k x' s) →
      r = x s ∨ (s ≤ k ∧ ∃ i < k, r = 4 * k ^ 2 + i * (k + 1) + s) ∨ r = x' s := by
    intro s hs1 hs2 r hr
    by_cases hsk : s ≤ k
    · rcases (mem_rows_low hsk r).1 hr with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hsk, h⟩)
      · exact Or.inr (Or.inr h)
    · rw [(rows_jumps_high (q := 4 * k ^ 2) (x := x) (x' := x') (by omega : k < s)).1] at hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  have memJ : ∀ s, 1 ≤ s → s ≤ 2 * k → ∀ j, j ∈ stairJumps k s →
      j = 2 * k + 1 - s ∨ (s ≤ k ∧ ∃ i < k, j = 2 * k + 1 + i * (k + 1) + k + 1 - s) := by
    intro s hs1 hs2 j hj
    by_cases hsk : s ≤ k
    · rcases (mem_jumps_low hsk j).1 hj with h | ⟨i, hi, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨hsk, i, hi, by rw [h]; simp only [cgY]⟩
    · rw [(rows_jumps_high (q := 4 * k ^ 2) (x := x) (x' := x') (by omega : k < s)).2] at hj
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      exact Or.inl hj
  refine ⟨fun s hs => ?_, fun s hs t ht hst => ?_⟩
  · simp only [Finset.mem_Icc] at hs
    by_cases hsk : s ≤ k
    · have hpw : List.Pairwise (· < ·) (stairJumps k s) := by
        simp only [stairJumps, ite_t hsk]
        refine List.pairwise_cons.2 ⟨fun a ha => ?_, ?_⟩
        · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
          simp only [cgY]; omega
        · rw [List.pairwise_map]
          refine List.Pairwise.imp (fun {a b} hab => ?_) List.pairwise_lt_range
          have := Nat.mul_le_mul_right (k + 1) (show a + 1 ≤ b by omega)
          rw [succ_mul_succ] at this
          simp only [cgY]; omega
      exact hpw.nodup
    · rw [(rows_jumps_high (q := 4 * k ^ 2) (x := x) (x' := x') (by omega : k < s)).2]
      exact List.nodup_singleton _
  · have hs' := hs
    have ht' := ht
    simp only [Finset.mem_Icc] at hs ht
    obtain ⟨hxs1, hxsq, hx's1, hx'sK⟩ := hxs s hs'
    obtain ⟨hxt1, hxtq, hx't1, hx'tK⟩ := hxs t ht'
    have hxne : x s ≠ x t := fun h => hst (hxm.injOn (by simpa using hs) (by simpa using ht) h)
    have hx'ne : x' s ≠ x' t := fun h => hst (hx'm.injOn (by simpa using hs) (by simpa using ht) h)
    constructor
    · rw [Finset.disjoint_left]
      intro r hr hr'
      rw [List.mem_toFinset] at hr hr'
      rcases memR s hs.1 hs.2 r hr with h1 | ⟨hsk, i, hi, h1⟩ | h1 <;>
        rcases memR t ht.1 ht.2 r hr' with g1 | ⟨htk, j, hj, g1⟩ | g1 <;>
        first
        | omega
        | (have f1 := idx_facts i k; omega)
        | (have f2 := idx_facts j k; omega)
        | (have f1 := idx_facts i k; have f2 := idx_facts j k; have f3 := pair_fact k i j; omega)
    · rw [Finset.disjoint_left]
      intro r hr hr'
      rw [List.mem_toFinset] at hr hr'
      rcases memJ s hs.1 hs.2 r hr with h1 | ⟨hsk, i, hi, h1⟩ <;>
        rcases memJ t ht.1 ht.2 r hr' with g1 | ⟨htk, j, hj, g1⟩ <;>
        first
        | omega
        | (have f3 := pair_fact k i j; omega)

/-- Lines 9827 and 9831: the phases and the order of the jumps within a phase, read off the
definitions of the jump columns (`2k+1-s` in the first phase, `y_i+k+1-s` in the later phase `i`) and of the
rows (`x_s`, then `c_0 + s` or `x'_s`; in the later phase `i`, from `c_i + s` to `c_{i+1} + s` or `x'_s`),
with `x_s < x_t`, `x'_s < x'_t` for `s < t` and `c_i + s < x'_t` (`lem_close_grid.step_params`). -/
theorem lem_close_grid.step_phase_order (hpar : Paper.Statements.lem_close_grid.step_params) : Paper.Statements.lem_close_grid.step_phase_order := by
  intro k hk K hK π x x' incr hmr
  obtain ⟨-, hck, -, -⟩ := hpar k hk K hK
  simp only [cgC] at hck
  have hkk := kk_fact k
  obtain ⟨hxm, hx'm, h2q, hxs, -⟩ := hmr
  have hJ0 : ∀ s, 1 ≤ s → s ≤ 2 * k → (stairJumps k s).getD 0 0 = 2 * k + 1 - s := by
    intro s hs1 hs2
    by_cases hsk : s ≤ k
    · exact (jumps_getD_low hsk).1
    · rw [(rows_jumps_high (q := 0) (x := x) (x' := x') (by omega : k < s)).2]; rfl
  have hR1 : ∀ s, 1 ≤ s → s ≤ 2 * k →
      (x s :: stairRows (4 * k ^ 2) k x' s).getD 1 0 = if s ≤ k then 4 * k ^ 2 + s else x' s := by
    intro s hs1 hs2
    by_cases hsk : s ≤ k
    · rw [ite_t hsk, (rows_getD_low hsk).2.1 0 (by omega)]; simp
    · rw [ite_f hsk, (rows_jumps_high (q := 4 * k ^ 2) (x := x) (x' := x') (by omega : k < s)).1]; rfl
  refine ⟨fun s hs => ?_, fun s hs i hi => ?_, fun s hs t ht hst => ?_, fun s hs t ht hst i hi => ?_⟩
  · simp only [Finset.mem_Icc] at hs
    rw [hJ0 s hs.1 hs.2]; omega
  · simp only [Finset.mem_Icc] at hs
    rw [(jumps_getD_low hs.2).2 i hi]; simp only [cgY]; omega
  · have hxst : x s < x t := hxm (by simpa using hs) (by simpa using ht) hst
    have hx'st : x' s < x' t := hx'm (by simpa using hs) (by simpa using ht) hst
    have hs' := hs
    have ht' := ht
    simp only [Finset.mem_Icc] at hs ht
    obtain ⟨-, -, hx's1, -⟩ := hxs s hs'
    obtain ⟨-, -, hx't1, -⟩ := hxs t ht'
    rw [hJ0 s hs.1 hs.2, hJ0 t ht.1 ht.2, hR1 s hs.1 hs.2, hR1 t ht.1 ht.2]
    refine ⟨by omega, hxst, ?_⟩
    split_ifs <;> omega
  · have hxst : x s < x t := hxm (by simp at hs ⊢; omega) (by simp at ht ⊢; omega) hst
    have hx'st : x' s < x' t := hx'm (by simp at hs ⊢; omega) (by simp at ht ⊢; omega) hst
    simp only [Finset.mem_Icc] at hs ht
    obtain ⟨-, -, hx's1, -⟩ := hxs s (Finset.mem_Icc.2 ⟨hs.1, by omega⟩)
    obtain ⟨-, -, hx't1, -⟩ := hxs t (Finset.mem_Icc.2 ⟨ht.1, by omega⟩)
    rw [(jumps_getD_low hs.2).2 i hi, (jumps_getD_low ht.2).2 i hi, (rows_getD_low hs.2).2.1 i hi,
      (rows_getD_low ht.2).2.1 i hi]
    refine ⟨by simp only [cgY]; omega, by omega, ?_⟩
    by_cases hik : i + 1 < k
    · rw [(rows_getD_low hs.2).2.1 (i + 1) hik, (rows_getD_low ht.2).2.1 (i + 1) hik]; omega
    · have e : i + 2 = k + 1 := by omega
      rw [e, (rows_getD_low hs.2).2.2, (rows_getD_low ht.2).2.2]; exact hx'st

/-- Line 9832: "When `Q_t` jumps, each `Q_s` with `s < t` is still on a row of smaller index than the
source of this jump, and each `Q_s` with `s > t` is already on a row of larger index than its
destination." Read off the definitions (membership in `Q_s`, Lib `mem_cgQ_low`, `mem_cgQ_high`) and the
values of the rows and jump columns, with `lem_close_grid.step_params`. -/
theorem lem_close_grid.step_jump_position (hpar : Paper.Statements.lem_close_grid.step_params) : Paper.Statements.lem_close_grid.step_jump_position := by
  intro k hk K hK π x x' incr hmr t ht m hm s hs hsm v hv hvcol
  obtain ⟨-, hck, -, -⟩ := hpar k hk K hK
  simp only [cgC] at hck
  have hkk := kk_fact k
  obtain ⟨hxm, hx'm, h2q, hxs, -⟩ := hmr
  have hs' := hs
  have ht' := ht
  simp only [Finset.mem_Icc] at hs ht
  obtain ⟨hxs1, hxsq, hx's1, hx'sK⟩ := hxs s hs'
  obtain ⟨hxt1, hxtq, hx't1, hx'tK⟩ := hxs t ht'
  have hxo : s < t → x s < x t := fun h => hxm (by simpa using hs) (by simpa using ht) h
  have hxo' : t < s → x t < x s := fun h => hxm (by simpa using ht) (by simpa using hs) h
  have hx'o : s < t → x' s < x' t := fun h => hx'm (by simpa using hs) (by simpa using ht) h
  have hx'o' : t < s → x' t < x' s := fun h => hx'm (by simpa using ht) (by simpa using hs) h
  rcases hm with rfl | ⟨hm1, hmk, htk⟩
  · -- the first phase
    have hJ : (stairJumps k t).getD 0 0 = 2 * k + 1 - t := by
      by_cases htk : t ≤ k
      · exact (jumps_getD_low htk).1
      · rw [(rows_jumps_high (q := 0) (x := x) (x' := x') (by omega : k < t)).2]; rfl
    have hR1 : (x t :: stairRows (4 * k ^ 2) k x' t).getD (0 + 1) 0 =
        if t ≤ k then 4 * k ^ 2 + t else x' t := by
      by_cases htk : t ≤ k
      · rw [ite_t htk, (rows_getD_low htk).2.1 0 (by omega)]; simp
      · rw [ite_f htk, (rows_jumps_high (q := 4 * k ^ 2) (x := x) (x' := x') (by omega : k < t)).1]; rfl
    rw [hJ] at hvcol
    rw [hR1]
    show (s < t → v.1 < x t) ∧ (t < s → (if t ≤ k then 4 * k ^ 2 + t else x' t) < v.1)
    by_cases hsk : s ≤ k
    · rw [mem_cgQ_low (by omega) hsk] at hv
      rcases hv with ⟨h1, h2, h3⟩ | ⟨i, hi, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
          ⟨i, hi, hi', h1, h2, h3⟩ | ⟨i, hi, hi', h1, h2, h3⟩ <;>
        refine ⟨fun hst => ?_, fun hst => ?_⟩ <;>
        (try have := hxo hst) <;> (try have := hxo' hst) <;> (try have := hx'o hst) <;>
        (try have := hx'o' hst) <;> (try split_ifs) <;>
        omega
    · rw [mem_cgQ_high (by omega) (by omega)] at hv
      rcases hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        refine ⟨fun hst => ?_, fun hst => ?_⟩ <;>
        (try have := hxo hst) <;> (try have := hxo' hst) <;> (try have := hx'o hst) <;>
        (try have := hx'o' hst) <;> (try split_ifs) <;>
        omega
  · -- a later phase `i = m - 1`
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    have hsk : s ≤ k := by omega
    have hi : i < k := by omega
    rw [(jumps_getD_low htk).2 i hi, cgY] at hvcol
    rw [(rows_getD_low htk).2.1 i hi]
    have hR2 : (x t :: stairRows (4 * k ^ 2) k x' t).getD (i + 1 + 1) 0 =
        if i + 1 < k then 4 * k ^ 2 + (i + 1) * (k + 1) + t else x' t := by
      by_cases hik : i + 1 < k
      · rw [ite_t hik, (rows_getD_low htk).2.1 (i + 1) hik]
      · rw [ite_f hik, show i + 1 + 1 = k + 1 by omega, (rows_getD_low htk).2.2]
    rw [hR2, succ_mul_succ]
    rw [mem_cgQ_low (by omega) hsk] at hv
    rcases hv with ⟨h1, h2, h3⟩ | ⟨j, hj, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨j, hj, hj', h1, h2, h3⟩ | ⟨j, hj, hj', h1, h2, h3⟩ <;>
      refine ⟨fun hst => ?_, fun hst => ?_⟩ <;>
      (try have := hx'o hst) <;> (try have := hx'o' hst) <;> (try split_ifs) <;>
      first
      | omega
      | (have f1 := idx_facts i k; omega)
      | (have f1 := idx_facts i k; have f2 := idx_facts j k; have f3 := pair_fact k i j; omega)

/-- Line 9833: "In the later phases, the staircases `Q_s` with `s > k` do not jump and lie on their terminal
rows, below every destination of these phases." Read off the definitions (the single jump of `Q_s`,
`s > k`, is at the column `2k+1-s ≤ k`), with `x'_t < x'_s` for `t < s` and `c_i + t < x'_s`
(`lem_close_grid.step_params`). -/
theorem lem_close_grid.step_later_phases (hpar : Paper.Statements.lem_close_grid.step_params) : Paper.Statements.lem_close_grid.step_later_phases := by
  intro k hk K hK π x x' incr hmr s hs1 hs2
  obtain ⟨-, hck, -, -⟩ := hpar k hk K hK
  simp only [cgC] at hck
  have hkk := kk_fact k
  obtain ⟨hxm, hx'm, h2q, hxs, -⟩ := hmr
  have hsk : ¬ s ≤ k := by omega
  obtain ⟨-, -, hx's1, -⟩ := hxs s (Finset.mem_Icc.2 ⟨by omega, hs2⟩)
  refine ⟨fun j hj => ?_, by simp [stairRows, hsk], fun v hv hv2 => ?_, fun t ht i hi => ?_⟩
  · rw [(rows_jumps_high (q := 0) (x := x) (x' := x') (by omega : k < s)).2] at hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    omega
  · rw [mem_cgQ_high (by omega) (by omega)] at hv
    simp only [cgY] at hv2
    rcases hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega
  · simp only [Finset.mem_Icc] at ht
    have hx'ts : x' t < x' s := hx'm (by simp; omega) (by simp; omega) (by omega)
    by_cases hik : i + 1 < k
    · rw [(rows_getD_low ht.2).2.1 (i + 1) hik]
      have f1 := idx_facts (i + 1) k
      omega
    · rw [show i + 2 = k + 1 by omega, (rows_getD_low ht.2).2.2]; exact hx'ts

/-- Line 9842: "The odd paths use distinct columns and the row ranges `[c_i+1, c_i+k]`, which contain none
of the rows `c_1, …, c_k` of the even paths." Read off the definitions of `y_i`, `c_i` and `P_j`. -/
theorem lem_close_grid.step_P_rows : Paper.Statements.lem_close_grid.step_P_rows := by
  intro k hk
  have hmul : ∀ a b : ℕ, a * (k + 1) = b * (k + 1) → a = b := fun a b h =>
    Nat.eq_of_mul_eq_mul_right (by omega) h
  refine ⟨fun i hi i' hi' hne h => ?_, fun i hi v hv => ?_, fun i hi v hv => ?_, fun i hi i' hi' h => ?_⟩
  · simp only [cgY] at h
    exact hne (hmul i i' (by omega))
  · rw [mem_cgP_odd] at hv
    simp only [cgY, cgC]; omega
  · rw [mem_cgP_even] at hv
    simp only [cgC, succ_mul_succ]; omega
  · simp only [Finset.mem_Icc] at hi'
    simp only [cgC] at h
    rcases Nat.lt_or_ge i i' with hii | hii
    · have := Nat.mul_le_mul_right (k + 1) (show i + 1 ≤ i' by omega)
      rw [succ_mul_succ] at this; omega
    · have := Nat.mul_le_mul_right (k + 1) hii; omega

/-- Line 9849: "For `s > k`, the terminal row of `Q_s` is below every odd path, and `Q_s` crosses the row of
each even path at column `2k+1-s ≤ k < y_i+1`." Read off the definitions, with `c_i + k < c_k ≤ K - q < x'_s`
(`lem_close_grid.step_params`). -/
theorem lem_close_grid.step_high_staircases (hpar : Paper.Statements.lem_close_grid.step_params) :
    Paper.Statements.lem_close_grid.step_high_staircases := by
  intro k hk K hK π x x' incr hmr s hs1 hs2
  obtain ⟨-, hck, -, -⟩ := hpar k hk K hK
  simp only [cgC] at hck
  have hkk := kk_fact k
  obtain ⟨-, -, h2q, hxs, -⟩ := hmr
  obtain ⟨-, hxsq, hx's1, -⟩ := hxs s (Finset.mem_Icc.2 ⟨by omega, hs2⟩)
  refine ⟨fun i hi v hv => ?_, fun i hi v hv hrow => ?_, by omega, fun i hi => by simp only [cgY]; omega⟩
  · rw [mem_cgP_odd] at hv
    have f1 := idx_facts i k
    omega
  · rw [mem_cgQ_high (by omega) (by omega)] at hv
    simp only [cgC] at hrow
    have f1 := idx_facts (i + 1) k
    have e := succ_mul_succ i k
    rcases hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      first
      | omega
      | (have := Nat.mul_le_mul_right (k + 1) (show i + 1 ≤ k by omega); omega)

end Paper.Proofs
