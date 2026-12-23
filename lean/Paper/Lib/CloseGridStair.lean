import Paper.Lib.Stage3b2
import Paper.Lib.PrelimDigraphs
import Paper.Statements.PrelimDigraphs

/-!
# Helpers for the proofs of `Paper.Proofs.CloseGridStair` (`lem:close-grid`, lines 9809-9866)

* Membership in a staircase given by its rows and jump columns (`mem_stair_fun`), its decomposition into
  horizontal and vertical pieces (`mem_stair_pieces`), and membership in the
  staircases `Q_s` of the proof (`mem_cgQ_low`, `mem_cgQ_high`), read off the definitions `stair`,
  `cgQ`; membership in the paths `P_j` and the coordinates of the vertices `v_{s,j}` (`mem_cgP_odd`,
  `mem_cgP_even`, `cgV_odd`, `cgV_even`), read off the definitions `cgP`, `cgV`. Written without
  subtraction, for `omega`.
* The order of vertices along a list on which both coordinates are non-decreasing
  (`precedes_of_pairwise_le`; the monotonicity along a staircase is the claim
  `lem_close_grid.step_staircase_monotone`).
* General facts about cyclic lists and paths: the segments of a cycle between two of its vertices
  (`cseg`, `cseg_isPath`, `cseg_startsAt`, `cseg_endsAt`, `mem_innerVerts_cseg`), the inner vertices of a subpath
  (`mem_innerVerts_subpath`), in- and out-degrees in the subgraph formed by a cycle or a path
  (`IsCycle.inDeg_outDeg`, `listGraph_inDeg_outDeg`), and disjointness of the open intervals between
  consecutive values of a strictly increasing function (`cycInt_disjoint`, `int_disjoint`).
* The arcs of the cylindrical grid `G_k`, sorted into arcs of cycles and arcs of paths
  (`cylGrid_arc_cases`).

None of these facts is a claim of the paper. Those that use claims of Section 3.1 take them as
hypotheses: `cseg_isPath`, `cseg_startsAt`, `cseg_endsAt` (a segment `Z[u,v]` of a cycle is a path of
the cycle from `u` to `v`) and `mem_innerVerts_cseg` (which uses its ends) take
`sec_prelim_digraphs.cycle_segment`, applied through `cseg_eq_cycleSeg` (the index form `cseg` is the
notation `Z[u,v]`, a computation with list indices); `IsCycle.inDeg_outDeg` takes
`sec_prelim_digraphs.cycle_outdeg` (the out-degree) and `mem_innerVerts_subpath` takes
`sec_prelim_digraphs.subpath_wd`.
-/

namespace Paper.Lib.CloseGridStair

open Paper.Defs Paper.Lib.Stage3b2

/-- Membership in a staircase whose rows `ρ 0, …, ρ m` and jump columns `ι 0, …, ι (m-1)` are given by
functions. -/
theorem mem_stair_fun (K : ℕ) : ∀ (m : ℕ) (ρ ι : ℕ → ℕ) (c : ℕ) (v : ℕ × ℕ),
    v ∈ stair K (ρ 0) c ((List.range m).map (fun i => ρ (i + 1))) ((List.range m).map ι) ↔
    (v.1 = ρ 0 ∧ c ≤ v.2 ∧ v.2 ≤ (if m = 0 then K else ι 0)) ∨
    (∃ i < m, v.1 = ρ (i + 1) ∧ ι i + 1 ≤ v.2 ∧ v.2 ≤ (if i + 1 = m then K else ι (i + 1))) ∨
    (∃ i < m, v.2 = ι i ∧ ρ i < v.1 ∧ v.1 ≤ ρ (i + 1)) := by
  intro m
  induction m with
  | zero =>
    intro ρ ι c v
    simp [stair, mem_hPiece]
  | succ m ih =>
    intro ρ ι c v
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map]
    simp only [stair]
    have h := ih (fun i => ρ (i + 1)) (fun i => ι (i + 1)) (ι 0 + 1) v
    simp only [Function.comp_def] at h ⊢
    rw [List.mem_append, List.mem_append, mem_hPiece, mem_vPiece, h]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, add_left_inj]
    constructor
    · rintro (((h1 | h1) | (h1 | ⟨i, hi, h1⟩ | ⟨i, hi, h1⟩)))
      · exact Or.inl h1
      · exact Or.inr (Or.inr ⟨0, by omega, h1⟩)
      · refine Or.inr (Or.inl ⟨0, by omega, h1.1, h1.2.1, ?_⟩)
        have := h1.2.2; split_ifs at this ⊢ <;> omega
      · refine Or.inr (Or.inl ⟨i + 1, by omega, h1.1, h1.2.1, ?_⟩)
        have := h1.2.2; split_ifs at this ⊢ <;> omega
      · exact Or.inr (Or.inr ⟨i + 1, by omega, h1⟩)
    · rintro (h1 | ⟨i, hi, h1⟩ | ⟨i, hi, h1⟩)
      · exact Or.inl (Or.inl h1)
      · rcases i with _ | i
        · refine Or.inr (Or.inl ⟨h1.1, h1.2.1, ?_⟩)
          have := h1.2.2; split_ifs at this ⊢ <;> omega
        · refine Or.inr (Or.inr (Or.inl ⟨i, by omega, h1.1, h1.2.1, ?_⟩))
          have := h1.2.2; split_ifs at this ⊢ <;> omega
      · rcases i with _ | i
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr (Or.inr ⟨i, by omega, h1⟩))


theorem ite_t {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) : (if p then a else b) = a := by
  simp [h]

theorem ite_f {α : Type} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) : (if p then a else b) = b := by
  simp [h]

theorem succ_mul_succ (i k : ℕ) : (i + 1) * (k + 1) = i * (k + 1) + (k + 1) := by ring

/-- Membership in the staircase `Q_s` for `1 ≤ s ≤ k`: its first row, its rows `c_i + s` (`i < k`), its
last row, its first jump and its later jumps (of the last phase or not). Written without subtraction. -/
theorem mem_cgQ_low {K q k : ℕ} {x x' : ℕ → ℕ} {s : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (v : ℕ × ℕ) :
    v ∈ cgQ K q k x x' s ↔
      (v.1 = x s ∧ 1 ≤ v.2 ∧ v.2 + s ≤ 2 * k + 1) ∨
      (∃ i < k, v.1 = q + i * (k + 1) + s ∧ 2 * k + 2 + i * (k + 1) ≤ v.2 + s ∧
        v.2 + s ≤ 2 * k + 1 + i * (k + 1) + (k + 1)) ∨
      (v.1 = x' s ∧ 2 * k + 2 + k * (k + 1) ≤ v.2 + s ∧ v.2 ≤ K) ∨
      (v.2 + s = 2 * k + 1 ∧ x s < v.1 ∧ v.1 ≤ q + s) ∨
      (∃ i < k, i + 1 < k ∧ v.2 + s = 2 * k + 1 + i * (k + 1) + (k + 1) ∧ q + i * (k + 1) + s < v.1 ∧
        v.1 ≤ q + i * (k + 1) + (k + 1) + s) ∨
      (∃ i < k, i + 1 = k ∧ v.2 + s = 2 * k + 1 + i * (k + 1) + (k + 1) ∧ q + i * (k + 1) + s < v.1 ∧
        v.1 ≤ x' s) := by
  set ρ : ℕ → ℕ := fun i => if i = 0 then x s else if i ≤ k then q + (i - 1) * (k + 1) + s else x' s
    with hρ
  set ι : ℕ → ℕ := fun i => 2 * k + 1 + i * (k + 1) - s with hι
  have hrows : stairRows q k x' s = (List.range (k + 1)).map (fun i => ρ (i + 1)) := by
    rw [stairRows, ite_t hs, List.range_succ, List.map_append]
    congr 1
    · refine List.map_congr_left (fun i hi => ?_)
      rw [List.mem_range] at hi
      simp only [hρ, cgC]
      rw [ite_f (by omega), ite_t (by omega)]
      simp
    · simp [hρ]
  have hjumps : stairJumps k s = (List.range (k + 1)).map ι := by
    rw [stairJumps, ite_t hs, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp [hι]
    · refine List.map_congr_left (fun i _ => ?_)
      simp only [Function.comp_apply, hι, cgY, succ_mul_succ]
      omega
  have e0 : ρ 0 = x s := by simp [hρ]
  have hQ : cgQ K q k x x' s =
      stair K (ρ 0) 1 ((List.range (k + 1)).map (fun i => ρ (i + 1))) ((List.range (k + 1)).map ι) := by
    rw [cgQ, hrows, hjumps, e0]
  rw [hQ, mem_stair_fun]
  have eS : ∀ i, i < k → ρ (i + 1) = q + i * (k + 1) + s := by
    intro i hi; simp only [hρ]; rw [ite_f (by omega), ite_t (by omega)]; simp
  have eK : ρ (k + 1) = x' s := by simp only [hρ]; rw [ite_f (by omega), ite_f (by omega)]
  have eι : ∀ i, ι i + s = 2 * k + 1 + i * (k + 1) := by
    intro i; simp only [hι]; exact Nat.sub_add_cancel (by omega)
  have eι0 : ι 0 + s = 2 * k + 1 := by simpa using eι 0
  have eι1 : ∀ i, ι (i + 1) + s = 2 * k + 1 + i * (k + 1) + (k + 1) := by
    intro i; rw [eι, succ_mul_succ]; omega
  clear_value ι
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨i, hi, h1, h2, h3⟩ | ⟨i, hi, h1, h2, h3⟩)
    · rw [e0] at h1; rw [ite_f (by omega)] at h3
      exact Or.inl ⟨h1, h2, by omega⟩
    · have := eι i
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [eS i hi] at h1; rw [ite_f (by omega)] at h3
        have := eι1 i
        exact Or.inr (Or.inl ⟨i, hi, h1, by omega, by omega⟩)
      · rw [eK] at h1; rw [ite_t rfl] at h3
        exact Or.inr (Or.inr (Or.inl ⟨h1, by omega, h3⟩))
    · rcases i with _ | i
      · rw [e0] at h2; rw [eS 0 (by omega)] at h3
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h2, by simpa using h3⟩)))
      · have := eι1 i
        rw [eS i (by omega)] at h2
        by_cases hik : i + 1 < k
        · rw [eS (i + 1) hik, succ_mul_succ] at h3
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, by omega, hik, by omega, h2, by omega⟩))))
        · have hik' : i + 1 = k := by omega
          rw [hik', eK] at h3
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, by omega, hik', by omega, h2, h3⟩))))
  · rintro (⟨h1, h2, h3⟩ | ⟨i, hi, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨i, hi, hik, h1, h2, h3⟩ | ⟨i, hi, hik, h1, h2, h3⟩)
    · refine Or.inl ⟨by rw [e0]; exact h1, h2, ?_⟩
      rw [ite_f (by omega)]; omega
    · have := eι i; have := eι1 i
      refine Or.inr (Or.inl ⟨i, by omega, by rw [eS i hi]; exact h1, by omega, ?_⟩)
      rw [ite_f (by omega)]; omega
    · have := eι k
      refine Or.inr (Or.inl ⟨k, by omega, by rw [eK]; exact h1, by omega, by rw [ite_t rfl]; exact h3⟩)
    · refine Or.inr (Or.inr ⟨0, by omega, by omega, by rw [e0]; exact h2, ?_⟩)
      rw [eS 0 (by omega)]; simpa using h3
    · have := eι1 i
      refine Or.inr (Or.inr ⟨i + 1, by omega, by omega, by rw [eS i hi]; exact h2, ?_⟩)
      rw [eS (i + 1) hik, succ_mul_succ]; omega
    · have := eι1 i
      refine Or.inr (Or.inr ⟨i + 1, by omega, by omega, by rw [eS i hi]; exact h2, ?_⟩)
      rw [hik, eK]; exact h3

/-- Membership in the staircase `Q_s` for `k < s ≤ 2k + 1`: its first row, its single jump and its last
row. Written without subtraction. -/
theorem mem_cgQ_high {K q k : ℕ} {x x' : ℕ → ℕ} {s : ℕ} (hs : k < s) (hs2 : s ≤ 2 * k + 1)
    (v : ℕ × ℕ) :
    v ∈ cgQ K q k x x' s ↔
      (v.1 = x s ∧ 1 ≤ v.2 ∧ v.2 + s ≤ 2 * k + 1) ∨ (v.2 + s = 2 * k + 1 ∧ x s < v.1 ∧ v.1 ≤ x' s) ∨
      (v.1 = x' s ∧ 2 * k + 2 ≤ v.2 + s ∧ v.2 ≤ K) := by
  have hsk : ¬ s ≤ k := by omega
  simp only [cgQ, stairRows, stairJumps, hsk, ite_false, stair, List.mem_append, mem_hPiece, mem_vPiece]
  omega

/-- A staircase consists of its horizontal pieces and its vertical pieces (read off the definition `stair`):
the `m`-th horizontal piece (`m ≤ |jumps|`) is the row `(r :: rows)[m]` from the column `c` (`m = 0`) or
`jumps[m-1] + 1` to the column `jumps[m]` (or `K` for the last piece), and the `m`-th vertical piece
(`m < |jumps|`) is the column `jumps[m]` below the row `(r :: rows)[m]` down to the row
`(r :: rows)[m+1]`. -/
theorem mem_stair_pieces (K : ℕ) : ∀ (rows jumps : List ℕ) (r c : ℕ) (v : ℕ × ℕ),
    rows.length = jumps.length →
    (v ∈ stair K r c rows jumps ↔
      (∃ m ≤ jumps.length, v ∈ hPiece ((r :: rows).getD m 0)
        (if m = 0 then c else jumps.getD (m - 1) 0 + 1)
        (if m = jumps.length then K else jumps.getD m 0)) ∨
      (∃ m < jumps.length,
        v ∈ vPiece (jumps.getD m 0) ((r :: rows).getD m 0) ((r :: rows).getD (m + 1) 0))) := by
  intro rows
  induction rows with
  | nil =>
    intro jumps r c v hl
    rcases jumps with _ | ⟨j, js⟩
    · simp only [stair, List.length_nil, Nat.le_zero, Nat.not_lt_zero, false_and, exists_false,
        or_false]
      constructor
      · intro hv; exact ⟨0, rfl, by simpa using hv⟩
      · rintro ⟨m, rfl, hv⟩; simpa using hv
    · simp at hl
  | cons r' rs ih =>
    intro jumps r c v hl
    rcases jumps with _ | ⟨j, js⟩
    · simp at hl
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [stair, List.mem_append, ih js r' (j + 1) v hl, List.length_cons]
      constructor
      · rintro ((h | h) | ⟨m, hm, h⟩ | ⟨m, hm, h⟩)
        · exact Or.inl ⟨0, by omega, by simpa using h⟩
        · exact Or.inr ⟨0, by omega, by simpa using h⟩
        · refine Or.inl ⟨m + 1, by omega, ?_⟩
          rcases m with _ | m
          · simpa [eq_comm (a := 0), List.length_eq_zero_iff] using h
          · simpa using h
        · exact Or.inr ⟨m + 1, by omega, by simpa using h⟩
      · rintro (⟨m, hm, h⟩ | ⟨m, hm, h⟩)
        · rcases m with _ | m
          · exact Or.inl (Or.inl (by simpa using h))
          · refine Or.inr (Or.inl ⟨m, by omega, ?_⟩)
            rcases m with _ | m
            · simpa [eq_comm (a := 0), List.length_eq_zero_iff] using h
            · simpa using h
        · rcases m with _ | m
          · exact Or.inl (Or.inr (by simpa using h))
          · exact Or.inr (Or.inr ⟨m, by omega, by simpa using h⟩)

/-- The number of jumps of `Q_s` (read off `stairJumps`). -/
theorem stairJumps_length (k s : ℕ) :
    (stairJumps k s).length = if s ≤ k then k + 1 else 1 := by
  unfold stairJumps; split_ifs <;> simp

/-- `Q_s` has as many later rows as jumps (read off `stairRows`, `stairJumps`). -/
theorem stairRows_length (q k : ℕ) (x' : ℕ → ℕ) (s : ℕ) :
    (stairRows q k x' s).length = (stairJumps k s).length := by
  unfold stairRows stairJumps; split_ifs <;> simp

/-- An entry of a list read with `getD` at an index in range is a member of the list. -/
theorem getD_mem_of_lt {l : List ℕ} {m : ℕ} (h : m < l.length) : l.getD m 0 ∈ l := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

/-! ### Arithmetic of the multiples `i (k+1)` -/

theorem idx_fact {i k : ℕ} (hi : i < k) : i * (k + 1) + (k + 1) ≤ k * (k + 1) := by
  have := Nat.mul_le_mul_right (k + 1) (show i + 1 ≤ k by omega)
  rwa [succ_mul_succ] at this

theorem idx_facts (i k : ℕ) :
    (i < k → i * (k + 1) + (k + 1) ≤ k * (k + 1)) ∧ (i + 1 < k → i * (k + 1) + 2 * (k + 1) ≤ k * (k + 1)) := by
  refine ⟨idx_fact, fun h => ?_⟩
  have := Nat.mul_le_mul_right (k + 1) (show i + 2 ≤ k by omega)
  have e : (i + 2) * (k + 1) = i * (k + 1) + 2 * (k + 1) := by ring
  omega

theorem pair_fact (k i j : ℕ) :
    (i = j → i * (k + 1) = j * (k + 1)) ∧ (i + 1 = j → j * (k + 1) = i * (k + 1) + (k + 1)) ∧
    (i + 2 ≤ j → i * (k + 1) + 2 * (k + 1) ≤ j * (k + 1)) ∧
    (j + 1 = i → i * (k + 1) = j * (k + 1) + (k + 1)) ∧
    (j + 2 ≤ i → j * (k + 1) + 2 * (k + 1) ≤ i * (k + 1)) := by
  refine ⟨fun h => by rw [h], fun h => by rw [← h, succ_mul_succ], fun h => ?_, fun h => by
    rw [← h, succ_mul_succ], fun h => ?_⟩
  · have := Nat.mul_le_mul_right (k + 1) h
    have e : (i + 2) * (k + 1) = i * (k + 1) + 2 * (k + 1) := by ring
    omega
  · have := Nat.mul_le_mul_right (k + 1) h
    have e : (j + 2) * (k + 1) = j * (k + 1) + 2 * (k + 1) := by ring
    omega

theorem kk_fact (k : ℕ) : k * (k + 1) = k ^ 2 + k := by ring


/-! ### The crossing paths `P_j` and their common vertices -/

theorem mem_cgP_odd {q k i : ℕ} (v : ℕ × ℕ) :
    v ∈ cgP q k (2 * i + 1) ↔
      v.2 = 2 * k + 1 + i * (k + 1) ∧ q + i * (k + 1) + 1 ≤ v.1 ∧ v.1 ≤ q + i * (k + 1) + k := by
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  rw [cgP, ite_t h1, h2]
  simp only [cgC, cgY, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨r, hr, rfl⟩; simp only [true_and]; omega
  · rintro ⟨e1, e2, e3⟩; exact ⟨v.1, by omega, Prod.ext rfl (by simp only; omega)⟩

theorem mem_cgP_even {q k i : ℕ} (v : ℕ × ℕ) :
    v ∈ cgP q k (2 * i + 2) ↔
      v.1 = q + i * (k + 1) + (k + 1) ∧ 2 * k + 2 + i * (k + 1) ≤ v.2 ∧
        v.2 ≤ 2 * k + 1 + i * (k + 1) + k := by
  have h1 : (2 * i + 2) % 2 = 0 := by omega
  have h2 : (2 * i + 2) / 2 = i + 1 := by omega
  rw [cgP, ite_f (by omega), h2]
  simp only [cgC, cgY, List.mem_map, List.mem_range'_1, Nat.add_sub_cancel, succ_mul_succ]
  constructor
  · rintro ⟨r, hr, rfl⟩; simp only; omega
  · rintro ⟨e1, e2, e3⟩; exact ⟨v.2, by omega, Prod.ext (by simp only; omega) rfl⟩

theorem cgV_odd (q k s i : ℕ) : cgV q k s (2 * i + 1) = (q + i * (k + 1) + s, 2 * k + 1 + i * (k + 1)) := by
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  rw [cgV, ite_t h1, h2]; simp only [cgC, cgY]

theorem cgV_even {q k s : ℕ} (i : ℕ) (hs : s ≤ k + 1) :
    (cgV q k s (2 * i + 2)).1 = q + i * (k + 1) + (k + 1) ∧
      (cgV q k s (2 * i + 2)).2 + s = 2 * k + 1 + i * (k + 1) + (k + 1) := by
  have h1 : (2 * i + 2) % 2 = 0 := by omega
  have h2 : (2 * i + 2) / 2 = i + 1 := by omega
  rw [cgV, ite_f (by omega), h2]; simp only [cgC, cgY, Nat.add_sub_cancel, succ_mul_succ]
  omega

/-- An index `j ∈ [2k]` is `2i + 1` or `2i + 2` with `i < k`. -/
theorem odd_or_even_idx {k j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2 * k) :
    ∃ i < k, j = 2 * i + 1 ∨ j = 2 * i + 2 :=
  ⟨(j - 1) / 2, by omega, by omega⟩


/-! ### Monotonicity along a staircase -/

/-- In a list along which both coordinates are non-decreasing, a vertex precedes every other vertex
that is coordinatewise at least as large. -/
theorem precedes_of_pairwise_le {L : List (ℕ × ℕ)}
    (hL : L.Pairwise (fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2)) {u w : ℕ × ℕ} (hu : u ∈ L) (hw : w ∈ L)
    (hne : u ≠ w) (hle : u.1 ≤ w.1 ∧ u.2 ≤ w.2) : Precedes L u w := by
  rcases Paper.Lib.precedes_or_precedes hu hw hne with h | h
  · exact h
  · exfalso
    obtain ⟨-, i, j, hij, hi, hj⟩ := h
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
    have := List.pairwise_iff_getElem.1 hL i j hi' hj' hij
    exact hne (Prod.ext (by omega) (by omega))


section CycleSeg

variable {V : Type}

/-- The segment of a cyclic list `L` from the entry `a` to the entry `b`, going forward and
wrapping around the end of the list when `b < a`. -/
def cseg (L : List V) (a b : ℕ) : List V :=
  if a ≤ b then (L.drop a).take (b + 1 - a) else L.drop a ++ L.take (b + 1)

/-- The open cyclic interval of indices strictly between `a` and `b` (wrapping around when
`b < a`). -/
def CycInt (a b n : ℕ) : Prop := if a ≤ b then a < n ∧ n < b else a < n ∨ n < b

theorem cseg_ne_nil {L : List V} {a b : ℕ} (ha : a < L.length) : cseg L a b ≠ [] := by
  unfold cseg
  split_ifs with h
  · intro h0
    have := congrArg List.length h0
    simp at this; omega
  · intro h0
    have := congrArg List.length h0
    simp at this; omega

theorem cseg_nodup {L : List V} (hL : L.Nodup) {a b : ℕ} (ha : a < L.length) :
    (cseg L a b).Nodup := by
  unfold cseg
  split_ifs with h
  · exact hL.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))
  · have hrot : (L.drop a ++ L.take a).Nodup := by
      rw [← List.rotate_eq_drop_append_take (by omega)]; exact (List.nodup_rotate).2 hL
    exact hrot.sublist (List.Sublist.append_left (List.take_sublist_take_left (by omega)) _)

/-- A cyclic list of a cycle, followed by itself, is a walk of the cycle. -/
theorem isWalk_cycleGraph_append_self [DecidableEq V] {D : Digraph V} {L : List V} (hL : IsCycle D L) :
    IsWalk (cycleGraph L) (L ++ L) := by
  have hW : IsWalk (cycleGraph L) L := by
    refine Paper.Lib.IsWalk.mono ?_ (Paper.Lib.IsWalk.isWalk_listGraph hL.2.1.1)
    exact Paper.Lib.listGraph_isSubgraph_of_infix (List.prefix_append _ _).isInfix
  obtain ⟨-, -, a, b, ha, hb, -⟩ := id hL
  exact Paper.Lib.IsWalk.append hW hW ha hb
    ((Paper.Lib.IsCycle.mem_cycleGraph_arcs hL).2 (Or.inr ⟨ha, hb⟩))

/-- The index form `cseg` of a segment of a cyclic list agrees with the notation `Z[u,v]` of Section 3.1
(`cycleSeg`, rotate to start at `u` and cut after `v`). -/
theorem cseg_eq_cycleSeg [DecidableEq V] {L : List V} (hL : L.Nodup) {a b : ℕ} (ha : a < L.length)
    (hb : b < L.length) : cseg L a b = cycleSeg L L[a] L[b] := by
  unfold cycleSeg
  rw [List.Nodup.idxOf_getElem hL a ha]
  have hrot : L.rotate a = L.drop a ++ L.take a := List.rotate_eq_drop_append_take ha.le
  have hRn : (L.rotate a).Nodup := List.nodup_rotate.2 hL
  have hlt : (b + L.length - a) % L.length < (L.rotate a).length := by
    rw [List.length_rotate]; exact Nat.mod_lt _ (by omega)
  have hval : (L.rotate a)[(b + L.length - a) % L.length] = L[b] := by
    rw [List.getElem_rotate]
    congr 1
    rw [Nat.mod_add_mod, show b + L.length - a + a = b + L.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hb]
  have hidx : (L.rotate a).idxOf L[b] = (b + L.length - a) % L.length := by
    rw [← hval, List.Nodup.idxOf_getElem hRn]
  rw [hidx, hrot]
  unfold cseg
  split_ifs with h
  · have e : (b + L.length - a) % L.length = b - a := by
      rw [show b + L.length - a = (b - a) + L.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [e, List.take_append_of_le_length (by simp; omega)]
    congr 1; omega
  · have e : (b + L.length - a) % L.length = (L.length - a) + b := by
      rw [Nat.mod_eq_of_lt (show b + L.length - a < L.length by omega)]; omega
    rw [e, show L.length - a + b + 1 = (L.drop a).length + (b + 1) by simp; omega,
      List.take_length_add_append, List.take_take]
    congr 2; omega

/-- A segment of a cycle is a path of the subgraph formed by the cycle. (Takes the claim
`sec_prelim_digraphs.cycle_segment`, of which it is the first conjunct, via `cseg_eq_cycleSeg`.) -/
theorem cseg_isPath [DecidableEq V] (hC : Paper.Statements.sec_prelim_digraphs.cycle_segment)
    {D : Digraph V} {L : List V} (hL : IsCycle D L) {a b : ℕ}
    (ha : a < L.length) (hb : b < L.length) : IsPath (cycleGraph L) (cseg L a b) := by
  rw [cseg_eq_cycleSeg hL.2.1.2 ha hb]
  exact (hC V D L hL L[a] (List.getElem_mem ha) L[b] (List.getElem_mem hb)).1

/-- A segment of a cycle starts at its first entry. (Takes the claim
`sec_prelim_digraphs.cycle_segment`, of which it is the second conjunct, via `cseg_eq_cycleSeg`.) -/
theorem cseg_startsAt [DecidableEq V] (hC : Paper.Statements.sec_prelim_digraphs.cycle_segment)
    {D : Digraph V} {L : List V} (hL : IsCycle D L) {a b : ℕ}
    (ha : a < L.length) (hb : b < L.length) : StartsAt (cseg L a b) L[a] := by
  rw [cseg_eq_cycleSeg hL.2.1.2 ha hb]
  exact (hC V D L hL L[a] (List.getElem_mem ha) L[b] (List.getElem_mem hb)).2.1

/-- A segment of a cycle ends at its last entry. (Takes the claim
`sec_prelim_digraphs.cycle_segment`, of which it is the third conjunct, via `cseg_eq_cycleSeg`.) -/
theorem cseg_endsAt [DecidableEq V] (hC : Paper.Statements.sec_prelim_digraphs.cycle_segment)
    {D : Digraph V} {L : List V} (hL : IsCycle D L) {a b : ℕ}
    (ha : a < L.length) (hb : b < L.length) : EndsAt (cseg L a b) L[b] := by
  rw [cseg_eq_cycleSeg hL.2.1.2 ha hb]
  exact (hC V D L hL L[a] (List.getElem_mem ha) L[b] (List.getElem_mem hb)).2.2.1

/-- The inner vertices of a segment of a cycle are the entries at the indices of the open cyclic
interval. (Uses the ends of the segment, `cseg_startsAt` and `cseg_endsAt`, and therefore takes the
claim `sec_prelim_digraphs.cycle_segment`.) -/
theorem mem_innerVerts_cseg [DecidableEq V] (hC : Paper.Statements.sec_prelim_digraphs.cycle_segment)
    {D : Digraph V} {L : List V} (hLc : IsCycle D L) {a b : ℕ} (ha : a < L.length)
    (hb : b < L.length) {v : V} (hv : v ∈ innerVerts (cseg L a b)) :
    ∃ n, ∃ hn : n < L.length, L[n] = v ∧ CycInt a b n := by
  have hL : L.Nodup := hLc.2.1.2
  rw [Paper.Lib.mem_innerVerts_iff (cseg_nodup hL ha)] at hv
  obtain ⟨hv, hst, hen⟩ := hv
  have hst' : v ≠ L[a] := fun h => hst (h ▸ cseg_startsAt hC hLc ha hb)
  have hen' : v ≠ L[b] := fun h => hen (h ▸ cseg_endsAt hC hLc ha hb)
  unfold cseg at hv
  unfold CycInt
  split_ifs at hv ⊢ with h
  · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hv
    simp only [List.length_take, List.length_drop] at ht
    refine ⟨a + t, by omega, by simp, ?_⟩
    have e : (List.take (b + 1 - a) (List.drop a L))[t] = L[a + t] := by simp
    constructor
    · by_contra hc
      exact hst' (by rw [e]; congr 1; omega)
    · by_contra hc
      exact hen' (by rw [e]; congr 1; omega)
  · rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hv
      simp only [List.length_drop] at ht
      refine ⟨a + t, by omega, by simp, Or.inl ?_⟩
      by_contra hc
      exact hst' (by simp only [List.getElem_drop]; congr 1; omega)
    · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hv
      simp only [List.length_take] at ht
      refine ⟨t, by omega, by simp, Or.inr ?_⟩
      by_contra hc
      exact hen' (by simp only [List.getElem_take]; congr 1; omega)

end CycleSeg

/-! ### Open cyclic intervals between the values of a strictly increasing function -/

section CycIntArith

/-- The next index on a cycle of length `m`: `j + 1`, and `1` after `m`. -/
def nxt (m j : ℕ) : ℕ := if j < m then j + 1 else 1

theorem cycInt_disjoint {m : ℕ} {p : ℕ → ℕ}
    (hp : ∀ a b, 1 ≤ a → a < b → b ≤ m → p a < p b) {j j' : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ m)
    (hj1' : 1 ≤ j') (hj' : j' ≤ m) (hne : j ≠ j') {n : ℕ} (h1 : CycInt (p j) (p (nxt m j)) n)
    (h2 : CycInt (p j') (p (nxt m j')) n) : False := by
  have hp' : ∀ a b, 1 ≤ a → a ≤ b → b ≤ m → p a ≤ p b := by
    intro a b ha hab hb
    rcases Nat.lt_or_eq_of_le hab with h | rfl
    · exact le_of_lt (hp a b ha h hb)
    · exact le_rfl
  have key : ∀ j j', 1 ≤ j → j < j' → j' ≤ m → CycInt (p j) (p (nxt m j)) n →
      CycInt (p j') (p (nxt m j')) n → False := by
    intro j j' hj1 hjj' hj' h1 h2
    have hjm : j < m := by omega
    simp only [nxt, hjm, ite_true, CycInt] at h1
    have hlt := hp j (j + 1) hj1 (by omega) (by omega)
    rw [ite_t (le_of_lt hlt)] at h1
    have hA := hp' (j + 1) j' (by omega) (by omega) hj'
    have hB := hp' 1 j le_rfl hj1 (by omega)
    by_cases hj'm : j' < m
    · simp only [nxt, hj'm, ite_true, CycInt] at h2
      have hlt' := hp j' (j' + 1) (by omega) (by omega) (by omega)
      rw [ite_t (le_of_lt hlt')] at h2
      omega
    · have hj'e : j' = m := by omega
      subst hj'e
      simp only [nxt, lt_irrefl, ite_false, CycInt] at h2
      have hC := hp' (j + 1) j' (by omega) (by omega) le_rfl
      have hlt' := hp 1 j' le_rfl (by omega) le_rfl
      rw [ite_f (by omega)] at h2
      omega
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key j j' hj1 h hj' h1 h2
  · exact key j' j hj1' h hj h2 h1

theorem not_cycInt {m : ℕ} {p : ℕ → ℕ}
    (hp : ∀ a b, 1 ≤ a → a < b → b ≤ m → p a < p b) {j j'' : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ m)
    (hj1'' : 1 ≤ j'') (hj'' : j'' ≤ m) : ¬ CycInt (p j) (p (nxt m j)) (p j'') := by
  have hp' : ∀ a b, 1 ≤ a → a ≤ b → b ≤ m → p a ≤ p b := by
    intro a b ha hab hb
    rcases Nat.lt_or_eq_of_le hab with h | rfl
    · exact le_of_lt (hp a b ha h hb)
    · exact le_rfl
  intro h
  by_cases hjm : j < m
  · simp only [nxt, hjm, ite_true, CycInt] at h
    have hlt := hp j (j + 1) hj1 (by omega) (by omega)
    rw [ite_t (le_of_lt hlt)] at h
    by_cases hjj : j'' ≤ j
    · have := hp' j'' j hj1'' hjj hj; omega
    · have := hp' (j + 1) j'' (by omega) (by omega) hj''; omega
  · have hje : j = m := by omega
    subst hje
    simp only [nxt, lt_irrefl, ite_false, CycInt] at h
    have h1 := hp' 1 j'' le_rfl hj1'' hj''
    have h2 := hp' j'' j hj1'' hj'' le_rfl
    split_ifs at h <;> omega

end CycIntArith

/-! ### Degrees in the subgraph formed by a cycle -/

section CycleDeg

variable {V : Type}

theorem map_snd_listArcs (l : List V) : (listArcs l).map Prod.snd = l.tail := by
  unfold listArcs
  exact List.map_snd_zip (by simp)

/-- If the values of `f` along a list are distinct and include `v`, exactly one entry has value `v`. -/
theorem card_filter_eq_one [DecidableEq V] {LA : List (V × V)} (f : V × V → V) (hf : (LA.map f).Nodup)
    {v : V} (hvf : v ∈ LA.map f) : ((LA.toFinset).filter (fun e => f e = v)).card = 1 := by
  obtain ⟨e, he, hev⟩ := List.mem_map.1 hvf
  rw [Finset.card_eq_one]
  refine ⟨e, ?_⟩
  ext e'
  simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨he', hfe'⟩
    exact List.inj_on_of_nodup_map hf he' he (hfe'.trans hev.symm)
  · rintro rfl; exact ⟨he, hev⟩

/-- In the subgraph formed by a cycle, every vertex of the cycle has in-degree and out-degree one.
(The out-degree is the claim `sec_prelim_digraphs.cycle_outdeg`, taken as a hypothesis; the in-degree
is computed here.) -/
theorem IsCycle.inDeg_outDeg [DecidableEq V] (hout : Paper.Statements.sec_prelim_digraphs.cycle_outdeg)
    {D : Digraph V} {C : List V} (hC : IsCycle D C) {v : V} (hv : v ∈ C) :
    (cycleGraph C).inDeg v = 1 ∧ (cycleGraph C).outDeg v = 1 := by
  refine ⟨?_, hout V D C hC v hv⟩
  set LA := listArcs (C ++ C.take 1) with hLA
  have harcs : (cycleGraph C).arcs = LA.toFinset := Paper.Lib.PrelimDigraphs.IsCycle.cycleGraph_arcs hC
  have hfst : LA.map Prod.fst = C := Paper.Lib.PrelimDigraphs.IsCycle.map_fst_listArcs hC
  obtain ⟨b, hb, htake⟩ := Paper.Lib.PrelimDigraphs.IsCycle.take_one hC
  obtain ⟨c, C', rfl⟩ := List.exists_cons_of_ne_nil hC.2.1.1.1
  simp only [List.head?_cons, Option.some.injEq] at hb
  subst hb
  have hnd : (c :: C').Nodup := hC.2.1.2
  have hsnd : LA.map Prod.snd = C' ++ [c] := by
    rw [hLA, map_snd_listArcs, htake]; rfl
  have hnd2 : (C' ++ [c]).Nodup := by
    rw [List.nodup_cons] at hnd
    rw [List.nodup_append]
    exact ⟨hnd.2, List.nodup_singleton c, by
      intro a ha b' hb' hab; simp at hb'; subst hb'; subst hab; exact hnd.1 ha⟩
  unfold Digraph.inDeg
  rw [harcs]
  exact card_filter_eq_one Prod.snd (by rw [hsnd]; exact hnd2) (by rw [hsnd]; simpa [or_comm] using hv)

end CycleDeg

/-! ### Degrees in the subgraph formed by a path -/

section PathDeg

variable {V : Type} [DecidableEq V]

theorem listGraph_arcs_of_nodup {Q : List V} (hQ : Q.Nodup) :
    (listGraph Q).arcs = (listArcs Q).toFinset := by
  show ((listArcs Q).filter (fun e => decide (e.1 ≠ e.2))).toFinset = _
  congr 1
  rw [List.filter_eq_self]
  intro e he
  obtain ⟨i, hi, rfl⟩ := Paper.Lib.PrelimDigraphs.mem_listArcs_iff_getElem.1 he
  simp only [ne_eq, decide_eq_true_eq]
  intro h
  have := (List.Nodup.getElem_inj_iff hQ).1 h
  omega

/-- In the subgraph formed by a path, an inner vertex has in-degree and out-degree one. -/
theorem listGraph_inDeg_outDeg {Q : List V} (hQ : Q.Nodup) {v : V} (hv : v ∈ Q)
    (hs : ¬ StartsAt Q v) (he : ¬ EndsAt Q v) :
    (listGraph Q).inDeg v = 1 ∧ (listGraph Q).outDeg v = 1 := by
  have harcs := listGraph_arcs_of_nodup hQ
  refine ⟨?_, ?_⟩
  · unfold Digraph.inDeg
    rw [harcs]
    refine card_filter_eq_one Prod.snd (by rw [map_snd_listArcs]; exact hQ.sublist (List.tail_sublist _))
      ?_
    rw [map_snd_listArcs]
    obtain ⟨a, Q', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hv)
    rcases List.mem_cons.1 hv with rfl | h
    · exact absurd (by simp [StartsAt]) hs
    · exact h
  · unfold Digraph.outDeg
    rw [harcs]
    refine card_filter_eq_one Prod.fst
      (by rw [Paper.Lib.PrelimDigraphs.map_fst_listArcs]; exact hQ.sublist (List.dropLast_sublist _)) ?_
    rw [Paper.Lib.PrelimDigraphs.map_fst_listArcs]
    have hne : Q ≠ [] := List.ne_nil_of_mem hv
    have hQe := List.dropLast_append_getLast hne
    rw [← hQe] at hv
    rcases List.mem_append.1 hv with h | h
    · exact h
    · simp only [List.mem_singleton] at h
      exact absurd (by rw [h]; exact List.getLast?_eq_some_getLast hne) he

/-- The inner vertices of a subpath `Q[u,w]` (with `u` preceding `w`) lie strictly between `u` and `w`. -/
theorem mem_innerVerts_subpath (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {Q : List V}
    (hQ : Q.Nodup) {u w z : V} (hu : u ∈ Q)
    (huw : Precedes Q u w) (hz : z ∈ innerVerts (subpath Q u w)) :
    z ∈ Q ∧ Q.idxOf u < Q.idxOf z ∧ Q.idxOf z < Q.idxOf w := by
  have hnd : (subpath Q u w).Nodup := hQ.sublist (Paper.Lib.subpath_sublist Q u w)
  rw [Paper.Lib.mem_innerVerts_iff hnd] at hz
  obtain ⟨hz, hst, hen⟩ := hz
  rw [Paper.Lib.mem_subpath_iff_precedes hQ hu (Or.inr huw)] at hz
  rcases hz with rfl | rfl | ⟨h1, h2⟩
  · exact absurd (Paper.Lib.startsAt_subpath' hC hQ hu (Or.inr huw)) hst
  · exact absurd (Paper.Lib.endsAt_subpath' hC hQ hu (Or.inr huw)) hen
  · exact ⟨Paper.Lib.Precedes.mem_right h1, Paper.Lib.Precedes.idxOf_lt hQ h1,
      Paper.Lib.Precedes.idxOf_lt hQ h2⟩

/-- If every arc of `D` with head `v` lies in `H ⊆ D`, then `v` has the same in-degree in both. -/
theorem inDeg_eq_of_subgraph {D H : Digraph V} (hHD : H.IsSubgraph D) {v : V}
    (h : ∀ e ∈ D.arcs, e.2 = v → e ∈ H.arcs) : D.inDeg v = H.inDeg v := by
  unfold Digraph.inDeg
  congr 1
  ext e
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨he, hv⟩ => ⟨h e he hv, hv⟩, fun ⟨he, hv⟩ => ⟨hHD.2 he, hv⟩⟩

theorem outDeg_eq_of_subgraph {D H : Digraph V} (hHD : H.IsSubgraph D) {v : V}
    (h : ∀ e ∈ D.arcs, e.1 = v → e ∈ H.arcs) : D.outDeg v = H.outDeg v := by
  unfold Digraph.outDeg
  congr 1
  ext e
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨he, hv⟩ => ⟨h e he hv, hv⟩, fun ⟨he, hv⟩ => ⟨hHD.2 he, hv⟩⟩

end PathDeg

/-! ### Consecutive intervals between the values of a strictly increasing function -/

theorem int_disjoint {m : ℕ} {p : ℕ → ℕ} (hp : ∀ a b, 1 ≤ a → a < b → b ≤ m → p a < p b)
    {t t' n : ℕ} (ht1 : 1 ≤ t) (ht : t + 1 ≤ m) (ht1' : 1 ≤ t') (ht' : t' + 1 ≤ m) (hne : t ≠ t')
    (h1 : p t < n ∧ n < p (t + 1)) (h2 : p t' < n ∧ n < p (t' + 1)) : False := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : p (t + 1) ≤ p t' := by
      rcases Nat.lt_or_eq_of_le (show t + 1 ≤ t' by omega) with h' | h'
      · exact le_of_lt (hp _ _ (by omega) h' (by omega))
      · rw [h']
    omega
  · have : p (t' + 1) ≤ p t := by
      rcases Nat.lt_or_eq_of_le (show t' + 1 ≤ t by omega) with h' | h'
      · exact le_of_lt (hp _ _ (by omega) h' (by omega))
      · rw [h']
    omega

theorem not_int {m : ℕ} {p : ℕ → ℕ} (hp : ∀ a b, 1 ≤ a → a < b → b ≤ m → p a < p b)
    {t t'' : ℕ} (ht1 : 1 ≤ t) (ht : t + 1 ≤ m) (h1 : 1 ≤ t'') (h2 : t'' ≤ m) :
    ¬ (p t < p t'' ∧ p t'' < p (t + 1)) := by
  rintro ⟨ha, hb⟩
  by_cases h : t'' ≤ t
  · rcases Nat.lt_or_eq_of_le h with h' | h'
    · have := hp _ _ h1 h' (by omega); omega
    · rw [h'] at ha; omega
  · rcases Nat.lt_or_eq_of_le (show t + 1 ≤ t'' by omega) with h' | h'
    · have := hp _ _ (by omega) h' h2; omega
    · rw [h'] at hb; omega

/-! ### The arcs of the cylindrical grid -/

/-- The order of the common vertices along the path `P_j` of a cylindrical grid: the `t`-th vertex is
`v_{t,j}` for odd `j` and `v_{k+1-t,j}` for even `j`. -/
def sg (k j t : ℕ) : ℕ := if j % 2 = 1 then t else k + 1 - t

theorem sg_bounds {k j t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ k) : 1 ≤ sg k j t ∧ sg k j t ≤ k := by
  unfold sg; split_ifs <;> omega

theorem sg_sg {k j t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ k) : sg k j (sg k j t) = t := by
  unfold sg; split_ifs <;> omega

/-- Every arc of `G_k` is an arc `v_{i,j} v_{i,j⁺}` of a cycle (`j⁺ = nxt (2k) j`) or an arc
`v_{sg t, j} v_{sg (t+1), j}` of a path. -/
theorem cylGrid_arc_cases {k : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)} (he : e ∈ (cylGrid k).arcs) :
    (∃ i j, 1 ≤ i ∧ i ≤ k ∧ 1 ≤ j ∧ j ≤ 2 * k ∧ e = ((i, j), (i, nxt (2 * k) j))) ∨
    (∃ j t, 1 ≤ j ∧ j ≤ 2 * k ∧ 1 ≤ t ∧ t + 1 ≤ k ∧ e = ((sg k j t, j), (sg k j (t + 1), j))) := by
  simp only [cylGrid, cylGridArcs, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc] at he
  rcases he with ((⟨t, ht, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
  · refine Or.inl ⟨t.1, t.2, ht.1.1, ht.1.2, ht.2.1, by omega, ?_⟩
    simp only [nxt, Prod.mk.injEq, true_and]; rw [ite_t (by omega)]
  · refine Or.inl ⟨i, 2 * k, hi.1, hi.2, by omega, le_rfl, ?_⟩
    simp only [nxt, lt_irrefl, ite_false]
  · refine Or.inr ⟨t.2, t.1, ht.1.2.1, ht.1.2.2, ht.1.1.1, by omega, ?_⟩
    simp only [sg, ht.2, ite_true]
  · refine Or.inr ⟨t.2, k - t.1, ht.1.2.1, ht.1.2.2, by omega, by omega, ?_⟩
    have h2 : ¬ t.2 % 2 = 1 := by omega
    simp only [sg, h2, ite_false, Prod.mk.injEq, and_true]
    omega

/-- The cycle arcs of `G_k`. -/
theorem cylGrid_cyc_arc {k i j : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ k) (hj1 : 1 ≤ j) (hj : j ≤ 2 * k) :
    ((i, j), (i, nxt (2 * k) j)) ∈ (cylGrid k).arcs := by
  simp only [cylGrid, cylGridArcs, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc]
  by_cases hjk : j < 2 * k
  · refine Or.inl (Or.inl (Or.inl ⟨(i, j), ⟨⟨hi1, hi⟩, hj1, by omega⟩, ?_⟩))
    simp only [nxt, hjk, ite_true]
  · refine Or.inl (Or.inl (Or.inr ⟨i, ⟨hi1, hi⟩, ?_⟩))
    have : j = 2 * k := by omega
    subst this
    simp only [nxt, lt_irrefl, ite_false]

/-- The path arcs of `G_k`, in the direction of the path (`sg`). -/
theorem cylGrid_path_arc {k j t : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 2 * k) (ht1 : 1 ≤ t) (ht : t + 1 ≤ k) :
    ((sg k j t, j), (sg k j (t + 1), j)) ∈ (cylGrid k).arcs := by
  simp only [cylGrid, cylGridArcs, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc]
  by_cases hodd : j % 2 = 1
  · refine Or.inl (Or.inr ⟨(t, j), ⟨⟨⟨ht1, by omega⟩, hj1, hj⟩, hodd⟩, ?_⟩)
    simp only [sg, hodd, ite_true]
  · refine Or.inr ⟨(k - t, j), ⟨⟨⟨by omega, by omega⟩, hj1, hj⟩, by omega⟩, ?_⟩
    simp only [sg, hodd, ite_false, Prod.mk.injEq, and_true]
    omega

/-! ### The rows and jump columns of the staircases `Q_s` (read off `stairRows`, `stairJumps`) -/

theorem rows_getD_low {q k s : ℕ} {x x' : ℕ → ℕ} (hs : s ≤ k) :
    (x s :: stairRows q k x' s).getD 0 0 = x s ∧
    (∀ i < k, (x s :: stairRows q k x' s).getD (i + 1) 0 = q + i * (k + 1) + s) ∧
    (x s :: stairRows q k x' s).getD (k + 1) 0 = x' s := by
  refine ⟨rfl, fun i hi => ?_, ?_⟩
  · simp [stairRows, hs, List.getD_eq_getElem?_getD, List.getElem?_append, hi, cgC]
  · simp [stairRows, hs, List.getD_eq_getElem?_getD]

theorem jumps_getD_low {k s : ℕ} (hs : s ≤ k) :
    (stairJumps k s).getD 0 0 = 2 * k + 1 - s ∧
    ∀ i < k, (stairJumps k s).getD (i + 1) 0 = cgY k i + k + 1 - s := by
  refine ⟨by simp [stairJumps, hs], fun i hi => ?_⟩
  simp [stairJumps, hs, List.getD_eq_getElem?_getD, hi]

theorem rows_jumps_high {q k s : ℕ} {x x' : ℕ → ℕ} (hs : k < s) :
    x s :: stairRows q k x' s = [x s, x' s] ∧ stairJumps k s = [2 * k + 1 - s] := by
  have : ¬ s ≤ k := by omega
  simp [stairRows, stairJumps, this]

theorem mem_rows_low {q k s : ℕ} {x x' : ℕ → ℕ} (hs : s ≤ k) (r : ℕ) :
    r ∈ (x s :: stairRows q k x' s) ↔ r = x s ∨ (∃ i < k, r = q + i * (k + 1) + s) ∨ r = x' s := by
  simp only [stairRows, ite_t hs, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.mem_nil_iff, or_false, cgC]
  constructor
  · rintro (h | ⟨i, hi, h⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨i, hi, h.symm⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨i, hi, h⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨i, hi, h.symm⟩)
    · exact Or.inr (Or.inr h)

theorem mem_jumps_low {k s : ℕ} (hs : s ≤ k) (j : ℕ) :
    j ∈ stairJumps k s ↔ j = 2 * k + 1 - s ∨ ∃ i < k, j = cgY k i + k + 1 - s := by
  simp only [stairJumps, ite_t hs, List.mem_cons, List.mem_map, List.mem_range]
  constructor
  · rintro (h | ⟨i, hi, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, h.symm⟩
  · rintro (h | ⟨i, hi, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, h.symm⟩

/-! ### Covering a path or a cycle by the segments between marked vertices -/

section SegCover

variable {V : Type}

/-- Integer bookkeeping: if `f 1 ≤ t ≤ f K` (and `f 1 ≤ f 2`), then `f h ≤ t ≤ f (h+1)` for some
`1 ≤ h < K`. -/
theorem seg_cover_vert' (f : ℕ → ℕ) {K t : ℕ} (hK : 2 ≤ K) (hm : f 1 ≤ f 2) (h1 : f 1 ≤ t)
    (ht : t ≤ f K) : ∃ h, 1 ≤ h ∧ h < K ∧ f h ≤ t ∧ t ≤ f (h + 1) := by
  classical
  have hex : ∃ h, t ≤ f (h + 1) := ⟨K - 1, by rw [show K - 1 + 1 = K by omega]; exact ht⟩
  have hspec : t ≤ f (Nat.find hex + 1) := Nat.find_spec hex
  have hle : Nat.find hex ≤ K - 1 :=
    Nat.find_min' hex (by rw [show K - 1 + 1 = K by omega]; exact ht)
  by_cases h0 : Nat.find hex = 0
  · rw [h0, zero_add] at hspec
    exact ⟨1, le_rfl, by omega, h1, by show t ≤ f 2; omega⟩
  · have hmin : ¬ t ≤ f (Nat.find hex - 1 + 1) := Nat.find_min hex (by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hmin
    exact ⟨Nat.find hex, by omega, by omega, by omega, hspec⟩

/-- Integer bookkeeping: if `f 1 ≤ t < f K`, then `f h ≤ t` and `t + 1 ≤ f (h+1)` for some
`1 ≤ h < K`. -/
theorem seg_cover_arc' (f : ℕ → ℕ) {K t : ℕ} (hK : 2 ≤ K) (h1 : f 1 ≤ t) (ht : t < f K) :
    ∃ h, 1 ≤ h ∧ h < K ∧ f h ≤ t ∧ t + 1 ≤ f (h + 1) := by
  classical
  have hex : ∃ h, t < f (h + 1) := ⟨K - 1, by rw [show K - 1 + 1 = K by omega]; exact ht⟩
  have hspec : t < f (Nat.find hex + 1) := Nat.find_spec hex
  have hle : Nat.find hex ≤ K - 1 :=
    Nat.find_min' hex (by rw [show K - 1 + 1 = K by omega]; exact ht)
  by_cases h0 : Nat.find hex = 0
  · rw [h0, zero_add] at hspec; omega
  · have hmin : ¬ t < f (Nat.find hex - 1 + 1) := Nat.find_min hex (by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hmin
    exact ⟨Nat.find hex, by omega, by omega, by omega, hspec⟩

theorem mem_dropTake {L : List V} {a n i : ℕ} (hi : i < L.length) (h1 : a ≤ i) (h2 : i < a + n) :
    L[i] ∈ (L.drop a).take n := by
  rw [List.mem_iff_getElem]
  refine ⟨i - a, by simp only [List.length_take, List.length_drop]; omega, ?_⟩
  simp only [List.getElem_take, List.getElem_drop]
  congr 1; omega

theorem mem_listArcs_dropTake {L : List V} {a n i : ℕ} (hi : i + 1 < L.length) (h1 : a ≤ i)
    (h2 : i + 1 < a + n) : (L[i], L[i + 1]) ∈ listArcs ((L.drop a).take n) := by
  rw [Paper.Lib.Stage3b2.mem_listArcs_iff]
  refine ⟨i - a, by simp only [List.length_take, List.length_drop]; omega, ?_, ?_⟩
  · simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
  · simp only [List.getElem_take, List.getElem_drop]; congr 1; omega

theorem mem_listArcs_drop {L : List V} {a i : ℕ} (hi : i + 1 < L.length) (h1 : a ≤ i) :
    (L[i], L[i + 1]) ∈ listArcs (L.drop a) := by
  rw [Paper.Lib.Stage3b2.mem_listArcs_iff]
  refine ⟨i - a, by simp only [List.length_drop]; omega, ?_, ?_⟩
  · simp only [List.getElem_drop]; congr 1; omega
  · simp only [List.getElem_drop]; congr 1; omega

theorem mem_listArcs_take {L : List V} {n i : ℕ} (hi : i + 1 < L.length) (h2 : i + 1 < n) :
    (L[i], L[i + 1]) ∈ listArcs (L.take n) := by
  rw [Paper.Lib.Stage3b2.mem_listArcs_iff]
  exact ⟨i, by simp only [List.length_take]; omega, by simp only [List.getElem_take],
    by simp only [List.getElem_take]⟩

/-- A cyclic list with `m ≥ 2` marked positions `p 1 < ⋯ < p m` is covered by its cyclic segments
between consecutive marked positions: every entry and every arc of the cycle (including the closing arc
from the last entry to the first) lies in one of them. -/
theorem cyc_seg_cover {L : List V} {m : ℕ} (hm : 2 ≤ m) (p : ℕ → ℕ)
    (hp : ∀ a b, 1 ≤ a → a < b → b ≤ m → p a < p b) (hpl : p m < L.length) :
    (∀ n (hn : n < L.length), ∃ j, 1 ≤ j ∧ j ≤ m ∧ L[n] ∈ cseg L (p j) (p (nxt m j))) ∧
    (∀ e ∈ listArcs (L ++ L.take 1), ∃ j, 1 ≤ j ∧ j ≤ m ∧
      e ∈ listArcs (cseg L (p j) (p (nxt m j)))) := by
  have hp1m : p 1 < p m := hp 1 m le_rfl (by omega) le_rfl
  have hp12 : p 1 ≤ p 2 := (hp 1 2 le_rfl (by omega) hm).le
  have hwrap : cseg L (p m) (p (nxt m m)) = L.drop (p m) ++ L.take (p 1 + 1) := by
    unfold nxt cseg
    rw [ite_f (lt_irrefl m), ite_f (by omega)]
  have hseg : ∀ j, 1 ≤ j → j < m →
      cseg L (p j) (p (nxt m j)) = (L.drop (p j)).take (p (j + 1) + 1 - p j) := by
    intro j hj1 hj
    unfold nxt cseg
    rw [ite_t hj, ite_t (hp j (j + 1) hj1 (by omega) (by omega)).le]
  refine ⟨fun n hn => ?_, fun e he => ?_⟩
  · by_cases h : p m ≤ n
    · refine ⟨m, by omega, le_rfl, ?_⟩
      rw [hwrap]
      refine List.mem_append_left _ ?_
      rw [List.mem_iff_getElem]
      exact ⟨n - p m, by simp only [List.length_drop]; omega, by simp only [List.getElem_drop]; congr 1; omega⟩
    by_cases h' : n ≤ p 1
    · refine ⟨m, by omega, le_rfl, ?_⟩
      rw [hwrap]
      refine List.mem_append_right _ ?_
      rw [List.mem_iff_getElem]
      exact ⟨n, by simp only [List.length_take]; omega, by simp only [List.getElem_take]⟩
    obtain ⟨j, hj1, hjm, hf1, hf2⟩ := seg_cover_vert' p (K := m) (t := n) hm hp12 (by omega) (by omega)
    refine ⟨j, hj1, by omega, ?_⟩
    rw [hseg j hj1 hjm]
    exact mem_dropTake hn hf1 (by omega)
  · obtain ⟨a, b⟩ := e
    obtain ⟨i, hi, ha, hb⟩ := Paper.Lib.Stage3b2.mem_listArcs_iff.1 he
    have hLne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlen1 : (L.take 1).length = 1 := by
      simp only [List.length_take]; have := List.length_pos_of_ne_nil hLne; omega
    simp only [List.length_append, hlen1] at hi
    by_cases hin : i + 1 < L.length
    · have ha' : a = L[i] := by rw [← ha, List.getElem_append_left (by omega)]
      have hb' : b = L[i + 1] := by rw [← hb, List.getElem_append_left hin]
      subst ha' hb'
      by_cases h : p m ≤ i
      · refine ⟨m, by omega, le_rfl, ?_⟩
        rw [hwrap, mem_listArcs_append]
        exact Or.inl (mem_listArcs_drop hin h)
      by_cases h' : i + 1 ≤ p 1
      · refine ⟨m, by omega, le_rfl, ?_⟩
        rw [hwrap, mem_listArcs_append]
        exact Or.inr (Or.inl (mem_listArcs_take hin (by omega)))
      obtain ⟨j, hj1, hjm, hf1, hf2⟩ := seg_cover_arc' p (K := m) (t := i) hm (by omega) (by omega)
      refine ⟨j, hj1, by omega, ?_⟩
      rw [hseg j hj1 hjm]
      exact mem_listArcs_dropTake hin hf1 (by omega)
    · -- the closing arc from the last entry to the first
      have hi' : i = L.length - 1 := by omega
      have ha' : a = L[L.length - 1] := by
        rw [← ha]; rw [List.getElem_append_left (by omega)]; congr 1
      have hb' : b = L[0]'(by omega) := by
        rw [← hb, List.getElem_append_right (by omega)]
        simp only [List.getElem_take]; congr 1; omega
      subst ha' hb'
      refine ⟨m, by omega, le_rfl, ?_⟩
      rw [hwrap, mem_listArcs_append]
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · rw [List.getLast?_drop, ite_f (by omega), List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (by omega)]
      · rw [List.head?_take, ite_f (by omega), List.head?_eq_getElem?,
          List.getElem?_eq_getElem (by omega)]

end SegCover

end Paper.Lib.CloseGridStair
