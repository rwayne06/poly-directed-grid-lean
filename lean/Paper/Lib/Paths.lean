import Paper.Lib.Walks

/-!
# Helpers: walks to paths, reachability, the order along a list, subpaths

General lemmas about the core definitions of `Paper.Defs.Digraph` (helpers for the proofs). A helper
never states a claim of the paper: the lemmas whose content is a claim of Section 3.1 (or a conjunct
or strengthening of one) take that claim as their first argument `hC` and are derived from it, and
the lemmas proved with them take the same claims as arguments, so that every proof using them has
these claims among its hypotheses:
* `exists_path_of_walk`, `exists_path_of_walk'`: `obs_walk_path` (walk to path);
* `IsWalk.reachable`, `reachable_iff_exists_walk`: `sec_prelim_digraphs.reach_iff_walk`;
* `Reachable.refl`, `reachable_self_iff`: `sec_prelim_digraphs.reach_self`;
* `Reachable.trans`, `Reachable.arc_trans`, `Reachable.trans_arc` (transitivity of reachability,
  through a walk): `sec_prelim_digraphs.reach_iff_walk` and `sec_prelim_digraphs.concat_wd`;
  `IsWalk.reachable_of_mem`, `IsWalk.reachable_to_of_mem`: `sec_prelim_digraphs.reach_iff_walk`;
* `Reachable.rev`, `reachable_rev_iff`, `IsCycle.reverse`, `isCycle_reverse_rev`,
  `isAcyclic_rev_iff`, `IsStronglyConnected.rev`, `isStronglyConnected_rev_iff`:
  `sec_prelim_digraphs.rev_path`;
* `IsPath.subpath`, `startsAt_subpath'`, `endsAt_subpath'`: `sec_prelim_digraphs.subpath_wd`.
The other lemmas (the order `Precedes` along a list, the entries of `subpath` as a list operation,
inner vertices) are facts about lists and the defining equations of the core definitions.
-/

namespace Paper.Lib

open Paper.Defs

variable {V : Type}

/-! ### From walks to paths -/

section WalkToPath

variable {D : Digraph V} {W : List V} {u v : V}

/-- Every walk from `u` to `v` contains a path from `u` to `v` all of whose vertices and arcs are
vertices and arcs of the walk (derived from the claim `obs_walk_path`). -/
theorem exists_path_of_walk (hC : Paper.Statements.obs_walk_path) (hW : IsWalk D W)
    (hu : StartsAt W u) (hv : EndsAt W v) :
    ∃ Q, IsPath D Q ∧ StartsAt Q u ∧ EndsAt Q v ∧ (∀ x ∈ Q, x ∈ W) ∧
      ∀ e ∈ listArcs Q, e ∈ listArcs W := by
  classical
  exact hC V D W u v hW hu hv

/-- Every walk from `u` to `v` contains a path from `u` to `v` all of whose vertices are vertices
of the walk and which is a subgraph of the subgraph formed by the walk (derived from the claim
`obs_walk_path`). -/
theorem exists_path_of_walk' [DecidableEq V] (hC : Paper.Statements.obs_walk_path)
    (hW : IsWalk D W) (hu : StartsAt W u) (hv : EndsAt W v) :
    ∃ Q, IsPath D Q ∧ StartsAt Q u ∧ EndsAt Q v ∧ (∀ x ∈ Q, x ∈ W) ∧
      (listGraph Q).IsSubgraph (listGraph W) := by
  obtain ⟨Q, hQ, hQu, hQv, hsub, harcs⟩ := exists_path_of_walk hC hW hu hv
  refine ⟨Q, hQ, hQu, hQv, hsub, fun x hx => ?_, fun e he => ?_⟩
  · exact mem_listGraph_verts.2 (hsub x (mem_listGraph_verts.1 hx))
  · rw [Paper.Lib.mem_listGraph_arcs] at he ⊢
    exact ⟨harcs e he.1, he.2⟩

end WalkToPath

/-! ### Reachability -/

section Reach

variable {D D' : Digraph V} {W : List V} {u v w x : V}

/-- The end of a walk is reachable from its start (derived from the claim
`sec_prelim_digraphs.reach_iff_walk`). -/
theorem IsWalk.reachable (hC : Paper.Statements.sec_prelim_digraphs.reach_iff_walk)
    (h : IsWalk D W) (hu : StartsAt W u) (hv : EndsAt W v) : Reachable D u v := by
  classical
  exact (hC V D u v).2 ⟨W, h, hu, hv⟩

/-- The end of a path is reachable from its start. -/
theorem IsPath.reachable (h : IsPath D W) (hu : StartsAt W u) (hv : EndsAt W v) :
    Reachable D u v := ⟨W, h, hu, hv⟩

/-- `v` is reachable from `u` iff there is a walk from `u` to `v` (the claim
`sec_prelim_digraphs.reach_iff_walk`, taken as the argument `hC`). -/
theorem reachable_iff_exists_walk (hC : Paper.Statements.sec_prelim_digraphs.reach_iff_walk) :
    Reachable D u v ↔ ∃ W, IsWalk D W ∧ StartsAt W u ∧ EndsAt W v := by
  classical
  exact hC V D u v

/-- Every vertex is reachable from itself (derived from the claim
`sec_prelim_digraphs.reach_self`). -/
theorem Reachable.refl (hC : Paper.Statements.sec_prelim_digraphs.reach_self) (hv : v ∈ D.verts) :
    Reachable D v v := by
  classical
  exact hC V D v hv

/-- The start of a reachability is a vertex. -/
theorem Reachable.mem_verts_left (h : Reachable D u v) : u ∈ D.verts := by
  obtain ⟨Q, hQ, hu, -⟩ := h; exact IsPath.mem_verts hQ (StartsAt.mem hu)

/-- The end of a reachability is a vertex. -/
theorem Reachable.mem_verts_right (h : Reachable D u v) : v ∈ D.verts := by
  obtain ⟨Q, hQ, -, hv⟩ := h; exact IsPath.mem_verts hQ (EndsAt.mem hv)

/-- `v` is reachable from itself iff `v ∈ V(D)` (derived from the claim
`sec_prelim_digraphs.reach_self`). -/
theorem reachable_self_iff (hC : Paper.Statements.sec_prelim_digraphs.reach_self) :
    Reachable D v v ↔ v ∈ D.verts :=
  ⟨Reachable.mem_verts_left, Reachable.refl hC⟩

/-- The head of an arc is reachable from its tail. -/
theorem Reachable.of_arc (h : (u, v) ∈ D.arcs) : Reachable D u v :=
  ⟨[u, v], isPath_pair.2 h, by simp, by simp⟩

/-- Reachability is transitive: the concatenation of a path from `u` to `v` and a path from `v` to
`w` is a walk (claim `sec_prelim_digraphs.concat_wd`), so `w` is reachable from `u` (claim
`sec_prelim_digraphs.reach_iff_walk`). -/
theorem Reachable.trans (hW : Paper.Statements.sec_prelim_digraphs.reach_iff_walk)
    (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) (h₁ : Reachable D u v)
    (h₂ : Reachable D v w) : Reachable D u w := by
  obtain ⟨Q₁, hQ₁, hu, hv⟩ := h₁
  obtain ⟨Q₂, hQ₂, hv', hw⟩ := h₂
  exact IsWalk.reachable hW (IsWalk.concat hC hQ₁.1 hQ₂.1 hv hv')
    (StartsAt.concat hC hQ₁.1 hQ₂.1 hv hv' hu) (EndsAt.concat hC hQ₁.1 hQ₂.1 hv hv' hw)

/-- An arc followed by a reachability (by `Reachable.trans`, with its arguments). -/
theorem Reachable.arc_trans (hW : Paper.Statements.sec_prelim_digraphs.reach_iff_walk)
    (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) (h₁ : (u, v) ∈ D.arcs)
    (h₂ : Reachable D v w) : Reachable D u w :=
  Reachable.trans hW hC (Reachable.of_arc h₁) h₂

/-- A reachability followed by an arc (by `Reachable.trans`, with its arguments). -/
theorem Reachable.trans_arc (hW : Paper.Statements.sec_prelim_digraphs.reach_iff_walk)
    (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) (h₁ : Reachable D u v)
    (h₂ : (v, w) ∈ D.arcs) : Reachable D u w :=
  Reachable.trans hW hC h₁ (Reachable.of_arc h₂)

/-- Reachability is monotone under taking supergraphs. -/
theorem Reachable.mono (hD : D.IsSubgraph D') (h : Reachable D u v) : Reachable D' u v := by
  obtain ⟨Q, hQ, hu, hv⟩ := h; exact ⟨Q, IsPath.mono hD hQ, hu, hv⟩

/-- Reachability in `D^rev` is reversed reachability in `D` (by the claim
`sec_prelim_digraphs.rev_path`, taken as the argument `hC`). -/
theorem Reachable.rev [DecidableEq V] (hC : Paper.Statements.sec_prelim_digraphs.rev_path)
    (h : Reachable D u v) : Reachable D.rev v u := by
  obtain ⟨Q, hQ, hu, hv⟩ := h
  exact ⟨Q.reverse, IsPath.reverse hC hQ, startsAt_reverse.2 hv, endsAt_reverse.2 hu⟩

/-- `u` is reachable from `v` in `D^rev` iff `v` is reachable from `u` in `D` (by the claim
`sec_prelim_digraphs.rev_path`, taken as the argument `hC`). -/
theorem reachable_rev_iff [DecidableEq V] (hC : Paper.Statements.sec_prelim_digraphs.rev_path) :
    Reachable D.rev v u ↔ Reachable D u v :=
  ⟨fun h => by simpa using Reachable.rev hC h, Reachable.rev hC⟩

/-- Every vertex of a walk is reachable from its start (the initial segment up to it is a walk; by
the claim `sec_prelim_digraphs.reach_iff_walk`, taken as the argument `hC`). -/
theorem IsWalk.reachable_of_mem (hC : Paper.Statements.sec_prelim_digraphs.reach_iff_walk)
    (h : IsWalk D W) (hu : StartsAt W u) (hx : x ∈ W) : Reachable D u x := by
  classical
  have hlt := List.idxOf_lt_length_of_mem hx
  refine IsWalk.reachable hC (IsWalk.take h (n := W.idxOf x + 1) (by omega))
    ((startsAt_take (by omega)).2 hu) ?_
  rw [endsAt_take (by omega) (by omega)]
  simpa using List.getElem?_idxOf hx

/-- The end of a walk is reachable from each of its vertices (the final segment from it is a walk;
by the claim `sec_prelim_digraphs.reach_iff_walk`, taken as the argument `hC`). -/
theorem IsWalk.reachable_to_of_mem (hC : Paper.Statements.sec_prelim_digraphs.reach_iff_walk)
    (h : IsWalk D W) (hv : EndsAt W v) (hx : x ∈ W) : Reachable D x v := by
  classical
  have hlt := List.idxOf_lt_length_of_mem hx
  exact IsWalk.reachable hC (IsWalk.drop h hlt) (startsAt_drop.2 (List.getElem?_idxOf hx))
    ((endsAt_drop hlt).2 hv)

/-- In a strongly connected digraph, every vertex is reachable from every vertex. -/
theorem IsStronglyConnected.reachable (h : IsStronglyConnected D) (hu : u ∈ D.verts)
    (hv : v ∈ D.verts) : Reachable D u v := h.2 u hu v hv

end Reach

/-! ### The order of the vertices along a list -/

section Order

variable {Q Q' : List V} {a u v w x : V}

/-- A vertex does not precede itself: `u ≠ v` if `u` precedes `v`. -/
theorem Precedes.ne (h : Precedes Q u v) : u ≠ v := h.1

/-- The earlier vertex is a vertex of the list. -/
theorem Precedes.mem_left (h : Precedes Q u v) : u ∈ Q := by
  obtain ⟨-, i, j, -, hi, -⟩ := h; exact List.mem_of_getElem? hi

/-- The later vertex is a vertex of the list. -/
theorem Precedes.mem_right (h : Precedes Q u v) : v ∈ Q := by
  obtain ⟨-, i, j, -, -, hj⟩ := h; exact List.mem_of_getElem? hj

/-- No vertex precedes itself. -/
@[simp] theorem not_precedes_self : ¬ Precedes Q u u := fun h => h.1 rfl

/-- `Precedes` on `a :: Q`. -/
theorem precedes_cons_iff :
    Precedes (a :: Q) u v ↔ (u = a ∧ v ∈ Q ∧ u ≠ v) ∨ Precedes Q u v := by
  constructor
  · rintro ⟨hne, i, j, hij, hi, hj⟩
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
        exact Or.inl ⟨hi.symm, List.mem_of_getElem? hj, hne⟩
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi hj
        exact Or.inr ⟨hne, i, j, by omega, hi, hj⟩
  · rintro (⟨rfl, hv, hne⟩ | ⟨hne, i, j, hij, hi, hj⟩)
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hv
      exact ⟨hne, 0, j + 1, by omega, by simp, by simpa using hj⟩
    · exact ⟨hne, i + 1, j + 1, by omega, by simpa using hi, by simpa using hj⟩

/-- The order along an infix is the order along the list. -/
theorem Precedes.of_infix (h' : Q' <:+: Q) (h : Precedes Q' u v) : Precedes Q u v := by
  obtain ⟨hne, i, j, hij, hi, hj⟩ := h
  obtain ⟨k, -, hk⟩ := List.infix_iff_getElem?.1 h'
  obtain ⟨hi', hi⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hj', hj⟩ := List.getElem?_eq_some_iff.1 hj
  exact ⟨hne, i + k, j + k, by omega, by rw [hk i hi', hi], by rw [hk j hj', hj]⟩

/-- The first vertex precedes every other vertex. -/
theorem StartsAt.precedes (hQ : StartsAt Q u) (hv : v ∈ Q) (h : u ≠ v) : Precedes Q u v := by
  rw [StartsAt.eq_cons hQ] at hv ⊢
  rcases List.mem_cons.1 hv with rfl | hv
  · exact absurd rfl h
  · exact precedes_cons_iff.2 (Or.inl ⟨rfl, hv, h⟩)

/-- `u` precedes `v` on `Q^rev` iff `v` precedes `u` on `Q`. -/
theorem precedes_reverse_iff : Precedes Q.reverse u v ↔ Precedes Q v u := by
  have key : ∀ {Q : List V} {u v : V}, Precedes Q.reverse u v → Precedes Q v u := by
    intro Q u v ⟨hne, i, j, hij, hi, hj⟩
    obtain ⟨hi', -⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨hj', -⟩ := List.getElem?_eq_some_iff.1 hj
    rw [List.length_reverse] at hi' hj'
    rw [List.getElem?_reverse (by omega)] at hi hj
    exact ⟨hne.symm, Q.length - 1 - j, Q.length - 1 - i, by omega, hj, hi⟩
  exact ⟨key, fun h => key (by simpa using h)⟩

/-- The last vertex is preceded by every other vertex. -/
theorem EndsAt.precedes (hQ : EndsAt Q v) (hu : u ∈ Q) (h : u ≠ v) : Precedes Q u v :=
  precedes_reverse_iff.1 (StartsAt.precedes (startsAt_reverse.2 hQ) (List.mem_reverse.2 hu) h.symm)

/-- For a list without repetitions, `Precedes` compares the indices of the vertices. -/
theorem precedes_iff_idxOf [DecidableEq V] (hQ : Q.Nodup) :
    Precedes Q u v ↔ u ∈ Q ∧ v ∈ Q ∧ Q.idxOf u < Q.idxOf v := by
  constructor
  · intro h
    refine ⟨Precedes.mem_left h, Precedes.mem_right h, ?_⟩
    obtain ⟨-, i, j, hij, hi, hj⟩ := h
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
    rw [List.Nodup.idxOf_getElem hQ, List.Nodup.idxOf_getElem hQ]; exact hij
  · rintro ⟨hu, hv, hlt⟩
    refine ⟨fun huv => by subst huv; omega, _, _, hlt, List.getElem?_idxOf hu,
      List.getElem?_idxOf hv⟩

/-- If `u` precedes `v` on a list without repetitions, then `u` has the smaller index. -/
theorem Precedes.idxOf_lt [DecidableEq V] (hQ : Q.Nodup) (h : Precedes Q u v) :
    Q.idxOf u < Q.idxOf v := ((precedes_iff_idxOf hQ).1 h).2.2

/-- `Precedes` is transitive on a list without repetitions. -/
theorem Precedes.trans (hQ : Q.Nodup) (h₁ : Precedes Q u v) (h₂ : Precedes Q v w) :
    Precedes Q u w := by
  classical
  rw [precedes_iff_idxOf hQ] at h₁ h₂ ⊢
  exact ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩

/-- `Precedes` is asymmetric on a list without repetitions. -/
theorem Precedes.asymm (hQ : Q.Nodup) (h : Precedes Q u v) : ¬ Precedes Q v u := by
  classical
  rw [precedes_iff_idxOf hQ] at h ⊢
  omega

/-- Two distinct vertices of a list are comparable. -/
theorem precedes_or_precedes (hu : u ∈ Q) (hv : v ∈ Q) (h : u ≠ v) :
    Precedes Q u v ∨ Precedes Q v u := by
  classical
  have hu' := List.getElem?_idxOf hu
  have hv' := List.getElem?_idxOf hv
  rcases lt_trichotomy (Q.idxOf u) (Q.idxOf v) with hlt | heq | hgt
  · exact Or.inl ⟨h, _, _, hlt, hu', hv'⟩
  · rw [heq, hv'] at hu'; exact absurd (Option.some_injective _ hu').symm h
  · exact Or.inr ⟨h.symm, _, _, hgt, hv', hu'⟩

/-- On an infix of a list without repetitions, the order is the order of the list. -/
theorem precedes_iff_of_infix (hQ : Q.Nodup) (h' : Q' <:+: Q) (hu : u ∈ Q') (hv : v ∈ Q') :
    Precedes Q' u v ↔ Precedes Q u v := by
  refine ⟨Precedes.of_infix h', fun h => ?_⟩
  rcases precedes_or_precedes hu hv (Precedes.ne h) with h₁ | h₁
  · exact h₁
  · exact absurd (Precedes.of_infix h' h₁) (Precedes.asymm hQ h)

end Order

/-! ### Subpaths -/

section Subpath

variable [DecidableEq V] {D : Digraph V} {Q : List V} {u v x : V}

/-- `Q[u,v]` unfolded (definition). -/
theorem subpath_def (Q : List V) (u v : V) :
    subpath Q u v = (Q.drop (Q.idxOf u)).take (Q.idxOf v + 1 - Q.idxOf u) := rfl

/-- `Q[u,v]` is an infix (contiguous sublist) of `Q`. -/
theorem subpath_infix (Q : List V) (u v : V) : subpath Q u v <:+: Q :=
  (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- `Q[u,v]` is a sublist of `Q`. -/
theorem subpath_sublist (Q : List V) (u v : V) : (subpath Q u v).Sublist Q :=
  (subpath_infix Q u v).sublist

/-- The vertices of `Q[u,v]` are vertices of `Q`. -/
theorem mem_of_mem_subpath (hx : x ∈ subpath Q u v) : x ∈ Q := (subpath_infix Q u v).subset hx

/-- The entries of `Q[u,v]`. -/
theorem getElem?_subpath (i : ℕ) :
    (subpath Q u v)[i]? = if i < Q.idxOf v + 1 - Q.idxOf u then Q[Q.idxOf u + i]? else none := by
  rw [subpath_def, List.getElem?_take, List.getElem?_drop]

/-- The length of `Q[u,v]`. -/
theorem length_subpath (hv : v ∈ Q) (h : Q.idxOf u ≤ Q.idxOf v) :
    (subpath Q u v).length = Q.idxOf v + 1 - Q.idxOf u := by
  have := List.idxOf_lt_length_of_mem hv
  rw [subpath_def, List.length_take, List.length_drop]
  omega

/-- The first entry of the list `subpath Q u v` is `u` when `u ∈ Q` and `Q.idxOf u ≤ Q.idxOf v`
(a computation with list indices). -/
theorem getElem?_zero_subpath (hu : u ∈ Q) (h : Q.idxOf u ≤ Q.idxOf v) :
    (subpath Q u v)[0]? = some u := by
  rw [getElem?_subpath, ite_eq_left (by omega), Nat.add_zero]
  exact List.getElem?_idxOf hu

/-- The list `subpath Q u v` is not empty if `u ∈ Q` and `Q.idxOf u ≤ Q.idxOf v`. -/
theorem subpath_ne_nil (hu : u ∈ Q) (h : Q.idxOf u ≤ Q.idxOf v) : subpath Q u v ≠ [] := by
  intro hnil
  have h0 := getElem?_zero_subpath (v := v) hu h
  rw [hnil] at h0
  simp at h0

/-- Vertices of `Q[u,v]` for a list without repetitions: the vertices between `u` and `v`. -/
theorem mem_subpath_iff (hQ : Q.Nodup) :
    x ∈ subpath Q u v ↔ x ∈ Q ∧ Q.idxOf u ≤ Q.idxOf x ∧ Q.idxOf x ≤ Q.idxOf v := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    rw [getElem?_subpath] at hi
    split_ifs at hi with hik
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
    rw [List.Nodup.idxOf_getElem hQ]
    exact ⟨List.getElem_mem _, by omega, by omega⟩
  · rintro ⟨hx, h1, h2⟩
    refine ⟨Q.idxOf x - Q.idxOf u, ?_⟩
    rw [getElem?_subpath, ite_eq_left (by omega),
      show Q.idxOf u + (Q.idxOf x - Q.idxOf u) = Q.idxOf x by omega]
    exact List.getElem?_idxOf hx

/-- If `u = v` or `u` precedes `v`, then `u` has an index at most that of `v`. -/
theorem idxOf_le_of_eq_or_precedes (hQ : Q.Nodup) (h : u = v ∨ Precedes Q u v) :
    Q.idxOf u ≤ Q.idxOf v := by
  rcases h with rfl | h
  · exact le_rfl
  · exact (Precedes.idxOf_lt hQ h).le

/-- `Q[u,v]` starts at `u`, for a list `Q` without repetitions, `u ∈ Q`, and `u = v` or `u`
preceding `v` (derived from the claim `sec_prelim_digraphs.subpath_wd`, applied to `Q` as a path of
the digraph `listGraph Q` that it forms). -/
theorem startsAt_subpath' (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) (hQ : Q.Nodup)
    (hu : u ∈ Q) (h : u = v ∨ Precedes Q u v) : StartsAt (subpath Q u v) u :=
  (hC V (listGraph Q) Q u v (isPath_listGraph_of_nodup (List.ne_nil_of_mem hu) hQ) hu h).2.1

/-- `Q[u,v]` ends at `v`, for a list `Q` without repetitions, `u ∈ Q`, and `u = v` or `u` preceding
`v` (derived from the claim `sec_prelim_digraphs.subpath_wd`, applied to `Q` as a path of the digraph
`listGraph Q` that it forms). -/
theorem endsAt_subpath' (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) (hQ : Q.Nodup)
    (hu : u ∈ Q) (h : u = v ∨ Precedes Q u v) : EndsAt (subpath Q u v) v :=
  (hC V (listGraph Q) Q u v (isPath_listGraph_of_nodup (List.ne_nil_of_mem hu) hQ) hu h).2.2.1

/-- Vertices of `Q[u,v]` in terms of `Precedes`: `u`, `v` and the vertices between them. -/
theorem mem_subpath_iff_precedes (hQ : Q.Nodup) (hu : u ∈ Q) (h : u = v ∨ Precedes Q u v) :
    x ∈ subpath Q u v ↔ x = u ∨ x = v ∨ (Precedes Q u x ∧ Precedes Q x v) := by
  have hv : v ∈ Q := by rcases h with rfl | h; exacts [hu, Precedes.mem_right h]
  have hle := idxOf_le_of_eq_or_precedes hQ h
  rw [mem_subpath_iff hQ]
  constructor
  · rintro ⟨hx, h1, h2⟩
    by_cases hxu : x = u
    · exact Or.inl hxu
    by_cases hxv : x = v
    · exact Or.inr (Or.inl hxv)
    refine Or.inr (Or.inr ⟨(precedes_iff_idxOf hQ).2 ⟨hu, hx, ?_⟩,
      (precedes_iff_idxOf hQ).2 ⟨hx, hv, ?_⟩⟩)
    · refine lt_of_le_of_ne h1 fun h' => hxu ?_
      have := List.getElem?_idxOf hx; rw [← h', List.getElem?_idxOf hu] at this
      exact (Option.some_injective _ this).symm
    · refine lt_of_le_of_ne h2 fun h' => hxv ?_
      have := List.getElem?_idxOf hx; rw [h', List.getElem?_idxOf hv] at this
      exact (Option.some_injective _ this).symm
  · rintro (rfl | rfl | ⟨h1, h2⟩)
    · exact ⟨hu, le_rfl, hle⟩
    · exact ⟨hv, hle, le_rfl⟩
    · exact ⟨Precedes.mem_right h1, (Precedes.idxOf_lt hQ h1).le, (Precedes.idxOf_lt hQ h2).le⟩

/-- `Q[u,u] = [u]` for `u ∈ Q`. -/
theorem subpath_self (hu : u ∈ Q) : subpath Q u u = [u] := by
  have hl := length_subpath (u := u) hu le_rfl
  have hs : StartsAt (subpath Q u u) u := by
    rw [startsAt_iff_head?, List.head?_eq_getElem?]; exact getElem?_zero_subpath hu le_rfl
  rw [Nat.add_sub_cancel_left] at hl
  rw [StartsAt.eq_cons hs] at hl ⊢
  have ht : (subpath Q u u).tail = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
  rw [ht]

/-- For a list without repetitions from `u` to `v`, `Q[u,v] = Q`. -/
theorem subpath_eq_self (hQ : Q.Nodup) (hu : StartsAt Q u) (hv : EndsAt Q v) :
    subpath Q u v = Q := by
  have hne := StartsAt.ne_nil hu
  have h0 : Q.idxOf u = 0 := by rw [StartsAt.eq_cons hu]; exact List.idxOf_cons_self
  have hlast : Q.idxOf v = Q.length - 1 := by
    rw [endsAt_iff_getLast?, List.getLast?_eq_getElem?] at hv
    obtain ⟨hlt, hq⟩ := List.getElem?_eq_some_iff.1 hv
    rw [← hq, List.Nodup.idxOf_getElem hQ]
  rw [subpath_def, h0, hlast, List.drop_zero]
  have : Q.length ≠ 0 := by simpa using hne
  rw [show Q.length - 1 + 1 - 0 = Q.length by omega, List.take_length]

/-- `Q[st(Q), v]` is the initial segment of `Q` up to `v`. -/
theorem subpath_eq_take (hu : StartsAt Q u) (v : V) : subpath Q u v = Q.take (Q.idxOf v + 1) := by
  have h0 : Q.idxOf u = 0 := by rw [StartsAt.eq_cons hu]; exact List.idxOf_cons_self
  rw [subpath_def, h0, List.drop_zero, Nat.sub_zero]

/-- `Q[u, en(Q)]` is the final segment of `Q` from `u`, for a list without repetitions. -/
theorem subpath_eq_drop (hQ : Q.Nodup) (hv : EndsAt Q v) (hu : u ∈ Q) :
    subpath Q u v = Q.drop (Q.idxOf u) := by
  have hlast : Q.idxOf v = Q.length - 1 := by
    rw [endsAt_iff_getLast?, List.getLast?_eq_getElem?] at hv
    obtain ⟨hlt, hq⟩ := List.getElem?_eq_some_iff.1 hv
    rw [← hq, List.Nodup.idxOf_getElem hQ]
  have := List.idxOf_lt_length_of_mem hu
  rw [subpath_def, hlast]
  apply List.take_of_length_le
  rw [List.length_drop]; omega

/-- If `u = v` or `u` precedes `v` on a path `Q`, then `Q[u,v]` is a path (derived from the claim
`sec_prelim_digraphs.subpath_wd`). -/
theorem IsPath.subpath (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) (hQ : IsPath D Q)
    (hu : u ∈ Q) (h : u = v ∨ Precedes Q u v) : IsPath D (subpath Q u v) :=
  (hC V D Q u v hQ hu h).1

end Subpath


/-! ### Inner vertices -/

section InnerVerts

variable [DecidableEq V] {Q : List V} {F F' : Digraph V} {x : V}

omit [DecidableEq V] in
/-- A list with at least two entries is `a :: (B ++ [c])`. -/
theorem exists_cons_append_singleton (h : 2 ≤ Q.length) : ∃ a B c, Q = a :: (B ++ [c]) := by
  have hne : Q ≠ [] := by rintro rfl; simp at h
  obtain ⟨a, T, rfl⟩ := List.exists_cons_of_ne_nil hne
  rcases List.eq_nil_or_concat' T with rfl | ⟨B, c, rfl⟩
  · simp at h
  · exact ⟨a, B, c, rfl⟩

/-- The inner vertices of `a :: (B ++ [c])` are the entries of `B`. -/
theorem innerVerts_cons_append_singleton (a : V) (B : List V) (c : V) :
    innerVerts (a :: (B ++ [c])) = B.toFinset := by
  simp [innerVerts]

/-- A list with at most one entry has no inner vertices. -/
theorem innerVerts_of_length_le_one (h : Q.length ≤ 1) : innerVerts Q = ∅ := by
  match Q, h with
  | [], _ => rfl
  | [_], _ => rfl

/-- A trivial path has no inner vertices. -/
@[simp] theorem innerVerts_singleton (a : V) : innerVerts [a] = ∅ := rfl

/-- A path with one arc has no inner vertices. -/
@[simp] theorem innerVerts_pair (a b : V) : innerVerts [a, b] = ∅ := rfl

/-- The inner vertices are vertices of the list. -/
theorem innerVerts_subset (Q : List V) : innerVerts Q ⊆ Q.toFinset := by
  intro x hx
  rw [innerVerts, List.mem_toFinset] at hx
  exact List.mem_toFinset.2 (List.mem_of_mem_drop (List.dropLast_subset _ hx))

/-- The reversed list has the same inner vertices. -/
@[simp] theorem innerVerts_reverse (Q : List V) : innerVerts Q.reverse = innerVerts Q := by
  by_cases h : 2 ≤ Q.length
  · obtain ⟨a, B, c, rfl⟩ := exists_cons_append_singleton h
    rw [innerVerts_cons_append_singleton,
      show (a :: (B ++ [c])).reverse = c :: (B.reverse ++ [a]) by simp,
      innerVerts_cons_append_singleton]
    ext x; simp
  · rw [innerVerts_of_length_le_one (Q := Q.reverse) (by simp only [List.length_reverse]; omega),
      innerVerts_of_length_le_one (Q := Q) (by omega)]

/-- For a list without repetitions, the inner vertices are the vertices other than the first and
the last. -/
theorem mem_innerVerts_iff (hQ : Q.Nodup) :
    x ∈ innerVerts Q ↔ x ∈ Q ∧ ¬ StartsAt Q x ∧ ¬ EndsAt Q x := by
  by_cases h : 2 ≤ Q.length
  · obtain ⟨a, B, c, rfl⟩ := exists_cons_append_singleton h
    rw [innerVerts_cons_append_singleton, List.mem_toFinset, startsAt_cons,
      endsAt_cons_of_ne_nil (by simp), endsAt_append_of_ne_nil (by simp), endsAt_singleton]
    have hQ' := hQ
    rw [List.nodup_cons, List.nodup_append] at hQ'
    constructor
    · intro hx
      refine ⟨by simp [hx], fun hax => hQ'.1 (by simp [hax, hx]), fun hcx => ?_⟩
      exact hQ'.2.2.2 x hx c (List.mem_singleton_self c) hcx.symm
    · rintro ⟨hx, hax, hcx⟩
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact absurd rfl hax
      · exact hx
      · exact absurd rfl hcx
  · rw [innerVerts_of_length_le_one (Q := Q) (by omega)]
    simp only [Finset.notMem_empty, false_iff, not_and, not_not]
    intro hx
    match Q, h with
    | [], _ => simp at hx
    | [a], _ => simp at hx; simp [hx]
    | _ :: _ :: _, h => simp at h

/-- Internal disjointness passes to subgraphs. -/
theorem InternallyDisjoint.mono (h : InternallyDisjoint Q F) (hF : F'.IsSubgraph F) :
    InternallyDisjoint Q F' :=
  Disjoint.mono_right hF.1 h

/-- A path (list without repetitions) is internally disjoint from `F` iff every vertex of it in
`F` is its first or its last vertex. -/
theorem internallyDisjoint_iff (hQ : Q.Nodup) :
    InternallyDisjoint Q F ↔ ∀ x ∈ Q, x ∈ F.verts → StartsAt Q x ∨ EndsAt Q x := by
  unfold InternallyDisjoint
  rw [Finset.disjoint_left]
  constructor
  · intro h x hx hxF
    by_contra hc
    rw [not_or] at hc
    exact h ((mem_innerVerts_iff hQ).2 ⟨hx, hc.1, hc.2⟩) hxF
  · intro h x hx hxF
    obtain ⟨hxQ, hs, he⟩ := (mem_innerVerts_iff hQ).1 hx
    rcases h x hxQ hxF with h' | h'
    · exact hs h'
    · exact he h'

/-- The reversed list is internally disjoint from the same subgraphs. -/
@[simp] theorem internallyDisjoint_reverse :
    InternallyDisjoint Q.reverse F ↔ InternallyDisjoint Q F := by
  simp [InternallyDisjoint]

end InnerVerts


/-! ### Cycles, acyclicity and strong connectivity -/

section Cycles

variable {D D' : Digraph V} {C : List V}

/-- The list of a cycle is a path. -/
theorem IsCycle.isPath (h : IsCycle D C) : IsPath D C := h.2.1

/-- A cycle has at least two vertices. -/
theorem IsCycle.two_le_length (h : IsCycle D C) : 2 ≤ C.length := h.1

/-- A cycle of a subgraph is a cycle of the digraph. -/
theorem IsCycle.mono (hD : D.IsSubgraph D') (h : IsCycle D C) : IsCycle D' C :=
  ⟨h.1, IsPath.mono hD h.2.1, let ⟨a, b, ha, hb, hab⟩ := h.2.2; ⟨a, b, ha, hb, hD.2 hab⟩⟩

/-- A subgraph of an acyclic digraph is acyclic. -/
theorem IsAcyclic.anti (hD : D.IsSubgraph D') (h : IsAcyclic D') : IsAcyclic D :=
  fun C hC => h C (IsCycle.mono hD hC)

/-- The reversed list of a cycle of `D` is a cycle of `D^rev` (by the claim
`sec_prelim_digraphs.rev_path`, taken as the argument `hC`). -/
theorem IsCycle.reverse [DecidableEq V] (hC : Paper.Statements.sec_prelim_digraphs.rev_path)
    (h : IsCycle D C) : IsCycle D.rev C.reverse := by
  obtain ⟨h1, h2, a, b, ha, hb, hab⟩ := h
  exact ⟨by simpa using h1, IsPath.reverse hC h2, b, a, by simpa using hb, by simpa using ha,
    by simpa using hab⟩

/-- `C^rev` is a cycle of `D^rev` iff `C` is a cycle of `D` (by the claim
`sec_prelim_digraphs.rev_path`, taken as the argument `hC`). -/
theorem isCycle_reverse_rev [DecidableEq V] (hC : Paper.Statements.sec_prelim_digraphs.rev_path) :
    IsCycle D.rev C.reverse ↔ IsCycle D C :=
  ⟨fun h => by simpa using IsCycle.reverse hC h, IsCycle.reverse hC⟩

/-- `D^rev` is acyclic iff `D` is acyclic (by the claim `sec_prelim_digraphs.rev_path`, taken as the
argument `hC`). -/
theorem isAcyclic_rev_iff [DecidableEq V] (hC : Paper.Statements.sec_prelim_digraphs.rev_path) :
    IsAcyclic D.rev ↔ IsAcyclic D := by
  constructor
  · intro h C hC'; exact h _ (IsCycle.reverse hC hC')
  · intro h C hC'
    have := IsCycle.reverse hC hC'
    rw [Digraph.rev_rev] at this
    exact h _ this

/-- The reverse of a strongly connected digraph is strongly connected (by the claim
`sec_prelim_digraphs.rev_path`, taken as the argument `hC`). -/
theorem IsStronglyConnected.rev [DecidableEq V] (hC : Paper.Statements.sec_prelim_digraphs.rev_path)
    (h : IsStronglyConnected D) : IsStronglyConnected D.rev :=
  ⟨h.1, fun u hu v hv => Reachable.rev hC (h.2 v hv u hu)⟩

/-- `D^rev` is strongly connected iff `D` is (by the claim `sec_prelim_digraphs.rev_path`, taken as
the argument `hC`). -/
theorem isStronglyConnected_rev_iff [DecidableEq V]
    (hC : Paper.Statements.sec_prelim_digraphs.rev_path) :
    IsStronglyConnected D.rev ↔ IsStronglyConnected D :=
  ⟨fun h => by simpa using IsStronglyConnected.rev hC h, IsStronglyConnected.rev hC⟩

end Cycles

end Paper.Lib
