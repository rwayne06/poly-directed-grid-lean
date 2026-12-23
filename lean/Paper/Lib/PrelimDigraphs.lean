import Paper.Defs.Prelim
import Paper.Lib.Linkages

/-!
# Helpers for the proofs of Section 3.1 (`sec:prelim-digraphs`)

General facts about lists (indices, `List.find?`, the pairs of consecutive entries), about the
concatenation of a sequence of walks (`concatPieces`) and about the list of a cycle. None of them is
a claim of the paper.

The section "Contiguous parts of paths" identifies a non-empty contiguous part (`<:+:`) of a list
without repetitions with the subpath `Q[u,v]` between its first and last entries (a computation with
list indices), and derives from the claim `sec_prelim_digraphs.subpath_wd`, which these lemmas take as
their first argument, that such a part of a path, in particular an initial or final segment, is a
path (`isPath_of_infix`, `isPath_take`, `isPath_drop`) and a subgraph of the path
(`listGraph_isSubgraph_of_infix_path`). The proofs that take a contiguous part of a path use these
lemmas, so that `subpath_wd` is among their hypotheses; `Paper.Lib` has no unconditional version of
them.

The defining equations of the unions of families (`Paper.Lib.Digraph.biUnion_verts`,
`Paper.Lib.Digraph.biUnion_arcs`) are unfoldings of the definition `Digraph.biUnion`, not uses of the
claim `sec_prelim_digraphs.union_arcs`, which states exactly these equations and is proved by `rfl`;
proofs that use them do not take that claim as a hypothesis.
-/

namespace Paper.Lib.PrelimDigraphs

open Paper.Defs

variable {V : Type}

/-! ### Consecutive entries -/

/-- The pairs of consecutive entries of a list, by index. -/
theorem mem_listArcs_iff_getElem {l : List V} {e : V × V} :
    e ∈ listArcs l ↔ ∃ (i : ℕ) (h : i + 1 < l.length), e = (l[i], l[i + 1]) := by
  unfold listArcs
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_zip, List.length_tail] at hi
    exact ⟨i, by omega, by simp [List.getElem_zip, List.getElem_tail]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simp; omega, by simp [List.getElem_zip, List.getElem_tail]⟩

/-- The pair of the entries `i` and `i + 1` is a pair of consecutive entries. -/
theorem getElem_pair_mem_listArcs {l : List V} (i : ℕ) (h : i + 1 < l.length) :
    (l[i], l[i + 1]) ∈ listArcs l :=
  mem_listArcs_iff_getElem.2 ⟨i, h, rfl⟩

/-- The first entries of the consecutive pairs: all entries but the last. -/
theorem map_fst_listArcs (l : List V) : (listArcs l).map Prod.fst = l.dropLast := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [Paper.Lib.listArcs_cons_cons, List.map_cons, ih]
      rfl

/-! ### Indices in lists without repetitions -/

section Idx

variable [DecidableEq V]

/-- Membership in an initial segment of a list without repetitions, by index. -/
theorem mem_take_iff_idxOf {l : List V} (hl : l.Nodup) {z : V} {i : ℕ} :
    z ∈ l.take i ↔ z ∈ l ∧ l.idxOf z < i := by
  constructor
  · intro hz
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hz
    rw [List.getElem_take]
    simp only [List.length_take] at hj
    refine ⟨List.getElem_mem _, ?_⟩
    rw [List.Nodup.idxOf_getElem hl]
    omega
  · rintro ⟨hz, hlt⟩
    have hlen := List.idxOf_lt_length_of_mem hz
    rw [List.mem_iff_getElem]
    refine ⟨l.idxOf z, by simp; omega, ?_⟩
    rw [List.getElem_take]
    exact List.getElem_idxOf hlen

/-- Membership in a final segment of a list without repetitions, by index. -/
theorem mem_drop_iff_idxOf {l : List V} (hl : l.Nodup) {z : V} {i : ℕ} :
    z ∈ l.drop i ↔ z ∈ l ∧ i ≤ l.idxOf z := by
  constructor
  · intro hz
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hz
    rw [List.getElem_drop]
    simp only [List.length_drop] at hj
    refine ⟨List.getElem_mem _, ?_⟩
    rw [List.Nodup.idxOf_getElem hl]
    omega
  · rintro ⟨hz, hle⟩
    have hlen := List.idxOf_lt_length_of_mem hz
    rw [List.mem_iff_getElem]
    refine ⟨l.idxOf z - i, by simp; omega, ?_⟩
    rw [List.getElem_drop]
    simp only [show i + (l.idxOf z - i) = l.idxOf z by omega]
    exact List.getElem_idxOf hlen

/-- In a list without repetitions, two members with the same index are equal. -/
theorem eq_of_idxOf_eq {l : List V} {x y : V} (hx : x ∈ l) (hy : y ∈ l)
    (h : l.idxOf x = l.idxOf y) : x = y := by
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
  simp only [h] at h1
  exact h1.symm.trans h2

/-- If `x` is the first entry of a list without repetitions with property `p`, then no entry
before `x` has property `p`. -/
theorem not_of_precedes_find? {l : List V} (hl : l.Nodup) {p : V → Bool} {x z : V}
    (hf : l.find? p = some x) (hz : Precedes l z x) : p z = false := by
  obtain ⟨-, i, hi, rfl, hbefore⟩ := List.find?_eq_some_iff_getElem.1 hf
  have hlt := Paper.Lib.Precedes.idxOf_lt hl hz
  rw [List.Nodup.idxOf_getElem hl] at hlt
  have hzmem := Paper.Lib.Precedes.mem_left hz
  have := hbefore _ hlt
  rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem hzmem)] at this
  simpa using this

end Idx

/-! ### Iterated concatenation -/

section Concat

/-- One step of the iterated concatenation. -/
theorem concatPieces_succ (q : ℕ → List V) {n : ℕ} (hn : 1 ≤ n) :
    concatPieces q (n + 1) = concat (concatPieces q n) (q (n + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rfl

/-- The iterated concatenation only depends on the walks `q 1, …, q n`. -/
theorem concatPieces_congr {q q' : ℕ → List V} {n : ℕ}
    (h : ∀ c, 1 ≤ c → c ≤ n → q c = q' c) : concatPieces q n = concatPieces q' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h 1 le_rfl le_rfl
    · rw [concatPieces_succ q hn, concatPieces_succ q' hn,
        ih (fun c h1 h2 => h c h1 (by omega)), h (n + 1) (by omega) le_rfl]

/-- A vertex of the iterated concatenation is a vertex of one of the walks. -/
theorem mem_concatPieces {q : ℕ → List V} {n : ℕ} {x : V} (hx : x ∈ concatPieces q n) :
    ∃ c, 1 ≤ c ∧ c ≤ n ∧ x ∈ q c := by
  induction n with
  | zero => simp [concatPieces] at hx
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, le_rfl, le_rfl, hx⟩
    · rw [concatPieces_succ q hn, Paper.Lib.concat_eq, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨c, h1, h2, h3⟩ := ih hx
        exact ⟨c, h1, by omega, h3⟩
      · exact ⟨n + 1, by omega, le_rfl, List.mem_of_mem_tail hx⟩

/-- The pieces of a sequence of pieces lie in their linkages. -/
theorem IsPieceSeq.mem {L : ℕ → Finset (List V)} {r : ℕ} {q : ℕ → List V} (hq : IsPieceSeq L r q)
    {c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ r) : q c ∈ L c := by
  rcases Nat.eq_or_lt_of_le h1 with rfl | h
  · exact hq.1
  · obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
    exact (hq.2 m (by omega) (by omega)).1

end Concat


/-! ### Contiguous parts of paths -/

section Infix

variable [DecidableEq V] {D : Digraph V} {Q Y : List V}

/-- A contiguous part `Y` of a list `Q` without repetitions, from `u` to `v`, is the list
`subpath Q u v` (a computation with list indices). -/
theorem subpath_eq_of_infix_ends (hQ : Q.Nodup) (hY : Y <:+: Q) {u v : V} (hu : StartsAt Y u)
    (hv : EndsAt Y v) : subpath Q u v = Y := by
  obtain ⟨A, B, rfl⟩ := hY
  have hnd := hQ
  rw [List.append_assoc, List.nodup_append] at hnd
  have hYnd : Y.Nodup := (List.nodup_append.1 hnd.2.1).1
  have huY : u ∈ Y := Paper.Lib.StartsAt.mem hu
  have hvY : v ∈ Y := Paper.Lib.EndsAt.mem hv
  have huA : u ∉ A := fun h => hnd.2.2 u h u (List.mem_append_left _ huY) rfl
  have hvA : v ∉ A := fun h => hnd.2.2 v h v (List.mem_append_left _ hvY) rfl
  have hidx : ∀ x, x ∉ A → x ∈ Y → (A ++ Y ++ B).idxOf x = A.length + Y.idxOf x := by
    intro x hxA hxY
    rw [List.append_assoc, List.idxOf_append_of_notMem hxA, List.idxOf_append_of_mem hxY]
  have hiu : Y.idxOf u < Y.length := List.idxOf_lt_length_of_mem huY
  have hiv : Y.idxOf v < Y.length := List.idxOf_lt_length_of_mem hvY
  have hsub : subpath (A ++ Y ++ B) u v = subpath Y u v := by
    simp only [subpath]
    rw [hidx u huA huY, hidx v hvA hvY, List.append_assoc, List.drop_append,
      List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
      List.drop_append_of_le_length hiu.le,
      show A.length + Y.idxOf v + 1 - (A.length + Y.idxOf u) = Y.idxOf v + 1 - Y.idxOf u by omega,
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  rw [hsub]
  exact Paper.Lib.subpath_eq_self hYnd hu hv

/-- A non-empty contiguous part of a path of `D` is a path of `D`: it is the subpath `Q[u,v]` between
its first and last vertices (`subpath_eq_of_infix_ends`), and that subpath is a path by the claim
`sec_prelim_digraphs.subpath_wd`, which this lemma takes as its argument. -/
theorem isPath_of_infix (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) (hQ : IsPath D Q)
    (hY : Y <:+: Q) (hne : Y ≠ []) : IsPath D Y := by
  obtain ⟨u, hu⟩ := Paper.Lib.exists_startsAt hne
  obtain ⟨v, hv⟩ := Paper.Lib.exists_endsAt hne
  have huv : u = v ∨ Precedes Q u v := by
    by_cases h : u = v
    · exact Or.inl h
    · exact Or.inr (Paper.Lib.Precedes.of_infix hY
        (Paper.Lib.StartsAt.precedes hu (Paper.Lib.EndsAt.mem hv) h))
  rw [← subpath_eq_of_infix_ends (Paper.Lib.IsPath.nodup hQ) hY hu hv]
  exact (hC V D Q u v hQ (hY.subset (Paper.Lib.StartsAt.mem hu)) huv).1

/-- An initial segment `Q.take n` (`n ≠ 0`) of a path is a path: the subpath `Q[st(Q), ·]` (derived
from the claim `sec_prelim_digraphs.subpath_wd`). -/
theorem isPath_take (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) (hQ : IsPath D Q)
    {n : ℕ} (hn : n ≠ 0) : IsPath D (Q.take n) :=
  isPath_of_infix hC hQ (List.take_prefix n Q).isInfix
    (by simpa [List.take_eq_nil_iff, hn] using Paper.Lib.IsPath.ne_nil hQ)

/-- A final segment `Q.drop n` (`n < |Q|`) of a path is a path: the subpath `Q[·, en(Q)]` (derived
from the claim `sec_prelim_digraphs.subpath_wd`). -/
theorem isPath_drop (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) (hQ : IsPath D Q)
    {n : ℕ} (hn : n < Q.length) : IsPath D (Q.drop n) :=
  isPath_of_infix hC hQ (List.drop_suffix n Q).isInfix
    (by rw [ne_eq, List.drop_eq_nil_iff]; omega)

/-- A non-empty contiguous part of a path is a subgraph of the path: it is the subpath `Q[u,v]`
between its first and last vertices (`subpath_eq_of_infix_ends`), whose vertices and arcs are vertices
and arcs of `Q` by the claim `sec_prelim_digraphs.subpath_wd`, which this lemma takes as its
argument. -/
theorem listGraph_isSubgraph_of_infix_path (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hQ : IsPath D Q) (hY : Y <:+: Q) (hne : Y ≠ []) : (listGraph Y).IsSubgraph (listGraph Q) := by
  obtain ⟨u, hu⟩ := Paper.Lib.exists_startsAt hne
  obtain ⟨v, hv⟩ := Paper.Lib.exists_endsAt hne
  have huv : u = v ∨ Precedes Q u v := by
    by_cases h : u = v
    · exact Or.inl h
    · exact Or.inr (Paper.Lib.Precedes.of_infix hY
        (Paper.Lib.StartsAt.precedes hu (Paper.Lib.EndsAt.mem hv) h))
  rw [← subpath_eq_of_infix_ends (Paper.Lib.IsPath.nodup hQ) hY hu hv]
  exact (hC V D Q u v hQ (hY.subset (Paper.Lib.StartsAt.mem hu)) huv).2.2.2

end Infix

/-! ### The list of a cycle -/

section Cycle

variable [DecidableEq V] {D : Digraph V} {C : List V}

omit [DecidableEq V] in
/-- The list of a cycle closed up by its first entry. -/
theorem IsCycle.take_one (hC : IsCycle D C) : ∃ b, C.head? = some b ∧ C.take 1 = [b] := by
  obtain ⟨-, hP, a, b, -, hb, -⟩ := hC
  obtain ⟨c, T, rfl⟩ := List.exists_cons_of_ne_nil hP.1.1
  simp only [List.head?_cons, Option.some.injEq] at hb
  exact ⟨b, by simp [hb], by simp [hb]⟩

omit [DecidableEq V] in
/-- The first entries of the pairs of consecutive entries of the closed-up list of a cycle are the
entries of the cycle. -/
theorem IsCycle.map_fst_listArcs (hC : IsCycle D C) :
    (listArcs (C ++ C.take 1)).map Prod.fst = C := by
  obtain ⟨b, -, hb⟩ := IsCycle.take_one hC
  rw [Paper.Lib.PrelimDigraphs.map_fst_listArcs, hb, List.dropLast_concat]

omit [DecidableEq V] in
/-- The pairs of consecutive entries of the closed-up list of a cycle are distinct. -/
theorem IsCycle.nodup_listArcs (hC : IsCycle D C) : (listArcs (C ++ C.take 1)).Nodup :=
  List.Nodup.of_map Prod.fst (by rw [IsCycle.map_fst_listArcs hC]; exact hC.2.1.2)

/-- The arcs of the subgraph formed by a cycle: the pairs of consecutive entries of the closed-up
list (no pair is a loop). -/
theorem IsCycle.cycleGraph_arcs (hC : IsCycle D C) :
    (cycleGraph C).arcs = (listArcs (C ++ C.take 1)).toFinset := by
  have hfilt : (listArcs (C ++ C.take 1)).filter (fun e => decide (e.1 ≠ e.2)) =
      listArcs (C ++ C.take 1) := by
    rw [List.filter_eq_self]
    intro e he
    obtain ⟨b', hb', h1⟩ := IsCycle.take_one hC
    obtain ⟨-, hP, a, b, ha, hb, hab⟩ := hC
    rw [h1, Paper.Lib.mem_listArcs_append] at he
    simp only [decide_eq_true_eq]
    rcases he with he | he | ⟨he1, he2⟩
    · exact Paper.Lib.IsWalk.fst_ne_snd hP.1 he
    · simp at he
    · rw [ha] at he1
      simp only [List.head?_cons, Option.some.injEq] at he2
      rw [hb] at hb'
      cases hb'
      have := D.loopless _ hab
      rw [Option.some.injEq] at he1
      rw [← he1, ← he2]; exact this
  show ((listArcs (C ++ C.take 1)).filter (fun e => decide (e.1 ≠ e.2))).toFinset = _
  rw [hfilt]

/-- The arc from the entry `i` of a cycle to the next one (cyclically). -/
theorem IsCycle.getElem_succ_mem_arcs (hC : IsCycle D C) (i : ℕ) (hi : i < C.length) :
    (C[i], C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) ∈ (cycleGraph C).arcs := by
  rw [IsCycle.cycleGraph_arcs hC, List.mem_toFinset]
  obtain ⟨b, hb, h1⟩ := IsCycle.take_one hC
  have hlen : (C ++ C.take 1).length = C.length + 1 := by rw [h1]; simp
  have key := getElem_pair_mem_listArcs (l := C ++ C.take 1) i (by omega)
  convert key using 2
  · rw [List.getElem_append_left hi]
  · by_cases h : i + 1 < C.length
    · rw [List.getElem_append_left h]; simp only [Nat.mod_eq_of_lt h]
    · have hi1 : i + 1 = C.length := by omega
      simp only [hi1, Nat.mod_self]
      rw [List.getElem_append_right (by omega)]
      simp only [h1, Nat.sub_self, List.getElem_cons_zero]
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb
      exact Option.some_injective _ hb

end Cycle

end Paper.Lib.PrelimDigraphs
