import Paper.Defs.Prep
import Paper.Statements.Prep
import Paper.Lib.Linkages
import Mathlib.Data.List.NodupEquivFin

/-!
# Helpers for the proofs of Sections 7 and 8

General facts about lists, finite sets and paths used in the proofs of `Paper.Proofs.AnchorPrep1`.
No claim of the paper is stated here. The helpers that use a claim take it as their first argument:
`seg_nodup` takes `sec_prep_ears.segments_blocks` (segments are paths). The proofs that need the facts of
`lem_prep_size.step_1` take `lem_prep_size` and project them out of its first part.
-/

namespace Paper.Lib.AnchorPrep1

open Paper.Defs

variable {V : Type} [DecidableEq V]

/-- Counting the meeting pairs by their second coordinate: the number of pairs `(P, Q) ∈ T × C` with a
common vertex is the sum over `Q ∈ C` of the number of paths of `T` that `Q` meets. -/
theorem card_meetPairs (T C : Finset (List V)) :
    (meetPairs T C).card = ∑ Q ∈ C, meetCount Q T := by
  classical
  unfold meetPairs meetCount
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun P _ => ?_
  have : (∃ v ∈ P, v ∈ Q) ↔ (∃ v ∈ Q, v ∈ P) :=
    ⟨fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩, fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩⟩
  simp only [this]

/-- A non-empty list without repetitions is a subpath of itself (`Q = Q[st(Q), en(Q)]`). -/
theorem isSubpath_self {Q : List V} (hQ : Q.Nodup) (hne : Q ≠ []) : IsSubpath Q Q := by
  obtain ⟨a, ha⟩ := Paper.Lib.exists_startsAt hne
  obtain ⟨b, hb⟩ := Paper.Lib.exists_endsAt hne
  refine ⟨a, b, Paper.Lib.StartsAt.mem ha, ?_, (Paper.Lib.subpath_eq_self hQ ha hb).symm⟩
  by_cases hab : a = b
  · exact Or.inl hab
  · exact Or.inr (Paper.Lib.StartsAt.precedes ha (Paper.Lib.EndsAt.mem hb) hab)

/-- Under the standing assumptions of Section 8, the linked set `A` lies in `V(D)` (as `A ⊆ V(P)` and `P` is
a path of `D`). -/
theorem standing_A_subset {D : Digraph V} {I : PrepInput V} {J : Finset (Fin I.n × Fin I.n)}
    (hS : IsPrepStanding D I J) : I.A ⊆ D.verts := by
  intro a ha
  have := hS.2.2.2.2.2.2.1 ha
  exact Paper.Lib.IsPath.mem_verts hS.2.2.2.2.2.1 (List.mem_toFinset.1 this)

/-- A list meets another one iff their vertex sets are not disjoint. -/
theorem not_disjoint_iff_exists {Q X : List V} :
    ¬ Disjoint Q.toFinset X.toFinset ↔ ∃ v ∈ X, v ∈ Q := by
  rw [Finset.not_disjoint_iff]
  simp only [List.mem_toFinset]
  exact ⟨fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩, fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩⟩

/-- `meetCount` as the number of paths whose vertex set is not disjoint from the list. -/
theorem meetCount_eq_card_filter (X : List V) (R : Finset (List V)) :
    meetCount X R = (R.filter (fun Q => ¬ Disjoint Q.toFinset X.toFinset)).card := by
  unfold meetCount
  congr 1
  exact Finset.filter_congr (fun Q _ => not_disjoint_iff_exists.symm)

/-- A list without vertices meets no path. -/
theorem meetCount_nil (R : Finset (List V)) : meetCount ([] : List V) R = 0 := by
  unfold meetCount; simp

/-- `spanA P A k k'` is a sublist of `P`. -/
theorem spanA_sublist (P : List V) (A : Finset V) (k k' : ℕ) : (spanA P A k k').Sublist P := by
  unfold spanA
  split
  · exact Paper.Lib.subpath_sublist _ _ _
  · exact List.nil_sublist _

/-- Under the standing assumptions, every segment `W_i`, `i < n_g`, has no repeated vertex, as it is a path
of `D` (derived from the claim `sec_prep_ears.segments_blocks`, taken as the argument `hC`). -/
theorem seg_nodup (hC : Paper.Statements.sec_prep_ears.segments_blocks) {D : Digraph V} {I : PrepInput V}
    {J : Finset (Fin I.n × Fin I.n)} (hS : IsPrepStanding D I J) {i : ℕ} (hi : i < I.ng) :
    (I.seg i).Nodup :=
  ((hC V D I J hS).2.1 i hi).1.2

/-- The vertices of a trim are vertices of the path (by the definition of `trim`, a subpath or `[]`). -/
theorem mem_of_mem_trim {Q : List V} {S T : Finset V} {v : V} (h : v ∈ trim Q S T) : v ∈ Q := by
  unfold trim at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · exact Paper.Lib.mem_of_mem_subpath h

/-- In a list `a ++ b ++ c` without repetitions, `a` and `c` have no common vertex. -/
theorem disjoint_of_nodup_append3 {a b c : List V} (h : (a ++ b ++ c).Nodup) :
    Disjoint a.toFinset c.toFinset := by
  rw [Finset.disjoint_left]
  intro x hxa hxc
  rw [List.mem_toFinset] at hxa hxc
  rw [List.append_assoc, List.nodup_append] at h
  exact h.2.2 x hxa x (List.mem_append_right _ hxc) rfl

/-- In a list `a ++ b ++ c` without repetitions, `a` and `b` have no common vertex. -/
theorem disjoint_of_nodup_append3_left {a b c : List V} (h : (a ++ b ++ c).Nodup) :
    Disjoint a.toFinset b.toFinset := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  rw [List.mem_toFinset] at hxa hxb
  rw [List.append_assoc, List.nodup_append] at h
  exact h.2.2 x hxa x (List.mem_append_left _ hxb) rfl

/-- In a list `a ++ b ++ c` without repetitions, `b` and `c` have no common vertex. -/
theorem disjoint_of_nodup_append3_right {a b c : List V} (h : (a ++ b ++ c).Nodup) :
    Disjoint b.toFinset c.toFinset := by
  rw [Finset.disjoint_left]
  intro x hxb hxc
  rw [List.mem_toFinset] at hxb hxc
  rw [List.append_assoc, List.nodup_append, List.nodup_append] at h
  exact h.2.1.2.2 x hxb x hxc rfl

/-- A heavy list (one that meets at least `F/r` paths of `𝓛_i`) is non-empty when `F > 0`. -/
theorem ne_nil_of_heavy {F r : ℕ} {X : List V} {L : Finset (List V)}
    (hF : 0 < F) (h : F ≤ r * meetCount X L) : X ≠ [] := by
  rintro rfl
  rw [Paper.Lib.AnchorPrep1.meetCount_nil] at h
  omega

omit [DecidableEq V] in
/-- `K₁ > 0` gives `F > 0`, as `K₁ = 2γ₁F`. -/
theorem F_pos_of_K1_pos {I : PrepInput V} (h : 0 < I.K1) : 0 < I.F := by
  change 0 < prepK1 I.n I.g I.w I.ℓ at h
  unfold prepK1 at h
  change 0 < prepF I.n I.g I.w I.ℓ
  rcases Nat.eq_zero_or_pos (prepF I.n I.g I.w I.ℓ) with h0 | h0
  · rw [h0] at h; simp at h
  · exact h0

/-! ### Lists: sublists, windows, infixes -/

theorem idxOf_lt_of_sublist {l P : List V} (h : l.Sublist P) (hP : P.Nodup) {i j : ℕ} (hij : i < j)
    (hj : j < l.length) : P.idxOf (l[i]'(by omega)) < P.idxOf l[j] := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1 h
  have hi' := hf ⟨i, by omega⟩
  have hj' := hf ⟨j, hj⟩
  simp only [List.get_eq_getElem] at hi' hj'
  rw [hi', hj', List.Nodup.idxOf_getElem hP, List.Nodup.idxOf_getElem hP]
  have : (⟨i, by omega⟩ : Fin l.length) < ⟨j, hj⟩ := by simp [Fin.lt_def]; omega
  exact f.lt_iff_lt.2 this

theorem idxOf_le_of_sublist {l P : List V} (h : l.Sublist P) (hP : P.Nodup) {i j : ℕ} (hij : i ≤ j)
    (hj : j < l.length) : P.idxOf (l[i]'(by omega)) ≤ P.idxOf l[j] := by
  rcases Nat.lt_or_eq_of_le hij with h' | rfl
  · exact (idxOf_lt_of_sublist h hP h' hj).le
  · exact le_rfl

theorem idxOf_lt_iff_of_sublist {l P : List V} (h : l.Sublist P) (hP : P.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) : P.idxOf l[i] < P.idxOf l[j] ↔ i < j := by
  constructor
  · intro hlt
    by_contra hc
    have := idxOf_le_of_sublist h hP (not_lt.1 hc) hi
    omega
  · intro hij; exact idxOf_lt_of_sublist h hP hij hj

theorem idxOf_le_iff_of_sublist {l P : List V} (h : l.Sublist P) (hP : P.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) : P.idxOf l[i] ≤ P.idxOf l[j] ↔ i ≤ j := by
  rw [← not_lt, idxOf_lt_iff_of_sublist h hP hj hi, not_lt]

theorem mem_aAlong {P : List V} {A : Finset V} {v : V} : v ∈ aAlong P A ↔ v ∈ P ∧ v ∈ A := by
  unfold aAlong; simp

theorem aAlong_sublist (P : List V) (A : Finset V) : (aAlong P A).Sublist P := List.filter_sublist

theorem length_aAlong {P : List V} {A : Finset V} (hP : P.Nodup) (hA : A ⊆ P.toFinset) :
    (aAlong P A).length = A.card := by
  have hnd : (aAlong P A).Nodup := (aAlong_sublist P A).nodup hP
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  rw [List.mem_toFinset, mem_aAlong]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.1 (hA h), h⟩⟩

theorem spanA_eq {P : List V} {A : Finset V} {k k' : ℕ} (hk : k ≤ k') (hk' : k' < (aAlong P A).length) :
    spanA P A k k' = subpath P ((aAlong P A)[k]'(by omega)) (aAlong P A)[k'] := by
  unfold spanA
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hk']

/-- `Q[u',v'] ⊆ Q[u,v]` (as an infix) when `u'`, `v'` lie between `u` and `v`. -/
theorem subpath_infix_subpath {Q : List V} {u v u' v' : V} (hu : Q.idxOf u ≤ Q.idxOf u')
    (hu' : Q.idxOf u' ≤ Q.idxOf v' + 1) (hv : Q.idxOf v' ≤ Q.idxOf v) :
    subpath Q u' v' <:+: subpath Q u v := by
  rw [Paper.Lib.subpath_def, Paper.Lib.subpath_def]
  set X := Q.drop (Q.idxOf u)
  have hX : Q.drop (Q.idxOf u') = X.drop (Q.idxOf u' - Q.idxOf u) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hX]
  have : (X.drop (Q.idxOf u' - Q.idxOf u)).take (Q.idxOf v' + 1 - Q.idxOf u') =
      ((X.take (Q.idxOf v + 1 - Q.idxOf u)).drop (Q.idxOf u' - Q.idxOf u)).take
        (Q.idxOf v' + 1 - Q.idxOf u') := by
    rw [List.drop_take, List.take_take]
    congr 1; omega
  rw [this]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- Membership in a window of a list without repetitions. -/
theorem mem_take_drop_iff {l : List V} (hl : l.Nodup) {k n : ℕ} {v : V} :
    v ∈ (l.drop k).take n ↔ v ∈ l ∧ k ≤ l.idxOf v ∧ l.idxOf v < k + n := by
  constructor
  · intro hv
    rw [List.mem_iff_getElem] at hv
    obtain ⟨m, hm, rfl⟩ := hv
    rw [List.length_take, List.length_drop] at hm
    rw [List.getElem_take, List.getElem_drop]
    refine ⟨List.getElem_mem _, ?_, ?_⟩ <;> rw [List.Nodup.idxOf_getElem hl] <;> omega
  · rintro ⟨hv, h1, h2⟩
    rw [List.mem_iff_getElem]
    have hlt := List.idxOf_lt_length_of_mem hv
    refine ⟨l.idxOf v - k, by rw [List.length_take, List.length_drop]; omega, ?_⟩
    rw [List.getElem_take, List.getElem_drop]
    simp only [show k + (l.idxOf v - k) = l.idxOf v by omega, List.getElem_idxOf]

/-- The vertices of `A` on `spanA P A k k'` are the entries `k, …, k'` of `aAlong P A`, so there are
`k' + 1 - k` of them. -/
theorem card_inter_spanA {P : List V} {A : Finset V} (hP : P.Nodup) {k k' : ℕ} (hk : k ≤ k')
    (hk' : k' < (aAlong P A).length) : (A ∩ (spanA P A k k').toFinset).card = k' + 1 - k := by
  have hsub := aAlong_sublist P A
  have hnd : (aAlong P A).Nodup := hsub.nodup hP
  have heq : A ∩ (spanA P A k k').toFinset = (((aAlong P A).drop k).take (k' + 1 - k)).toFinset := by
    ext v
    rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset, spanA_eq hk hk',
      Paper.Lib.mem_subpath_iff hP, mem_take_drop_iff hnd]
    constructor
    · rintro ⟨hvA, hvP, h1, h2⟩
      have hval : v ∈ (aAlong P A) := mem_aAlong.2 ⟨hvP, hvA⟩
      have hm := List.idxOf_lt_length_of_mem hval
      have hv' : (aAlong P A)[(aAlong P A).idxOf v] = v := List.getElem_idxOf hm
      rw [← hv'] at h1 h2
      rw [idxOf_le_iff_of_sublist hsub hP (by omega) hm] at h1
      rw [idxOf_le_iff_of_sublist hsub hP hm hk'] at h2
      exact ⟨hval, h1, by omega⟩
    · rintro ⟨hval, h1, h2⟩
      have hm := List.idxOf_lt_length_of_mem hval
      have hv' : (aAlong P A)[(aAlong P A).idxOf v] = v := List.getElem_idxOf hm
      obtain ⟨hvP, hvA⟩ := mem_aAlong.1 hval
      refine ⟨hvA, hvP, ?_, ?_⟩
      · rw [← hv', idxOf_le_iff_of_sublist hsub hP (by omega) hm]; exact h1
      · rw [← hv', idxOf_le_iff_of_sublist hsub hP hm hk']; omega
  rw [heq, List.toFinset_card_of_nodup ((List.drop_sublist _ _).nodup hnd |> (List.take_sublist _ _).nodup),
    List.length_take, List.length_drop]
  omega


/-- The index of the entry at position `n` of `s ++ X ++ t`, for a list without repetitions. -/
theorem idxOf_of_infix_split {s X t : List V} (h : (s ++ X ++ t).Nodup) {i : ℕ} (hi : i < X.length) :
    (s ++ X ++ t).idxOf X[i] = s.length + i := by
  have hlt : s.length + i < (s ++ X ++ t).length := by simp; omega
  have : (s ++ X ++ t)[s.length + i] = X[i] := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp
  rw [← this, List.Nodup.idxOf_getElem h]

/-- A non-empty infix `X` of a list `W` without repetitions splits `W` as the part before the first
vertex of `X`, `X`, and the part after the last vertex of `X`. -/
theorem eq_take_append_append_drop {W X : List V} (hW : W.Nodup) (hX : X <:+: W) {x y : V}
    (hx : X.head? = some x) (hy : X.getLast? = some y) :
    W = W.take (W.idxOf x) ++ X ++ W.drop (W.idxOf y + 1) := by
  obtain ⟨s, t, rfl⟩ := hX
  have hne : X ≠ [] := by rintro rfl; simp at hx
  have hlen : 0 < X.length := List.length_pos_iff.2 hne
  have hx' : X[0] = x := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at hx; exact Option.some_injective _ hx
  have hy' : X[X.length - 1] = y := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hy
    exact Option.some_injective _ hy
  rw [← hx', ← hy', idxOf_of_infix_split hW hlen, idxOf_of_infix_split hW (by omega)]
  rw [Nat.add_zero, List.append_assoc, List.take_left' rfl,
    show s.length + (X.length - 1) + 1 = (s ++ X).length by simp; omega,
    ← List.append_assoc, List.drop_left' rfl]

/-- A non-empty infix `B` of a list `W` without repetitions all of whose vertices have index less than `k`
is an infix of `W.take k`. -/
theorem infix_take_of_idxOf_lt {W B : List V} (hW : W.Nodup) (hB : B <:+: W) (hne : B ≠ [])
    {k : ℕ} (h : ∀ a ∈ B, W.idxOf a < k) : B <:+: W.take k := by
  obtain ⟨u, v, rfl⟩ := hB
  have hlen : 0 < B.length := List.length_pos_iff.2 hne
  have hl := h (B[B.length - 1]'(by omega)) (List.getElem_mem _)
  rw [idxOf_of_infix_split hW (by omega)] at hl
  rw [List.take_append, List.take_of_length_le (by simp; omega)]
  exact ⟨u, v.take (k - (u ++ B).length), by simp⟩

/-- A non-empty infix `B` of a list `W` without repetitions all of whose vertices have index at least `k`
is an infix of `W.drop k`. -/
theorem infix_drop_of_le_idxOf {W B : List V} (hW : W.Nodup) (hB : B <:+: W) (hne : B ≠ [])
    {k : ℕ} (h : ∀ a ∈ B, k ≤ W.idxOf a) : B <:+: W.drop k := by
  obtain ⟨u, v, rfl⟩ := hB
  have hlen : 0 < B.length := List.length_pos_iff.2 hne
  have hl := h (B[0]'hlen) (List.getElem_mem _)
  rw [idxOf_of_infix_split hW hlen, Nat.add_zero] at hl
  rw [List.append_assoc, List.drop_append_of_le_length hl]
  exact ⟨u.drop k, v, by simp⟩

/-- Precedence along a chain of non-empty lists in which consecutive lists are ordered. -/
theorem precedes_chain {W : List V} (hW : W.Nodup) (X : ℕ → List V) (m : ℕ)
    (hne : ∀ j ≤ m, X j ≠ [])
    (hc : ∀ j < m, ∀ x ∈ X j, ∀ y ∈ X (j + 1), Precedes W x y) :
    ∀ j j', j < j' → j' ≤ m → ∀ x ∈ X j, ∀ y ∈ X j', Precedes W x y := by
  intro j j' hjj' hj'
  induction j' with
  | zero => omega
  | succ j' ih =>
    intro x hx y hy
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hjj') with hlt | rfl
    · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (hne j' (by omega))
      exact Paper.Lib.Precedes.trans hW (ih hlt (by omega) x hx z hz) (hc j' (by omega) z hz y hy)
    · exact hc j (by omega) x hx y hy


/-- Entries of a sublist of a list without repetitions are equal or in the same order in the list. -/
theorem eq_or_precedes_of_sublist {l P : List V} (h : l.Sublist P) (hP : P.Nodup) {i j : ℕ} (hij : i ≤ j)
    (hj : j < l.length) : l[i]'(by omega) = l[j] ∨ Precedes P (l[i]'(by omega)) l[j] := by
  rcases Nat.lt_or_eq_of_le hij with h' | rfl
  · right
    rw [Paper.Lib.precedes_iff_idxOf hP]
    exact ⟨h.subset (List.getElem_mem _), h.subset (List.getElem_mem _), idxOf_lt_of_sublist h hP h' hj⟩
  · left; rfl

/-! ### Counting paths that meet a vertex set -/

/-- If the lists `g a`, `a ∈ S`, are pairwise disjoint, then at most `|Z|` of them meet `Z`. -/
theorem card_filter_meets_le {α : Type} [DecidableEq α] (S : Finset α) (g : α → List V)
    (hdis : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (g a).toFinset (g b).toFinset) (Z : Finset V) :
    (S.filter (fun a => ¬ Disjoint (g a).toFinset Z)).card ≤ Z.card := by
  classical
  set T := S.filter (fun a => ¬ Disjoint (g a).toFinset Z)
  calc T.card = ∑ a ∈ T, 1 := (Finset.card_eq_sum_ones T)
    _ ≤ ∑ a ∈ T, ((g a).toFinset ∩ Z).card := by
      refine Finset.sum_le_sum fun a ha => ?_
      obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 ha).2
      exact Finset.card_pos.2 ⟨v, Finset.mem_inter.2 ⟨hv1, hv2⟩⟩
    _ = (T.biUnion (fun a => (g a).toFinset ∩ Z)).card := by
      rw [Finset.card_biUnion]
      intro a ha b hb hab
      exact Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left
          (hdis a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab))
    _ ≤ Z.card := Finset.card_le_card (Finset.biUnion_subset.2 fun a _ => Finset.inter_subset_right)

/-- One of more than `|Z|` pairwise disjoint paths avoids `Z`. -/
theorem exists_avoid_of_card_lt {D : Digraph V} {R : Finset (List V)} (hR : IsLinkage D R)
    {Z : Finset V} (h : Z.card < R.card) : ∃ P ∈ R, Disjoint P.toFinset Z := by
  classical
  by_contra hc
  push Not at hc
  have hle := card_filter_meets_le R id (fun a ha b hb hab => hR.2 ha hb hab) Z
  simp only [id] at hle
  rw [Finset.filter_true_of_mem (fun P hP => hc P hP)] at hle
  omega

/-- Reversing the paths of a family does not change how many of them meet a vertex set. -/
theorem meetSetCount_linkRev (X : Finset V) (Y : Finset (List V)) :
    meetSetCount X (linkRev Y) = meetSetCount X Y := by
  unfold meetSetCount linkRev
  rw [Finset.filter_image, Finset.card_image_of_injective _ List.reverse_injective]
  congr 1
  refine Finset.filter_congr fun Q _ => ?_
  simp

end Paper.Lib.AnchorPrep1
