import Paper.Defs.Time
import Paper.Statements.Time
import Paper.Lib.Paths
import Paper.Lib.Linkages
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Find

/-!
# Helpers for the proofs of Section 4 (`sec:time`)

General facts used by the proofs of `Paper.Proofs.Time` and `Paper.Proofs.Time_2`. No claim of the
paper is stated here unconditionally: the helpers whose content is a claim, or that are proved from
helpers of this kind, take the claim as their first argument and are derived from it.

* `nodup_auxSeq` takes `sec_time_cuts.seq_distinct` (line 4148) and `not_mem_residual_same` takes
  `sec_time_cuts.arcs_bipartite` (line 4146);
* the strong-component helpers take `sec_prelim_digraphs.reach_self`, `reach_iff_walk` and
  `concat_wd` (Section 3.1, lines 3237 and 3287-3288), through the transitivity of reachability.

The closed-set certificates for separators (`meets_of_closed`, `card_le_of_closed`) are the pigeonhole
count that the paper uses at lines 4356-4357 (disjoint paths that each meet `S` number at most `|S|`),
applied to explicit sets; they serve only to verify the explicit figures. Likewise
`mem_of_reachable_of_closed` (a vertex set closed under the arcs of a digraph contains every vertex
reachable from it) is used only to compute reachability in the explicit digraphs `Γ - e` and `Γ - e - S`
of the figures; the paper's claim of this kind, line 4212 (`sec_time_cuts.cut_reach_closed`), concerns
the cuts of `𝓝` and is taken as a hypothesis wherever the proofs use it.

* the auxiliary sequence `auxSeq` of a list: length, entries at even and odd positions, membership,
  absence of repetitions, the pairs of consecutive entries;
* a property that passes along every pair of consecutive entries of a list passes from an entry to
  every later entry;
* a downward closed set of positions `0, …, n-1` is an initial segment; filtering a list by a
  property that holds exactly on an initial segment of positions gives that segment;
* strong components: every vertex lies in one, two of them sharing a vertex are equal, and any two
  of their vertices are mutually reachable;
* a family of pairwise disjoint lists each meeting a set `S` has at most `|S|` members;
* a set `Z` closed under the arcs of a digraph contains everything reachable from it; closed sets as
  certificates for separators and for `G`-minimality (used to verify the explicit figures);
* positions in lists without repetitions (`take`, `drop`, consecutive entries);
* deleting an arc, the digraph `D(𝓡 ∪ G)`, the four arc types of the residual digraph, the set `Z` of
  the proof of `lem:chain-of-cuts`;
* the flow interpretation: membership in `splitArcs`, values of `rowFlow`, residual arc sets; the
  numbers of arcs of `D(𝓡)` entering and leaving a vertex, for a linkage `𝓡`.
-/

set_option linter.unusedSectionVars false

namespace Paper.Lib.Time

open Paper.Defs Paper.Lib

variable {V : Type} [DecidableEq V]

/-! ### The auxiliary sequence -/

@[simp] theorem auxSeq_nil : auxSeq ([] : List V) = [] := rfl

@[simp] theorem auxSeq_cons (v : V) (Q : List V) :
    auxSeq (v :: Q) = auxNeg v :: auxPos v :: auxSeq Q := by
  simp [auxSeq]

theorem length_auxSeq (Q : List V) : (auxSeq Q).length = 2 * Q.length := by
  induction Q with
  | nil => rfl
  | cons v Q ih => rw [auxSeq_cons, List.length_cons, List.length_cons, ih, List.length_cons]; ring

theorem getElem?_auxSeq_even (Q : List V) (i : ℕ) :
    (auxSeq Q)[2 * i]? = Q[i]?.map auxNeg := by
  induction Q generalizing i with
  | nil => simp
  | cons v Q ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h2 : 2 * (i + 1) = 2 * i + 1 + 1 := by ring
      rw [auxSeq_cons, h2, List.getElem?_cons_succ, List.getElem?_cons_succ, ih,
        List.getElem?_cons_succ]

theorem getElem?_auxSeq_odd (Q : List V) (i : ℕ) :
    (auxSeq Q)[2 * i + 1]? = Q[i]?.map auxPos := by
  induction Q generalizing i with
  | nil => simp
  | cons v Q ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h2 : 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 := by ring
      rw [auxSeq_cons, h2, List.getElem?_cons_succ, List.getElem?_cons_succ, ih,
        List.getElem?_cons_succ]

theorem getElem_auxSeq_even (Q : List V) (i : ℕ) (h : 2 * i < (auxSeq Q).length) :
    (auxSeq Q)[2 * i] = auxNeg (Q[i]'(by rw [length_auxSeq] at h; omega)) := by
  have h1 := getElem?_auxSeq_even Q i
  rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by rw [length_auxSeq] at h; omega)]
    at h1
  simpa using h1

theorem getElem_auxSeq_odd (Q : List V) (i : ℕ) (h : 2 * i + 1 < (auxSeq Q).length) :
    (auxSeq Q)[2 * i + 1] = auxPos (Q[i]'(by rw [length_auxSeq] at h; omega)) := by
  have h1 := getElem?_auxSeq_odd Q i
  rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by rw [length_auxSeq] at h; omega)]
    at h1
  simpa using h1

theorem mem_auxSeq {Q : List V} {x : V} {b : Bool} : (x, b) ∈ auxSeq Q ↔ x ∈ Q := by
  induction Q with
  | nil => simp
  | cons v Q ih =>
    rw [auxSeq_cons, List.mem_cons, List.mem_cons, ih, List.mem_cons]
    cases b <;> simp [auxNeg, auxPos]

/-- The auxiliary sequence of a list without repetitions has no repetitions. Derived from the claim
`sec_time_cuts.seq_distinct` (line 4148), applied to the one-row linkage `{Q}` of the digraph formed by
the vertices and consecutive pairs of `Q`. -/
theorem nodup_auxSeq (hC : Paper.Statements.sec_time_cuts.seq_distinct) {Q : List V} (h : Q.Nodup) :
    (auxSeq Q).Nodup := by
  rcases Q with _ | ⟨a, Q⟩
  · simp
  · have hP : IsPath (listGraph (a :: Q)) (a :: Q) := isPath_listGraph_of_nodup (by simp) h
    refine hC V (listGraph (a :: Q)) (listGraph (a :: Q)) {a :: Q} (isSubgraph_refl _)
      ⟨fun Q' hQ' => ?_, by simp⟩ _ (Finset.mem_singleton_self _)
    rw [Finset.mem_singleton.1 hQ']
    exact hP

theorem listArcs_auxSeq_cons_cons (v w : V) (Q : List V) :
    listArcs (auxSeq (v :: w :: Q)) =
      (auxNeg v, auxPos v) :: (auxPos v, auxNeg w) :: listArcs (auxSeq (w :: Q)) := by
  simp only [auxSeq_cons, listArcs_cons_cons]

theorem mem_listArcs_auxSeq {Q : List V} {a : (V × Bool) × (V × Bool)} :
    a ∈ listArcs (auxSeq Q) ↔
      (∃ v ∈ Q, a = (auxNeg v, auxPos v)) ∨ (∃ e ∈ listArcs Q, a = (auxPos e.1, auxNeg e.2)) := by
  induction Q with
  | nil => simp
  | cons v Q ih =>
    cases Q with
    | nil => simp [listArcs_cons_cons]
    | cons w Q =>
      rw [listArcs_auxSeq_cons_cons, List.mem_cons, List.mem_cons, ih, listArcs_cons_cons]
      constructor
      · rintro (h | h | (⟨x, hx, h⟩ | ⟨e, he, h⟩))
        · exact Or.inl ⟨v, List.mem_cons_self, h⟩
        · exact Or.inr ⟨(v, w), List.mem_cons_self, h⟩
        · exact Or.inl ⟨x, List.mem_cons_of_mem _ hx, h⟩
        · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, h⟩
      · rintro (⟨x, hx, h⟩ | ⟨e, he, h⟩)
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl ⟨x, hx, h⟩))
        · rcases List.mem_cons.1 he with rfl | he
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr ⟨e, he, h⟩))

/-! ### Properties passing along consecutive entries -/

theorem forall_mem_of_closed {α : Type} {P : α → Prop} :
    ∀ (l : List α) (a : α), l.head? = some a → P a → (∀ e ∈ listArcs l, P e.1 → P e.2) →
      ∀ y ∈ l, P y := by
  intro l
  induction l with
  | nil => intro a h; simp at h
  | cons b l ih =>
    intro a ha hPa hcl y hy
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hPa
    · cases l with
      | nil => simp at hy
      | cons c l =>
        have hc : P c := hcl (b, c) (by simp [listArcs_cons_cons]) hPa
        exact ih c rfl hc (fun e he => hcl e (by rw [listArcs_cons_cons]; exact List.mem_cons_of_mem _ he))
          y hy

theorem precedes_closed {α : Type} {P : α → Prop} {Q : List α} {x y : α}
    (hcl : ∀ e ∈ listArcs Q, P e.1 → P e.2) (hxy : Precedes Q x y) (hx : P x) : P y := by
  obtain ⟨-, i, j, hij, hi, hj⟩ := hxy
  refine forall_mem_of_closed (Q.drop i) x (by rw [List.head?_drop]; exact hi) hx
    (fun e he => hcl e (listArcs_subset_of_infix (List.drop_suffix i Q).isInfix he)) y ?_
  exact List.mem_iff_getElem?.2 ⟨j - i, by rw [List.getElem?_drop, show i + (j - i) = j by omega]; exact hj⟩

/-- Two consecutive entries of a list without repetitions: the first precedes the second. -/
theorem precedes_of_mem_listArcs {α : Type} {Q : List α} {u v : α} (h : (u, v) ∈ listArcs Q)
    (hne : u ≠ v) : Precedes Q u v :=
  Precedes.of_infix (mem_listArcs_iff_infix.1 h) ⟨hne, 0, 1, by omega, rfl, rfl⟩

/-! ### Initial segments of positions -/

theorem exists_initial_segment (n : ℕ) (P : ℕ → Prop)
    (h : ∀ i j, i < j → j < n → P j → P i) : ∃ L ≤ n, ∀ i < n, (P i ↔ i < L) := by
  classical
  by_cases hall : ∀ i < n, P i
  · exact ⟨n, le_rfl, fun i hi => iff_of_true (hall i hi) hi⟩
  · push Not at hall
    have hex : ∃ i, i < n ∧ ¬ P i := hall
    refine ⟨Nat.find hex, (Nat.find_spec hex).1.le, fun i hi => ⟨fun hPi => ?_, fun hlt => ?_⟩⟩
    · by_contra hge
      push Not at hge
      rcases hge.lt_or_eq with hlt | heq
      · exact (Nat.find_spec hex).2 (h _ _ hlt hi hPi)
      · exact (Nat.find_spec hex).2 (heq ▸ hPi)
    · have := Nat.find_min hex hlt
      push Not at this
      exact this hi

theorem filter_eq_take {α : Type} (l : List α) (p : α → Bool) (L : ℕ)
    (h : ∀ (i : ℕ) (hi : i < l.length), (p l[i] = true ↔ i < L)) : l.filter p = l.take L := by
  induction l generalizing L with
  | nil => simp
  | cons a l ih =>
    cases L with
    | zero =>
      have ha : p a = false := by
        have := h 0 (by simp); simp at this; simpa using this
      rw [List.filter_cons_of_neg (by simp [ha]), List.take_zero]
      have := ih 0 (fun i hi => by
        have := h (i + 1) (by simp; omega); simp at this; simpa using this)
      rw [this, List.take_zero]
    | succ L =>
      have ha : p a = true := by
        have := h 0 (by simp); simpa using this
      rw [List.filter_cons_of_pos ha, List.take_succ_cons]
      rw [ih L (fun i hi => by
        have := h (i + 1) (by simp; omega); simpa using this)]

/-! ### Strong components -/

section StrongComponents

variable {W : Type} [DecidableEq W] {D : Digraph W}

theorem IsStrongComponent.reachable {X : Finset W} (hX : IsStrongComponent D X) {u v : W}
    (hu : u ∈ X) (hv : v ∈ X) : Reachable D u v :=
  Reachable.mono (induce_isSubgraph D X)
    (hX.2.1.2 u (Finset.mem_inter.2 ⟨hX.1 hu, hu⟩) v (Finset.mem_inter.2 ⟨hX.1 hv, hv⟩))

/-- Every vertex lies in a strong component (the component is the set of the vertices that reach `v`
and are reached from `v`). Uses the claims `sec_prelim_digraphs.reach_self` (line 3287, `v` reaches
itself) and `reach_iff_walk` with `concat_wd` (lines 3288 and 3237, transitivity of reachability). -/
theorem exists_isStrongComponent_mem (hS : Paper.Statements.sec_prelim_digraphs.reach_self)
    (hW : Paper.Statements.sec_prelim_digraphs.reach_iff_walk)
    (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {v : W} (hv : v ∈ D.verts) :
    ∃ X, IsStrongComponent D X ∧ v ∈ X := by
  classical
  let C := D.verts.filter (fun y => Reachable D v y ∧ Reachable D y v)
  have hvC : v ∈ C := Finset.mem_filter.2 ⟨hv, Reachable.refl hS hv, Reachable.refl hS hv⟩
  have hCD : C ⊆ D.verts := Finset.filter_subset _ _
  -- every vertex of `C` reaches `v` and is reached from `v` inside `D[C]`
  have hto : ∀ a ∈ C, Reachable (D.induce C) a v := by
    intro a ha
    obtain ⟨-, hva, hav⟩ := Finset.mem_filter.1 ha
    obtain ⟨P, hP, hPa, hPv⟩ := hav
    refine ⟨P, isPath_induce_iff.2 ⟨hP, fun z hz => ?_⟩, hPa, hPv⟩
    exact Finset.mem_filter.2 ⟨IsPath.mem_verts hP hz,
      Reachable.trans hW hC hva (IsWalk.reachable_of_mem hW hP.1 hPa hz),
      IsWalk.reachable_to_of_mem hW hP.1 hPv hz⟩
  have hfrom : ∀ a ∈ C, Reachable (D.induce C) v a := by
    intro a ha
    obtain ⟨-, hva, hav⟩ := Finset.mem_filter.1 ha
    obtain ⟨P, hP, hPv, hPa⟩ := hva
    refine ⟨P, isPath_induce_iff.2 ⟨hP, fun z hz => ?_⟩, hPv, hPa⟩
    exact Finset.mem_filter.2 ⟨IsPath.mem_verts hP hz,
      IsWalk.reachable_of_mem hW hP.1 hPv hz,
      Reachable.trans hW hC (IsWalk.reachable_to_of_mem hW hP.1 hPa hz) hav⟩
  refine ⟨C, ⟨hCD, ⟨⟨v, Finset.mem_inter.2 ⟨hv, hvC⟩⟩, fun a ha b hb => ?_⟩, ?_⟩, hvC⟩
  · exact Reachable.trans hW hC (hto a (Finset.mem_inter.1 ha).2)
      (hfrom b (Finset.mem_inter.1 hb).2)
  · intro Y hCY hYD hY
    obtain ⟨z, hzY, hzC⟩ := Finset.exists_of_ssubset hCY
    have hvY : v ∈ (D.induce Y).verts := Finset.mem_inter.2 ⟨hv, hCY.1 hvC⟩
    have hzY' : z ∈ (D.induce Y).verts := Finset.mem_inter.2 ⟨hYD hzY, hzY⟩
    exact hzC (Finset.mem_filter.2 ⟨hYD hzY,
      Reachable.mono (induce_isSubgraph D Y) (hY.2 v hvY z hzY'),
      Reachable.mono (induce_isSubgraph D Y) (hY.2 z hzY' v hvY)⟩)

/-- Two strong components that share a vertex are equal. Uses the claims
`sec_prelim_digraphs.reach_iff_walk` and `concat_wd` (lines 3288 and 3237, transitivity of
reachability). -/
theorem IsStrongComponent.eq_of_mem (hW : Paper.Statements.sec_prelim_digraphs.reach_iff_walk)
    (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {X Y : Finset W}
    (hX : IsStrongComponent D X) (hY : IsStrongComponent D Y) {v : W} (hvX : v ∈ X) (hvY : v ∈ Y) :
    X = Y := by
  have hU : IsStronglyConnected (D.induce (X ∪ Y)) := by
    have hsubX : (D.induce X).IsSubgraph (D.induce (X ∪ Y)) :=
      induce_mono D Finset.subset_union_left
    have hsubY : (D.induce Y).IsSubgraph (D.induce (X ∪ Y)) :=
      induce_mono D Finset.subset_union_right
    have hvXi : v ∈ (D.induce X).verts := Finset.mem_inter.2 ⟨hX.1 hvX, hvX⟩
    have hvYi : v ∈ (D.induce Y).verts := Finset.mem_inter.2 ⟨hY.1 hvY, hvY⟩
    have hto : ∀ a ∈ (D.induce (X ∪ Y)).verts, Reachable (D.induce (X ∪ Y)) a v := by
      intro a ha
      obtain ⟨haD, haXY⟩ := Finset.mem_inter.1 ha
      rcases Finset.mem_union.1 haXY with haX | haY
      · exact Reachable.mono hsubX (hX.2.1.2 a (Finset.mem_inter.2 ⟨haD, haX⟩) v hvXi)
      · exact Reachable.mono hsubY (hY.2.1.2 a (Finset.mem_inter.2 ⟨haD, haY⟩) v hvYi)
    have hfrom : ∀ a ∈ (D.induce (X ∪ Y)).verts, Reachable (D.induce (X ∪ Y)) v a := by
      intro a ha
      obtain ⟨haD, haXY⟩ := Finset.mem_inter.1 ha
      rcases Finset.mem_union.1 haXY with haX | haY
      · exact Reachable.mono hsubX (hX.2.1.2 v hvXi a (Finset.mem_inter.2 ⟨haD, haX⟩))
      · exact Reachable.mono hsubY (hY.2.1.2 v hvYi a (Finset.mem_inter.2 ⟨haD, haY⟩))
    exact ⟨⟨v, Finset.mem_inter.2 ⟨hX.1 hvX, Finset.mem_union_left _ hvX⟩⟩,
      fun a ha b hb => Reachable.trans hW hC (hto a ha) (hfrom b hb)⟩
  have hUD : X ∪ Y ⊆ D.verts := Finset.union_subset hX.1 hY.1
  have h1 : X ∪ Y = X := by
    by_contra hne
    exact hX.2.2 _ (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, Ne.symm hne⟩) hUD hU
  have h2 : X ∪ Y = Y := by
    by_contra hne
    exact hY.2.2 _ (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_right, Ne.symm hne⟩) hUD hU
  rw [← h1, h2]

end StrongComponents

/-! ### Disjoint lists meeting a set -/

theorem card_le_of_pairwise_disjoint_meet {L : Finset (List V)} {S : Finset V}
    (hdisj : (L : Set (List V)).Pairwise (fun Q Q' => Disjoint Q.toFinset Q'.toFinset))
    (hmeet : ∀ Q ∈ L, ∃ x ∈ Q, x ∈ S) : L.card ≤ S.card := by
  classical
  rcases L.eq_empty_or_nonempty with hL | ⟨Q₀, hQ₀⟩
  · simp [hL]
  obtain ⟨x₀, -, -⟩ := hmeet Q₀ hQ₀
  have : Nonempty V := ⟨x₀⟩
  choose! f hfQ hfS using hmeet
  refine Finset.card_le_card_of_injOn f (fun Q hQ => hfS Q hQ) (fun Q hQ Q' hQ' heq => ?_)
  by_contra hne
  exact Finset.disjoint_left.1 (hdisj hQ hQ' hne) (List.mem_toFinset.2 (hfQ Q hQ))
    (List.mem_toFinset.2 (heq ▸ hfQ Q' hQ'))

/-! ### Closed sets (certificates for the explicit figures) -/

/-- If `Z` contains `X ∖ S`, misses `Y`, and every arc with tail in `Z` and head outside `S` has its
head in `Z`, then every `X`-`Y`-walk meets `S`. -/
theorem meets_of_closed {D : Digraph V} {X Y S Z : Finset V} (hXZ : ∀ x ∈ X, x ∉ S → x ∈ Z)
    (hZY : Disjoint Z Y) (hcl : ∀ a ∈ D.arcs, a.1 ∈ Z → a.2 ∉ S → a.2 ∈ Z) {Q : List V}
    (hQ : IsWalk D Q) (hXY : IsXYPath X Y Q) : ∃ x ∈ Q, x ∈ S := by
  by_contra hno
  push Not at hno
  obtain ⟨⟨x, hxX, hx⟩, y, hyY, hy⟩ := hXY
  have hall := forall_mem_of_closed (P := fun z => z ∈ Z) Q x hx (hXZ x hxX (hno x (StartsAt.mem hx)))
    (fun e he h1 => hcl e (IsWalk.mem_arcs hQ he) h1 (hno _ (snd_mem_of_mem_listArcs he)))
  exact Finset.disjoint_left.1 hZY (hall y (EndsAt.mem hy)) hyY

/-- A certificate that an `X`-`Y`-linkage has at most `|S|` paths. -/
theorem card_le_of_closed {D : Digraph V} {X Y S Z : Finset V} (hXZ : ∀ x ∈ X, x ∉ S → x ∈ Z)
    (hZY : Disjoint Z Y) (hcl : ∀ a ∈ D.arcs, a.1 ∈ Z → a.2 ∉ S → a.2 ∈ Z) {L : Finset (List V)}
    (hL : IsXYLinkage D X Y L) : L.card ≤ S.card :=
  card_le_of_pairwise_disjoint_meet hL.1.2
    (fun Q hQ => meets_of_closed hXZ hZY hcl (hL.1.1 Q hQ).1 (hL.2 Q hQ))

/-- A certificate that `S` is an `X`-`Y`-separator. -/
theorem isSeparator_of_closed {D : Digraph V} {X Y S Z : Finset V} (hXZ : ∀ x ∈ X, x ∉ S → x ∈ Z)
    (hZY : Disjoint Z Y) (hcl : ∀ a ∈ D.arcs, a.1 ∈ Z → a.2 ∉ S → a.2 ∈ Z) :
    IsSeparator D X Y S := by
  intro Q hQ hXY
  obtain ⟨x, hxQ, hxS⟩ := meets_of_closed hXZ hZY hcl
    (IsWalk.mono (deleteVerts_isSubgraph D S) hQ.1) hXY
  exact (isPath_deleteVerts_iff.1 hQ).2 x hxQ hxS

/-- A set closed under the arcs of `D` contains every vertex reachable from one of its vertices. -/
theorem mem_of_reachable_of_closed {D : Digraph V} {Z : Finset V}
    (hcl : ∀ a ∈ D.arcs, a.1 ∈ Z → a.2 ∈ Z) {u v : V} (h : Reachable D u v) (hu : u ∈ Z) :
    v ∈ Z := by
  obtain ⟨Q, hQ, hQu, hQv⟩ := h
  exact forall_mem_of_closed (P := fun z => z ∈ Z) Q u hQu hu
    (fun e he h1 => hcl e (IsPath.mem_arcs hQ he) h1) v (EndsAt.mem hQv)

/-! ### Positions in lists without repetitions -/

theorem mem_take_iff_idxOf_lt {Q : List V} (hQ : Q.Nodup) {x : V} {n : ℕ} :
    x ∈ Q.take n ↔ x ∈ Q ∧ Q.idxOf x < n := by
  constructor
  · intro hx
    have hxQ := List.mem_of_mem_take hx
    refine ⟨hxQ, ?_⟩
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.1 hx
    rw [List.length_take] at hi
    rw [List.getElem_take] at hix
    rw [← hix, List.Nodup.idxOf_getElem hQ]
    omega
  · rintro ⟨hx, hlt⟩
    have hl := List.idxOf_lt_length_of_mem hx
    refine List.mem_iff_getElem.2 ⟨Q.idxOf x, by rw [List.length_take]; omega, ?_⟩
    rw [List.getElem_take, List.getElem_idxOf]

theorem mem_drop_iff_idxOf_ge {Q : List V} (hQ : Q.Nodup) {x : V} {n : ℕ} :
    x ∈ Q.drop n ↔ x ∈ Q ∧ n ≤ Q.idxOf x := by
  constructor
  · intro hx
    have hxQ := List.mem_of_mem_drop hx
    refine ⟨hxQ, ?_⟩
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.1 hx
    rw [List.getElem_drop] at hix
    rw [← hix, List.Nodup.idxOf_getElem hQ]
    omega
  · rintro ⟨hx, hle⟩
    have hl := List.idxOf_lt_length_of_mem hx
    refine List.mem_iff_getElem.2 ⟨Q.idxOf x - n, by rw [List.length_drop]; omega, ?_⟩
    rw [List.getElem_drop]
    simp only [show n + (Q.idxOf x - n) = Q.idxOf x by omega]
    exact List.getElem_idxOf hl

theorem idxOf_snd_of_mem_listArcs {Q : List V} (hQ : Q.Nodup) {f : V × V} (hf : f ∈ listArcs Q) :
    Q.idxOf f.2 = Q.idxOf f.1 + 1 := by
  obtain ⟨i, hi, hfi⟩ := List.mem_iff_getElem.1 hf
  unfold listArcs at hi hfi
  rw [List.getElem_zip] at hfi
  rw [← hfi]
  simp only [List.getElem_tail]
  rw [List.Nodup.idxOf_getElem hQ, List.Nodup.idxOf_getElem hQ]

/-! ### Deleting an arc; the digraph `D(𝓡 ∪ G)`; the residual digraph -/

theorem isPath_deleteArc_iff {D : Digraph V} {e : V × V} {Q : List V} :
    IsPath (D.deleteArc e) Q ↔ IsPath D Q ∧ e ∉ listArcs Q := by
  unfold IsPath
  rw [isWalk_iff_listArcs, isWalk_iff_listArcs]
  simp only [Digraph.deleteArc, Finset.mem_erase]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, h3⟩
    exact ⟨⟨⟨h0, h1, fun f hf => (h2 f hf).2⟩, h3⟩, fun he => (h2 e he).1 rfl⟩
  · rintro ⟨⟨⟨h0, h1, h2⟩, h3⟩, he⟩
    exact ⟨⟨h0, h1, fun f hf => ⟨fun hfe => he (hfe ▸ hf), h2 f hf⟩⟩, h3⟩

theorem linkVerts_subset_linkUnion (R : Finset (List V)) (G : Digraph V) :
    linkVerts R ⊆ (linkUnion R G).verts :=
  (Finset.subset_union_left : linkVerts R ⊆ (linkUnion R G).verts)

theorem verts_subset_linkUnion (R : Finset (List V)) (G : Digraph V) :
    G.verts ⊆ (linkUnion R G).verts :=
  Finset.subset_union_right

theorem mem_linkUnion_arcs {R : Finset (List V)} {G : Digraph V} {e : V × V} :
    e ∈ (linkUnion R G).arcs ↔ e ∈ (linkGraph R).arcs ∨ e ∈ G.arcs :=
  Finset.mem_union

theorem resN1_subset (R : Finset (List V)) (G : Digraph V) : resN1 R ⊆ (residual R G).arcs :=
  fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))

theorem resN2_subset (R : Finset (List V)) (G : Digraph V) : resN2 R ⊆ (residual R G).arcs :=
  fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))

theorem resN3_subset (R : Finset (List V)) (G : Digraph V) : resN3 R G ⊆ (residual R G).arcs :=
  fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)

theorem resN4_subset (R : Finset (List V)) (G : Digraph V) : resN4 G ⊆ (residual R G).arcs :=
  fun _ h => Finset.mem_union_right _ h

theorem mem_residual_verts {R : Finset (List V)} {G : Digraph V} {a : V × Bool} :
    a ∈ (residual R G).verts ↔ a.1 ∈ (linkUnion R G).verts := by
  simp [Paper.Defs.residual]

theorem auxSeq_append (l₁ l₂ : List V) : auxSeq (l₁ ++ l₂) = auxSeq l₁ ++ auxSeq l₂ :=
  List.flatMap_append

/-- The image in the residual digraph of a path `a, M, b` of `G` whose inner vertices are off the
rows: `a^+, m₁^-, m₁^+, …, b^-` is a chain of arcs of types (N4) and (N3). -/
theorem isChain_residual_of_chain {R : Finset (List V)} {G : Digraph V} :
    ∀ (M : List V) (a b : V), (a :: (M ++ [b])).IsChain (fun x y => (x, y) ∈ G.arcs) →
      (∀ m ∈ M, m ∈ (linkUnion R G).verts ∧ m ∉ linkVerts R) →
      (auxPos a :: (auxSeq M ++ [auxNeg b])).IsChain
        (fun x y => (x, y) ∈ (residual R G).arcs) := by
  intro M
  induction M with
  | nil =>
    intro a b h _
    simp only [List.nil_append, List.isChain_cons_cons, auxSeq_nil, List.isChain_singleton,
      and_true] at h ⊢
    exact resN4_subset R G (Finset.mem_image.2 ⟨(a, b), h, rfl⟩)
  | cons m M ih =>
    intro a b h hM
    rw [List.cons_append, List.isChain_cons_cons] at h
    rw [auxSeq_cons, List.cons_append, List.cons_append, List.isChain_cons_cons,
      List.isChain_cons_cons]
    refine ⟨resN4_subset R G (Finset.mem_image.2 ⟨(a, m), h.1, rfl⟩),
      resN3_subset R G (Finset.mem_image.2 ⟨m, Finset.mem_sdiff.2 (hM m List.mem_cons_self), rfl⟩),
      ?_⟩
    exact ih m b h.2 (fun x hx => hM x (List.mem_cons_of_mem _ hx))

/-! ### The set `Z` of the proof of `lem:chain-of-cuts` -/

theorem mem_Z_iff {R : Finset (List V)} {G : Digraph V} {e : V × V} {S : Finset V} {p : V} :
    p ∈ lem_chain_of_cuts.Z R G e S ↔
      p ∈ (((linkUnion R G).deleteArc e).deleteVerts S).verts ∧
        ∃ s ∈ starts R \ S, Reachable (((linkUnion R G).deleteArc e).deleteVerts S) s p := by
  simp only [lem_chain_of_cuts.Z, Finset.mem_filter]

/-! ### The flow interpretation of the residual digraph; degrees in `D(𝓡)` -/


theorem mem_residualArcsOf {W : Type} [DecidableEq W] {A : Finset (W × W)} {cap f : W × W → ℕ}
    {a : W × W} : a ∈ residualArcsOf A cap f ↔ (a ∈ A ∨ a.swap ∈ A) ∧
      0 < (if a ∈ A then (cap a : ℤ) - f a else 0) + (if a.swap ∈ A then (f a.swap : ℤ) else 0) := by
  unfold residualArcsOf
  rw [Finset.mem_filter, Finset.mem_union]
  have : a ∈ A.image Prod.swap ↔ a.swap ∈ A := by
    constructor
    · rintro h
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
      simpa using hb
    · intro h
      exact Finset.mem_image.2 ⟨a.swap, h, Prod.swap_swap a⟩
  rw [this]

theorem mem_splitArcs_neg_pos {Γ : Digraph V} {x y : V} :
    ((x, false), (y, true)) ∈ splitArcs Γ ↔ x = y ∧ x ∈ Γ.verts := by
  simp only [splitArcs, Finset.mem_union, Finset.mem_image, Prod.mk.injEq, auxNeg, auxPos]
  constructor
  · rintro (⟨v, hv, ⟨rfl, -⟩, rfl, -⟩ | ⟨e, -, ⟨-, h⟩, -⟩)
    · exact ⟨rfl, hv⟩
    · exact absurd h (by simp)
  · rintro ⟨rfl, hx⟩
    exact Or.inl ⟨x, hx, by simp⟩

theorem mem_splitArcs_pos_neg {Γ : Digraph V} {x y : V} :
    ((x, true), (y, false)) ∈ splitArcs Γ ↔ (x, y) ∈ Γ.arcs := by
  simp only [splitArcs, Finset.mem_union, Finset.mem_image, Prod.mk.injEq, auxNeg, auxPos]
  constructor
  · rintro (⟨v, -, ⟨-, h⟩, -⟩ | ⟨e, he, ⟨rfl, -⟩, rfl, -⟩)
    · exact absurd h (by simp)
    · exact he
  · intro h
    exact Or.inr ⟨(x, y), h, by simp⟩

theorem not_mem_splitArcs_same {Γ : Digraph V} {x y : V} {b : Bool} :
    ((x, b), (y, b)) ∉ splitArcs Γ := by
  simp only [splitArcs, Finset.mem_union, Finset.mem_image, Prod.mk.injEq, auxNeg, auxPos]
  rintro (⟨v, -, ⟨-, h1⟩, -, h2⟩ | ⟨e, -, ⟨-, h1⟩, -, h2⟩) <;> cases b <;> simp_all


theorem rowFlow_neg_pos (R : Finset (List V)) (x y : V) :
    rowFlow R ((x, false), (y, true)) = if x = y ∧ x ∈ linkVerts R then 1 else 0 := by
  unfold rowFlow
  congr 1
  apply propext
  simp only [Finset.mem_union, Finset.mem_image, Prod.mk.injEq, auxNeg, auxPos]
  constructor
  · rintro (⟨v, hv, h⟩ | ⟨e, -, h⟩)
    · simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, hv⟩
    · simp at h
  · rintro ⟨rfl, hx⟩
    exact Or.inl ⟨x, hx, by simp⟩

theorem rowFlow_pos_neg (R : Finset (List V)) (x y : V) :
    rowFlow R ((x, true), (y, false)) = if (x, y) ∈ (linkGraph R).arcs then 1 else 0 := by
  unfold rowFlow
  congr 1
  apply propext
  simp only [Finset.mem_union, Finset.mem_image, Prod.mk.injEq, auxNeg, auxPos]
  constructor
  · rintro (⟨v, -, h⟩ | ⟨e, he, h⟩)
    · simp at h
    · simp at h; obtain ⟨rfl, rfl⟩ := h; exact he
  · intro h
    exact Or.inr ⟨(x, y), h, by simp⟩

theorem mem_residual_neg_pos {R : Finset (List V)} {G : Digraph V} {x y : V} :
    ((x, false), (y, true)) ∈ (residual R G).arcs ↔
      (x = y ∧ x ∈ (linkUnion R G).verts ∧ x ∉ linkVerts R) ∨ (y, x) ∈ (linkGraph R).arcs := by
  simp only [Paper.Defs.residual, Finset.mem_union, resN1, resN2, resN3, resN4, Finset.mem_image,
    Finset.mem_sdiff, Prod.mk.injEq, auxNeg, auxPos]
  constructor
  · rintro (((⟨v, -, h⟩ | ⟨e, he, h⟩) | ⟨v, hv, h⟩) | ⟨e, -, h⟩)
    · simp at h
    · simp at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inr he
    · simp at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inl ⟨rfl, hv⟩
    · simp at h
  · rintro (⟨rfl, hv⟩ | h)
    · exact Or.inl (Or.inr ⟨x, hv, by simp⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨(y, x), h, by simp⟩))

theorem mem_residual_pos_neg {R : Finset (List V)} {G : Digraph V} {x y : V} :
    ((x, true), (y, false)) ∈ (residual R G).arcs ↔
      (x = y ∧ x ∈ linkVerts R) ∨ (x, y) ∈ G.arcs := by
  simp only [Paper.Defs.residual, Finset.mem_union, resN1, resN2, resN3, resN4, Finset.mem_image,
    Finset.mem_sdiff, Prod.mk.injEq, auxNeg, auxPos]
  constructor
  · rintro (((⟨v, hv, h⟩ | ⟨e, -, h⟩) | ⟨v, -, h⟩) | ⟨e, he, h⟩)
    · simp at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inl ⟨rfl, hv⟩
    · simp at h
    · simp at h
    · simp at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inr he
  · rintro (⟨rfl, hv⟩ | h)
    · exact Or.inl (Or.inl (Or.inl ⟨x, hv, by simp⟩))
    · exact Or.inr ⟨(x, y), h, by simp⟩

/-- No arc of `𝓝` joins two copies of the same sign. Derived from the claim
`sec_time_cuts.arcs_bipartite` (line 4146). -/
theorem not_mem_residual_same (hC : Paper.Statements.sec_time_cuts.arcs_bipartite) {D : Digraph V}
    {R : Finset (List V)} {G : Digraph V} (hG : G.IsSubgraph D) (hR : IsLinkage D R) {x y : V}
    {b : Bool} : ((x, b), (y, b)) ∉ (residual R G).arcs :=
  fun h => hC V D G R hG hR _ h rfl


theorem mem_listArcs_getElem (Q : List V) (i : ℕ) (h : i + 1 < Q.length) :
    (Q[i], Q[i + 1]) ∈ listArcs Q := by
  unfold listArcs
  refine List.mem_iff_getElem.2 ⟨i, by simp; omega, ?_⟩
  rw [List.getElem_zip]
  simp

theorem idxOf_eq_zero_of_startsAt {Q : List V} {x : V} (h : StartsAt Q x) : Q.idxOf x = 0 := by
  rw [StartsAt.eq_cons h]
  exact List.idxOf_cons_self

theorem idxOf_eq_of_endsAt {Q : List V} (hQ : Q.Nodup) {x : V} (h : EndsAt Q x) :
    Q.idxOf x = Q.length - 1 := by
  have hne := EndsAt.ne_nil h
  have hl : Q.length - 1 < Q.length := by
    have := List.length_pos_of_ne_nil hne; omega
  have h' : Q.getLast? = some x := h
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl, Option.some.injEq] at h'
  rw [← h', List.Nodup.idxOf_getElem hQ]

theorem card_filter_snd_linkGraph {D : Digraph V} {R : Finset (List V)} (hR : IsLinkage D R)
    (x : V) : ((linkGraph R).arcs.filter (fun e => e.2 = x)).card =
      if x ∈ linkVerts R ∧ x ∉ starts R then 1 else 0 := by
  have huniq : ∀ e ∈ (linkGraph R).arcs, ∀ e' ∈ (linkGraph R).arcs, e.2 = x → e'.2 = x →
      e = e' := by
    intro e he e' he' h h'
    obtain ⟨Q, hQ, heQ⟩ := mem_linkGraph_arcs.1 he
    obtain ⟨Q', hQ', heQ'⟩ := mem_linkGraph_arcs.1 he'
    have heQ1 := (mem_listGraph_arcs.1 heQ).1
    have heQ1' := (mem_listGraph_arcs.1 heQ').1
    have hQQ' : Q = Q' := IsLinkage.eq_of_mem hR hQ hQ' (h ▸ snd_mem_of_mem_listArcs heQ1)
      (h' ▸ snd_mem_of_mem_listArcs heQ1')
    subst hQQ'
    have hQn := (hR.1 Q hQ).2
    have i1 := idxOf_snd_of_mem_listArcs hQn heQ1
    have i2 := idxOf_snd_of_mem_listArcs hQn heQ1'
    rw [h, ← h'] at i1
    have heq : Q.idxOf e.1 = Q.idxOf e'.1 := by omega
    have h1 : e.1 = e'.1 := by
      rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem (fst_mem_of_mem_listArcs heQ1)),
        ← List.getElem_idxOf (List.idxOf_lt_length_of_mem (fst_mem_of_mem_listArcs heQ1'))]
      simp only [heq]
    exact Prod.ext h1 (h.trans h'.symm)
  have hex : (∃ e ∈ (linkGraph R).arcs, e.2 = x) ↔ x ∈ linkVerts R ∧ x ∉ starts R := by
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨Q, hQ, heQ⟩ := mem_linkGraph_arcs.1 he
      have heQ1 := (mem_listGraph_arcs.1 heQ).1
      refine ⟨mem_linkVerts_of_mem hQ (snd_mem_of_mem_listArcs heQ1), fun hs => ?_⟩
      obtain ⟨Q'', hQ'', hst⟩ := mem_starts.1 hs
      have hQQ := IsLinkage.eq_of_mem hR hQ'' hQ (StartsAt.mem hst) (snd_mem_of_mem_listArcs heQ1)
      subst hQQ
      have := idxOf_snd_of_mem_listArcs (hR.1 Q'' hQ'').2 heQ1
      rw [idxOf_eq_zero_of_startsAt hst] at this
      omega
    · rintro ⟨hx, hxs⟩
      obtain ⟨Q, hQ, hxQ⟩ := mem_linkVerts.1 hx
      have hQn := (hR.1 Q hQ).2
      have hl := List.idxOf_lt_length_of_mem hxQ
      have hi : Q.idxOf x ≠ 0 := by
        intro h0
        apply hxs
        refine mem_starts_of_startsAt hQ ?_
        have := List.getElem_idxOf hl
        rw [StartsAt, List.head?_eq_getElem?]
        simp only [← h0]
        rw [List.getElem?_eq_getElem hl, this]
      have harc := mem_listArcs_getElem Q (Q.idxOf x - 1) (by omega)
      simp only [show Q.idxOf x - 1 + 1 = Q.idxOf x by omega] at harc
      refine ⟨_, mem_linkGraph_arcs.2 ⟨Q, hQ, mem_listGraph_arcs.2 ⟨harc, ?_⟩⟩, ?_⟩
      · intro h
        have := (List.Nodup.getElem_inj_iff hQn).1 h
        omega
      · exact List.getElem_idxOf hl
  split_ifs with hc
  · obtain ⟨e, he, hex'⟩ := hex.2 hc
    exact Finset.card_eq_one.2 ⟨e, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨he, hex'⟩, fun e' he' => huniq _ (Finset.mem_filter.1 he').1 _ he
        (Finset.mem_filter.1 he').2 hex'⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hex'
    exact hc (hex.1 ⟨e, he, hex'⟩)

theorem card_filter_fst_linkGraph {D : Digraph V} {R : Finset (List V)} (hR : IsLinkage D R)
    (x : V) : ((linkGraph R).arcs.filter (fun e => e.1 = x)).card =
      if x ∈ linkVerts R ∧ x ∉ ends R then 1 else 0 := by
  have huniq : ∀ e ∈ (linkGraph R).arcs, ∀ e' ∈ (linkGraph R).arcs, e.1 = x → e'.1 = x →
      e = e' := by
    intro e he e' he' h h'
    obtain ⟨Q, hQ, heQ⟩ := mem_linkGraph_arcs.1 he
    obtain ⟨Q', hQ', heQ'⟩ := mem_linkGraph_arcs.1 he'
    have heQ1 := (mem_listGraph_arcs.1 heQ).1
    have heQ1' := (mem_listGraph_arcs.1 heQ').1
    have hQQ' : Q = Q' := IsLinkage.eq_of_mem hR hQ hQ' (h ▸ fst_mem_of_mem_listArcs heQ1)
      (h' ▸ fst_mem_of_mem_listArcs heQ1')
    subst hQQ'
    have hQn := (hR.1 Q hQ).2
    have i1 := idxOf_snd_of_mem_listArcs hQn heQ1
    have i2 := idxOf_snd_of_mem_listArcs hQn heQ1'
    rw [h, ← h'] at i1
    have heq : Q.idxOf e.2 = Q.idxOf e'.2 := by omega
    have h2 : e.2 = e'.2 := by
      rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem (snd_mem_of_mem_listArcs heQ1)),
        ← List.getElem_idxOf (List.idxOf_lt_length_of_mem (snd_mem_of_mem_listArcs heQ1'))]
      simp only [heq]
    exact Prod.ext (h.trans h'.symm) h2
  have hex : (∃ e ∈ (linkGraph R).arcs, e.1 = x) ↔ x ∈ linkVerts R ∧ x ∉ ends R := by
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨Q, hQ, heQ⟩ := mem_linkGraph_arcs.1 he
      have heQ1 := (mem_listGraph_arcs.1 heQ).1
      refine ⟨mem_linkVerts_of_mem hQ (fst_mem_of_mem_listArcs heQ1), fun hs => ?_⟩
      obtain ⟨Q'', hQ'', hen⟩ := mem_ends.1 hs
      have hQQ := IsLinkage.eq_of_mem hR hQ'' hQ (EndsAt.mem hen) (fst_mem_of_mem_listArcs heQ1)
      subst hQQ
      have hQn := (hR.1 Q'' hQ'').2
      have := idxOf_snd_of_mem_listArcs hQn heQ1
      rw [idxOf_eq_of_endsAt hQn hen] at this
      have := List.idxOf_lt_length_of_mem (snd_mem_of_mem_listArcs heQ1)
      omega
    · rintro ⟨hx, hxs⟩
      obtain ⟨Q, hQ, hxQ⟩ := mem_linkVerts.1 hx
      have hQn := (hR.1 Q hQ).2
      have hl := List.idxOf_lt_length_of_mem hxQ
      have hi : Q.idxOf x + 1 < Q.length := by
        by_contra hge
        apply hxs
        refine mem_ends_of_endsAt hQ ?_
        have := List.getElem_idxOf hl
        rw [EndsAt, List.getLast?_eq_getElem?]
        simp only [show Q.length - 1 = Q.idxOf x by omega]
        rw [List.getElem?_eq_getElem hl, this]
      have harc := mem_listArcs_getElem Q (Q.idxOf x) hi
      refine ⟨_, mem_linkGraph_arcs.2 ⟨Q, hQ, mem_listGraph_arcs.2 ⟨harc, ?_⟩⟩, ?_⟩
      · intro h
        have := (List.Nodup.getElem_inj_iff hQn).1 h
        omega
      · exact List.getElem_idxOf hl
  split_ifs with hc
  · obtain ⟨e, he, hex'⟩ := hex.2 hc
    exact Finset.card_eq_one.2 ⟨e, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨he, hex'⟩, fun e' he' => huniq _ (Finset.mem_filter.1 he').1 _ he
        (Finset.mem_filter.1 he').2 hex'⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hex'
    exact hc (hex.1 ⟨e, he, hex'⟩)



/-- A certificate of `G`-minimality: for every arc `e ∈ E(𝓡) ∖ E(G)`, a set `S e` with fewer than
`|𝓡|` vertices and a set `Z e` closed in `D(𝓡 ∪ G) - e` outside `S e`, containing `st(𝓡) ∖ S e` and
missing `en(𝓡)` (used to verify the explicit figures). -/
theorem isMinimalWrt_of_cert (G : Digraph V) (R : Finset (List V)) (S Z : V × V → Finset V)
    (h : ∀ e ∈ (linkGraph R).arcs, e ∉ G.arcs → (S e).card < R.card ∧
      (∀ x ∈ starts R, x ∉ S e → x ∈ Z e) ∧ Disjoint (Z e) (ends R) ∧
      ∀ a ∈ ((linkUnion R G).deleteArc e).arcs, a.1 ∈ Z e → a.2 ∉ S e → a.2 ∈ Z e) :
    IsMinimalWrt G R := by
  rintro e he heG ⟨L, hL, hc⟩
  obtain ⟨h1, h2, h3, h4⟩ := h e he heG
  have := card_le_of_closed h2 h3 h4 hL
  omega

end Paper.Lib.Time
