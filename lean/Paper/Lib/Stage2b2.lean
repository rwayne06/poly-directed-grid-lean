import Mathlib.Tactic
import Paper.Defs.Stage2b
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.List.GetD
import Paper.Lib.Linkages
import Paper.Statements.Stage2b
import Paper.Statements.Stage2a

/-!
# Helper lemmas for the proofs of Section 12, second half, part 2

General facts about real monomials, lists and finite sets used by `Paper.Proofs.Stage2b2` and the
files that follow it. None of them states a claim of the paper. The helpers whose content uses a claim
take that claim as an argument (so that every proof using them has it among its hypotheses):
`part_isSubgraph` and `linkUnion_R0_D0_sub_D` take `sec_prelim_digraphs.path_subgraph`;
`goodRows_Fret_isPath` and `goodRows_Fret_pairwise` take `sec_stage2_linkages.rows_order` and
`def_slab.Fret_linkage`.
-/

namespace Paper.Lib.Stage2b2

/-- Monotonicity of `c W^a L^b` in the coefficient and the exponents, for `W, L ≥ 1`. -/
theorem mono_monomial {W L : ℝ} (hW : 1 ≤ W) (hL : 1 ≤ L) {c d : ℝ} (hcd : c ≤ d) (hc : 0 ≤ c)
    {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : c * W ^ a * L ^ b ≤ d * W ^ a' * L ^ b' := by
  have h1 : W ^ a ≤ W ^ a' := pow_le_pow_right₀ hW ha
  have h2 : L ^ b ≤ L ^ b' := pow_le_pow_right₀ hL hb
  have h3 : 0 ≤ W ^ a := by positivity
  have h4 : 0 ≤ L ^ b := by positivity
  have hd : 0 ≤ d := le_trans hc hcd
  gcongr

/-- Strict version of `mono_monomial`: a strictly larger coefficient. -/
theorem mono_monomial_lt {W L : ℝ} (hW : 1 ≤ W) (hL : 1 ≤ L) {c d : ℝ} (hcd : c < d) (hc : 0 ≤ c)
    {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : c * W ^ a * L ^ b < d * W ^ a' * L ^ b' := by
  have h1 := mono_monomial hW hL (le_refl c) hc ha hb
  have h5 : 0 < W ^ a' * L ^ b' := by
    have : 0 < W := by linarith
    have : 0 < L := by linarith
    positivity
  calc c * W ^ a * L ^ b ≤ c * W ^ a' * L ^ b' := h1
    _ = c * (W ^ a' * L ^ b') := by ring
    _ < d * (W ^ a' * L ^ b') := by gcongr
    _ = d * W ^ a' * L ^ b' := by ring

open Paper.Defs in
/-- `u` precedes `v` on `Q` as soon as `u ≠ v`, `v ∈ Q` and the first occurrence of `u` comes before
the first occurrence of `v`. -/
theorem precedes_of_idxOf {V : Type} [DecidableEq V] (Q : List V) (u v : V) (hne : u ≠ v)
    (hv : v ∈ Q) (h : Q.idxOf u < Q.idxOf v) : Precedes Q u v := by
  refine ⟨hne, Q.idxOf u, Q.idxOf v, h, ?_, ?_⟩
  · have hu : Q.idxOf u < Q.length := lt_of_lt_of_le h (List.idxOf_le_length)
    rw [List.getElem?_eq_getElem hu, List.getElem_idxOf hu]
  · have hv' : Q.idxOf v < Q.length := List.idxOf_lt_length_iff.mpr hv
    rw [List.getElem?_eq_getElem hv', List.getElem_idxOf hv']

/-! ## Lists: precedence, idxOf, the segment between the first and the last member of a set -/

section Lists

open Paper.Defs

variable {V : Type} [DecidableEq V]

/-- In a list without repetitions, `u` precedes `v` iff both occur and `u` occurs first. -/
theorem precedes_iff_idxOf {Q : List V} (hQ : Q.Nodup) {u v : V} :
    Precedes Q u v ↔ u ∈ Q ∧ v ∈ Q ∧ Q.idxOf u < Q.idxOf v := by
  constructor
  · rintro ⟨-, i, j, hij, hi, hj⟩
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
    refine ⟨List.getElem_mem _, List.getElem_mem _, ?_⟩
    rw [hQ.idxOf_getElem, hQ.idxOf_getElem]; exact hij
  · rintro ⟨-, hv, h⟩
    exact precedes_of_idxOf Q u v (fun e => by subst e; exact lt_irrefl _ h) hv h

/-- The list `holePiece x S` (from the first to the last entry of `x` in `S`) is a contiguous segment
of `x`, the entries of `x` before and after it are not in `S`, and its first and last entries (if any)
are in `S`. -/
theorem holePiece_decomp (x : List V) (S : Finset V) :
    ∃ A B, x = A ++ holePiece x S ++ B ∧ (∀ a ∈ A, a ∉ S) ∧ (∀ b ∈ B, b ∉ S) ∧
      (∀ h, (holePiece x S).head? = some h → h ∈ S) ∧
      (∀ t, (holePiece x S).getLast? = some t → t ∈ S) := by
  set p : V → Bool := fun v => decide (v ∉ S) with hp
  set y := x.dropWhile p with hy
  set z := y.reverse.dropWhile p with hz
  have hhp : holePiece x S = z.reverse := rfl
  have h1 : x = x.takeWhile p ++ y := (List.takeWhile_append_dropWhile).symm
  have h2 : y.reverse = y.reverse.takeWhile p ++ z := (List.takeWhile_append_dropWhile).symm
  have h3 : y = z.reverse ++ (y.reverse.takeWhile p).reverse := by
    have := congrArg List.reverse h2
    simpa using this
  refine ⟨x.takeWhile p, (y.reverse.takeWhile p).reverse, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hhp, List.append_assoc, ← h3]; exact h1
  · intro a ha
    have := List.mem_takeWhile_imp ha
    simpa [hp] using this
  · intro b hb
    rw [List.mem_reverse] at hb
    have := List.mem_takeWhile_imp hb
    simpa [hp] using this
  · intro h hh
    rw [hhp] at hh
    have hyh : y.head? = some h := by
      rw [h3]
      cases hzr : z.reverse with
      | nil => rw [hzr] at hh; simp at hh
      | cons a l => rw [hzr] at hh; simpa using hh
    have := List.head?_dropWhile_not p x
    rw [← hy, hyh] at this
    simpa [hp] using this
  · intro t ht
    rw [hhp, List.getLast?_reverse] at ht
    have := List.head?_dropWhile_not p y.reverse
    rw [← hz, ht] at this
    simpa [hp] using this

/-- Position of an entry of the middle part of a decomposition of a list without repetitions. -/
theorem idxOf_middle {x A P B : List V} (hx : x = A ++ P ++ B) (hnd : x.Nodup) {u : V}
    (hu : u ∈ P) : x.idxOf u = A.length + P.idxOf u := by
  have hA : u ∉ A := by
    intro hua
    rw [hx, List.append_assoc] at hnd
    exact List.disjoint_of_nodup_append hnd hua (List.mem_append_left _ hu)
  rw [hx, List.append_assoc, List.idxOf_append_of_notMem hA, List.idxOf_append_of_mem hu]

/-- In a list without repetitions, every entry occurs at or before the last entry. -/
theorem idxOf_le_of_getLast {P : List V} (hP : P.Nodup) {u t : V} (hu : u ∈ P)
    (ht : P.getLast? = some t) : P.idxOf u ≤ P.idxOf t := by
  have hne : P ≠ [] := by rintro rfl; simp at ht
  have htl : P.getLast hne = t := by
    rw [List.getLast?_eq_some_getLast hne] at ht; exact Option.some.inj ht
  have hlen : P.length - 1 < P.length := by
    have : 0 < P.length := List.length_pos_iff.mpr hne
    omega
  have htget : P[P.length - 1] = t := by rw [← htl, List.getLast_eq_getElem]
  have h1 : P.idxOf t = P.length - 1 := by rw [← htget, hP.idxOf_getElem]
  have h2 : P.idxOf u < P.length := List.idxOf_lt_length_iff.mpr hu
  omega

/-- The first entry of a list occurs at index `0`. -/
theorem idxOf_of_head {P : List V} {h : V} (hh : P.head? = some h) : P.idxOf h = 0 := by
  cases P with
  | nil => simp at hh
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp

/-- `holePiece x S` is a sublist of `x`. -/
theorem holePiece_sublist (x : List V) (S : Finset V) : List.Sublist (holePiece x S) x := by
  obtain ⟨A, B, hx, -⟩ := holePiece_decomp x S
  have := (List.infix_append A (holePiece x S) B).sublist
  rwa [← hx] at this

/-- `holePiece x S` is a contiguous segment of `x`. -/
theorem holePiece_infix (x : List V) (S : Finset V) : List.IsInfix (holePiece x S) x := by
  obtain ⟨A, B, hx, -⟩ := holePiece_decomp x S
  exact ⟨A, B, hx.symm⟩

/-- Every entry of `x` in `S` lies in `holePiece x S`. -/
theorem mem_holePiece_of_mem {x : List V} {S : Finset V} {v : V} (hv : v ∈ x) (hS : v ∈ S) :
    v ∈ holePiece x S := by
  obtain ⟨A, B, hx, hA, hB, -⟩ := holePiece_decomp x S
  rw [hx] at hv
  simp only [List.mem_append] at hv
  rcases hv with (hv | hv) | hv
  · exact absurd hS (hA v hv)
  · exact hv
  · exact absurd hS (hB v hv)

/-- In a list without repetitions `x = A ++ P ++ B`, if the entries of `x` in `T` are exactly those of
`P`, then filtering `x` by `T` gives `P`. -/
theorem filter_eq_middle {x A P B : List V} (hx : x = A ++ P ++ B) (hnd : x.Nodup) (T : Finset V)
    (hT : x.toFinset ∩ T = P.toFinset) : x.filter (fun v => decide (v ∈ T)) = P := by
  have hnd' := hnd
  rw [hx, List.append_assoc] at hnd'
  have hAP : ∀ a ∈ A, a ∉ P := fun a ha hp =>
    List.disjoint_of_nodup_append hnd' ha (List.mem_append_left _ hp)
  have hnd2 := (List.nodup_append.mp hnd').2.1
  have hPB : ∀ b ∈ B, b ∉ P := fun b hb hp => List.disjoint_of_nodup_append hnd2 hp hb
  have hmemT : ∀ v ∈ x, v ∈ T → v ∈ P := by
    intro v hv hvT
    have : v ∈ x.toFinset ∩ T := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hv, hvT⟩
    rw [hT] at this
    exact List.mem_toFinset.mp this
  have hPT : ∀ v ∈ P, v ∈ T := by
    intro v hv
    have : v ∈ P.toFinset := List.mem_toFinset.mpr hv
    rw [← hT] at this
    exact (Finset.mem_inter.mp this).2
  have hxA : ∀ a ∈ A, a ∈ x := fun a ha => by rw [hx]; simp [ha]
  have hxB : ∀ b ∈ B, b ∈ x := fun b hb => by rw [hx]; simp [hb]
  rw [hx, List.filter_append, List.filter_append]
  have e1 : A.filter (fun v => decide (v ∈ T)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha haT
    exact hAP a ha (hmemT a (hxA a ha) (by simpa using haT))
  have e2 : P.filter (fun v => decide (v ∈ T)) = P := by
    rw [List.filter_eq_self]
    intro a ha
    simpa using hPT a ha
  have e3 : B.filter (fun v => decide (v ∈ T)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro b hb hbT
    exact hPB b hb (hmemT b (hxB b hb) (by simpa using hbT))
  rw [e1, e2, e3]
  simp

end Lists

/-! ## Parts of paths of well-linked sets -/

section Parts

open Paper.Defs

variable {V : Type} [DecidableEq V]

/-- The union of a path of well-linked sets in `D` is a subgraph of `D` (the clusters are subgraphs of
`D` by the definition of a path of well-linked sets, and the paths of its linkages are subgraphs of `D`
by the claim `sec_prelim_digraphs.path_subgraph`, which is therefore an argument). -/
theorem part_isSubgraph (hC : Paper.Statements.sec_prelim_digraphs.path_subgraph) {D : Digraph V}
    {p : WLData V} {w a b : ℕ} (h : IsWLPath D p w a b) :
    (p.part a b).IsSubgraph D := by
  apply Paper.Lib.union_isSubgraph
  · apply Paper.Lib.biUnion_isSubgraph
    intro i hi
    exact h.2.2.1 i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2
  · apply Paper.Lib.linkGraph_isSubgraph hC
    intro Q hQ
    obtain ⟨i, hi, hQ⟩ := Finset.mem_biUnion.1 hQ
    exact Paper.Lib.IsXYLinkage.isPath
      (h.2.2.2.2.2.2 i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2).1 hQ

/-- The vertices of the union of a path of well-linked sets in `D` are vertices of `D` (by the
definitions: the clusters are subgraphs of `D`, and the vertices of a path of `D` are vertices of `D`).
Only the vertex sets are compared, so no claim is used. -/
theorem part_verts_subset {D : Digraph V} {p : WLData V} {w a b : ℕ} (h : IsWLPath D p w a b) :
    (p.part a b).verts ⊆ D.verts := by
  intro v hv
  rcases Finset.mem_union.1 hv with h1 | h2
  · obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.1 h1
    exact (h.2.2.1 i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2).1 hvi
  · obtain ⟨Q, hQ, hvQ⟩ := Paper.Lib.mem_linkVerts.1 h2
    obtain ⟨i, hi, hQ⟩ := Finset.mem_biUnion.1 hQ
    exact Paper.Lib.IsWalk.mem_verts (Paper.Lib.IsXYLinkage.isPath
      (h.2.2.2.2.2.2 i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2).1 hQ).1 hvQ

/-- `D_{i,j} ⊆ D_{i',j'}` for `[i,j] ⊆ [i',j']` (definition of the part). -/
theorem part_mono (p : WLData V) {i j i' j' : ℕ} (hi : i' ≤ i) (hj : j ≤ j') :
    (p.part i j).IsSubgraph (p.part i' j') := by
  apply Paper.Lib.union_isSubgraph
  · exact Paper.Lib.IsSubgraph.trans (Paper.Lib.biUnion_mono p.S (Finset.Icc_subset_Icc hi hj))
      (Paper.Lib.isSubgraph_union_left _ _)
  · refine Paper.Lib.IsSubgraph.trans (Paper.Lib.linkGraph_mono ?_)
      (Paper.Lib.isSubgraph_union_right _ _)
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.Ico_subset_Ico hi hj)

/-- A vertex of a cluster `S_i`, `i ∈ [a, b]`, is a vertex of the part `D_{a,b}`. -/
theorem mem_part_of_mem_S (p : WLData V) {a b i : ℕ} (hi : i ∈ Finset.Icc a b) {v : V}
    (hv : v ∈ (p.S i).verts) : v ∈ (p.part a b).verts :=
  Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, hi, hv⟩)

end Parts

/-! ## Enumerations of finite sets -/

/-- A finite set of size `n` is enumerated by `1, …, n`. -/
theorem exists_bijOn_Icc {α : Type} (s : Finset α) (a₀ : α) :
    ∃ f : ℕ → α, Set.BijOn f (Finset.Icc 1 s.card : Set ℕ) (s : Set α) := by
  classical
  set l := s.toList with hl
  have hlen : l.length = s.card := Finset.length_toList s
  have hnd : l.Nodup := Finset.nodup_toList s
  refine ⟨fun j => l.getD (j - 1) a₀, ?_, ?_, ?_⟩
  · intro j hj
    have hj' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
    have hlt : j - 1 < l.length := by omega
    simp only [Finset.mem_coe]
    rw [List.getD_eq_getElem _ _ hlt]
    exact Finset.mem_toList.mp (List.getElem_mem hlt)
  · intro j hj k hk he
    have hj' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
    have hk' := Finset.mem_Icc.mp (Finset.mem_coe.mp hk)
    have hlt : j - 1 < l.length := by omega
    have hlt' : k - 1 < l.length := by omega
    simp only at he
    rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt'] at he
    have := (List.Nodup.getElem_inj_iff hnd).mp he
    omega
  · intro b hb
    have hbl : b ∈ l := Finset.mem_toList.mpr (Finset.mem_coe.mp hb)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hbl
    refine ⟨i + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
    simp only [Nat.add_sub_cancel]
    rw [List.getD_eq_getElem _ _ hi]

/-! ## Concatenation of families (the return walks) -/

section Families

open Paper.Defs

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
/-- `pathFrom B x` is a path of `B` starting at `x` when there is one. -/
theorem pathFrom_spec {B : Finset (List V)} {x : V} (h : ∃ Q ∈ B, StartsAt Q x) :
    pathFrom B x ∈ B ∧ StartsAt (pathFrom B x) x := by
  unfold pathFrom
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- A member of `famConcat A B`, when every member of `A` ends at the start of a member of `B`, is the
concatenation of a member of `A` and a member of `B` starting at its end. -/
theorem mem_famConcat {A B : Finset (List V)} {Λ : List V} (hΛ : Λ ∈ famConcat A B)
    (hAB : ∀ Q ∈ A, ∃ e, EndsAt Q e ∧ ∃ R ∈ B, StartsAt R e) :
    ∃ Q ∈ A, ∃ e, EndsAt Q e ∧ ∃ R ∈ B, StartsAt R e ∧ Λ = concat Q R := by
  unfold famConcat at hΛ
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hΛ
  obtain ⟨e, he, hex⟩ := hAB Q hQ
  obtain ⟨hR, hRs⟩ := pathFrom_spec hex
  refine ⟨Q, hQ, e, he, pathFrom B e, hR, hRs, ?_⟩
  have he' : Q.getLast? = some e := he
  simp only [he']

/-- `famConcat A B` is the image of `A` under a map that keeps the first vertex of every non-empty
list. -/
theorem famConcat_eq_image (A B : Finset (List V)) :
    ∃ g : List V → List V, famConcat A B = A.image g ∧ ∀ Q, Q ≠ [] → g Q ≠ [] ∧ (g Q).head? = Q.head? := by
  refine ⟨fun Q => match Q.getLast? with
    | some y => concat Q (pathFrom B y)
    | none => Q, rfl, fun Q hQ => ?_⟩
  beta_reduce
  cases h : Q.getLast? with
  | none => exact ⟨hQ, rfl⟩
  | some y =>
    simp only [concat]
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hQ
    simp

/-- A list that meets `X` only at its first position. -/
def VisitsOnlyAtStart (Q : List V) (X : Finset V) : Prop :=
  ∀ (k : ℕ) (v : V), Q[k]? = some v → v ∈ X → k = 0

/-- A list that meets `X` only at its last position. -/
def VisitsOnlyAtEnd (Q : List V) (X : Finset V) : Prop :=
  ∀ (k : ℕ) (v : V), Q[k]? = some v → v ∈ X → k + 1 = Q.length

omit [DecidableEq V] in
theorem visitsOnlyAtStart_concat {A B : List V} {X : Finset V} (hA : VisitsOnlyAtStart A X)
    (hB : ∀ v ∈ B, v ∉ X) : VisitsOnlyAtStart (concat A B) X := by
  intro k v hk hv
  simp only [concat] at hk
  by_cases hlt : k < A.length
  · rw [List.getElem?_append_left hlt] at hk
    exact hA k v hk hv
  · push Not at hlt
    rw [List.getElem?_append_right hlt] at hk
    exact absurd hv (hB v (List.mem_of_mem_tail (List.mem_of_getElem? hk)))

omit [DecidableEq V] in
theorem visitsOnlyAtEnds_concat {A B : List V} {X : Finset V} (hA : VisitsOnlyAtStart A X)
    (hB : VisitsOnlyAtEnd B X) (hBne : B ≠ []) : VisitsOnlyAtEnds (concat A B) X := by
  intro k v hk hv
  simp only [concat] at hk
  by_cases hlt : k < A.length
  · rw [List.getElem?_append_left hlt] at hk
    exact Or.inl (hA k v hk hv)
  · push Not at hlt
    right
    rw [List.getElem?_append_right hlt, List.getElem?_tail] at hk
    have := hB _ v hk hv
    obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil hBne
    simp only [concat, List.tail_cons, List.length_append, List.length_cons] at this ⊢
    omega

omit [DecidableEq V] in
/-- A list without repetitions whose first entry is the only entry in `X` meets `X` only at its first
position. -/
theorem visitsOnlyAtStart_of_nodup {Q : List V} {X : Finset V} {b : V} (hQ : Q.Nodup)
    (hb : StartsAt Q b) (h : ∀ v ∈ Q, v ∈ X → v = b) : VisitsOnlyAtStart Q X := by
  intro k v hk hv
  have hkl : k < Q.length := (List.getElem?_eq_some_iff.mp hk).1
  have hvk : Q[k] = v := (List.getElem?_eq_some_iff.mp hk).2
  have hvb := h v (hvk ▸ List.getElem_mem hkl) hv
  have h0 : 0 < Q.length := by omega
  have hQ0 : Q[0] = b := by
    have : Q[0]? = some b := by rw [← List.head?_eq_getElem?]; exact hb
    exact (List.getElem?_eq_some_iff.mp this).2
  exact (hQ.getElem_inj_iff).mp (hvk.trans (hvb.trans hQ0.symm))

omit [DecidableEq V] in
/-- A list without repetitions whose last entry is the only entry in `X` meets `X` only at its last
position. -/
theorem visitsOnlyAtEnd_of_nodup {Q : List V} {X : Finset V} {c : V} (hQ : Q.Nodup)
    (hc : EndsAt Q c) (h : ∀ v ∈ Q, v ∈ X → v = c) : VisitsOnlyAtEnd Q X := by
  intro k v hk hv
  have hkl : k < Q.length := (List.getElem?_eq_some_iff.mp hk).1
  have hvk : Q[k] = v := (List.getElem?_eq_some_iff.mp hk).2
  have hvc := h v (hvk ▸ List.getElem_mem hkl) hv
  have hne : Q ≠ [] := by rintro rfl; simp at hkl
  have hlast : Q[Q.length - 1] = c := by
    have h1 : Q.getLast? = some c := hc
    rw [List.getLast?_eq_some_getLast hne] at h1
    rw [← Option.some.inj h1, List.getLast_eq_getElem]
  have := (hQ.getElem_inj_iff (i := k) (j := Q.length - 1) (hi := hkl) (hj := by omega)).mp
    (hvk.trans (hvc.trans hlast.symm))
  omega

/-- A vertex at or before `c` on a path lies in the prefix `Q[st(Q), c]`. -/
theorem mem_densPrefixTo {Q : List V} (hQ : Q.Nodup) {v c : V} (hv : v ∈ Q)
    (h : v = c ∨ Precedes Q v c) : v ∈ densPrefixTo Q c := by
  have hle : Q.idxOf v ≤ Q.idxOf c := by
    rcases h with rfl | h
    · exact le_rfl
    · exact (Paper.Lib.Precedes.idxOf_lt hQ h).le
  have hvl : Q.idxOf v < Q.length := List.idxOf_lt_length_iff.mpr hv
  unfold densPrefixTo
  rw [List.mem_take_iff_getElem]
  exact ⟨Q.idxOf v, by omega, List.getElem_idxOf hvl⟩

/-- A vertex at or after `b` on a path lies in the suffix `Q[b, en(Q)]`. -/
theorem mem_densSuffixFrom {Q : List V} (hQ : Q.Nodup) {v b : V} (hv : v ∈ Q)
    (h : v = b ∨ Precedes Q b v) : v ∈ densSuffixFrom Q b := by
  have hle : Q.idxOf b ≤ Q.idxOf v := by
    rcases h with rfl | h
    · exact le_rfl
    · exact (Paper.Lib.Precedes.idxOf_lt hQ h).le
  have hvl : Q.idxOf v < Q.length := List.idxOf_lt_length_iff.mpr hv
  unfold densSuffixFrom
  rw [List.mem_drop_iff_getElem]
  refine ⟨Q.idxOf v - Q.idxOf b, by omega, ?_⟩
  have e : Q.idxOf b + (Q.idxOf v - Q.idxOf b) = Q.idxOf v := by omega
  simp only [e]
  exact List.getElem_idxOf hvl

end Families

/-! ## Structural facts of the setting of Section 12 (from the data of the structures)

The paper states that `D(𝓡₀ ∪ D₀) ⊆ D̄` (line 6718, `sec_stage2_base.normalized_base_path`), that the rows
lie in `D(𝓡₀ ∪ D₀)` (line 6978, `sec_stage2_linkages.rows_order`) and that the retained forward paths form
a linkage (`def:slab` (iv), `def_slab.Fret_linkage`). The helpers below that use the content of the last
two take these claims as arguments. `linkUnion_R0_D0_sub_D` (the inclusion in `D`, not in `D̄`) is not a
claim of the paper: it follows from the data of the setting (`𝓡₀ ⊆ 𝓚`, a linkage of `D`, and the base
path in normal form, a path of well-linked sets in `D`) and from `sec_prelim_digraphs.path_subgraph`. -/

section Setting

open Paper.Defs

variable {V : Type} [DecidableEq V]

/-- `D(𝓡₀ ∪ D₀) ⊆ D` (data of the setting: `𝓡₀ ⊆ 𝓚`, a linkage of `D`, and the base path in normal form
is a path of well-linked sets in `D`; its paths and those of `𝓡₀` are subgraphs of `D` by
`sec_prelim_digraphs.path_subgraph`). -/
theorem linkUnion_R0_D0_sub_D (hC : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (τ : Stage2Normal V) : (linkUnion τ.R0 τ.D0).IsSubgraph τ.D := by
  apply Paper.Lib.union_isSubgraph
  · apply Paper.Lib.linkGraph_isSubgraph hC
    intro Q hQ
    exact τ.hK.1.1 Q (τ.hR0 hQ)
  · exact part_isSubgraph hC τ.hnf

/-- The good rows and the retained forward paths are paths of `D(𝓡₀ ∪ D₀)`: the rows lie in
`D(𝓡₀ ∪ D₀)` (`sec_stage2_linkages.rows_order`), and the retained forward paths form a linkage of `D₀`
(`def_slab.Fret_linkage`). -/
theorem goodRows_Fret_isPath (hro : Paper.Statements.sec_stage2_linkages.rows_order)
    (hFr : Paper.Statements.def_slab.Fret_linkage) (τ : Stage2Slab V) :
    ∀ Q ∈ τ.goodRows ∪ τ.Fret, IsPath (linkUnion τ.R0 τ.D0) Q := by
  intro Q hQ
  rcases Finset.mem_union.mp hQ with hg | hF
  · have : Q ∈ τ.R := by
      have := hg; simp only [Stage2Slab.goodRows, Finset.mem_filter] at this; exact this.1
    exact (hro V τ.toStage2Rows).2.2.2.1.1 Q this
  · exact Paper.Lib.IsPath.mono (Paper.Lib.isSubgraph_union_right _ _) ((hFr V τ).1 Q hF)

/-- The good rows, and the retained forward paths, are pairwise disjoint: the rows form a linkage
(`sec_stage2_linkages.rows_order`), and so do the retained forward paths (`def_slab.Fret_linkage`). -/
theorem goodRows_Fret_pairwise (hro : Paper.Statements.sec_stage2_linkages.rows_order)
    (hFr : Paper.Statements.def_slab.Fret_linkage) (τ : Stage2Slab V) :
    (τ.goodRows : Set (List V)).Pairwise (fun Q Q' => Disjoint Q.toFinset Q'.toFinset) ∧
    (τ.Fret : Set (List V)).Pairwise (fun Q Q' => Disjoint Q.toFinset Q'.toFinset) := by
  constructor
  · refine (hro V τ.toStage2Rows).2.2.2.1.2.mono ?_
    intro a ha
    have := Finset.mem_coe.mp ha
    simp only [Stage2Slab.goodRows, Finset.mem_filter] at this
    exact Finset.mem_coe.mpr this.1
  · exact (hFr V τ).2

end Setting

end Paper.Lib.Stage2b2
