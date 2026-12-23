import Paper.Defs.Density
import Paper.Statements.Density
import Paper.Statements.PrelimDigraphs
import Paper.Lib.Linkages
import Paper.Lib.Paths
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# Helpers for the proofs of Section 6 (`sec:density`), second half of the density theorem and corollaries

General facts about finite sums, lists, linkages and the local objects of the proofs of
`thm:density` and `cor:timed-dense` (unfolding lemmas of `Paper.Defs.Density`). None of them states
a claim of the paper. The lemmas that use the content of a claim take that claim as their first
argument: `isPath_of_isSubpath` (`sec_prelim_digraphs.subpath_wd`), `Vr_subset` (the first conjunct of
`thm_density.retained`, `𝓥' ⊆ 𝓥`) and the lemmas derived from it (`lines_subset`, `cross_subset`,
`lines_linkage`, `cross_linkage`, `chosen_piece_inj`). `card_mul_sum_le_of_dominates` is a general fact about finite sums,
used for the specific mean comparisons of the paper (`thm_density.chosen_mean`,
`obs_dens_rows.mean`), which are claims.
-/

namespace Paper.Lib.Density2

open Paper.Defs

/-- A top part of a finite set has at least the mean of the whole set: if `B ⊆ A` and every value
on `B` dominates every value on `A ∖ B`, then `|B| · ∑_A f ≤ |A| · ∑_B f`. -/
theorem card_mul_sum_le_of_dominates {α : Type} [DecidableEq α] (A B : Finset α) (f : α → ℝ)
    (hBA : B ⊆ A) (hdom : ∀ b ∈ B, ∀ a ∈ A \ B, f a ≤ f b) :
    (B.card : ℝ) * ∑ a ∈ A, f a ≤ (A.card : ℝ) * ∑ b ∈ B, f b := by
  have hsplit : ∑ a ∈ A, f a = ∑ b ∈ B, f b + ∑ a ∈ A \ B, f a := by
    rw [add_comm, Finset.sum_sdiff hBA]
  have hcard : (A.card : ℝ) = B.card + (A \ B).card := by
    rw [Finset.card_sdiff_of_subset hBA]
    have := Finset.card_le_card hBA
    push_cast [this]
    ring
  have key : (B.card : ℝ) * ∑ a ∈ A \ B, f a ≤ ((A \ B).card : ℝ) * ∑ b ∈ B, f b := by
    have e1 : (B.card : ℝ) * ∑ a ∈ A \ B, f a = ∑ a ∈ A \ B, ∑ _b ∈ B, f a := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have e2 : ((A \ B).card : ℝ) * ∑ b ∈ B, f b = ∑ _a ∈ A \ B, ∑ b ∈ B, f b := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [e1, e2]
    exact Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hdom b hb a ha
  rw [hsplit, hcard]
  nlinarith [key]


/-- A finite set has a top part of every size with respect to a real function. -/
theorem exists_top {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    ∀ k ≤ s.card, ∃ t ⊆ s, t.card = k ∧ ∀ x ∈ t, ∀ y ∈ s \ t, f y ≤ f x := by
  intro k
  induction k with
  | zero => intro _; exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨t, hts, htc, htop⟩ := ih (by omega)
    have hne : (s \ t).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hts]; omega
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (s \ t) f hne
    refine ⟨insert m t, Finset.insert_subset (Finset.mem_sdiff.1 hm).1 hts, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hm).2, htc]
    · intro x hx y hy
      have hy' : y ∈ s \ t := Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hy).1,
        fun h => (Finset.mem_sdiff.1 hy).2 (Finset.mem_insert_of_mem h)⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hmax y hy'
      · exact htop x hx y hy'


/-- A sequence of finite sets with `Ω i ⊆ Ω (i+1)` for `i < M` is nested on `[0, M]`. -/
theorem subset_of_succ_subset {α : Type} {Ω : ℕ → Finset α} {M : ℕ}
    (h : ∀ i < M, Ω i ⊆ Ω (i + 1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M) : Ω i ⊆ Ω j := by
  induction j with
  | zero => rw [Nat.le_zero.1 hij]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact (ih (by omega) (by omega)).trans (h j (by omega))
    · rw [show i = j + 1 by omega]


variable {V : Type} [DecidableEq V]

/-- Unfolding: the lines of the second orientation are the retained columns. -/
theorem lines_false (S : thm_density.Setup V) : S.lines false = S.Vr := rfl

/-- Unfolding: the lines of the forward orientation are the rows. -/
theorem lines_true (S : thm_density.Setup V) : S.lines true = S.T := rfl

/-- Unfolding: the crossers of the second orientation are the rows. -/
theorem cross_false (S : thm_density.Setup V) : S.cross false = S.T := rfl

/-- Unfolding: the crossers of the forward orientation are the retained columns. -/
theorem cross_true (S : thm_density.Setup V) : S.cross true = S.Vr := rfl

omit [DecidableEq V] in
/-- Unfolding of `r_A` in the second orientation. -/
theorem rA_false (S : thm_density.Setup V) : S.rA false = S.h := rfl

omit [DecidableEq V] in
/-- Unfolding of `r_A` in the forward orientation. -/
theorem rA_true (S : thm_density.Setup V) : S.rA true = S.r := rfl

omit [DecidableEq V] in
/-- Unfolding of `r_B` in the second orientation. -/
theorem rB_false (S : thm_density.Setup V) : S.rB false = S.r := rfl

omit [DecidableEq V] in
/-- Unfolding of `r_B` in the forward orientation. -/
theorem rB_true (S : thm_density.Setup V) : S.rB true = S.h := rfl

/-- A range of an orientation is a pair `(x, Λ)` with `x` a line, `Λ` a run of `x`, and
`1 ≤ Λ.1 ≤ Λ.2 ≤ K`. -/
theorem mem_allRanges {S : thm_density.Setup V} {fwd : Bool} {xΛ : List V × (ℕ × ℕ)}
    (h : xΛ ∈ S.allRanges fwd) :
    xΛ.1 ∈ S.lines fwd ∧ xΛ.2 ∈ S.rangesOf fwd xΛ.1 ∧ 1 ≤ xΛ.2.1 ∧ xΛ.2.1 ≤ xΛ.2.2 ∧
      xΛ.2.2 ≤ S.Kn := by
  unfold thm_density.Setup.allRanges at h
  obtain ⟨x, hx, hxΛ⟩ := Finset.mem_biUnion.1 h
  obtain ⟨Λ, hΛ, rfl⟩ := Finset.mem_image.1 hxΛ
  refine ⟨hx, hΛ, ?_⟩
  unfold thm_density.Setup.rangesOf thm_density.runRanges at hΛ
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hΛ
  exact ⟨hΛ.1.1.1, hΛ.2.1, hΛ.1.2.2⟩

/-- The non-empty pieces of ranges of the second orientation are pieces of that orientation. -/
theorem chosenPieces_subset (S : thm_density.Setup V) {chosen : Finset (List V × (ℕ × ℕ))}
    (h : chosen ⊆ S.allRanges false) : S.chosenPieces chosen ⊆ S.pieces false := by
  intro z hz
  unfold thm_density.Setup.chosenPieces at hz
  unfold thm_density.Setup.pieces
  simp only [Finset.mem_filter, Finset.mem_image] at hz ⊢
  obtain ⟨⟨xΛ, hxΛ, rfl⟩, hne⟩ := hz
  exact ⟨⟨xΛ, h hxΛ, rfl⟩, hne⟩

/-- There are at most as many non-empty pieces of a set of ranges as ranges. -/
theorem card_chosenPieces_le (S : thm_density.Setup V) (chosen : Finset (List V × (ℕ × ℕ))) :
    (S.chosenPieces chosen).card ≤ chosen.card :=
  (Finset.card_filter_le _ _).trans Finset.card_image_le

omit [DecidableEq V] in
/-- The order of the windows maps `[1, K]` into itself. -/
theorem order_mem (S : thm_density.Setup V) (fwd : Bool) {i : ℕ} (hi : i ∈ Finset.Icc 1 S.Kn) :
    S.order fwd i ∈ Finset.Icc 1 S.Kn := by
  unfold thm_density.Setup.order
  simp only [Finset.mem_Icc] at hi ⊢
  split_ifs <;> omega

/-- The windows of the web of lines or of pieces are `[1, K]`. -/
theorem webOf_windows (S : thm_density.Setup V) (fwd pc : Bool) :
    (S.webOf fwd pc).windows = Finset.Icc 1 S.Kn := by
  unfold thm_density.Setup.webOf
  split_ifs <;> rfl

/-- Unfolding of `webOf` for pieces. -/
theorem webOf_true (S : thm_density.Setup V) (fwd : Bool) : S.webOf fwd true = S.pieceWeb fwd := rfl

/-- Unfolding of `webOf` for lines. -/
theorem webOf_false (S : thm_density.Setup V) (fwd : Bool) : S.webOf fwd false = S.web fwd := rfl

/-- The number of meeting pairs is the sum over the rows of the numbers of columns they meet. -/
theorem card_meetPairs (T C : Finset (List V)) :
    (meetPairs T C).card = ∑ P ∈ T, colDeg C P := by
  unfold meetPairs colDeg
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.card_filter]

omit [DecidableEq V] in
/-- A function that increases along consecutive entries of a list increases along the list. -/
theorem lt_of_precedes_of_isChain {t : V → ℕ} {P : List V}
    (h : P.IsChain (fun a b => t a < t b)) {x y : V} (hxy : Precedes P x y) : t x < t y := by
  have hm : (P.map t).IsChain (· < ·) := List.isChain_map_of_isChain t (fun _ _ h => h) h
  have hp : (P.map t).Pairwise (· < ·) := List.isChain_iff_pairwise.1 hm
  obtain ⟨-, i, j, hij, hi, hj⟩ := hxy
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
  have := List.pairwise_iff_getElem.1 hp i j (by simpa using hi') (by simpa using hj') hij
  simpa using this

/-- Membership in `Π(J)`. -/
theorem mem_hitPairs {T C : Finset (List V)} {t : V → ℤ} {J : Set ℤ} {pq : List V × List V} :
    pq ∈ hitPairs T C t J ↔ pq.1 ∈ T ∧ pq.2 ∈ C ∧ ∃ v ∈ pq.1, v ∈ pq.2 ∧ t v ∈ J := by
  classical
  unfold hitPairs
  simp only [Finset.mem_filter, Finset.mem_product, and_assoc]

/-- A vertex of a member of a family is a vertex of the union of the family. -/
theorem mem_linkGraph_verts {R : Finset (List V)} {Q : List V} {v : V} (hQ : Q ∈ R) (hv : v ∈ Q) :
    v ∈ (linkGraph R).verts :=
  (Paper.Lib.listGraph_isSubgraph_linkGraph hQ).1 (List.mem_toFinset.2 hv)

omit [DecidableEq V] in
/-- Unfolding of the extended chain at an index of the original range. -/
theorem extCut_of_le {M : ℕ} {Ω : ℕ → Finset (V × Bool)} {top : Finset (V × Bool)} {j : ℕ}
    (hj : j ≤ M) : cor_timed_dense.extCut M Ω top (j : ℤ) = Ω j := by
  unfold cor_timed_dense.extCut
  split_ifs <;> first | omega | rfl

/-- A vertex of `D(𝓡)` is a vertex of `D(𝓡 ∪ G)`. -/
theorem mem_linkUnion_left {R : Finset (List V)} {G : Digraph V} {v : V}
    (h : v ∈ (linkGraph R).verts) : v ∈ (linkUnion R G).verts :=
  Finset.mem_union_left _ h

/-- A vertex of `G` is a vertex of `D(𝓡 ∪ G)`. -/
theorem mem_linkUnion_right {R : Finset (List V)} {G : Digraph V} {v : V}
    (h : v ∈ G.verts) : v ∈ (linkUnion R G).verts :=
  Finset.mem_union_right _ h

/-- A subpath (`IsSubpath`) of a path of `D` is a path of `D`: the first conjunct of the claim
`sec_prelim_digraphs.subpath_wd`, which this lemma takes as its argument. -/
theorem isPath_of_isSubpath (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {D : Digraph V}
    {Q Y : List V} (hQ : IsPath D Q) (h : IsSubpath Q Y) : IsPath D Y := by
  obtain ⟨u, v, hu, huv, rfl⟩ := h
  exact Paper.Lib.IsPath.subpath hC hQ hu huv

omit [DecidableEq V] in
/-- A subpath (`IsSubpath`) of a list is a contiguous segment of it. -/
theorem infix_of_isSubpath [DecidableEq V] {Q Y : List V} (h : IsSubpath Q Y) : Y <:+: Q := by
  obtain ⟨u, v, -, -, rfl⟩ := h
  exact Paper.Lib.subpath_infix Q u v

omit [DecidableEq V] in
/-- In a family of pairwise disjoint lists, the members containing the entries of a list whose
consecutive entries lie in a common member are all equal. -/
theorem eq_of_isChain_common {F : Finset (List V)}
    (hF : ∀ A ∈ F, ∀ B ∈ F, ∀ x, x ∈ A → x ∈ B → A = B) :
    ∀ (l : List V), l.IsChain (fun a b => ∃ A ∈ F, a ∈ A ∧ b ∈ A) →
      ∀ x ∈ l, ∀ y ∈ l, ∀ A ∈ F, ∀ B ∈ F, x ∈ A → y ∈ B → A = B
  | [], _ => by simp
  | [a], _ => by
    intro x hx y hy A hA B hB hxA hyB
    simp only [List.mem_singleton] at hx hy
    rw [hx] at hxA; rw [hy] at hyB
    exact hF A hA B hB a hxA hyB
  | a :: b :: l, hl => by
    rw [List.isChain_cons_cons] at hl
    obtain ⟨⟨C, hC, haC, hbC⟩, hl⟩ := hl
    have ih := eq_of_isChain_common hF (b :: l) hl
    -- every member containing an entry contains an entry of the tail
    have red : ∀ x ∈ a :: b :: l, ∀ A ∈ F, x ∈ A → ∃ x' ∈ b :: l, x' ∈ A := by
      intro x hx A hA hxA
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨b, List.mem_cons_self, (hF A hA C hC x hxA haC) ▸ hbC⟩
      · exact ⟨x, hx, hxA⟩
    intro x hx y hy A hA B hB hxA hyB
    obtain ⟨x', hx', hx'A⟩ := red x hx A hA hxA
    obtain ⟨y', hy', hy'B⟩ := red y hy B hB hyB
    exact ih x' hx' y' hy' A hA B hB hx'A hy'B


/-- The vertices of the union of a family of lists. -/
theorem mem_linkGraph_verts_iff {R : Finset (List V)} {v : V} :
    v ∈ (linkGraph R).verts ↔ ∃ Q ∈ R, v ∈ Q := by
  unfold linkGraph Digraph.biUnion listGraph
  simp

/-- The vertices of the union `D(𝓢,𝓟)` of a path of well-linked sets. -/
theorem mem_part_verts {p : WLData V} {a b : ℕ} {v : V} :
    v ∈ (p.part a b).verts ↔
      (∃ i ∈ Finset.Icc a b, v ∈ (p.S i).verts) ∨ ∃ i ∈ Finset.Ico a b, ∃ Q ∈ p.P i, v ∈ Q := by
  unfold WLData.part
  simp only [Digraph.union, Finset.mem_union, mem_linkGraph_verts_iff, Digraph.biUnion,
    Finset.mem_biUnion]
  constructor
  · rintro (h | ⟨Q, ⟨i, hi, hQ⟩, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, Q, hQ, hv⟩
  · rintro (h | ⟨i, hi, Q, hQ, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Q, ⟨i, hi, hQ⟩, hv⟩

/-- Membership in the set of the non-empty pieces of an orientation. -/
theorem mem_pieces {S : thm_density.Setup V} {fwd : Bool} {z : List V} :
    z ∈ S.pieces fwd ↔ (∃ xΛ ∈ S.allRanges fwd, S.piece xΛ.1 xΛ.2 = z) ∧ z ≠ [] := by
  unfold thm_density.Setup.pieces
  simp only [Finset.mem_filter, Finset.mem_image]

/-- The retained columns are columns: the first conjunct of the claim `thm_density.retained`
(`𝓥' ⊆ 𝓥`), which this lemma takes as its argument. -/
theorem Vr_subset (hC : Paper.Statements.thm_density.retained) {S : thm_density.Setup V}
    (hS : S.Valid) : S.Vr ⊆ S.C :=
  (hC V S hS).1

/-- The lines of an orientation are rows or columns (uses `𝓥' ⊆ 𝓥`, see `Vr_subset`). -/
theorem lines_subset (hC : Paper.Statements.thm_density.retained) {S : thm_density.Setup V}
    (hS : S.Valid) (fwd : Bool) : S.lines fwd ⊆ S.T ∪ S.C := by
  cases fwd
  · exact (Vr_subset hC hS).trans Finset.subset_union_right
  · exact Finset.subset_union_left

/-- The crossers of an orientation are rows or columns (uses `𝓥' ⊆ 𝓥`, see `Vr_subset`). -/
theorem cross_subset (hC : Paper.Statements.thm_density.retained) {S : thm_density.Setup V}
    (hS : S.Valid) (fwd : Bool) : S.cross fwd ⊆ S.T ∪ S.C := by
  cases fwd
  · exact Finset.subset_union_left
  · exact (Vr_subset hC hS).trans Finset.subset_union_right

/-- The lines of an orientation form a linkage (a subset of the rows or of the columns; uses
`𝓥' ⊆ 𝓥`, see `Vr_subset`). -/
theorem lines_linkage (hC : Paper.Statements.thm_density.retained) {S : thm_density.Setup V}
    (hS : S.Valid) (fwd : Bool) : IsLinkage S.D (S.lines fwd) := by
  cases fwd
  · exact Paper.Lib.IsLinkage.subset hS.hyp.hC (Vr_subset hC hS)
  · exact hS.hyp.hT

/-- The crossers of an orientation form a linkage (a subset of the rows or of the columns; uses
`𝓥' ⊆ 𝓥`, see `Vr_subset`). -/
theorem cross_linkage (hC : Paper.Statements.thm_density.retained) {S : thm_density.Setup V}
    (hS : S.Valid) (fwd : Bool) : IsLinkage S.D (S.cross fwd) := by
  cases fwd
  · exact hS.hyp.hT
  · exact Paper.Lib.IsLinkage.subset hS.hyp.hC (Vr_subset hC hS)

omit [DecidableEq V] in
/-- The order of the windows is an involution of `[1, K]`. -/
theorem order_order (S : thm_density.Setup V) (fwd : Bool) {i : ℕ} (hi : i ∈ Finset.Icc 1 S.Kn) :
    S.order fwd (S.order fwd i) = i := by
  unfold thm_density.Setup.order
  simp only [Finset.mem_Icc] at hi
  split_ifs <;> omega

omit [DecidableEq V] in
/-- The order of the windows is injective on `[1, K]`. -/
theorem order_inj (S : thm_density.Setup V) (fwd : Bool) {i j : ℕ} (hi : i ∈ Finset.Icc 1 S.Kn)
    (hj : j ∈ Finset.Icc 1 S.Kn) (h : S.order fwd i = S.order fwd j) : i = j := by
  rw [← order_order S fwd hi, ← order_order S fwd hj, h]

omit [DecidableEq V] in
/-- A piece of a line is a sublist of the line. -/
theorem piece_sublist (S : thm_density.Setup V) (x : List V) (Λ : ℕ × ℕ) : (S.piece x Λ).Sublist x :=
  List.filter_sublist

omit [DecidableEq V] in
/-- The first element of a filter of a list without repetitions is not preceded by another element
satisfying the predicate. -/
theorem not_precedes_head_filter [DecidableEq V] {x : List V} (hx : x.Nodup) {p : V → Bool} {c u : V}
    (hc : (x.filter p).head? = some c) (hu : u ∈ x) (hpu : p u = true) : ¬ Precedes x u c := by
  induction x with
  | nil => simp at hu
  | cons a l ih =>
    intro hprec
    rw [List.nodup_cons] at hx
    by_cases hpa : p a = true
    · rw [List.filter_cons_of_pos hpa] at hc
      simp only [List.head?_cons, Option.some.injEq] at hc
      subst hc
      -- `a` is the head of the list, so nothing precedes it
      rw [Paper.Lib.precedes_iff_idxOf (List.nodup_cons.2 hx)] at hprec
      simp at hprec
    · rw [List.filter_cons_of_neg hpa] at hc
      rcases List.mem_cons.1 hu with rfl | hu'
      · exact hpa hpu
      · have hcl : c ∈ l := by
          have := List.mem_of_mem_head? hc
          exact (List.mem_filter.1 this).1
        have hne : c ≠ a := fun h => hx.1 (h ▸ hcl)
        rw [Paper.Lib.precedes_cons_iff] at hprec
        rcases hprec with ⟨rfl, -⟩ | h
        · exact hpa hpu
        · exact ih hx.2 hc hu' h

omit [DecidableEq V] in
/-- The last element of a filter of a list without repetitions does not precede another element
satisfying the predicate. -/
theorem not_precedes_getLast_filter [DecidableEq V] {x : List V} (hx : x.Nodup) {p : V → Bool}
    {c u : V} (hc : (x.filter p).getLast? = some c) (hu : u ∈ x) (hpu : p u = true) :
    ¬ Precedes x c u := by
  intro h
  have hc' : (x.reverse.filter p).head? = some c := by
    rw [List.filter_reverse, List.head?_reverse]; exact hc
  exact not_precedes_head_filter (List.nodup_reverse.2 hx) hc' (List.mem_reverse.2 hu) hpu
    (Paper.Lib.precedes_reverse_iff.2 h)

/-- The states of a sequence construction: the sets `U_i` lie in the sets of the chains. -/
theorem U_subset_Y {W : WindowedWeb V} {w₀ L : ℕ} {s : ℕ → WebState V} {U : ℕ → Finset (List V)}
    (h : W.IsSeqConstruction w₀ L s U) {i : ℕ} (hi : i ∈ Finset.Icc 1 L) :
    U i ⊆ (s i).c.Y ∧ U i ⊆ (s (i - 1)).c.Y := by
  have h1 := (h.2 i hi).1
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have := (Finset.mem_inter.1 (h1 ha)).2
    exact (Finset.mem_filter.1 this).1
  · have := (Finset.mem_inter.1 (h1 ha)).1
    exact (Finset.mem_sdiff.1 this).1



/-- Two maximal runs without a break that contain the same slot are equal. -/
theorem runRanges_eq_of_mem {K : ℕ} {B : Finset ℕ} {Λ Λ' : ℕ × ℕ} (hΛ : Λ ∈ thm_density.runRanges K B)
    (hΛ' : Λ' ∈ thm_density.runRanges K B) {i : ℕ} (hi : i ∈ Finset.Icc Λ.1 Λ.2)
    (hi' : i ∈ Finset.Icc Λ'.1 Λ'.2) : Λ = Λ' := by
  unfold thm_density.runRanges at hΛ hΛ'
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hΛ hΛ' hi hi'
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, hle, hnb, hlo, hhi⟩ := hΛ
  obtain ⟨⟨⟨a1', a2'⟩, b1', b2'⟩, hle', hnb', hlo', hhi'⟩ := hΛ'
  have h1 : Λ.1 = Λ'.1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · rcases hlo' with h0 | hb
      · omega
      · exact hnb (Λ'.1 - 1) ⟨by omega, by omega⟩ hb
    · rcases hlo with h0 | hb
      · omega
      · exact hnb' (Λ.1 - 1) ⟨by omega, by omega⟩ hb
  have h2 : Λ.2 = Λ'.2 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · rcases hhi with h0 | hb
      · omega
      · exact hnb' (Λ.2 + 1) ⟨by omega, by omega⟩ hb
    · rcases hhi' with h0 | hb
      · omega
      · exact hnb (Λ'.2 + 1) ⟨by omega, by omega⟩ hb
  exact Prod.ext h1 h2

omit [DecidableEq V] in
/-- A vertex of a line with time in the slot `J_i`, `i ∈ Λ`, lies on the piece of `Λ`. -/
theorem mem_piece_of_slot (S : thm_density.Setup V) {x : List V} {Λ : ℕ × ℕ} {i : ℕ}
    (hi : i ∈ Finset.Icc Λ.1 Λ.2) {v : V} (hv : v ∈ x) (ht : S.t v ∈ S.J i) : v ∈ S.piece x Λ := by
  unfold thm_density.Setup.piece
  refine List.mem_filter.2 ⟨hv, decide_eq_true ⟨i, hi, ?_⟩⟩
  exact ht



omit [DecidableEq V] in
/-- In the forward orientation the windows are ordered by slot index. -/
theorem order_true (S : thm_density.Setup V) (k : ℕ) : S.order true k = k := by
  unfold thm_density.Setup.order
  simp

/-- Membership in the set of chains after the replacement. -/
theorem mem_replacedChains {S : thm_density.Setup V} {fwd : Bool}
    {rec : ℕ → List (List V × Finset (List V))} {c : WebChain V} :
    c ∈ S.replacedChains fwd rec ↔ ∃ i ∈ Finset.Icc 1 S.Kn, ∃ qZ ∈ rec i,
      c = ⟨S.order fwd i, qZ.1, if fwd then S.replaceSet fwd i qZ.2 else qZ.2⟩ := by
  unfold thm_density.Setup.replacedChains
  simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i, hi, qZ, hqZ, rfl⟩; exact ⟨i, hi, qZ, hqZ, rfl⟩
  · rintro ⟨i, hi, qZ, hqZ, rfl⟩; exact ⟨i, hi, qZ, hqZ, rfl⟩

/-- Membership in the image of a recorded set under the replacement. -/
theorem mem_replaceSet {S : thm_density.Setup V} {fwd : Bool} {i : ℕ} {Z : Finset (List V)}
    {z : List V} :
    z ∈ S.replaceSet fwd i Z ↔ ∃ xΛ ∈ S.allRanges fwd, xΛ.1 ∈ Z ∧ i ∈ Finset.Icc xΛ.2.1 xΛ.2.2 ∧
      S.piece xΛ.1 xΛ.2 = z := by
  unfold thm_density.Setup.replaceSet
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨xΛ, ⟨h1, h2, h3⟩, h4⟩; exact ⟨xΛ, h1, h2, h3, h4⟩
  · rintro ⟨xΛ, h1, h2, h3, h4⟩; exact ⟨xΛ, ⟨h1, h2, h3⟩, h4⟩

/-- A slot that is not a break lies in a maximal run without breaks. -/
theorem exists_run {K : ℕ} {B : Finset ℕ} {i : ℕ} (hi : i ∈ Finset.Icc 1 K) (hiB : i ∉ B) :
    ∃ Λ ∈ thm_density.runRanges K B, i ∈ Finset.Icc Λ.1 Λ.2 := by
  classical
  rw [Finset.mem_Icc] at hi
  -- the upper end: the least `n ≥ i` with `n = K` or `n + 1 ∈ B`
  have hex : ∃ n, i ≤ n ∧ (n = K ∨ n + 1 ∈ B) := ⟨K, hi.2, Or.inl rfl⟩
  set hiN := Nat.find hex with hhiN
  have hspec := Nat.find_spec hex
  have hmin : ∀ n, i ≤ n → (n = K ∨ n + 1 ∈ B) → hiN ≤ n := fun n h1 h2 => Nat.find_min' hex ⟨h1, h2⟩
  -- the lower end: `i - d` for the least `d` with `i - d = 1` or `i - d - 1 ∈ B`
  have hex' : ∃ d, d < i ∧ (i - d = 1 ∨ i - d - 1 ∈ B) := ⟨i - 1, by omega, Or.inl (by omega)⟩
  set dN := Nat.find hex' with hdN
  have hspec' := Nat.find_spec hex'
  have hmin' : ∀ d, d < i → (i - d = 1 ∨ i - d - 1 ∈ B) → dN ≤ d :=
    fun d h1 h2 => Nat.find_min' hex' ⟨h1, h2⟩
  have hiK : hiN ≤ K := hmin K hi.2 (Or.inl rfl)
  refine ⟨(i - dN, hiN), ?_, Finset.mem_Icc.2 ⟨by omega, hspec.1⟩⟩
  unfold thm_density.runRanges
  refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩,
    Finset.mem_Icc.2 ⟨by omega, hiK⟩⟩, by simp only; omega, fun j hj hjB => ?_, hspec'.2, hspec.2⟩
  simp only [Finset.mem_Icc] at hj
  rcases lt_trichotomy j i with h | h | h
  · have := hmin' (i - j - 1) (by omega) (Or.inr (by
      rw [show i - (i - j - 1) - 1 = j by omega]; exact hjB))
    omega
  · exact hiB (h ▸ hjB)
  · have := hmin (j - 1) (by omega) (Or.inr (by rw [show j - 1 + 1 = j by omega]; exact hjB))
    omega

/-- The slots of a range are not breaks of its line. -/
theorem nobreak_of_mem_allRanges {S : thm_density.Setup V} {fwd : Bool} {xΛ : List V × (ℕ × ℕ)}
    (h : xΛ ∈ S.allRanges fwd) {i : ℕ} (hi : i ∈ Finset.Icc xΛ.2.1 xΛ.2.2) :
    i ∉ S.brk fwd xΛ.1 := by
  have h2 := (mem_allRanges h).2.1
  unfold thm_density.Setup.rangesOf thm_density.runRanges at h2
  exact (Finset.mem_filter.1 h2).2.2.1 i hi

/-- Distinct chosen ranges that contain the slot `i` have distinct non-empty pieces: their lines are
disjoint (tacit use of `thm_density.retained`, `𝓥' ⊆ 𝓥`, the lines of the second orientation form a
linkage), and two maximal runs of one line that contain `i` are equal. (Used tacitly by the paper in the proofs of
`thm_density.slot_alpha_covered` and `thm_density.slot_alpha_uncovered`; not a statement of the paper.)
Takes `thm_density.retained` as its first argument, for the disjointness of the lines. -/
theorem chosen_piece_inj (hret : Paper.Statements.thm_density.retained)
    {S : thm_density.Setup V} (hS : S.Valid) {R : ℕ → Finset (List V)}
    {chosen : Finset (List V × (ℕ × ℕ))} (hch : S.IsChosen R chosen) {i : ℕ}
    {xΛ xΛ' : List V × (ℕ × ℕ)} (hxΛc : xΛ ∈ chosen) (hxΛc' : xΛ' ∈ chosen)
    (hiΛ : i ∈ Finset.Icc xΛ.2.1 xΛ.2.2) (hiΛ' : i ∈ Finset.Icc xΛ'.2.1 xΛ'.2.2)
    (hne : S.piece xΛ.1 xΛ.2 ≠ []) (heq : S.piece xΛ.1 xΛ.2 = S.piece xΛ'.1 xΛ'.2) : xΛ = xΛ' := by
  obtain ⟨hx, hΛ, -⟩ := mem_allRanges (hch.1 hxΛc)
  obtain ⟨hx', hΛ', -⟩ := mem_allRanges (hch.1 hxΛc')
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
  have hv1 : v ∈ xΛ.1 := (List.filter_sublist).subset hv
  have hv2 : v ∈ xΛ'.1 := (List.filter_sublist).subset (heq ▸ hv)
  have hxx : xΛ.1 = xΛ'.1 :=
    Paper.Lib.IsLinkage.eq_of_mem (lines_linkage hret hS false) hx hx' hv1 hv2
  rw [← hxx] at hΛ'
  exact Prod.ext hxx (runRanges_eq_of_mem hΛ hΛ' hiΛ hiΛ')

/-- Double counting of the pairs `(i, x)` with `P i x`. -/
theorem sum_card_filter_comm {α : Type} (I : Finset ℕ) (T : Finset α) (P : ℕ → α → Prop)
    [∀ i x, Decidable (P i x)] :
    ∑ i ∈ I, (T.filter (fun x => P i x)).card = ∑ x ∈ T, (I.filter (fun i => P i x)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm


/-- There are at most as many chains after the replacement as recorded sets. -/
theorem card_replacedChains_le (S : thm_density.Setup V) (fwd : Bool)
    (rec : ℕ → List (List V × Finset (List V))) :
    (S.replacedChains fwd rec).card ≤ ∑ i ∈ Finset.Icc 1 S.Kn, (rec i).length := by
  unfold thm_density.Setup.replacedChains
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
  exact (List.toFinset_card_le _).trans (le_of_eq (List.length_map _))



omit [DecidableEq V] in
/-- A path whose first vertex lies in a set `Z` closed under the arcs not entering `z`, and that
avoids `z`, lies in `Z`. -/
theorem mem_of_closed {D : Digraph V} {Z : Finset V} {z : V}
    (hcl : ∀ p ∈ D.arcs, p.1 ∈ Z → p.2 ≠ z → p.2 ∈ Z) :
    ∀ (P : List V), P.IsChain (fun a b => (a, b) ∈ D.arcs) → (∀ x ∈ P.head?, x ∈ Z) → z ∉ P →
      ∀ v ∈ P, v ∈ Z
  | [], _, _, _ => by simp
  | [a], _, h, _ => by simpa using h
  | a :: b :: l, hc, h, hz => by
    rw [List.isChain_cons_cons] at hc
    have ha : a ∈ Z := h a rfl
    have hb : b ∈ Z := hcl (a, b) hc.1 ha (fun hb => hz (hb ▸ List.mem_cons_of_mem _ List.mem_cons_self))
    have ih := mem_of_closed hcl (b :: l) hc.2 (by simpa using hb)
      (fun h' => hz (List.mem_cons_of_mem _ h'))
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ha
    · exact ih v hv

/-- A separation by one vertex `z`: there is no `X`-`Y`-linkage of order two. -/
theorem no_linkage_two {D : Digraph V} {X Y Z : Finset V} {z : V}
    (hX : ∀ x ∈ X, x ≠ z → x ∈ Z) (hY : ∀ y ∈ Y, y ∉ Z)
    (hcl : ∀ p ∈ D.arcs, p.1 ∈ Z → p.2 ≠ z → p.2 ∈ Z) :
    ¬ ∃ L, IsXYLinkage D X Y L ∧ L.card = 2 := by
  rintro ⟨L, hL, hc⟩
  obtain ⟨P1, P2, hne, rfl⟩ := Finset.card_eq_two.1 hc
  have hP1 : P1 ∈ ({P1, P2} : Finset (List V)) := Finset.mem_insert_self _ _
  have hP2 : P2 ∈ ({P1, P2} : Finset (List V)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  -- one of the two paths avoids `z`
  have : ∃ P ∈ ({P1, P2} : Finset (List V)), z ∉ P := by
    by_contra h
    push Not at h
    exact Finset.disjoint_left.1 (Paper.Lib.IsLinkage.disjoint hL.1 hP1 hP2 hne)
      (List.mem_toFinset.2 (h P1 hP1)) (List.mem_toFinset.2 (h P2 hP2))
  obtain ⟨P, hP, hzP⟩ := this
  have hpath := hL.1.1 P hP
  obtain ⟨⟨x, hx, hxs⟩, y, hy, hye⟩ := hL.2 P hP
  have hall := mem_of_closed hcl P hpath.1.2.2 (fun x' hx' => by
    rw [Option.mem_def] at hx'
    have := hxs.symm.trans hx'
    rw [Option.some.injEq] at this
    subst this
    exact hX x hx (fun h => hzP (h ▸ Paper.Lib.StartsAt.mem hxs))) hzP
  exact hY y hy (hall y (Paper.Lib.EndsAt.mem hye))


/-- Separators of `fig:residual-clock` (data for the proof of `fig_residual_clock.Q_minimal`): for
each arc `e` of a row outside the columns, a vertex `z` and the set `Z` of the vertices reachable from
the starts of the rows other than `z` in `D(𝓡 ∪ 𝓠) - e - z`. -/
def figSep : ℕ × ℕ → ℕ × Finset ℕ
  | (1, 2) => (6, {1})
  | (3, 4) => (6, {1, 2, 3, 12})
  | (4, 5) => (7, {1, 2, 3, 4, 6, 11, 12})
  | (6, 7) => (1, {6})
  | (7, 8) => (1, {6, 7, 15})
  | (8, 9) => (1, {6, 7, 8, 15})
  | (9, 10) => (1, {6, 7, 8, 9, 13, 15})
  | _ => (0, ∅)


end Paper.Lib.Density2
