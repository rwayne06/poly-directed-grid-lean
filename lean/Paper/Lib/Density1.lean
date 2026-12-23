import Paper.Defs.Density
import Paper.Statements.Density
import Paper.Lib.Linkages
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Helpers for the proofs of Section 6 (the density theorem)

General facts about the definitions of `Paper.Defs.Density` and about lists and finite sets. None of
them states a claim of the paper. Two lemmas restate the content of a claim and therefore take that
claim as their first argument and are derived from it: `Vr_subset` (the first conjunct of
`thm_density.retained`, `𝓥' ⊆ 𝓥`) and `slot_unique` (the first conjunct of
`thm_density.windows_disjoint`, the slots are pairwise disjoint).
-/

namespace Paper.Lib.Density1

open Paper.Defs

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

/-- A vertex of a cluster `S_i`, `a ≤ i ≤ b`, is a vertex of the union `D(𝓢,𝓟) = p.part a b`. -/
theorem mem_part_verts_of_mem_S {p : WLData V} {a b i : ℕ} {v : V} (hai : a ≤ i) (hib : i ≤ b)
    (hv : v ∈ (p.S i).verts) : v ∈ (p.part a b).verts := by
  unfold WLData.part
  exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_Icc.2 ⟨hai, hib⟩, hv⟩)

/-- The interfaces `A(S_a)` and `B(S_b)` of a path of well-linked sets lie in its union. -/
theorem A_subset_part {F : Digraph V} {p : WLData V} {w a b : ℕ} (hp : IsWLPath F p w a b) :
    p.A a ⊆ (p.part a b).verts := fun _ hv =>
  mem_part_verts_of_mem_S le_rfl hp.2.1 ((hp.2.2.2.2.1 a le_rfl hp.2.1).1 hv)

/-- See `A_subset_part`. -/
theorem B_subset_part {F : Digraph V} {p : WLData V} {w a b : ℕ} (hp : IsWLPath F p w a b) :
    p.B b ⊆ (p.part a b).verts := fun _ hv =>
  mem_part_verts_of_mem_S hp.2.1 le_rfl ((hp.2.2.2.2.1 b hp.2.1 le_rfl).2.1 hv)

/-- The retained columns are columns: the first conjunct of the claim `thm_density.retained`
(`𝓥' ⊆ 𝓥`), which this lemma takes as its argument. -/
theorem Vr_subset (hC : Paper.Statements.thm_density.retained) {S : thm_density.Setup V}
    (hS : S.Valid) : S.Vr ⊆ S.C :=
  (hC V S hS).1

/-! ### Orientations -/

section Orient
variable (S : thm_density.Setup V)

@[simp] theorem lines_true : S.lines true = S.T := rfl
@[simp] theorem lines_false : S.lines false = S.Vr := rfl
@[simp] theorem cross_true : S.cross true = S.Vr := rfl
@[simp] theorem cross_false : S.cross false = S.T := rfl
omit [DecidableEq V] in
@[simp] theorem rA_true : S.rA true = S.r := rfl
omit [DecidableEq V] in
@[simp] theorem rA_false : S.rA false = S.h := rfl
omit [DecidableEq V] in
@[simp] theorem rB_true : S.rB true = S.h := rfl
omit [DecidableEq V] in
@[simp] theorem rB_false : S.rB false = S.r := rfl

/-- The lines and the crossers of an orientation are rows and retained columns. -/
theorem lines_union_cross (fwd : Bool) : S.lines fwd ∪ S.cross fwd = S.T ∪ S.Vr := by
  cases fwd
  · simp [Finset.union_comm]
  · simp

theorem lines_subset (fwd : Bool) : S.lines fwd ⊆ S.T ∪ S.Vr := by
  rw [← lines_union_cross S fwd]; exact Finset.subset_union_left

theorem cross_subset (fwd : Bool) : S.cross fwd ⊆ S.T ∪ S.Vr := by
  rw [← lines_union_cross S fwd]; exact Finset.subset_union_right

end Orient

/-! ### Hits -/

theorem mem_hitPairs {T C : Finset (List V)} {t : V → ℤ} {J : Set ℤ} {x : List V × List V} :
    x ∈ hitPairs T C t J ↔ x.1 ∈ T ∧ x.2 ∈ C ∧ ∃ v ∈ x.1, v ∈ x.2 ∧ t v ∈ J := by
  unfold hitPairs
  simp only [Finset.mem_filter, Finset.mem_product, and_assoc]

theorem hitPairs_mono {T T' C C' : Finset (List V)} {t : V → ℤ} {J J' : Set ℤ} (hT : T ⊆ T')
    (hC : C ⊆ C') (hJ : J ⊆ J') : hitPairs T C t J ⊆ hitPairs T' C' t J' := by
  intro x hx
  rw [mem_hitPairs] at hx ⊢
  obtain ⟨h1, h2, v, hv1, hv2, hv3⟩ := hx
  exact ⟨hT h1, hC h2, v, hv1, hv2, hJ hv3⟩

theorem hitPairs_swap (T C : Finset (List V)) (t : V → ℤ) (J : Set ℤ) :
    hitPairs C T t J = (hitPairs T C t J).image Prod.swap := by
  ext ⟨a, b⟩
  simp only [mem_hitPairs, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, v, hva, hvb, hv⟩
    exact ⟨b, a, ⟨hb, ha, v, hvb, hva, hv⟩, rfl, rfl⟩
  · rintro ⟨b', a', ⟨hb, ha, v, hvb, hva, hv⟩, rfl, rfl⟩
    exact ⟨ha, hb, v, hva, hvb, hv⟩

theorem card_hitPairs_swap (T C : Finset (List V)) (t : V → ℤ) (J : Set ℤ) :
    (hitPairs C T t J).card = (hitPairs T C t J).card := by
  rw [hitPairs_swap, Finset.card_image_of_injective _ Prod.swap_injective]

theorem hitPairs_empty_J (T C : Finset (List V)) (t : V → ℤ) : hitPairs T C t ∅ = ∅ := by
  ext x; simp [mem_hitPairs]

theorem e_empty (T C : Finset (List V)) (t : V → ℤ) : thm_density.e T C t ∅ = 0 := by
  unfold thm_density.e; rw [hitPairs_empty_J]; simp

theorem e_nonneg (T C : Finset (List V)) (t : V → ℤ) (J : Set ℤ) : 0 ≤ thm_density.e T C t J := by
  unfold thm_density.e; positivity

/-- `e(J) r h = |Π(J)|` when `rh ≠ 0` (definition of `e`). -/
theorem e_mul {T C : Finset (List V)} {t : V → ℤ} (J : Set ℤ) (h : (T.card : ℝ) * C.card ≠ 0) :
    thm_density.e T C t J * T.card * C.card = (hitPairs T C t J).card := by
  unfold thm_density.e; rw [mul_assoc, div_mul_cancel₀ _ h]

/-! ### Slots -/

/-- With `ν > 0`, the slot boundaries chosen as least ends strictly increase. -/
theorem tau_lt {T C : Finset (List V)} {t : V → ℤ} {ν : ℝ} {K : ℕ} {τ : ℕ → ℤ}
    (h : thm_density.IsSlotSeq T C t ν K τ) (hν : 0 < ν) {i : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ K) :
    τ (i - 1) < τ i := by
  by_contra hle
  have hle := not_lt.1 hle
  have h1 := (h.2 i hi1 hiK).1
  rw [Set.Ioc_eq_empty (not_lt.2 hle), e_empty] at h1
  linarith

theorem tau_mono {T C : Finset (List V)} {t : V → ℤ} {ν : ℝ} {K : ℕ} {τ : ℕ → ℤ}
    (h : thm_density.IsSlotSeq T C t ν K τ) (hν : 0 < ν) {i j : ℕ} (hij : i ≤ j) (hjK : j ≤ K) :
    τ i ≤ τ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have := tau_lt h hν (i := j + 1) (by omega) hjK
    simp only [Nat.add_sub_cancel] at this
    exact (ih (by omega)).trans this.le

/-! ### Lists: filters that are subpaths -/

/-- If the vertices of a path `x` satisfying `p` form the empty set or the vertex set of a subpath,
then the list of these vertices (in the order of `x`) is empty or that subpath. -/
theorem filter_empty_or_subpath {x : List V} (hx : x.Nodup) (p : V → Prop) [DecidablePred p]
    (h : IsEmptyOrSubpath x (x.toFinset.filter p)) :
    x.filter (fun v => decide (p v)) = [] ∨ IsSubpath x (x.filter (fun v => decide (p v))) := by
  rcases h with h | ⟨Y, hY, hYeq⟩
  · left
    rw [List.filter_eq_nil_iff]
    intro a ha hpa
    have : a ∈ x.toFinset.filter p := Finset.mem_filter.2 ⟨List.mem_toFinset.2 ha, by simpa using hpa⟩
    rw [h] at this; simp at this
  · right
    have hYx : Y <:+: x := by
      obtain ⟨u, v, -, -, rfl⟩ := hY
      exact Paper.Lib.subpath_infix x u v
    have hmemY : ∀ a, a ∈ Y ↔ a ∈ x ∧ p a := by
      intro a
      have := congrArg (a ∈ ·) hYeq
      simp only [Finset.mem_filter, List.mem_toFinset] at this
      exact Iff.of_eq this.symm
    have heq : x.filter (fun v => decide (p v)) = Y := by
      obtain ⟨s, s', rfl⟩ := hYx
      have hnd := hx
      rw [List.nodup_append, List.nodup_append] at hnd
      rw [List.filter_append, List.filter_append]
      have h1 : s.filter (fun v => decide (p v)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha hpa
        have haY : a ∈ Y := (hmemY a).2 ⟨by simp [ha], by simpa using hpa⟩
        exact hnd.1.2.2 a ha a haY rfl
      have h2 : Y.filter (fun v => decide (p v)) = Y := by
        rw [List.filter_eq_self]
        intro a ha
        simpa using ((hmemY a).1 ha).2
      have h3 : s'.filter (fun v => decide (p v)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha hpa
        have haY : a ∈ Y := (hmemY a).2 ⟨by simp [ha], by simpa using hpa⟩
        exact hnd.2.2 a (List.mem_append_right _ haY) a ha rfl
      rw [h1, h2, h3]; simp
    rw [heq]; exact hY

/-- `l.filter p` is a contiguous block of `l`: `l = s ++ m ++ s'` with `p` true on `m` and false on
`s`, `s'`. -/
def IsBlock (p : V → Bool) (l : List V) : Prop :=
  ∃ s m s', l = s ++ m ++ s' ∧ (∀ v ∈ s, p v = false) ∧ (∀ v ∈ m, p v = true) ∧
    ∀ v ∈ s', p v = false

theorem isBlock_of_filter_infix {p : V → Bool} {l : List V} (h : l.filter p <:+: l) :
    IsBlock p l := by
  obtain ⟨s, s', hl⟩ := h
  refine ⟨s, l.filter p, s', hl.symm, ?_, fun v hv => (List.mem_filter.1 hv).2, ?_⟩
  · have hff : (l.filter p).filter p = l.filter p :=
      List.filter_eq_self.2 (fun a ha => (List.mem_filter.1 ha).2)
    have hlen := congrArg (fun l' => (l'.filter p).length) hl
    simp only [List.filter_append, List.length_append, hff] at hlen
    have : (s.filter p).length = 0 := by omega
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at this
    intro v hv; simpa using this v hv
  · have hff : (l.filter p).filter p = l.filter p :=
      List.filter_eq_self.2 (fun a ha => (List.mem_filter.1 ha).2)
    have hlen := congrArg (fun l' => (l'.filter p).length) hl
    simp only [List.filter_append, List.length_append, hff] at hlen
    have : (s'.filter p).length = 0 := by omega
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at this
    intro v hv; simpa using this v hv

theorem filter_infix_of_isBlock {p : V → Bool} {l : List V} (h : IsBlock p l) :
    l.filter p <:+: l := by
  obtain ⟨s, m, s', rfl, hs, hm, hs'⟩ := h
  have h1 : s.filter p = [] := List.filter_eq_nil_iff.2 fun v hv => by simp [hs v hv]
  have h2 : m.filter p = m := List.filter_eq_self.2 hm
  have h3 : s'.filter p = [] := List.filter_eq_nil_iff.2 fun v hv => by simp [hs' v hv]
  rw [List.filter_append, List.filter_append, h1, h2, h3]
  simp only [List.nil_append, List.append_nil]
  exact ⟨s, s', rfl⟩

theorem IsBlock.cons {p : V → Bool} {a : V} {l : List V} (h : IsBlock p (a :: l)) : IsBlock p l := by
  obtain ⟨s, m, s', hl, hs, hm, hs'⟩ := h
  rcases s with _ | ⟨b, s⟩
  · rcases m with _ | ⟨c, m⟩
    · rcases s' with _ | ⟨d, s'⟩
      · simp at hl
      · simp only [List.nil_append, List.cons.injEq] at hl
        exact ⟨[], [], s', by simp [hl.2], by simp, by simp,
          fun v hv => hs' v (List.mem_cons_of_mem _ hv)⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hl
      exact ⟨[], m, s', by simp [hl.2], by simp, fun v hv => hm v (List.mem_cons_of_mem _ hv), hs'⟩
  · simp only [List.cons_append, List.cons.injEq] at hl
    exact ⟨s, m, s', hl.2, fun v hv => hs v (List.mem_cons_of_mem _ hv), hm, hs'⟩

theorem IsBlock.reverse {p : V → Bool} {l : List V} (h : IsBlock p l) : IsBlock p l.reverse := by
  obtain ⟨s, m, s', rfl, hs, hm, hs'⟩ := h
  exact ⟨s'.reverse, m.reverse, s.reverse, by simp,
    fun v hv => hs' v (List.mem_reverse.1 hv), fun v hv => hm v (List.mem_reverse.1 hv),
    fun v hv => hs v (List.mem_reverse.1 hv)⟩

theorem IsBlock.append_left {p : V → Bool} {t l : List V} (h : IsBlock p (t ++ l)) : IsBlock p l := by
  induction t with
  | nil => simpa using h
  | cons a t ih => exact ih (IsBlock.cons h)

theorem IsBlock.append_right {p : V → Bool} {l t : List V} (h : IsBlock p (l ++ t)) :
    IsBlock p l := by
  have := (IsBlock.reverse h)
  rw [List.reverse_append] at this
  simpa using IsBlock.reverse (IsBlock.append_left this)

/-- If the vertices of `l` satisfying `p` form a contiguous block of `l`, then so do those of every
contiguous segment of `l`. -/
theorem filter_infix_of_infix {p : V → Bool} {l z : List V} (h : l.filter p <:+: l) (hz : z <:+: l) :
    z.filter p <:+: z := by
  obtain ⟨t, t', rfl⟩ := hz
  exact filter_infix_of_isBlock (IsBlock.append_left (IsBlock.append_right (isBlock_of_filter_infix h)))

/-! ### Windows, parts and the order of the windows -/

section Windows

variable (S : thm_density.Setup V)

theorem order_mem (fwd : Bool) {k : ℕ} (hk : k ∈ Finset.Icc 1 S.Kn) :
    S.order fwd k ∈ Finset.Icc 1 S.Kn := by
  rw [Finset.mem_Icc] at hk ⊢
  unfold thm_density.Setup.order
  split_ifs <;> omega

theorem order_order (fwd : Bool) {k : ℕ} (hk : k ∈ Finset.Icc 1 S.Kn) :
    S.order fwd (S.order fwd k) = k := by
  rw [Finset.mem_Icc] at hk
  unfold thm_density.Setup.order
  split_ifs <;> omega

theorem order_inj (fwd : Bool) {k k' : ℕ} (hk : k ∈ Finset.Icc 1 S.Kn)
    (hk' : k' ∈ Finset.Icc 1 S.Kn) (h : S.order fwd k = S.order fwd k') : k = k' := by
  rw [← order_order S fwd hk, ← order_order S fwd hk', h]

theorem mem_window {i : ℕ} {v : V} :
    v ∈ S.window i ↔ v ∈ linkVerts (S.T ∪ S.C) ∧ S.τ (i - 1) < S.t v ∧ S.t v ≤ S.τ i := by
  unfold thm_density.Setup.window; rw [Finset.mem_filter]

theorem mem_part {x : List V} {i : ℕ} {v : V} :
    v ∈ S.part x i ↔ v ∈ x ∧ S.τ (i - 1) < S.t v ∧ S.t v ≤ S.τ i := by
  unfold thm_density.Setup.part; simp

/-- On a row or a column, the vertices in the window `I_i` are the vertices of time in `J_i`. -/
theorem filter_window_eq_part {x : List V} (hx : x ∈ S.T ∪ S.C) (i : ℕ) :
    x.filter (fun v => decide (v ∈ S.window i)) = S.part x i := by
  unfold thm_density.Setup.part
  apply List.filter_congr
  intro v hv
  have : (v ∈ S.window i) ↔ (S.τ (i - 1) < S.t v ∧ S.t v ≤ S.τ i) := by
    rw [mem_window]; simp [Paper.Lib.mem_linkVerts_of_mem hx hv]
  exact decide_eq_decide.2 this

theorem web_piece_eq_part (fwd : Bool) {x : List V} (hx : x ∈ S.T ∪ S.C) (k : ℕ) :
    (S.web fwd).piece x k = S.part x (S.order fwd k) :=
  filter_window_eq_part S hx _

end Windows

/-! ### Slots: disjointness and unions of consecutive slots -/

section Slots

variable (S : thm_density.Setup V)

/-- Times in two slots `i < i'` are ordered. -/
theorem slot_lt (hS : S.Valid) (hν : 0 < densNu S.w0 S.L S.δ) {i i' : ℕ} (hii' : i < i')
    (hi' : i' ≤ S.Kn) {s s' : ℤ} (hs : s ≤ S.τ i) (hs' : S.τ (i' - 1) < s') : s < s' := by
  have := tau_mono hS.slots hν (show i ≤ i' - 1 by omega) (show i' - 1 ≤ S.Kn by omega)
  omega

/-- A time lies in at most one slot: the first conjunct of the claim `thm_density.windows_disjoint`
(the slots are pairwise disjoint, line 4990), which this lemma takes as its argument. -/
theorem slot_unique (hC : Paper.Statements.thm_density.windows_disjoint)
    {S : thm_density.Setup V} (hS : S.Valid) {i i' : ℕ}
    (hi : i ∈ Finset.Icc 1 S.Kn) (hi' : i' ∈ Finset.Icc 1 S.Kn) {s : ℤ}
    (h1 : S.τ (i - 1) < s ∧ s ≤ S.τ i) (h2 : S.τ (i' - 1) < s ∧ s ≤ S.τ i') : i = i' := by
  by_contra hne
  exact Set.disjoint_left.1 (hC V S hS i hi i' hi' hne).1 (Set.mem_Ioc.2 h1) (Set.mem_Ioc.2 h2)

/-- The union of the slots `lo, …, hi` is `(τ_{lo-1}, τ_{hi}]`. -/
theorem mem_slots_iff (hS : S.Valid) (hν : 0 < densNu S.w0 S.L S.δ) {lo hi : ℕ} (hlo : 1 ≤ lo)
    (hlohi : lo ≤ hi) (hhi : hi ≤ S.Kn) (s : ℤ) :
    (∃ i ∈ Finset.Icc lo hi, S.τ (i - 1) < s ∧ s ≤ S.τ i) ↔ S.τ (lo - 1) < s ∧ s ≤ S.τ hi := by
  classical
  constructor
  · rintro ⟨i, hi', h1, h2⟩
    rw [Finset.mem_Icc] at hi'
    exact ⟨lt_of_le_of_lt (tau_mono hS.slots hν (by omega) (by omega)) h1,
      h2.trans (tau_mono hS.slots hν hi'.2 hhi)⟩
  · rintro ⟨h1, h2⟩
    have hex : ∃ i, lo ≤ i ∧ s ≤ S.τ i := ⟨hi, hlohi, h2⟩
    let i := Nat.find hex
    have hi1 : lo ≤ i ∧ s ≤ S.τ i := Nat.find_spec hex
    have hile : i ≤ hi := Nat.find_min' hex ⟨hlohi, h2⟩
    refine ⟨i, Finset.mem_Icc.2 ⟨hi1.1, hile⟩, ?_, hi1.2⟩
    by_cases hilo : i = lo
    · rw [hilo]; exact h1
    · have := Nat.find_min hex (show i - 1 < i by omega)
      push Not at this
      exact this (by omega)

end Slots

/-! ### The greedy scan -/

section Greedy

variable (ρ : ℝ) (m : ℕ → ℝ)

theorem scan_succ (n : ℕ) :
    thm_density.greedyScan ρ m (n + 1) =
      if ρ ≤ (thm_density.greedyScan ρ m n).1 + m (n + 1) then
        (0, insert (n + 1) (thm_density.greedyScan ρ m n).2)
      else ((thm_density.greedyScan ρ m n).1 + m (n + 1), (thm_density.greedyScan ρ m n).2) := rfl

theorem scan_breaks_subset (n : ℕ) : (thm_density.greedyScan ρ m n).2 ⊆ Finset.Icc 1 n := by
  induction n with
  | zero => simp [thm_density.greedyScan]
  | succ n ih =>
    rw [scan_succ]
    split_ifs
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · simp
      · have := Finset.mem_Icc.1 (ih hi); exact Finset.mem_Icc.2 ⟨this.1, by omega⟩
    · intro i hi
      have := Finset.mem_Icc.1 (ih hi); exact Finset.mem_Icc.2 ⟨this.1, by omega⟩

theorem mem_scan_breaks (n i : ℕ) :
    i ∈ (thm_density.greedyScan ρ m n).2 ↔
      1 ≤ i ∧ i ≤ n ∧ ρ ≤ (thm_density.greedyScan ρ m (i - 1)).1 + m i := by
  induction n with
  | zero => simp [thm_density.greedyScan]; omega
  | succ n ih =>
    rw [scan_succ]
    split_ifs with h
    · rw [Finset.mem_insert, ih]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨by omega, le_rfl, by simpa using h⟩
        · exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hi : i = n + 1
        · exact Or.inl hi
        · exact Or.inr ⟨h1, by omega, h3⟩
    · rw [ih]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hi : i = n + 1
        · subst hi; simp at h3; exact absurd h3 h
        · exact ⟨h1, by omega, h3⟩

theorem scan_breaks_filter {i n : ℕ} (hin : i ≤ n) :
    (thm_density.greedyScan ρ m n).2.filter (fun j => j ≤ i) = (thm_density.greedyScan ρ m i).2 := by
  ext j
  rw [Finset.mem_filter, mem_scan_breaks, mem_scan_breaks]
  constructor
  · rintro ⟨⟨h1, -, h3⟩, h4⟩; exact ⟨h1, h4, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega, h3⟩, h2⟩

theorem scan_sup_le (n : ℕ) : (thm_density.greedyScan ρ m n).2.sup id ≤ n :=
  Finset.sup_le fun _ hj => (Finset.mem_Icc.1 (scan_breaks_subset ρ m n hj)).2

/-- The running sum is the total weight of the slots after the last break. -/
theorem scan_sum (n : ℕ) :
    (thm_density.greedyScan ρ m n).1 =
      ∑ j ∈ Finset.Ioc ((thm_density.greedyScan ρ m n).2.sup id) n, m j := by
  induction n with
  | zero => simp [thm_density.greedyScan]
  | succ n ih =>
    rw [scan_succ]
    split_ifs
    · simp only
      have : (insert (n + 1) (thm_density.greedyScan ρ m n).2).sup id = n + 1 := by
        rw [Finset.sup_insert]
        have := scan_sup_le ρ m n
        simp only [id_eq]
        omega
      rw [this]; simp
    · simp only
      have hle := scan_sup_le ρ m n
      rw [Finset.sum_Ioc_succ_top (by omega), ih]

/-- The block completed by a break `i` is the interval `(previous break, i]`: the slots after the
largest break of the scan before `i`, up to `i` (an unfolding of `breakBlock`). -/
theorem breakBlock_eq {K i : ℕ} (hi : i ∈ thm_density.greedyBreaks ρ m K) :
    thm_density.breakBlock (thm_density.greedyBreaks ρ m K) i =
      Finset.Ioc ((thm_density.greedyScan ρ m (i - 1)).2.sup id) i := by
  have hi' := (mem_scan_breaks ρ m K i).1 hi
  unfold thm_density.breakBlock thm_density.greedyBreaks
  congr 2
  rw [← scan_breaks_filter ρ m (show i - 1 ≤ K by omega)]
  congr 1
  ext _; constructor <;> intro h <;> omega

end Greedy

/-! ### Maximal runs -/

section Runs

theorem mem_runRanges {K : ℕ} {brk : Finset ℕ} {Λ : ℕ × ℕ} :
    Λ ∈ thm_density.runRanges K brk ↔
      1 ≤ Λ.1 ∧ Λ.1 ≤ Λ.2 ∧ Λ.2 ≤ K ∧ (∀ i ∈ Finset.Icc Λ.1 Λ.2, i ∉ brk) ∧
        (Λ.1 = 1 ∨ Λ.1 - 1 ∈ brk) ∧ (Λ.2 = K ∨ Λ.2 + 1 ∈ brk) := by
  unfold thm_density.runRanges
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, ⟨-, h2⟩⟩, h3, h4, h5, h6⟩; exact ⟨h1, h3, h2, h4, h5, h6⟩
  · rintro ⟨h1, h3, h2, h4, h5, h6⟩; exact ⟨⟨⟨h1, by omega⟩, ⟨by omega, h2⟩⟩, h3, h4, h5, h6⟩

/-- Two maximal runs that share a slot are equal. -/
theorem runRanges_eq_of_mem {K : ℕ} {brk : Finset ℕ} {Λ Λ' : ℕ × ℕ}
    (hΛ : Λ ∈ thm_density.runRanges K brk) (hΛ' : Λ' ∈ thm_density.runRanges K brk) {i : ℕ}
    (hi : i ∈ Finset.Icc Λ.1 Λ.2) (hi' : i ∈ Finset.Icc Λ'.1 Λ'.2) : Λ = Λ' := by
  rw [mem_runRanges] at hΛ hΛ'
  rw [Finset.mem_Icc] at hi hi'
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hΛ
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hΛ'
  have e1 : Λ.1 = Λ'.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · rcases b5 with b5 | b5
      · omega
      · exact a4 _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩) b5
    · rcases a5 with a5 | a5
      · omega
      · exact b4 _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩) a5
  have e2 : Λ.2 = Λ'.2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · rcases a6 with a6 | a6
      · omega
      · exact b4 _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩) a6
    · rcases b6 with b6 | b6
      · omega
      · exact a4 _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩) b6
  exact Prod.ext e1 e2

/-- Every slot that is not a break lies in a maximal run. -/
theorem exists_runRanges {K : ℕ} {brk : Finset ℕ} {i : ℕ} (hi : i ∈ Finset.Icc 1 K) (hib : i ∉ brk) :
    ∃ Λ ∈ thm_density.runRanges K brk, i ∈ Finset.Icc Λ.1 Λ.2 := by
  rw [Finset.mem_Icc] at hi
  set lo := (brk.filter (fun b => b < i)).sup id + 1 with hlo
  have hne : (brk.filter (fun b => i < b) ∪ {K + 1}).Nonempty := ⟨K + 1, by simp⟩
  set M := (brk.filter (fun b => i < b) ∪ {K + 1}).min' hne with hM
  have hMmem := Finset.min'_mem _ hne
  have hMle : M ≤ K + 1 := Finset.min'_le _ _ (by simp)
  have hMgt : i < M := by
    rw [← hM] at hMmem
    rcases Finset.mem_union.1 hMmem with h | h
    · exact (Finset.mem_filter.1 h).2
    · rw [Finset.mem_singleton] at h; omega
  have hsup : (brk.filter (fun b => b < i)).sup id < i := by
    rcases Finset.eq_empty_or_nonempty (brk.filter (fun b => b < i)) with h | h
    · rw [h]; simp; omega
    · obtain ⟨b, hb, hbs⟩ := Finset.exists_mem_eq_sup _ h id
      rw [hbs]; exact (Finset.mem_filter.1 hb).2
  refine ⟨(lo, M - 1), ?_, Finset.mem_Icc.2 ⟨by simp only; omega, by simp only; omega⟩⟩
  rw [mem_runRanges]
  simp only
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro b hb hbb
    rw [Finset.mem_Icc] at hb
    rcases lt_trichotomy b i with h | rfl | h
    · have : b ≤ (brk.filter (fun b => b < i)).sup id :=
        Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hbb, h⟩)
      omega
    · exact hib hbb
    · have : M ≤ b := Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hbb, h⟩))
      omega
  · rcases Finset.eq_empty_or_nonempty (brk.filter (fun b => b < i)) with h | h
    · left; rw [hlo, h]; simp
    · right
      obtain ⟨b, hb, hbs⟩ := Finset.exists_mem_eq_sup _ h id
      rw [hlo, hbs]; simpa using (Finset.mem_filter.1 hb).1
  · rw [← hM] at hMmem
    rcases Finset.mem_union.1 hMmem with h | h
    · right; rw [show M - 1 + 1 = M by omega]; exact (Finset.mem_filter.1 h).1
    · left; rw [Finset.mem_singleton] at h; omega

end Runs

/-! ### Double counting, ranges, pieces, crossers -/

theorem card_filter_product (T C : Finset (List V)) (P : List V → List V → Prop)
    [∀ x, DecidablePred (P x)] :
    ((T ×ˢ C).filter (fun pq => P pq.1 pq.2)).card = ∑ x ∈ T, (C.filter (P x)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.card_filter]

section Setup

variable (S : thm_density.Setup V)

/-- The pairs of a line and a crosser with a hit in the slot `i`, counted line by line. -/
theorem card_hitPairs_slot (A B : Finset (List V)) (i : ℕ) :
    ((hitPairs A B S.t (S.J i)).card : ℝ) = ∑ x ∈ A,
      ((B.filter (fun b => ∃ v ∈ x, v ∈ b ∧ S.τ (i - 1) < S.t v ∧ S.t v ≤ S.τ i)).card : ℝ) := by
  classical
  have h1 : (hitPairs A B S.t (S.J i)).card = ((A ×ˢ B).filter (fun pq =>
      (fun x b => ∃ v ∈ x, v ∈ b ∧ S.τ (i - 1) < S.t v ∧ S.t v ≤ S.τ i) pq.1 pq.2)).card := by
    unfold hitPairs
    congr 1
    apply Finset.filter_congr
    intro pq _
    simp [thm_density.Setup.J, Set.mem_Ioc]
  rw [h1, card_filter_product A B (fun x b => ∃ v ∈ x, v ∈ b ∧ S.τ (i - 1) < S.t v ∧ S.t v ≤ S.τ i)]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  congr 2

theorem mem_allRanges {fwd : Bool} {xΛ : List V × (ℕ × ℕ)} :
    xΛ ∈ S.allRanges fwd ↔ xΛ.1 ∈ S.lines fwd ∧ xΛ.2 ∈ S.rangesOf fwd xΛ.1 := by
  unfold thm_density.Setup.allRanges
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨Λ, hΛ, rfl⟩ := Finset.mem_image.1 h
    exact ⟨hx, hΛ⟩
  · rintro ⟨hx, hΛ⟩
    exact ⟨xΛ.1, hx, Finset.mem_image.2 ⟨xΛ.2, hΛ, rfl⟩⟩

theorem mem_rangesOf {fwd : Bool} {x : List V} {Λ : ℕ × ℕ} (h : Λ ∈ S.rangesOf fwd x) :
    1 ≤ Λ.1 ∧ Λ.1 ≤ Λ.2 ∧ Λ.2 ≤ S.Kn := by
  have := mem_runRanges.1 h
  exact ⟨this.1, this.2.1, this.2.2.1⟩

theorem mem_piece {x : List V} {Λ : ℕ × ℕ} {v : V} :
    v ∈ S.piece x Λ ↔ v ∈ x ∧ ∃ i ∈ Finset.Icc Λ.1 Λ.2, S.τ (i - 1) < S.t v ∧ S.t v ≤ S.τ i := by
  unfold thm_density.Setup.piece; simp

theorem mem_Q {fwd : Bool} {i : ℕ} {q : List V} :
    q ∈ S.Q fwd i ↔ (∃ b ∈ S.cross fwd, S.part b i = q) ∧ q ≠ [] := by
  unfold thm_density.Setup.Q
  rw [Finset.mem_filter, Finset.mem_image]

theorem rB_nonneg (fwd : Bool) : 0 ≤ S.rB fwd := by
  cases fwd <;> simp [thm_density.Setup.r, thm_density.Setup.h]

theorem rA_nonneg (fwd : Bool) : 0 ≤ S.rA fwd := by
  cases fwd <;> simp [thm_density.Setup.r, thm_density.Setup.h]

theorem weight_nonneg (fwd : Bool) (x : List V) (i : ℕ) : 0 ≤ S.weight fwd x i :=
  div_nonneg (Nat.cast_nonneg _) (rB_nonneg S fwd)

theorem rho_pos (hS : S.Valid) : 0 < S.ρ := by
  have hw : (1 : ℝ) ≤ S.w0 := by exact_mod_cast hS.hyp.hw0
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast hS.hyp.hL
  unfold thm_density.Setup.ρ densRho
  apply div_pos one_pos
  positivity

end Setup

/-! ### Lists and unions of paths -/

theorem find?_congr {l : List V} {p q : V → Bool} (h : ∀ a ∈ l, p a = q a) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.find?_cons, List.find?_cons, h a (List.mem_cons_self), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- If every list of `R` is a contiguous segment of a list of `R'`, then `D(R) ⊆ D(R')`. -/
theorem linkGraph_isSubgraph_of_infix {R R' : Finset (List V)} (h : ∀ Y ∈ R, ∃ X ∈ R', Y <:+: X) :
    (linkGraph R).IsSubgraph (linkGraph R') := by
  constructor
  · intro v hv
    unfold linkGraph Digraph.biUnion at hv ⊢
    obtain ⟨Y, hY, hv⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨X, hX, hYX⟩ := h Y hY
    exact Finset.mem_biUnion.2 ⟨X, hX, (Paper.Lib.listGraph_isSubgraph_of_infix hYX).1 hv⟩
  · intro e he
    obtain ⟨Y, hY, he⟩ := Paper.Lib.mem_linkGraph_arcs.1 he
    obtain ⟨X, hX, hYX⟩ := h Y hY
    exact Paper.Lib.mem_linkGraph_arcs.2 ⟨X, hX, (Paper.Lib.listGraph_isSubgraph_of_infix hYX).2 he⟩

section Setup

variable (S : thm_density.Setup V)

theorem mem_pieces {fwd : Bool} {z : List V} :
    z ∈ S.pieces fwd ↔ (∃ xΛ ∈ S.allRanges fwd, S.piece xΛ.1 xΛ.2 = z) ∧ z ≠ [] := by
  unfold thm_density.Setup.pieces
  rw [Finset.mem_filter, Finset.mem_image]

theorem piece_sublist (x : List V) (Λ : ℕ × ℕ) : (S.piece x Λ).Sublist x := by
  unfold thm_density.Setup.piece; exact List.filter_sublist

end Setup

/-! ### The covering process -/

/-- The covered set of the covering process consists of elements of the sets `Y^-(q)`. -/
theorem greedyCover_fst_subset {α β : Type} [DecidableEq α] (θ : ℝ) (Ym : β → Finset α)
    (U : Finset α) (ord : List β) (hU : ∀ q ∈ ord, Ym q ⊆ U) :
    (thm_density.greedyCover θ Ym ord).1 ⊆ U := by
  unfold thm_density.greedyCover
  suffices h : ∀ (l : List β) (st : Finset α × List (β × Finset α)), (∀ q ∈ l, Ym q ⊆ U) →
      st.1 ⊆ U → (l.foldl (thm_density.coverStep θ Ym) st).1 ⊆ U from
    h ord _ hU (Finset.empty_subset _)
  intro l
  induction l with
  | nil => intro st _ h; exact h
  | cons q l ih =>
    intro st hl hst
    rw [List.foldl_cons]
    apply ih _ (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))
    unfold thm_density.coverStep
    split_ifs
    · exact Finset.union_subset hst ((Finset.sdiff_subset).trans (hl q List.mem_cons_self))
    · exact hst

/-! ### Choosing elements of largest value -/

/-- A finite set with at least `n` elements has a subset of `n` elements whose values dominate the
values of the other elements. -/
theorem exists_top {α : Type} [DecidableEq α] (s : Finset α) (g : α → ℝ) :
    ∀ n : ℕ, n ≤ s.card → ∃ t ⊆ s, t.card = n ∧ ∀ a ∈ t, ∀ b ∈ s \ t, g b ≤ g a := by
  intro n
  induction n with
  | zero => intro _; exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨t, hts, htc, htm⟩ := ih (by omega)
    have hne : (s \ t).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hts]; omega
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (s \ t) g hne
    have hmt : m ∉ t := (Finset.mem_sdiff.1 hm).2
    refine ⟨insert m t, Finset.insert_subset (Finset.mem_sdiff.1 hm).1 hts, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hmt, htc]
    · intro a ha b hb
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hb
      have hb' : b ∈ s \ t := Finset.mem_sdiff.2 ⟨hb.1, hb.2.2⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hmax b hb'
      · exact htm a ha b hb'

end Paper.Lib.Density1
