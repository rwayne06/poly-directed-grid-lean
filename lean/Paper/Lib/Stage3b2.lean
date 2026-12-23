import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Paper.Defs.Stage3b
import Paper.Defs.PrelimWL
import Paper.Lib.Basic
import Paper.Lib.Linkages
import Paper.Lib.Paths
import Paper.Lib.Walks

/-!
# Helpers for the proofs of `Paper.Proofs.Stage3b2*`

General facts: polynomials with integer coefficients of a given degree with positive leading
coefficient (closure under sums, products, powers), positivity of the leading coefficient of a
polynomial with non-negative values, and sums of block sizes.
-/

namespace Paper.Lib.Stage3b2

open Polynomial

/-- A polynomial with integer coefficients of degree `d` with positive leading coefficient. -/
def PDP (P : Polynomial ℤ) (d : ℕ) : Prop := P.natDegree = d ∧ 0 < P.leadingCoeff

theorem PDP.ne_zero {P : Polynomial ℤ} {d : ℕ} (h : PDP P d) : P ≠ 0 := by
  intro h0; have := h.2; simp [h0] at this

theorem PDP.mul {P Q : Polynomial ℤ} {a b : ℕ} (hP : PDP P a) (hQ : PDP Q b) : PDP (P * Q) (a + b) :=
  ⟨by rw [natDegree_mul hP.ne_zero hQ.ne_zero, hP.1, hQ.1], by
    rw [leadingCoeff_mul]; exact mul_pos hP.2 hQ.2⟩

theorem PDP.pow {P : Polynomial ℤ} {a : ℕ} (hP : PDP P a) (n : ℕ) : PDP (P ^ n) (n * a) :=
  ⟨by rw [natDegree_pow, hP.1], by rw [leadingCoeff_pow]; exact pow_pos hP.2 n⟩

theorem PDP.add_low {P Q : Polynomial ℤ} {a : ℕ} (hP : PDP P a) (hQ : Q.natDegree < a) :
    PDP (P + Q) a := by
  have hlt : Q.natDegree < P.natDegree := hP.1 ▸ hQ
  refine ⟨?_, ?_⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt hlt, hP.1]
  · rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hlt)]; exact hP.2

theorem PDP.add_C {P : Polynomial ℤ} {a : ℕ} (hP : PDP P a) (ha : 0 < a) (c : ℤ) :
    PDP (P + C c) a :=
  hP.add_low (by rw [natDegree_C]; exact ha)

theorem PDP.sub_C {P : Polynomial ℤ} {a : ℕ} (hP : PDP P a) (ha : 0 < a) (c : ℤ) :
    PDP (P - C c) a := by
  rw [sub_eq_add_neg, ← C_neg]; exact hP.add_C ha _

theorem PDP.add {P Q : Polynomial ℤ} {a b : ℕ} (hP : PDP P a) (hQ : PDP Q b) :
    PDP (P + Q) (max a b) := by
  rcases lt_trichotomy a b with h | h | h
  · rw [max_eq_right h.le, add_comm]; exact hQ.add_low (hP.1 ▸ h)
  · subst h
    have hdeg : P.degree = Q.degree := by
      rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree hQ.ne_zero, hP.1, hQ.1]
    have hne : P.leadingCoeff + Q.leadingCoeff ≠ 0 := by have := hP.2; have := hQ.2; omega
    have hlc := leadingCoeff_add_of_degree_eq hdeg hne
    have hPQ : P + Q ≠ 0 := by
      intro h0; rw [h0, leadingCoeff_zero] at hlc; exact hne hlc.symm
    refine ⟨?_, ?_⟩
    · have h1 := degree_add_eq_of_leadingCoeff_add_ne_zero hne
      rw [hdeg, max_self, degree_eq_natDegree hPQ, degree_eq_natDegree hQ.ne_zero] at h1
      rw [max_self, hQ.1] at *; exact_mod_cast h1
    · rw [hlc]; have := hP.2; have := hQ.2; omega
  · rw [max_eq_left h.le]; exact hP.add_low (hQ.1 ▸ h)

theorem PDP.C {c : ℤ} (hc : 0 < c) : PDP (Polynomial.C c) 0 :=
  ⟨natDegree_C c, by rw [leadingCoeff_C]; exact hc⟩

theorem PDP.X : PDP (Polynomial.X : Polynomial ℤ) 1 :=
  ⟨natDegree_X, by rw [leadingCoeff_X]; exact one_pos⟩

theorem PDP.C_mul {P : Polynomial ℤ} {a : ℕ} (hP : PDP P a) {c : ℤ} (hc : 0 < c) :
    PDP (Polynomial.C c * P) a := by
  have := (PDP.C hc).mul hP; rwa [zero_add] at this

/-- A polynomial with integer coefficients of positive degree that takes non-negative values at all
integers `K ≥ 2` has a positive leading coefficient. -/
theorem leadingCoeff_pos_of_eval_nonneg {P : Polynomial ℤ} (hd : 0 < P.natDegree)
    (hv : ∀ K : ℕ, 2 ≤ K → 0 ≤ P.eval (K : ℤ)) : 0 < P.leadingCoeff := by
  by_contra hneg
  push Not at hneg
  have hP0 : P ≠ 0 := by rintro rfl; simp at hd
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  set Pr := P.map (Int.castRingHom ℝ) with hPr
  have hdeg : 0 < Pr.degree := by
    rw [hPr, degree_map_eq_of_injective hinj, degree_eq_natDegree hP0]; exact_mod_cast hd
  have hlc : Pr.leadingCoeff ≤ 0 := by
    rw [hPr, leadingCoeff_map_of_injective hinj]; simpa using hneg
  have ht := (Polynomial.tendsto_atBot_of_leadingCoeff_nonpos hdeg hlc).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev := (ht.eventually (Filter.eventually_lt_atBot (0 : ℝ))).and
    (Filter.eventually_ge_atTop 2)
  obtain ⟨K, hK, hK2⟩ := hev.exists
  have h1 : Pr.eval (K : ℝ) = ((P.eval (K : ℤ) : ℤ) : ℝ) := by
    have := eval_intCast_map (Int.castRingHom ℝ) P (K : ℤ)
    simp [hPr]
  have h2 := hv K hK2
  simp only [Function.comp] at hK
  rw [h1] at hK
  have : (0 : ℝ) ≤ ((P.eval (K : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
  linarith

/-! ### Block intervals (sums of block sizes) -/

open Paper.Defs in
theorem agStart_succ (lA lB ν : ℕ) (hν : 1 ≤ ν) :
    agStart lA lB (ν + 1) = agStart lA lB ν + agSize lA lB ν + 1 := by
  unfold agStart; rw [Finset.sum_Ico_succ_top hν]; ring

open Paper.Defs in
theorem agStart_one (lA lB : ℕ) : agStart lA lB 1 = 0 := by simp [agStart]

open Paper.Defs in
theorem agStart_odd (lA lB i : ℕ) : agStart lA lB (2 * i + 1) = i * (lA + lB + 2) := by
  induction i with
  | zero => simp [agStart]
  | succ i ih =>
    have h1 : 2 * (i + 1) + 1 = (2 * i + 1 + 1) + 1 := by ring
    rw [h1, agStart_succ _ _ _ (by omega), agStart_succ _ _ _ (by omega), ih]
    have hs1 : agSize lA lB (2 * i + 1) = lB := by simp [agSize]
    have hs2 : agSize lA lB (2 * i + 1 + 1) = lA := by
      simp only [agSize]; split_ifs <;> omega
    rw [hs1, hs2]; ring

open Paper.Defs in
theorem agSize_pos (lA lB ν : ℕ) (hA : 0 < lA) (hB : 0 < lB) : 0 < agSize lA lB ν := by
  unfold agSize; split_ifs <;> assumption

/-! ### Fibers, maximum fibers and the layout of the extraction -/

section Fibers
open Paper.Defs

variable {V : Type} [DecidableEq V]

theorem S_verts_subset_part (p : WLData V) {i j k : ℕ} (h1 : i ≤ k) (h2 : k ≤ j) :
    (p.S k).verts ⊆ (p.part i j).verts := by
  intro v hv
  exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_Icc.2 ⟨h1, h2⟩, hv⟩)

theorem mem_powersetCard_prod {N p : ℕ} {X Y : Finset ℕ} (hX : IsPSet N p X) (hY : IsPSet N p Y) :
    (X, Y) ∈ ((Finset.Icc 1 N).powersetCard p) ×ˢ ((Finset.Icc 1 N).powersetCard p) := by
  simp only [Finset.mem_product, Finset.mem_powersetCard]
  exact ⟨⟨hX.1, hX.2⟩, hY.1, hY.2⟩

theorem le_maxFiber [Inhabited V] (s : S3Refs V) {g h p : ℕ} {X Y : Finset ℕ} (hX : IsPSet s.N p X)
    (hY : IsPSet s.N p Y) : (s.fiber g h X Y).card ≤ s.maxFiber g h p := by
  unfold S3Refs.maxFiber
  exact Finset.le_sup (f := fun XY => (s.fiber g h XY.1 XY.2).card) (mem_powersetCard_prod hX hY)

theorem maxFiber_le [Inhabited V] (s : S3Refs V) {g h p c : ℕ}
    (hc : ∀ X Y : Finset ℕ, IsPSet s.N p X → IsPSet s.N p Y → (s.fiber g h X Y).card ≤ c) :
    s.maxFiber g h p ≤ c := by
  unfold S3Refs.maxFiber
  apply Finset.sup_le
  intro XY hXY
  simp only [Finset.mem_product, Finset.mem_powersetCard] at hXY
  exact hc XY.1 XY.2 ⟨hXY.1.1, hXY.1.2⟩ ⟨hXY.2.1, hXY.2.2⟩

theorem exists_pset {N p : ℕ} (hp : p ≤ N) : ∃ X, IsPSet N p X :=
  ⟨Finset.Icc 1 p, fun x hx => by simp at hx ⊢; omega, by simp⟩

theorem exists_maxFiber [Inhabited V] (s : S3Refs V) {g h p : ℕ} (hp : p ≤ s.N) :
    ∃ X Y : Finset ℕ, IsPSet s.N p X ∧ IsPSet s.N p Y ∧
      (s.fiber g h X Y).card = s.maxFiber g h p := by
  have hne : (((Finset.Icc 1 s.N).powersetCard p) ×ˢ ((Finset.Icc 1 s.N).powersetCard p)).Nonempty := by
    have : ((Finset.Icc 1 s.N).powersetCard p).Nonempty := by
      rw [Finset.powersetCard_nonempty]; simpa using hp
    exact this.product this
  obtain ⟨XY, hXY, heq⟩ := Finset.exists_mem_eq_sup _ hne (fun XY => (s.fiber g h XY.1 XY.2).card)
  simp only [Finset.mem_product, Finset.mem_powersetCard] at hXY
  exact ⟨XY.1, XY.2, ⟨hXY.1.1, hXY.1.2⟩, ⟨hXY.2.1, hXY.2.2⟩, by unfold S3Refs.maxFiber; rw [heq]⟩

theorem extJEnd_mono (g T : ℕ) {i j : ℕ} (h : i ≤ j) : extJEnd g T i ≤ extJEnd g T j := by
  unfold extJEnd; have := Nat.mul_le_mul_right (T + 1) h; omega

theorem extJEnd_succ (g T i : ℕ) : extJEnd g T (i + 1) = extJEnd g T i + T + 1 := by
  unfold extJEnd; ring

end Fibers

/-! ### Bijections between finite sets of labels, realizations, linkages from zipped orders -/

section Bij
open Paper.Defs


/-- An injective map between finite sets of the same size is a bijection. -/
noncomputable def equivOfInj {α : Type} [DecidableEq α] {X Y : Finset α} (f : ↥X → ↥Y)
    (hf : Function.Injective f) (hc : X.card = Y.card) : ↥X ≃ ↥Y :=
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp [hc]⟩)

theorem equivOfInj_apply {α : Type} [DecidableEq α] {X Y : Finset α} (f : ↥X → ↥Y)
    (hf : Function.Injective f) (hc : X.card = Y.card) (x : ↥X) : equivOfInj f hf hc x = f x := rfl

theorem mem_fiber_iff {V : Type} [DecidableEq V] [Inhabited V] (s : S3Refs V) {g h : ℕ}
    {X Y : Finset ℕ} (φ : ↥X ≃ ↥Y) : φ ∈ s.fiber g h X Y ↔ s.IsRealized g h φ := by
  simp [S3Refs.fiber]

/-- Realizations only depend on the values of the bijection. -/
theorem isRealized_of_values {V : Type} [DecidableEq V] [Inhabited V] (s : S3Refs V) {g h : ℕ}
    {X Y Y' : Finset ℕ} (φ : ↥X ≃ ↥Y) (ψ : ↥X ≃ ↥Y') (hv : ∀ x, (φ x : ℕ) = ψ x)
    (hφ : s.IsRealized g h φ) : s.IsRealized g h ψ := by
  obtain ⟨Q, hQ, hd⟩ := hφ
  exact ⟨Q, fun x => ⟨(hQ x).1, (hQ x).2.1, by rw [← hv x]; exact (hQ x).2.2⟩, hd⟩

/-- The clusters `S_a` and `S_b` (`a < b`) of a path of well-linked sets have disjoint interfaces
`A(S_a)` and `B(S_b)`. This is a special case, `(i, j) = (a, b)`, of the first conjunct of the claim
`rem_cycle.step_interfaces` (line 3574, stated for every path of well-linked sets and all `i, j` in
`[a, b]`). Here it is used as a definitional unfolding of `IsWLPath` (distinct clusters are disjoint, and
the interfaces of a cluster are vertex sets of the cluster), so it takes no claim as an argument; its
users (`thm_s3_extraction.step_final`, `thm_s3_extraction.step_case_no_long_pair`) do not cite the
justification of line 3574. -/
theorem outer_disjoint {V : Type} [DecidableEq V] {D : Digraph V} {P : WLData V} {w a b : ℕ}
    (hP : IsWLPath D P w a b) (hab : a < b) : Disjoint (P.A a) (P.B b) := by
  have hd := hP.2.2.2.1 a b le_rfl (by omega) (by omega) le_rfl (by omega)
  exact Finset.disjoint_of_subset_left (hP.2.2.2.2.1 a le_rfl (by omega)).1
    (Finset.disjoint_of_subset_right (hP.2.2.2.2.1 b (by omega) le_rfl).2.1 hd)



/-- A linkage with `n` paths that contains, for each pair `(a_c, b_c)` of two orders of size `n`, a path
from `a_c` to `b_c`, is a linkage from the first set to the second (each of its paths is one of these). -/
theorem isXYLinkage_of_zip {V : Type} [DecidableEq V] {F : Digraph V} {a b : List V}
    {L : Finset (List V)} (ha : a.Nodup) (hlen : a.length = b.length) (hL : IsLinkage F L)
    (hc : L.card = a.length) (hz : ∀ e ∈ (a.zip b).toFinset, ∃ Q ∈ L, StartsAt Q e.1 ∧ EndsAt Q e.2) :
    IsXYLinkage F a.toFinset b.toFinset L := by
  classical
  refine ⟨hL, ?_⟩
  set Z := (a.zip b).toFinset
  let pick : ↥Z → List V := fun e => Classical.choose (hz e.1 e.2)
  have hpick : ∀ e : ↥Z, pick e ∈ L ∧ StartsAt (pick e) e.1.1 ∧ EndsAt (pick e) e.1.2 :=
    fun e => Classical.choose_spec (hz e.1 e.2)
  have hZfst : ∀ e ∈ Z, ∀ e' ∈ Z, e.1 = e'.1 → e = e' := by
    intro e he e' he' h
    simp only [Z, List.mem_toFinset] at he he'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he'
    simp only [List.getElem_zip] at h ⊢
    have hi' : i < a.length := by simp at hi; omega
    have hj' : j < a.length := by simp at hj; omega
    have := (List.Nodup.getElem_inj_iff ha).1 h
    subst this; rfl
  have hinj : Function.Injective pick := by
    intro e e' h
    have h1 := (hpick e).2.1
    have h2 := (hpick e').2.1
    rw [h] at h1
    unfold StartsAt at h1 h2
    rw [h1] at h2
    exact Subtype.ext (hZfst _ e.2 _ e'.2 (Option.some_injective _ h2))
  have hZc : Z.card = a.length := by
    simp only [Z]
    rw [List.toFinset_card_of_nodup]
    · simp [hlen]
    · exact List.Nodup.of_map Prod.fst (by rw [List.map_fst_zip (le_of_eq hlen)]; exact ha)
  have himg : Finset.univ.image pick = L := by
    apply Finset.eq_of_subset_of_card_le
    · intro Q hQ; obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hQ; exact (hpick e).1
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hZc, hc]
  intro Q hQ
  rw [← himg] at hQ
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hQ
  have he := e.2
  simp only [Z, List.mem_toFinset] at he
  exact ⟨⟨e.1.1, List.mem_toFinset.2 (List.of_mem_zip he).1, (hpick e).2.1⟩,
    ⟨e.1.2, List.mem_toFinset.2 (List.of_mem_zip he).2, (hpick e).2.2⟩⟩

/-- A finite set with `n` elements is the bijective image of `[1, n]`. -/
theorem exists_bijOn_Icc {α : Type} (R : Finset α) (x0 : α) :
    ∃ f : ℕ → α, Set.BijOn f (Finset.Icc 1 R.card : Set ℕ) (R : Set α) := by
  classical
  let l := R.toList
  have hl : l.length = R.card := Finset.length_toList R
  refine ⟨fun n => if h : n - 1 < l.length then l[n - 1] else x0, ?_, ?_, ?_⟩
  · intro n hn
    simp only [Finset.coe_Icc, Set.mem_Icc] at hn
    have hlt : n - 1 < l.length := by omega
    simp only [Finset.mem_coe, hlt, ↓reduceDIte]
    exact Finset.mem_toList.1 (List.getElem_mem hlt)
  · intro n hn n' hn' h
    simp only [Finset.coe_Icc, Set.mem_Icc] at hn hn'
    have hlt : n - 1 < l.length := by omega
    have hlt' : n' - 1 < l.length := by omega
    simp only [hlt, hlt', ↓reduceDIte] at h
    have := (List.Nodup.getElem_inj_iff (Finset.nodup_toList R)).1 h
    omega
  · intro y hy
    have hy' : y ∈ l := Finset.mem_toList.2 hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy'
    refine ⟨i + 1, ?_, ?_⟩
    · simp only [Finset.coe_Icc, Set.mem_Icc]; omega
    · simp only [Nat.add_sub_cancel, hi, ↓reduceDIte]

end Bij

/-! ### Monotonicity under passing to supergraphs, unions, block intervals -/

section Mono
open Paper.Defs
variable {V : Type} [DecidableEq V]

theorem isAcyclicGrid_mono {F F' : Digraph V} (hF : F.IsSubgraph F') {K : ℕ} {U Z : ℕ → List V}
    (h : IsAcyclicGrid F K U Z) : IsAcyclicGrid F' K U Z := by
  obtain ⟨hK, ⟨h1, h2, h3, h4⟩, hW1, hW2, hW3⟩ := h
  exact ⟨hK, ⟨fun x hx => Paper.Lib.IsPath.mono hF (h1 x hx), h2,
    fun y hy => Paper.Lib.IsPath.mono hF (h3 y hy), h4⟩, hW1, hW2, hW3⟩

theorem hasIncrLinkageThrough_mono {F F' : Digraph V} (hF : F.IsSubgraph F') {a b : List V} {p : ℕ}
    (h : HasIncrLinkageThrough F a b p) : HasIncrLinkageThrough F' a b p := by
  obtain ⟨⟨ha, hb, hd, hav, hbv⟩, hM⟩ := h
  refine ⟨⟨ha, hb, hd, hav.trans hF.1, hbv.trans hF.1⟩, fun M h1 h2 h3 => ?_⟩
  obtain ⟨P, hP, hPd⟩ := hM M h1 h2 h3
  exact ⟨P, fun e he => ⟨Paper.Lib.IsPath.mono hF (hP e he).1, (hP e he).2⟩, hPd⟩

theorem isButterflyMinor_mono {W : Type} {M : Digraph W} {F D : Digraph V} (hFD : F.IsSubgraph D)
    (h : IsButterflyMinor M F) : IsButterflyMinor M D := by
  obtain ⟨F', G, hF', hc, hi⟩ := h
  exact ⟨F', G, Paper.Lib.IsSubgraph.trans hF' hFD, hc, hi⟩

theorem biUnion_isSubgraph_biUnion {ι : Type} {s t : Finset ι} (hst : s ⊆ t) (f : ι → Digraph V) :
    (Digraph.biUnion s f).IsSubgraph (Digraph.biUnion t f) :=
  ⟨Finset.biUnion_subset_biUnion_of_subset_left _ hst,
    Finset.biUnion_subset_biUnion_of_subset_left _ hst⟩

theorem union_isSubgraph_union {F₁ F₂ G₁ G₂ : Digraph V} (h₁ : F₁.IsSubgraph G₁)
    (h₂ : F₂.IsSubgraph G₂) : (F₁.union F₂).IsSubgraph (G₁.union G₂) :=
  ⟨Finset.union_subset_union h₁.1 h₂.1, Finset.union_subset_union h₁.2 h₂.2⟩

theorem union_isSubgraph {F₁ F₂ G : Digraph V} (h₁ : F₁.IsSubgraph G) (h₂ : F₂.IsSubgraph G) :
    (F₁.union F₂).IsSubgraph G :=
  ⟨Finset.union_subset h₁.1 h₂.1, Finset.union_subset h₁.2 h₂.2⟩

theorem biUnion_isSubgraph {ι : Type} {s : Finset ι} {f : ι → Digraph V} {G : Digraph V}
    (h : ∀ i ∈ s, (f i).IsSubgraph G) : (Digraph.biUnion s f).IsSubgraph G :=
  ⟨Finset.biUnion_subset.2 fun i hi => (h i hi).1, Finset.biUnion_subset.2 fun i hi => (h i hi).2⟩

theorem block_end_le {ℓ τ : ℕ} {α β : ℕ → ℕ} (h : IsBlockIntervals ℓ τ α β) :
    ∀ ν, 1 ≤ ν → ν ≤ τ → β ν ≤ ℓ := by
  obtain ⟨hτ, hne, -, hend, hnext⟩ := h
  have key : ∀ d ν, ν + d = τ → 1 ≤ ν → β ν ≤ ℓ := by
    intro d
    induction d with
    | zero => intro ν h1 _; simp at h1; subst h1; omega
    | succ d ih =>
      intro ν h1 h2
      have h3 := ih (ν + 1) (by omega) (by omega)
      have h4 := hnext ν h2 (by omega)
      have h5 := hne (ν + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      omega
  intro ν h1 h2
  exact key (τ - ν) ν (by omega) h1

end Mono

/-! ### Arcs of lists, the last rows -/

section Lists
open Paper.Defs
variable {V : Type}

theorem mem_listArcs_iff {l : List V} {a b : V} :
    (a, b) ∈ listArcs l ↔ ∃ i, ∃ h : i + 1 < l.length, l[i] = a ∧ l[i + 1] = b := by
  unfold listArcs
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, he⟩
    simp only [List.length_zip, List.length_tail, lt_min_iff] at hi
    simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at he
    exact ⟨i, by omega, he.1, he.2⟩
  · rintro ⟨i, hi, ha, hb⟩
    refine ⟨i, by simp; omega, ?_⟩
    simp only [List.getElem_zip, List.getElem_tail, ha, hb]

theorem listArcs_fst_unique {l : List V} (hl : l.Nodup) {a b c : V} (h1 : (a, b) ∈ listArcs l)
    (h2 : (a, c) ∈ listArcs l) : b = c := by
  obtain ⟨i, hi, ha, hb⟩ := mem_listArcs_iff.1 h1
  obtain ⟨j, hj, ha', hc⟩ := mem_listArcs_iff.1 h2
  have : i = j := (List.Nodup.getElem_inj_iff hl).1 (ha.trans ha'.symm)
  subst this; rw [← hb, ← hc]

theorem listArcs_snd_unique {l : List V} (hl : l.Nodup) {a b c : V} (h1 : (a, c) ∈ listArcs l)
    (h2 : (b, c) ∈ listArcs l) : a = b := by
  obtain ⟨i, hi, ha, hc⟩ := mem_listArcs_iff.1 h1
  obtain ⟨j, hj, hb, hc'⟩ := mem_listArcs_iff.1 h2
  have : i + 1 = j + 1 := (List.Nodup.getElem_inj_iff hl).1 (hc.trans hc'.symm)
  have : i = j := by omega
  subst this; rw [← ha, ← hb]

theorem listArcs_fst_ne_last {l : List V} (hl : l.Nodup) {a b : V} (h : (a, b) ∈ listArcs l) :
    l.getLast? ≠ some a := by
  obtain ⟨i, hi, ha, -⟩ := mem_listArcs_iff.1 h
  intro hlast
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
  have := (List.Nodup.getElem_inj_iff hl).1 ((Option.some_injective _ hlast).trans ha.symm)
  omega

theorem listArcs_snd_ne_head {l : List V} (hl : l.Nodup) {a b : V} (h : (a, b) ∈ listArcs l) :
    l.head? ≠ some b := by
  obtain ⟨i, hi, -, hb⟩ := mem_listArcs_iff.1 h
  intro hhead
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead
  have := (List.Nodup.getElem_inj_iff hl).1 ((Option.some_injective _ hhead).trans hb.symm)
  omega

theorem mem_listGraph_arcs [DecidableEq V] {l : List V} {e : V × V} :
    e ∈ (listGraph l).arcs ↔ e ∈ listArcs l ∧ e.1 ≠ e.2 := by
  simp [listGraph]

theorem fst_mem_of_listArcs {l : List V} {a b : V} (h : (a, b) ∈ listArcs l) : a ∈ l := by
  obtain ⟨i, hi, ha, -⟩ := mem_listArcs_iff.1 h; rw [← ha]; exact List.getElem_mem _

theorem snd_mem_of_listArcs {l : List V} {a b : V} (h : (a, b) ∈ listArcs l) : b ∈ l := by
  obtain ⟨i, hi, -, hb⟩ := mem_listArcs_iff.1 h; rw [← hb]; exact List.getElem_mem _

end Lists

open Paper.Defs in
theorem retRows_eq {K q : ℕ} (h : q ≤ K) : retRows K q = Finset.Icc (K + 1 - q) K := by
  ext x; simp [retRows]; omega

open Paper.Defs in
theorem card_retRows {K q : ℕ} (h : q ≤ K) : (retRows K q).card = q := by
  rw [retRows_eq h, Nat.card_Icc]; omega

/-! ### Renumbering clusters -/

section Renum
open Paper.Defs

/-- The path data with clusters `S_α, …, S_β` renumbered `1, …, β + 1 - α`. -/
def renum {V : Type} (q : WLData V) (α : ℕ) : WLData V :=
  ⟨fun i => q.S (i + α - 1), fun i => q.A (i + α - 1), fun i => q.B (i + α - 1),
    fun i => q.P (i + α - 1)⟩

theorem renum_shift {V : Type} (q : WLData V) (α : ℕ) : (renum q α).shift 1 = q.shift α := by
  simp only [renum, WLData.shift]
  congr 1 <;> funext i <;> congr 1 <;> omega

end Renum

/-! ### Lists of values on intervals -/

theorem nodup_map_range' {V : Type} {f : ℕ → V} {a n : ℕ} (hinj : Set.InjOn f (Set.Ico a (a + n))) :
    ((List.range' a n).map f).Nodup :=
  (List.nodup_range').map_on (fun x hx y hy h => hinj (by simp at hx ⊢; omega)
    (by simp at hy ⊢; omega) h)

theorem idxOf_map_range' {V : Type} [DecidableEq V] {f : ℕ → V} {a n t : ℕ}
    (hinj : Set.InjOn f (Set.Ico a (a + n))) (ht : a ≤ t) (ht' : t < a + n) :
    ((List.range' a n).map f).idxOf (f t) = t - a := by
  have hlen : t - a < ((List.range' a n).map f).length := by simp; omega
  have hget : ((List.range' a n).map f)[t - a] = f t := by
    simp only [List.getElem_map, List.getElem_range']; congr 1; omega
  rw [← hget]
  exact (nodup_map_range' hinj).idxOf_getElem _ _

/-! ### The ordinary grid with return arcs -/

section OrdGrid
open Paper.Defs

theorem mem_ordGrid_arcs_h {K q : ℕ} {π : ℕ → ℕ} {r h : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ K) (h3 : 1 ≤ h)
    (h4 : h < K) : ((r, h), (r, h + 1)) ∈ (ordGrid K q π).arcs := by
  simp only [ordGrid, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_Icc]
  refine ⟨Or.inl (Or.inl ⟨(r, h), ⟨⟨⟨h1, h2⟩, h3, by omega⟩, h4⟩, rfl⟩), ⟨⟨h1, h2⟩, h3, by omega⟩,
    ⟨⟨h1, h2⟩, by omega, by omega⟩, by simp⟩

theorem mem_ordGrid_arcs_v {K q : ℕ} {π : ℕ → ℕ} {r h : ℕ} (h1 : 1 ≤ r) (h2 : r < K) (h3 : 1 ≤ h)
    (h4 : h ≤ K) : ((r, h), (r + 1, h)) ∈ (ordGrid K q π).arcs := by
  simp only [ordGrid, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_Icc]
  refine ⟨Or.inl (Or.inr ⟨(r, h), ⟨⟨⟨h1, by omega⟩, h3, h4⟩, h2⟩, rfl⟩), ⟨⟨h1, by omega⟩, h3, h4⟩,
    ⟨⟨by omega, by omega⟩, h3, h4⟩, by simp⟩

theorem mem_ordGrid_verts {K q : ℕ} {π : ℕ → ℕ} {v : ℕ × ℕ} :
    v ∈ (ordGrid K q π).verts ↔ (1 ≤ v.1 ∧ v.1 ≤ K) ∧ 1 ≤ v.2 ∧ v.2 ≤ K := by
  simp [ordGrid]

end OrdGrid

/-! ### Staircases -/

section Stair
open Paper.Defs

theorem mem_hPiece {r a b : ℕ} {v : ℕ × ℕ} : v ∈ hPiece r a b ↔ v.1 = r ∧ a ≤ v.2 ∧ v.2 ≤ b := by
  unfold hPiece
  constructor
  · intro hv; obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hv; rw [List.mem_range'_1] at hh; simp; omega
  · rintro ⟨h1, h2, h3⟩; exact List.mem_map.2 ⟨v.2, by rw [List.mem_range'_1]; omega, by rw [← h1]⟩

theorem mem_vPiece {h r r' : ℕ} {v : ℕ × ℕ} : v ∈ vPiece h r r' ↔ v.2 = h ∧ r < v.1 ∧ v.1 ≤ r' := by
  unfold vPiece
  constructor
  · intro hv; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv; rw [List.mem_range'_1] at ht; simp; omega
  · rintro ⟨h1, h2, h3⟩; exact List.mem_map.2 ⟨v.1, by rw [List.mem_range'_1]; omega, by rw [← h1]⟩

theorem nodup_hPiece (r a b : ℕ) : (hPiece r a b).Nodup :=
  (List.nodup_range').map (fun x y h => by simpa using h)

theorem nodup_vPiece (h r r' : ℕ) : (vPiece h r r').Nodup :=
  (List.nodup_range').map (fun x y h => by simpa using h)

theorem chain_hPiece {K q : ℕ} {π : ℕ → ℕ} {r a b : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ K) (h3 : 1 ≤ a)
    (h4 : b ≤ K) : (hPiece r a b).IsChain (fun u v => (u, v) ∈ (ordGrid K q π).arcs) := by
  unfold hPiece
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_map, List.length_range'] at hi
  simp only [List.getElem_map, List.getElem_range', one_mul]
  have := mem_ordGrid_arcs_h (K := K) (q := q) (π := π) (r := r) (h := a + i) h1 h2 (by omega)
    (by omega)
  simpa [add_assoc] using this

theorem chain_vPiece {K q : ℕ} {π : ℕ → ℕ} {h r r' : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ K) (h4 : r' ≤ K) :
    (vPiece h r r').IsChain (fun u v => (u, v) ∈ (ordGrid K q π).arcs) := by
  unfold vPiece
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_map, List.length_range'] at hi
  simp only [List.getElem_map, List.getElem_range', one_mul]
  have := mem_ordGrid_arcs_v (K := K) (q := q) (π := π) (r := r + 1 + i) (h := h) (by omega)
    (by omega) h1 h2
  simpa [add_assoc] using this

theorem head_hPiece {r a b : ℕ} (h : a ≤ b) : (hPiece r a b).head? = some (r, a) := by
  unfold hPiece
  rw [show b + 1 - a = (b - a) + 1 by omega, List.range'_succ]; simp

theorem last_hPiece {r a b : ℕ} (h : a ≤ b) : (hPiece r a b).getLast? = some (r, b) := by
  unfold hPiece
  rw [List.getLast?_eq_getElem?]
  simp only [List.length_map, List.length_range']
  rw [List.getElem?_map, List.getElem?_range' (by omega)]
  simp; omega

theorem head_vPiece {h r r' : ℕ} (hr : r < r') : (vPiece h r r').head? = some (r + 1, h) := by
  unfold vPiece
  rw [show r' - r = (r' - r - 1) + 1 by omega, List.range'_succ]; simp

theorem last_vPiece {h r r' : ℕ} (hr : r < r') : (vPiece h r r').getLast? = some (r', h) := by
  unfold vPiece
  rw [List.getLast?_eq_getElem?]
  simp only [List.length_map, List.length_range']
  rw [List.getElem?_map, List.getElem?_range' (by omega)]
  simp; omega

/-- The invariant of staircases, by induction on the later rows: consecutive vertices of a staircase
are joined by arcs of the ordinary grid (a staircase is a walk of the grid, which is how the paper
defines it, line 9811), its vertices lie in the rectangle of its rows and columns, and it starts at
`v_{r,c}`. (That it is a path, line 9812, is the claim `lem_close_grid.step_staircase_is_path`; its
proof is in `Paper.Proofs`.) -/
theorem stair_props {K q : ℕ} {π : ℕ → ℕ} : ∀ (rows jumps : List ℕ) (r c : ℕ), 1 ≤ r → r ≤ K →
    1 ≤ c → c ≤ K + 1 → List.Pairwise (· < ·) (r :: rows) → (∀ t ∈ rows, t ≤ K) →
    List.Pairwise (· < ·) jumps → (∀ j ∈ jumps, c ≤ j ∧ j ≤ K) → rows.length = jumps.length →
    (stair K r c rows jumps).IsChain (fun u v => (u, v) ∈ (ordGrid K q π).arcs) ∧
    (∀ v ∈ stair K r c rows jumps, r ≤ v.1 ∧ v.1 ≤ K ∧ c ≤ v.2 ∧ v.2 ≤ K) ∧
    (c ≤ K → (stair K r c rows jumps).head? = some (r, c)) := by
  intro rows
  induction rows with
  | nil =>
    intro jumps r c h1 h2 h3 h4 _ _ _ _ hlen
    have hj : jumps = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst hj
    simp only [stair]
    refine ⟨chain_hPiece h1 h2 h3 le_rfl, fun v hv => ?_, fun hc => head_hPiece hc⟩
    rw [mem_hPiece] at hv; omega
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
    obtain ⟨ihc, ihb, ihh⟩ := ih js r' (j + 1) (by omega) hr'K (by omega) (by omega) hpr'
      (fun t ht => hrK t (List.mem_cons_of_mem _ ht)) (List.pairwise_cons.1 hpj).2 hjs
      (by simpa using hlen)
    set L := stair K r' (j + 1) rs js
    refine ⟨?_, ?_, fun _ => ?_⟩
    · rw [List.isChain_append]
      refine ⟨?_, ihc, ?_⟩
      · rw [List.isChain_append]
        refine ⟨chain_hPiece h1 h2 h3 hjc.2, chain_vPiece (by omega) hjc.2 hr'K, ?_⟩
        intro x hx y hy
        rw [last_hPiece hjc.1] at hx; rw [head_vPiece hrr'] at hy
        simp at hx hy; subst hx; subst hy
        exact mem_ordGrid_arcs_v h1 (by omega) (by omega) hjc.2
      · intro x hx y hy
        have hx' : x = (r', j) := by
          rw [List.getLast?_append_of_ne_nil _ (by
            intro h0; have := last_vPiece (h := j) hrr'; rw [h0] at this; simp at this),
            last_vPiece hrr'] at hx
          simpa using hx.symm
        by_cases hjK' : j + 1 ≤ K
        · rw [ihh hjK'] at hy; simp at hy; subst hx'; subst hy
          exact mem_ordGrid_arcs_h (by omega) hr'K (by omega) (by omega)
        · exfalso
          have hL : L = [] := by
            cases hLe : L with
            | nil => rfl
            | cons a l =>
              have := ihb a (by rw [hLe]; exact List.mem_cons_self)
              omega
          rw [hL] at hy; simp at hy
    · intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · rcases List.mem_append.1 hv with hv | hv
        · rw [mem_hPiece] at hv; omega
        · rw [mem_vPiece] at hv; omega
      · have := ihb v hv; omega
    · rw [List.head?_append, List.head?_append, head_hPiece hjc.1]; rfl

end Stair

section StairLast
open Paper.Defs

/-- The last vertex of a staircase is on its last row, at column `K`. -/
theorem stair_last {K : ℕ} : ∀ (rows jumps : List ℕ) (r c : ℕ), c ≤ K →
    List.Pairwise (· < ·) (r :: rows) → List.Pairwise (· < ·) jumps →
    (∀ j ∈ jumps, c ≤ j ∧ j ≤ K) → rows.length = jumps.length →
    (stair K r c rows jumps).getLast? = some ((r :: rows).getLast (by simp), K) := by
  intro rows
  induction rows with
  | nil =>
    intro jumps r c hc _ _ _ hlen
    have hj : jumps = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst hj
    simp only [stair, List.getLast_singleton]
    exact last_hPiece hc
  | cons r' rs ih =>
    intro jumps r c hc hpr hpj hjK hlen
    obtain ⟨j, js, rfl⟩ : ∃ j js, jumps = j :: js := by
      cases jumps with
      | nil => simp at hlen
      | cons j js => exact ⟨j, js, rfl⟩
    simp only [stair]
    have hrr' : r < r' := List.rel_of_pairwise_cons hpr List.mem_cons_self
    have hjc := hjK j List.mem_cons_self
    rw [List.getLast_cons (by simp)]
    by_cases hjK' : j + 1 ≤ K
    · have := ih js r' (j + 1) hjK' (List.pairwise_cons.1 hpr).2 (List.pairwise_cons.1 hpj).2
        (fun j' hj' => ⟨List.rel_of_pairwise_cons hpj hj', (hjK j' (List.mem_cons_of_mem _ hj')).2⟩)
        (by simpa using hlen)
      have hne : stair K r' (j + 1) rs js ≠ [] := by intro h0; rw [h0] at this; simp at this
      rw [List.getLast?_append_of_ne_nil _ hne, this]
    · -- the last jump is at column `K`: no later rows
      have hjs : js = [] := by
        cases js with
        | nil => rfl
        | cons j' js' =>
          have h1 := List.rel_of_pairwise_cons hpj (List.mem_cons_self (a := j') (l := js'))
          have h2 := (hjK j' (List.mem_cons_of_mem _ List.mem_cons_self)).2
          omega
      subst hjs
      have hrs : rs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hrs
      have hj : j = K := by omega
      subst hj
      simp only [stair, List.getLast_singleton]
      have h0 : hPiece r' (j + 1) j = [] := by simp [hPiece]
      rw [h0, List.append_nil, List.getLast?_append_of_ne_nil _ (by
        intro h; have := last_vPiece (h := j) hrr'; rw [h] at this; simp at this), last_vPiece hrr']

end StairLast

end Paper.Lib.Stage3b2
