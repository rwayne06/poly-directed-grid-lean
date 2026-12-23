import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Paper.Lib.Linkages
import Paper.Defs.Embed
import Paper.Defs.Stage1
import Paper.Lib.Walks
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Helper lemmas for the proofs of Sections 1, 10 and 11

General facts (polynomial bounds, finite sets, lists and paths) used by the proofs in
`Paper.Proofs.EmbedStage1Intro*`. None of them states a claim of the paper.
-/

namespace Paper.Lib.EmbedStage1Intro

open Polynomial

/-- A polynomial with integer coefficients of degree at most `d` is bounded on the integers
`k ≥ 1` by the sum of the absolute values of its coefficients times `k^d`. -/
theorem poly_eval_le (P : Polynomial ℤ) (d : ℕ) (hd : P.natDegree ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    P.eval (k : ℤ) ≤ (∑ i ∈ Finset.range (d + 1), |P.coeff i|) * (k : ℤ) ^ d := by
  rw [eval_eq_sum_range' (n := d + 1) (by omega), Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have h1 : (k : ℤ) ^ i ≤ (k : ℤ) ^ d := pow_le_pow_right₀ hk' hi'
  have h0 : (0 : ℤ) ≤ (k : ℤ) ^ i := by positivity
  calc P.coeff i * (k : ℤ) ^ i ≤ |P.coeff i| * (k : ℤ) ^ i :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h0
    _ ≤ |P.coeff i| * (k : ℤ) ^ d := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- A natural-valued function that agrees with an integer polynomial of degree `d` on `k ≥ k₀`
(with `k₀ ≥ 1`) is at most `C k^d` there, for a natural constant `C`. -/
theorem exists_nat_bound_of_poly (f : ℕ → ℕ) (P : Polynomial ℤ) (d k₀ : ℕ) (hk₀ : 1 ≤ k₀)
    (hd : P.natDegree ≤ d) (hP : ∀ k, k₀ ≤ k → P.eval (k : ℤ) = (f k : ℤ)) :
    ∃ C : ℕ, ∀ k, k₀ ≤ k → f k ≤ C * k ^ d := by
  refine ⟨(∑ i ∈ Finset.range (d + 1), |P.coeff i|).toNat, fun k hk => ?_⟩
  have h := poly_eval_le P d hd k (le_trans hk₀ hk)
  rw [hP k hk] at h
  have hS : (0 : ℤ) ≤ ∑ i ∈ Finset.range (d + 1), |P.coeff i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have : ((∑ i ∈ Finset.range (d + 1), |P.coeff i|).toNat : ℤ) = ∑ i ∈ Finset.range (d + 1), |P.coeff i| :=
    Int.toNat_of_nonneg hS
  have h2 : (f k : ℤ) ≤ (((∑ i ∈ Finset.range (d + 1), |P.coeff i|).toNat * k ^ d : ℕ) : ℤ) := by
    push_cast; rw [this]; exact h
  exact_mod_cast h2

/-- The ceiling of a real number bounded by `C · m` (with `C` real and `m` a natural number) is at
most `⌈C⌉₊ · m`. -/
theorem ceil_le_ceil_mul {x C : ℝ} {m : ℕ} (h : x ≤ C * (m : ℝ)) : ⌈x⌉₊ ≤ ⌈C⌉₊ * m := by
  rw [Nat.ceil_le]
  refine le_trans h ?_
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg m)


open Paper.Defs

/-- Two arcs have no common end iff their four ends are pairwise distinct across the arcs. -/
theorem nonIncident_iff {U : Type} [DecidableEq U] (a b : U × U) :
    NonIncident a b ↔ a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := by
  unfold NonIncident
  rw [Finset.disjoint_left]
  constructor
  · intro h
    refine ⟨fun e => h (a := a.1) (by simp) (by simp [e]), fun e => h (a := a.1) (by simp) (by simp [e]),
      fun e => h (a := a.2) (by simp) (by simp [e]), fun e => h (a := a.2) (by simp) (by simp [e])⟩
  · rintro ⟨h1, h2, h3, h4⟩ v hv hv'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with h | h <;> simp_all

/-- A digraph with a vertex has `k_H ≥ 1`. -/
theorem one_le_kH {W : Type} (H : Digraph W) (hH : H.verts.Nonempty) : 1 ≤ kH H := by
  unfold kH; have := hH.card_pos; omega


/-- The successor map `m ↦ (m + 1) mod s` is injective on `{0, …, s - 1}`. -/
theorem succ_mod_inj {m m' s : ℕ} (hm : m < s) (hm' : m' < s) (h : (m + 1) % s = (m' + 1) % s) :
    m = m' := by
  rcases Nat.lt_or_ge (m + 1) s with h1 | h1 <;> rcases Nat.lt_or_ge (m' + 1) s with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, show m' + 1 = s by omega, Nat.mod_self] at h; omega
  · rw [Nat.mod_eq_of_lt h2, show m + 1 = s by omega, Nat.mod_self] at h; omega
  · omega


/-- A multivariate polynomial with natural coefficients, evaluated at arguments at most `M ≥ 1`, is at
most the sum of its coefficients times `M` to its total degree. -/
theorem mvpoly_eval_le {σ : Type} (p : MvPolynomial σ ℕ) (x : σ → ℕ) (M : ℕ) (hM : 1 ≤ M)
    (hx : ∀ i, x i ≤ M) :
    MvPolynomial.eval x p ≤ (∑ m ∈ p.support, p.coeff m) * M ^ p.totalDegree := by
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => Nat.mul_le_mul_left _ ?_
  calc ∏ i ∈ m.support, x i ^ m i ≤ ∏ i ∈ m.support, M ^ m i :=
        Finset.prod_le_prod fun i _ => Nat.pow_le_pow_left (hx i) _
    _ = M ^ (m.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ M ^ p.totalDegree := Nat.pow_le_pow_right hM (MvPolynomial.le_totalDegree hm)


/-! ### Images of lists under maps -/

section Transport

variable {U V : Type}

theorem listArcs_map (f : U → V) (W : List U) :
    listArcs (W.map f) = (listArcs W).map (fun e => (f e.1, f e.2)) := by
  unfold listArcs
  rw [← List.map_tail, List.zip_map]
  rfl

theorem mem_listArcs_map {f : U → V} {W : List U} {e : U × U} (he : e ∈ listArcs W) :
    (f e.1, f e.2) ∈ listArcs (W.map f) := by
  rw [listArcs_map]; exact List.mem_map_of_mem he

theorem isWalk_map {F : Digraph U} {G : Digraph V} {f : U → V} {W : List U} (hW : IsWalk F W)
    (hv : ∀ v ∈ W, f v ∈ G.verts) (ha : ∀ e ∈ listArcs W, (f e.1, f e.2) ∈ G.arcs) :
    IsWalk G (W.map f) := by
  rw [Paper.Lib.isWalk_iff_listArcs] at hW ⊢
  refine ⟨by simpa using hW.1, fun v hv' => ?_, fun e he => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv'; exact hv u hu
  · rw [listArcs_map] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact ha e' he'

theorem startsAt_map (f : U → V) {W : List U} {x : U} (h : StartsAt W x) :
    StartsAt (W.map f) (f x) := by
  unfold StartsAt at *; rw [List.head?_map, h]; rfl

theorem endsAt_map (f : U → V) {W : List U} {x : U} (h : EndsAt W x) :
    EndsAt (W.map f) (f x) := by
  unfold EndsAt at *; rw [List.getLast?_map, h]; rfl

theorem toFinset_map' [DecidableEq U] [DecidableEq V] (f : U → V) (W : List U) : (W.map f).toFinset = W.toFinset.image f := by
  ext v; simp

theorem innerVerts_map [DecidableEq U] [DecidableEq V] (f : U → V) (W : List U) : innerVerts (W.map f) = (innerVerts W).image f := by
  unfold innerVerts
  rw [← List.map_drop, ← List.map_dropLast, toFinset_map']

end Transport

/-! ### The routing digraph -/

section Routing

variable {V : Type} [DecidableEq V] {D : Digraph V} {X Sp Sm : Finset V}

theorem orig_mem_routingVerts {v : V} :
    RVert.orig v ∈ routingVerts D X Sp Sm ↔ v ∈ D.verts ∧ v ∉ X := by
  unfold routingVerts; simp

theorem plus_mem_routingVerts {v : V} : RVert.plus v ∈ routingVerts D X Sp Sm ↔ v ∈ Sp := by
  unfold routingVerts; simp

theorem minus_mem_routingVerts {v : V} : RVert.minus v ∈ routingVerts D X Sp Sm ↔ v ∈ Sm := by
  unfold routingVerts; simp

theorem mem_routingDigraph_arcs {e : RVert V × RVert V} :
    e ∈ (routingDigraph D X Sp Sm).arcs ↔ e.1 ∈ routingVerts D X Sp Sm ∧
      e.2 ∈ routingVerts D X Sp Sm ∧ (e.1.base, e.2.base) ∈ D.arcs ∧ ¬ e.1.IsMinus ∧ ¬ e.2.IsPlus := by
  show e ∈ ((routingVerts D X Sp Sm ×ˢ routingVerts D X Sp Sm).filter _) ↔ _
  rw [Finset.mem_filter, Finset.mem_product, and_assoc]

omit [DecidableEq V] in
theorem liftPath_cons_append (s t : V) (M : List V) :
    liftPath (s :: (M ++ [t])) = RVert.plus s :: (M.map RVert.orig ++ [RVert.minus t]) := by
  have h : (s :: (M ++ [t])).getLast? = some t := by
    rw [← List.cons_append, List.getLast?_append]; simp
  unfold liftPath
  rw [h]
  simp

omit [DecidableEq V] in
theorem map_base_liftPath_cons_append (s t : V) (M : List V) :
    (liftPath (s :: (M ++ [t]))).map RVert.base = s :: (M ++ [t]) := by
  rw [liftPath_cons_append]
  have : (RVert.base ∘ RVert.orig : V → V) = id := funext fun _ => rfl
  simp only [List.map_cons, List.map_append, List.map_map, this, List.map_id]
  rfl

omit [DecidableEq V] in
/-- A list of vertices of the routing digraph that starts with a vertex that is not an end copy,
continues with original vertices and ends with an end copy satisfies the chain condition "no end copy
is followed and no start copy is preceded". -/
theorem isChain_lift_aux (t : V) (M : List V) :
    ∀ u : RVert V, ¬ u.IsMinus →
      (u :: (M.map RVert.orig ++ [RVert.minus t])).IsChain (fun a b => ¬ a.IsMinus ∧ ¬ b.IsPlus) := by
  induction M with
  | nil =>
    intro u hu
    simp only [List.map_nil, List.nil_append]
    exact List.isChain_pair.2 ⟨hu, fun h => h⟩
  | cons m M ih =>
    intro u hu
    simp only [List.map_cons, List.cons_append]
    exact List.isChain_cons_cons.2 ⟨⟨hu, fun h => h⟩, ih _ (fun h => h)⟩

end Routing

/-! ### Transport along a map that is injective on the vertex set -/

section MapGraph

variable {U V : Type} [DecidableEq U] [DecidableEq V]

omit [DecidableEq U] in
theorem disjoint_image_of_injOn {f : U → V} {Z : Set U} (hf : Set.InjOn f Z) {s t : Finset U}
    (hs : (s : Set U) ⊆ Z) (ht : (t : Set U) ⊆ Z) (h : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 hv'
  have : b = a := hf (ht hb) (hs ha) hab
  exact Finset.disjoint_left.1 h ha (this ▸ hb)

omit [DecidableEq U] in
theorem mem_mapGraph_arcs {f : U → V} {F : Digraph U} {e : V × V} :
    e ∈ (mapGraph f F).arcs ↔ (∃ e' ∈ F.arcs, (f e'.1, f e'.2) = e) ∧ e.1 ≠ e.2 := by
  show e ∈ ((F.arcs.image (fun e => (f e.1, f e.2))).filter (fun e => e.1 ≠ e.2)) ↔ _
  rw [Finset.mem_filter, Finset.mem_image]

omit [DecidableEq U] in
theorem isWalk_mapGraph {f : U → V} {F : Digraph U} (hf : Set.InjOn f F.verts) {Q : List U}
    (hQ : IsWalk F Q) : IsWalk (mapGraph f F) (Q.map f) := by
  refine isWalk_map hQ (fun v hv => Finset.mem_image_of_mem f (Paper.Lib.IsWalk.mem_verts hQ hv))
    fun e he => ?_
  have he' := Paper.Lib.IsWalk.mem_arcs hQ he
  refine mem_mapGraph_arcs.2 ⟨⟨e, he', rfl⟩, fun h => ?_⟩
  exact F.loopless e he' (hf (F.arcs_sub e he').1 (F.arcs_sub e he').2 h)

theorem isPath_mapGraph {f : U → V} {F : Digraph U} (hf : Set.InjOn f F.verts) {Q : List U}
    (hQ : IsPath F Q) : IsPath (mapGraph f F) (Q.map f) := by
  refine ⟨isWalk_mapGraph hf hQ.1, List.Nodup.map_on ?_ hQ.2⟩
  intro x hx y hy h
  exact hf (Paper.Lib.IsPath.mem_verts hQ hx) (Paper.Lib.IsPath.mem_verts hQ hy) h

theorem isLinkage_mapGraph {f : U → V} {F : Digraph U} (hf : Set.InjOn f F.verts)
    {R : Finset (List U)} (hR : IsLinkage F R) :
    IsLinkage (mapGraph f F) (mapPaths f R) ∧ (mapPaths f R).card = R.card := by
  have hdisj : ∀ Q ∈ R, ∀ Q' ∈ R, Q ≠ Q' → Disjoint (Q.map f).toFinset (Q'.map f).toFinset := by
    intro Q hQ Q' hQ' hne
    rw [toFinset_map', toFinset_map']
    refine disjoint_image_of_injOn hf ?_ ?_ (hR.2 hQ hQ' hne)
    · intro v hv; exact Paper.Lib.IsPath.mem_verts (hR.1 Q hQ) (List.mem_toFinset.1 hv)
    · intro v hv; exact Paper.Lib.IsPath.mem_verts (hR.1 Q' hQ') (List.mem_toFinset.1 hv)
  have hinj : Set.InjOn (List.map f) (R : Set (List U)) := by
    intro Q hQ Q' hQ' h
    by_contra hne
    have hd := hdisj Q hQ Q' hQ' hne
    rw [h] at hd
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (Paper.Lib.IsPath.ne_nil (hR.1 Q' hQ'))
    exact Finset.disjoint_left.1 hd (List.mem_toFinset.2 (List.mem_map_of_mem hx))
      (List.mem_toFinset.2 (List.mem_map_of_mem hx))
  refine ⟨⟨fun P hP => ?_, fun P hP P' hP' hne => ?_⟩, Finset.card_image_of_injOn hinj⟩
  · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
    exact isPath_mapGraph hf (hR.1 Q hQ)
  · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hP)
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hP')
    exact hdisj Q hQ Q' hQ' (fun h => hne (by rw [h]))

theorem wellLinkedTo_mapGraph {f : U → V} {F : Digraph U} (hf : Set.InjOn f F.verts)
    {A B : Finset U} (hA : A ⊆ F.verts) (hB : B ⊆ F.verts) (h : WellLinkedTo F A B) :
    WellLinkedTo (mapGraph f F) (A.image f) (B.image f) := by
  intro X' hX' Y' hY' hc
  have hX : (A.filter (fun u => f u ∈ X')).image f = X' := by
    ext v; constructor
    · intro hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv; exact (Finset.mem_filter.1 hu).2
    · intro hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hX' hv)
      exact Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨hu, hv⟩)
  have hY : (B.filter (fun u => f u ∈ Y')).image f = Y' := by
    ext v; constructor
    · intro hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv; exact (Finset.mem_filter.1 hu).2
    · intro hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hY' hv)
      exact Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨hu, hv⟩)
  have hinjA : Set.InjOn f (A.filter (fun u => f u ∈ X') : Set U) := fun x hx y hy =>
    hf (hA (Finset.mem_filter.1 hx).1) (hA (Finset.mem_filter.1 hy).1)
  have hinjB : Set.InjOn f (B.filter (fun u => f u ∈ Y') : Set U) := fun x hx y hy =>
    hf (hB (Finset.mem_filter.1 hx).1) (hB (Finset.mem_filter.1 hy).1)
  have hcX := Finset.card_image_of_injOn hinjA
  have hcY := Finset.card_image_of_injOn hinjB
  rw [hX] at hcX
  rw [hY] at hcY
  obtain ⟨R, hR, hRc⟩ := h _ (Finset.filter_subset _ _) _ (Finset.filter_subset _ _)
    (by rw [← hcX, ← hcY, hc])
  obtain ⟨hL, hLc⟩ := isLinkage_mapGraph hf hR.1
  refine ⟨mapPaths f R, ⟨hL, fun P hP => ?_⟩, by rw [hLc, hRc, hcX]⟩
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
  obtain ⟨⟨x, hx, hQx⟩, ⟨y, hy, hQy⟩⟩ := hR.2 Q hQ
  exact ⟨⟨f x, (Finset.mem_filter.1 hx).2, startsAt_map f hQx⟩,
    ⟨f y, (Finset.mem_filter.1 hy).2, endsAt_map f hQy⟩⟩

theorem linkVerts_mapPaths (f : U → V) (R : Finset (List U)) :
    linkVerts (mapPaths f R) = (linkVerts R).image f := by
  ext v
  rw [Paper.Lib.mem_linkVerts, Finset.mem_image]
  constructor
  · rintro ⟨P, hP, hv⟩
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact ⟨u, Paper.Lib.mem_linkVerts.2 ⟨Q, hQ, hu⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨Q, hQ, hu⟩ := Paper.Lib.mem_linkVerts.1 hu
    exact ⟨Q.map f, Finset.mem_image_of_mem _ hQ, List.mem_map_of_mem hu⟩

end MapGraph

end Paper.Lib.EmbedStage1Intro
