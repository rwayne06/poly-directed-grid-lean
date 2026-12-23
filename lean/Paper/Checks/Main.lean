import Paper.Statements.Main
import Paper.Cited.Main
import Paper.Checks.Instances
import Mathlib.Tactic.ComputeDegree
import Paper.Checks.LibCopy

/-!
# Checks for Section 14 (`sec:main`) and the cited results of Sections 14-15

For every claim of `Paper.Statements.Main` and of `Paper.Cited.Main` whose statement has hypotheses,
a theorem `X_hyps` (dots of the name replaced by `_`) shows that all its hypotheses can be satisfied at
once by an explicit instance, so that the claim does not hold vacuously. Where a conjunct, or a
conclusion that is itself a universal statement, has hypotheses of its own (for instance the inner
hypotheses of `Paper.Cited.AKKW16_lem_4_2` under its existential `f`), these are witnessed as well.
After the witnesses, `example`s apply each claim to its witness, so that Lean checks that the
hypotheses written in `X_hyps` are exactly those of the claim. Nothing here is a claim of the paper.

The instances are small digraphs (`Paper.Checks.Instances`): the single vertex `pointD`, the `2`-cycle
`cycleD 2`, the directed triangle `cycleD 3`, the bidirected complete digraph `completeD n`, the
single arc `arcD` with its two-node arboreal decomposition, the cylindrical grid `G_2`. Hypotheses that
force a large instance are met parametrically, without evaluating the bounds:

* `dtw(D) ≥ p(k)`: the bidirected complete digraph `completeD (p(k) + 1)`, of directed treewidth `p(k)`;
* "a polynomial of degree `20` (`58`) that agrees with `w₃` (`ℓ₃`) at every integer `k ≥ 2`": the
  polynomials `pW3`, `pL3` below, written from the definitions of `eq:s3-thresholds` and
  `lem:anchored-grid`, whose degrees are computed symbolically (`compute_degree`) and whose values are
  checked against `w₃`, `ℓ₃` by casting the natural-number formulas (all subtractions are exact for
  `k ≥ 2`); likewise `pWp`, `pLp` and `pPk` for `w'`, `ℓ'` and `p` (degrees `2 320`, `1 852` and
  `20 031 568`). No bound is expanded or evaluated.
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib Polynomial

namespace MainAux

/-! ### Polynomials representing `w₃`, `ℓ₃`, `w'`, `ℓ'`, `p` -/

/-- `K = 11k²`. -/
noncomputable def pK : ℚ[X] := C 11 * X ^ 2
/-- `N = 4(4K-7)(w_K - 1)` with `w_K - 1 = (K²-1)²`. -/
noncomputable def pN : ℚ[X] := 4 * (4 * pK - 7) * (pK ^ 2 - 1) ^ 2
/-- `w₃(k) = W(11k²) = (N-1)²+1`. -/
noncomputable def pW3 : ℚ[X] := (pN - 1) ^ 2 + 1
/-- `q_K = 2K(K-1)`. -/
noncomputable def pQa : ℚ[X] := 2 * pK * (pK - 1)
/-- `Q = 3 + M(T+1)` with `M = 2LK²`, `L = (12K+1)K³`, `T = 4K-3`. -/
noncomputable def pQ : ℚ[X] := 3 + 2 * ((12 * pK + 1) * pK ^ 3) * pK ^ 2 * (4 * pK - 3 + 1)
/-- `ℓ_B = 2Q((N-1)⁴+1) - 1`. -/
noncomputable def pLB : ℚ[X] := 2 * pQ * ((pN - 1) ^ 4 + 1) - 1
/-- `ℓ_A = (w_K - 1)⁴ = ((K²-1)²)⁴`. -/
noncomputable def pLA : ℚ[X] := ((pK ^ 2 - 1) ^ 2) ^ 4
/-- `ℓ₃(k) = C(11k²) + 1`, `C(K) = (q+1)ℓ_B + qℓ_A + 2q`. -/
noncomputable def pL3 : ℚ[X] := (pQa + 1) * pLB + pQa * pLA + 2 * pQa + 1
/-- `w'` (`eq:main-wl`). -/
noncomputable def pWp : ℚ[X] := C (2 ^ 211 * 3 ^ 11) * pW3 ^ 29 * (pL3 + 1) ^ 30
/-- `ℓ'` (`eq:main-wl`). -/
noncomputable def pLp : ℚ[X] := C (2 ^ 162 * 3 ^ 8) * pW3 ^ 23 * (pL3 + 1) ^ 24
/-- The leading constant `6·2^{54126}` of `p` (`eq:pk`). -/
noncomputable def cPk : ℚ := 6 * 2 ^ 54126
/-- `p` (`eq:pk`). -/
noncomputable def pPk : ℚ[X] := C cPk * pWp ^ 4512 * pLp ^ 2100 * (pLp + 4) ^ 3064

theorem natDegree_pW3 : pW3.natDegree = 20 := by
  unfold pW3 pN pK
  compute_degree!

theorem natDegree_pL3 : pL3.natDegree = 58 := by
  unfold pL3 pQa pLB pQ pLA pN pK
  compute_degree!

theorem pW3_ne_zero : pW3 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_pW3]; norm_num)

theorem natDegree_pL3_add_one : (pL3 + 1).natDegree = 58 := by
  rw [show pL3 + 1 = pL3 + C 1 by simp, natDegree_add_C, natDegree_pL3]

theorem pL3_add_one_ne_zero : pL3 + 1 ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_pL3_add_one]; norm_num)

theorem natDegree_pWp : pWp.natDegree = 29 * 20 + 30 * 58 := by
  unfold pWp
  rw [natDegree_mul (mul_ne_zero (C_ne_zero.2 (by positivity)) (pow_ne_zero _ pW3_ne_zero))
      (pow_ne_zero _ pL3_add_one_ne_zero), natDegree_C_mul (by positivity), natDegree_pow,
    natDegree_pow, natDegree_pW3, natDegree_pL3_add_one]

theorem natDegree_pLp : pLp.natDegree = 23 * 20 + 24 * 58 := by
  unfold pLp
  rw [natDegree_mul (mul_ne_zero (C_ne_zero.2 (by positivity)) (pow_ne_zero _ pW3_ne_zero))
      (pow_ne_zero _ pL3_add_one_ne_zero), natDegree_C_mul (by positivity), natDegree_pow,
    natDegree_pow, natDegree_pW3, natDegree_pL3_add_one]

theorem pWp_ne_zero : pWp ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_pWp]; norm_num)

theorem pLp_ne_zero : pLp ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_pLp]; norm_num)

theorem natDegree_pLp_add_four : (pLp + 4).natDegree = 23 * 20 + 24 * 58 := by
  rw [show pLp + 4 = pLp + C 4 by rw [map_ofNat C 4], natDegree_add_C, natDegree_pLp]

theorem pLp_add_four_ne_zero : pLp + 4 ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_pLp_add_four]; norm_num)

/-- The leading constant `6·2^{54126}` of `p` is non-zero (proved without evaluating it). -/
theorem cPk_ne_zero : cPk ≠ 0 := by
  unfold cPk; exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))

/- Non-vanishing of the large powers is derived from their degrees: `pow_ne_zero` with a large
exponent makes the kernel unfold the power. -/
theorem pWp_pow_ne_zero : pWp ^ 4512 ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_pow, natDegree_pWp]; norm_num)

theorem pLp_pow_ne_zero : pLp ^ 2100 ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_pow, natDegree_pLp]; norm_num)

theorem pLp_add_four_pow_ne_zero : (pLp + 4) ^ 3064 ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_pow, natDegree_pLp_add_four]; norm_num)

theorem cPk_mul_ne_zero : C cPk * pWp ^ 4512 ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0)
    (by rw [natDegree_C_mul cPk_ne_zero, natDegree_pow, natDegree_pWp]; norm_num)

theorem natDegree_pPk : pPk.natDegree = 4512 * 2320 + (2100 + 3064) * 1852 := by
  unfold pPk
  rw [natDegree_mul (mul_ne_zero cPk_mul_ne_zero pLp_pow_ne_zero) pLp_add_four_pow_ne_zero,
    natDegree_mul cPk_mul_ne_zero pLp_pow_ne_zero, natDegree_C_mul cPk_ne_zero, natDegree_pow,
    natDegree_pow, natDegree_pow, natDegree_pWp, natDegree_pLp, natDegree_pLp_add_four]

theorem cast_anchorN {K : ℕ} (hK : 2 ≤ K) :
    (anchorN K : ℚ) = 4 * (4 * (K : ℚ) - 7) * ((K : ℚ) ^ 2 - 1) ^ 2 := by
  have h1 : 1 ≤ K ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : 7 ≤ 4 * K := by omega
  simp only [anchorN, bufferN, assemblyW, Nat.add_sub_cancel]
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
  ring

theorem one_le_anchorN {K : ℕ} (hK : 2 ≤ K) : 1 ≤ anchorN K := by
  have h1 : 4 ≤ K ^ 2 := by nlinarith
  simp only [anchorN, bufferN, assemblyW, Nat.add_sub_cancel]
  have ha : 0 < 4 * K - 7 := by omega
  have hb : 0 < K ^ 2 - 1 := by omega
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) ha) (pow_pos hb _)

theorem cast_w₃ {k : ℕ} (hk : 2 ≤ k) :
    (w₃ k : ℚ) = (4 * (4 * (11 * (k : ℚ) ^ 2) - 7) * ((11 * (k : ℚ) ^ 2) ^ 2 - 1) ^ 2 - 1) ^ 2 + 1 := by
  have hK : 2 ≤ 11 * k ^ 2 := by nlinarith
  simp only [w₃, anchorW]
  push_cast [Nat.cast_sub (one_le_anchorN hK), cast_anchorN hK]
  ring

theorem eval_pW3 {k : ℕ} (hk : 2 ≤ k) : pW3.eval (k : ℚ) = (w₃ k : ℚ) := by
  rw [cast_w₃ hk]
  simp [pW3, pN, pK]

theorem cast_assemblyQ {K : ℕ} (hK : 1 ≤ K) : (assemblyQ K : ℚ) = 2 * (K : ℚ) * ((K : ℚ) - 1) := by
  simp only [assemblyQ]
  push_cast [Nat.cast_sub hK]
  ring

theorem cast_anchorQ {K : ℕ} (hK : 1 ≤ K) :
    (anchorQ K : ℚ) = 3 + 2 * ((12 * (K : ℚ) + 1) * (K : ℚ) ^ 3) * (K : ℚ) ^ 2 * (4 * (K : ℚ) - 3 + 1) := by
  have h3 : 3 ≤ 4 * K := by omega
  simp only [anchorQ, bufferQ, bufferM, bufferL, bufferT]
  push_cast [Nat.cast_sub h3]
  ring

theorem cast_anchorLA {K : ℕ} (hK : 1 ≤ K) : (anchorLA K : ℚ) = (((K : ℚ) ^ 2 - 1) ^ 2) ^ 4 := by
  have h1 : 1 ≤ K ^ 2 := Nat.one_le_pow _ _ (by omega)
  simp only [anchorLA, assemblyW, Nat.add_sub_cancel]
  push_cast [Nat.cast_sub h1]
  ring

theorem cast_anchorLB {K : ℕ} (hK : 2 ≤ K) :
    (anchorLB K : ℚ) = 2 * (anchorQ K : ℚ) * (((anchorN K : ℚ) - 1) ^ 4 + 1) - 1 := by
  have hQ : 1 ≤ 2 * anchorQ K * ((anchorN K - 1) ^ 4 + 1) := by
    have h3 : 3 ≤ anchorQ K := by simp only [anchorQ, bufferQ]; omega
    have : 1 ≤ (anchorN K - 1) ^ 4 + 1 := by omega
    nlinarith
  simp only [anchorLB]
  push_cast [Nat.cast_sub hQ, Nat.cast_sub (one_le_anchorN hK)]
  ring

theorem cast_ℓ₃ {k : ℕ} (hk : 2 ≤ k) :
    (ℓ₃ k : ℚ) =
      (2 * (11 * (k : ℚ) ^ 2) * (11 * (k : ℚ) ^ 2 - 1) + 1) *
        (2 * (3 + 2 * ((12 * (11 * (k : ℚ) ^ 2) + 1) * (11 * (k : ℚ) ^ 2) ^ 3) * (11 * (k : ℚ) ^ 2) ^ 2 *
          (4 * (11 * (k : ℚ) ^ 2) - 3 + 1)) *
          ((4 * (4 * (11 * (k : ℚ) ^ 2) - 7) * ((11 * (k : ℚ) ^ 2) ^ 2 - 1) ^ 2 - 1) ^ 4 + 1) - 1) +
      2 * (11 * (k : ℚ) ^ 2) * (11 * (k : ℚ) ^ 2 - 1) * (((11 * (k : ℚ) ^ 2) ^ 2 - 1) ^ 2) ^ 4 +
      2 * (2 * (11 * (k : ℚ) ^ 2) * (11 * (k : ℚ) ^ 2 - 1)) + 1 := by
  have hK : 2 ≤ 11 * k ^ 2 := by nlinarith
  simp only [ℓ₃, anchorC]
  push_cast
  rw [cast_assemblyQ (by omega), cast_anchorLB hK, cast_anchorLA (by omega), cast_anchorQ (by omega),
    cast_anchorN hK]
  push_cast
  ring

theorem eval_pL3 {k : ℕ} (hk : 2 ≤ k) : pL3.eval (k : ℚ) = (ℓ₃ k : ℚ) := by
  rw [cast_ℓ₃ hk]
  simp [pL3, pQa, pLB, pQ, pLA, pN, pK]

theorem eval_pWp {k : ℕ} (hk : 2 ≤ k) : pWp.eval (k : ℚ) = (wPrime k : ℚ) := by
  simp only [pWp, eval_mul, eval_pow, eval_C, eval_add, eval_one, eval_pW3 hk, eval_pL3 hk, wPrime]
  push_cast
  ring

theorem eval_pLp {k : ℕ} (hk : 2 ≤ k) : pLp.eval (k : ℚ) = (lPrime k : ℚ) := by
  simp only [pLp, eval_mul, eval_pow, eval_C, eval_add, eval_one, eval_pW3 hk, eval_pL3 hk, lPrime]
  push_cast
  ring

theorem eval_pPk {k : ℕ} (hk : 2 ≤ k) : pPk.eval (k : ℚ) = (pk k : ℚ) := by
  simp only [pPk, cPk, eval_mul, eval_pow, eval_C, eval_add, eval_ofNat, eval_pWp hk, eval_pLp hk, pk,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]

theorem w₃_pos (k : ℕ) : 0 < w₃ k := by simp only [w₃, anchorW]; omega

theorem ℓ₃_pos (k : ℕ) : 0 < ℓ₃ k := by simp only [ℓ₃]; omega

theorem wPrime_pos (k : ℕ) : 0 < wPrime k := by
  unfold wPrime
  exact Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos (w₃_pos k) _)) (by positivity)

theorem lPrime_pos (k : ℕ) : 0 < lPrime k := by
  unfold lPrime
  exact Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos (w₃_pos k) _)) (by positivity)

/-- `p(k) ≥ 6` for every `k` (without evaluating `p`). -/
theorem six_le_pk (k : ℕ) : 6 ≤ pk k := by
  have h1 : 1 ≤ wPrime k ^ 4512 := Nat.one_le_pow _ _ (wPrime_pos k)
  have h2 : 1 ≤ lPrime k ^ 2100 := Nat.one_le_pow _ _ (lPrime_pos k)
  have h3 : 1 ≤ (lPrime k + 4) ^ 3064 := Nat.one_le_pow _ _ (by omega)
  have h4 : 1 ≤ 2 ^ 54126 := Nat.one_le_two_pow
  unfold pk
  calc 6 = 6 * 1 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h4) h1) h2) h3

/-! ### Small digraphs and their properties -/

section Digraphs

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
/-- Isomorphism is reflexive (identity map). -/
theorem isIso_refl (D : Digraph V) : IsIso D D :=
  ⟨id, Set.bijOn_id _, fun _ _ _ _ => Iff.rfl⟩

/-- Every digraph is a butterfly minor of itself. -/
theorem isButterflyMinor_refl (D : Digraph V) : IsButterflyMinor D D :=
  ⟨D, D, isSubgraph_refl D, ButterflyContracts.refl D, isIso_refl D⟩

/-- A cycle of length at least `ℓ` is a family of one cycle of length at least `ℓ`. -/
theorem hasLongCyclePacking_one {D : Digraph V} {c : List V} {ℓ : ℕ} (h : IsCycle D c)
    (hℓ : ℓ ≤ c.length) : HasLongCyclePacking D 1 ℓ :=
  ⟨{c}, ⟨by simpa using h, by simp⟩, by simp, by simpa using hℓ⟩

/-- A cycle is a family of one cycle. -/
theorem hasCyclePacking_one {D : Digraph V} {c : List V} (h : IsCycle D c) : HasCyclePacking D 1 :=
  ⟨{c}, ⟨by simpa using h, by simp⟩, by simp⟩

/-- No `k` disjoint cycles in a digraph with fewer than `2k` vertices. -/
theorem not_hasCyclePacking_of_lt {D : Digraph V} {k : ℕ} (h : D.verts.card < 2 * k) :
    ¬ HasCyclePacking D k := fun ⟨C, hC, hc⟩ => by
  have := IsCyclePacking.two_mul_card_le hC
  omega

/-- An acyclic digraph contains no family of `k ≥ 1` cycles. -/
theorem not_hasLongCyclePacking_of_isAcyclic {D : Digraph V} {k ℓ : ℕ} (hD : IsAcyclic D)
    (hk : 1 ≤ k) : ¬ HasLongCyclePacking D k ℓ := fun ⟨C, hC, hc, _⟩ => by
  obtain ⟨c, hc'⟩ : C.Nonempty := Finset.card_pos.1 (by omega)
  exact hD c (hC.1 c hc')

/-- An acyclic digraph contains no family of `k ≥ 1` cycles. -/
theorem not_hasCyclePacking_of_isAcyclic {D : Digraph V} {k : ℕ} (hD : IsAcyclic D)
    (hk : 1 ≤ k) : ¬ HasCyclePacking D k := fun ⟨C, hC, hc⟩ => by
  obtain ⟨c, hc'⟩ : C.Nonempty := Finset.card_pos.1 (by omega)
  exact hD c (hC.1 c hc')

/-- In a digraph with the single vertex `v`, `{v}` is a strong component. -/
theorem isStrongComponent_of_verts_eq_singleton {D : Digraph V} {v : V} (h : D.verts = {v}) :
    IsStrongComponent D {v} := by
  have hv : v ∈ (D.induce {v}).verts := by simp [h]
  refine ⟨h ▸ subset_rfl, ⟨⟨v, hv⟩, fun a ha b hb => ?_⟩, fun Y hY hYD => ?_⟩
  · simp only [Digraph.induce_verts, h, Finset.inter_self, Finset.mem_singleton] at ha hb
    subst ha; subst hb
    exact LibCopy.Reachable.refl hv
  · rw [h] at hYD
    exact absurd (lt_of_lt_of_le hY hYD) (lt_irrefl _)

/-- In a digraph with the single vertex `v`, `{v}` is the only strong component. -/
theorem isStrongComponent_iff_of_verts_eq_singleton {D : Digraph V} {v : V} (h : D.verts = {v})
    (C : Finset V) : IsStrongComponent D C ↔ C = {v} := by
  refine ⟨fun hC => ?_, fun hC => hC ▸ isStrongComponent_of_verts_eq_singleton h⟩
  obtain ⟨hCD, ⟨⟨w, hw⟩, -⟩, -⟩ := hC
  rw [h] at hCD
  rcases Finset.subset_singleton_iff.1 hCD with h' | h'
  · subst h'; simp at hw
  · exact h'

/-- A digraph in which any two distinct vertices are joined by an arc has a haven of order `|V(D)|`:
`β(Z) = V(D) ∖ Z`. -/
theorem isHaven_complete (D : Digraph V)
    (hc : ∀ u ∈ D.verts, ∀ v ∈ D.verts, u ≠ v → (u, v) ∈ D.arcs) :
    IsHaven D D.verts.card (fun Z => D.verts \ Z) := by
  refine ⟨fun Z hZ hZc => ⟨by simp, ⟨?_, fun a ha b hb => ?_⟩, fun Y hY hYD => ?_⟩,
    fun Z Z' _ hZ' _ => Finset.sdiff_subset_sdiff subset_rfl hZ'⟩
  · have : 0 < (D.verts \ Z).card := by rw [Finset.card_sdiff_of_subset hZ]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.1 this
    exact ⟨v, by simp only [Digraph.induce_verts, Digraph.deleteVerts_verts, Finset.inter_self]; exact hv⟩
  · simp only [Digraph.induce_verts, Digraph.deleteVerts_verts, Finset.inter_self] at ha hb
    by_cases hab : a = b
    · subst hab
      exact LibCopy.Reachable.refl (by simpa using ha)
    · refine Reachable.of_arc ?_
      rw [Digraph.mem_induce_arcs, Digraph.mem_deleteVerts_arcs]
      exact ⟨⟨hc a (Finset.mem_sdiff.1 ha).1 b (Finset.mem_sdiff.1 hb).1 hab,
        (Finset.mem_sdiff.1 ha).2, (Finset.mem_sdiff.1 hb).2⟩, ha, hb⟩
  · rw [Digraph.deleteVerts_verts] at hYD
    exact absurd (lt_of_lt_of_le hY hYD) (lt_irrefl _)

/-- A haven of order `q` is a haven of every order `q' ≤ q`. -/
theorem IsHaven.mono {D : Digraph V} {q q' : ℕ} {β : Finset V → Finset V} (h : IsHaven D q β)
    (hq : q' ≤ q) : IsHaven D q' β :=
  ⟨fun Z hZ hc => h.1 Z hZ (by omega), fun Z Z' hZ hZ' hc => h.2 Z Z' hZ hZ' (by omega)⟩

/-- `completeD n` has a haven of order `q` for every `q ≤ n`. -/
theorem hasHaven_completeD {n q : ℕ} (hq : q ≤ n) : HasHaven (completeD n) q := by
  have h := isHaven_complete (completeD n) (fun _ _ _ _ h => mem_completeD_arcs.2 h)
  rw [completeD_card_verts] at h
  exact ⟨_, IsHaven.mono h hq⟩

/-- The one-node decomposition is an arboreal decomposition in the sense of [Johnson2001]. -/
theorem isJRSTDecomp_point (D : Digraph V) (hD : D.verts.Nonempty) :
    IsJRSTDecomp D pointD (fun _ => ∅) (fun _ => D.verts) := by
  refine ⟨⟨0, by simp, fun r hr => ?_⟩, by simp, fun _ _ => ⟨hD, subset_rfl⟩, ?_, ?_, by simp⟩
  · simp only [pointD_verts, Finset.mem_singleton] at hr
    subst hr
    refine ⟨[0], ⟨isWalk_singleton (by simp), by simp, by simp⟩, fun W ⟨hW, hs, _⟩ => ?_⟩
    obtain ⟨hne, -, hch⟩ := hW
    match W, hne, hch, hs with
    | [a], _, _, hs => simp only [startsAt_cons] at hs; rw [hs]
    | a :: b :: _, _, hch, _ =>
      have : (a, b) ∈ pointD.arcs := (List.isChain_cons_cons.1 hch).1
      simp at this
  · intro y hy y' hy' hne
    simp only [pointD_verts, Finset.mem_singleton] at hy hy'
    exact absurd (hy.trans hy'.symm) hne
  · intro v hv; exact ⟨0, by simp, hv⟩

/-- `ButterflyContracts` only removes vertices. -/
theorem ButterflyContracts.verts_subset {F G : Digraph V} (h : ButterflyContracts F G) :
    G.verts ⊆ F.verts := by
  induction h with
  | refl F => exact subset_rfl
  | step F G u v h hc _ ih => exact ih.trans (Finset.erase_subset _ _)

/-- No digraph with a vertex is a butterfly minor of a digraph without vertices. -/
theorem not_isButterflyMinor_of_verts_eq_empty {W : Type} {M : Digraph W} (hM : M.verts.Nonempty)
    {D : Digraph V} (hD : D.verts = ∅) : ¬ IsButterflyMinor M D := by
  rintro ⟨F, G, hF, hFG, f, hf, -⟩
  obtain ⟨m, hm⟩ := hM
  obtain ⟨g, hg, -⟩ := hf.2.2 (Finset.mem_coe.2 hm)
  have := hF.1 (ButterflyContracts.verts_subset hFG (Finset.mem_coe.1 hg))
  rw [hD] at this
  simp at this

omit [DecidableEq V] in
/-- A digraph with one vertex and no arc is isomorphic to `pointD`. -/
theorem isIso_pointD {D : Digraph V} {v : V} (hv : D.verts = {v}) (ha : D.arcs = ∅) : IsIso D pointD := by
  refine ⟨fun _ => 0, ⟨fun x _ => by simp, fun x hx y hy _ => ?_, fun y hy => ?_⟩, fun a _ b _ => ?_⟩
  · rw [Finset.mem_coe, hv, Finset.mem_singleton] at hx hy; rw [hx, hy]
  · simp only [pointD_verts, Finset.coe_singleton, Set.mem_singleton_iff] at hy
    exact ⟨v, by simp [hv], hy.symm⟩
  · simp [ha]


/-- A digraph with at most one vertex is acyclic (a cycle has two distinct vertices). -/
theorem isAcyclic_of_card_le_one {D : Digraph V} (h : D.verts.card ≤ 1) : IsAcyclic D :=
  fun _ hc => by have := IsPath.length_le hc.2.1; have := hc.1; omega

/-- A digraph with a cycle has `ν ≥ 1`. -/
theorem one_le_nu_of_isCycle {D : Digraph V} {c : List V} (h : IsCycle D c) : 1 ≤ nu D := by
  simpa using card_le_nu (D := D) (C := {c}) ⟨by simpa using h, by simp⟩

/-- A set `Ω` disjoint from `Θ` is `Θ`-normal if `V(D) ⊆ Θ ∪ Ω`. -/
theorem isNormal_of_verts_subset {D : Digraph V} {Θ Ω : Finset V} (hd : Disjoint Ω Θ)
    (h : D.verts ⊆ Θ ∪ Ω) : IsNormal D Θ Ω :=
  ⟨hd, fun _ hW _ _ _ hv => h ((deleteVerts_isSubgraph D Θ).1 (IsWalk.mem_verts hW hv))⟩

/-- The single-vertex digraph `{v}` with no arc, as a subgraph. -/
def pointAt (v : V) : Digraph V := ⟨{v}, ∅, by simp, by simp⟩

omit [DecidableEq V] in
theorem isIso_pointAt (v : V) : IsIso (pointAt v) pointD := isIso_pointD rfl rfl

/-- `pointD` is a butterfly minor of every single vertex. -/
theorem isButterflyMinor_pointD_pointAt (v : V) : IsButterflyMinor pointD (pointAt v) :=
  ⟨pointAt v, pointAt v, isSubgraph_refl _, ButterflyContracts.refl _, isIso_pointAt v⟩

end Digraphs

/-- The subgraph of `G_2` with the single vertex `v_{1,1}`. -/
def gridPoint : Digraph (ℕ × ℕ) := ⟨{(1, 1)}, ∅, by simp, by simp⟩

/-- The single vertex (`pointD`, strongly connected) is a butterfly minor of `G_2`. -/
theorem isButterflyMinor_pointD_cylGrid : IsButterflyMinor pointD (cylGrid 2) :=
  ⟨gridPoint, gridPoint, ⟨by decide, by simp [gridPoint]⟩, ButterflyContracts.refl _,
    isIso_pointD (v := (1, 1)) rfl rfl⟩

/-- The `2`-cycle on `{0, 1}` contains one cycle of length `2`. -/
theorem hasLongCyclePacking_cycleD_two : HasLongCyclePacking (cycleD 2) 1 2 :=
  hasLongCyclePacking_one (isCycle_cycleD (le_refl 2)) (by simp)

/-- The digraph `{0, 1, 2, 3}` with the arcs `0 → 1`, `2 → 3`, `3 → 2`. -/
def arcPlusTwoCycle : Digraph ℕ := ⟨{0, 1, 2, 3}, {(0, 1), (2, 3), (3, 2)}, by decide, by decide⟩

theorem arcPlusTwoCycle_mem : (0, 1) ∈ arcPlusTwoCycle.arcs := by decide

/-- After contracting `0 → 1` in `arcPlusTwoCycle`, `[2, 3]` is a cycle avoiding the new vertex `0`. -/
theorem isCycle_contract_arcPlusTwoCycle :
    IsCycle (contract arcPlusTwoCycle 0 1 arcPlusTwoCycle_mem) [2, 3] :=
  ⟨by decide, by unfold IsPath IsWalk; decide, 3, 2, rfl, rfl, by decide⟩

theorem cycleD_three_mem : (0, 1) ∈ (cycleD 3).arcs := by decide

/-- After contracting `0 → 1` in the directed triangle, `[0, 2]` is a cycle through the new vertex. -/
theorem isCycle_contract_triangle : IsCycle (contract (cycleD 3) 0 1 cycleD_three_mem) [0, 2] :=
  ⟨by decide, by unfold IsPath IsWalk; decide, 2, 0, rfl, rfl, by decide⟩

/-- The two isolated vertices `0`, `1`. -/
def twoPoints : Digraph ℕ := ⟨{0, 1}, ∅, by simp, by simp⟩

/-- Every walk of `arcD` that starts at `1` is the trivial walk `[1]`. -/
theorem arcD_walk_from_one {W : List ℕ} (hW : IsWalk arcD W) (hs : StartsAt W 1) : W = [1] := by
  rw [StartsAt.eq_cons hs] at hW ⊢
  cases ht : W.tail with
  | nil => rfl
  | cons q rest =>
    rw [ht] at hW
    have := (isWalk_cons_cons.1 hW).1
    simp at this

/-- `{1}` is `∅`-normal in `arcD` (no arc leaves `1`). -/
theorem isNormal_arcD : IsNormal arcD ∅ {1} := by
  refine ⟨by simp, fun W hW hs _ v hv => ?_⟩
  obtain ⟨x, hx, hxs⟩ := hs
  rw [Finset.mem_singleton] at hx; subst hx
  rw [Digraph.deleteVerts_empty] at hW
  rw [arcD_walk_from_one hW hxs, List.mem_singleton] at hv
  simp [hv]

/-- The bijection between the vertex set `{0, 1}` of `arcD` and `Fin 2`. -/
def arcDEquiv : arcD.verts ≃ Fin 2 where
  toFun x := if x.1 = 0 then 0 else 1
  invFun i := if i = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  left_inv := by
    rintro ⟨x, hx⟩
    simp only [arcD_verts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rfl
  right_inv := by decide

theorem arcDEquiv_apply (x : arcD.verts) : arcDEquiv x = if x.1 = 0 then 0 else 1 := rfl

/-- The underlying graph of `arcD` is the path on two vertices. -/
def arcDIso : underlyingGraph arcD ≃g SimpleGraph.pathGraph 2 where
  toEquiv := arcDEquiv
  map_rel_iff' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    simp only [arcD_verts, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [underlyingGraph, SimpleGraph.pathGraph_adj, arcD]
    all_goals (erw [arcDEquiv_apply, arcDEquiv_apply]; simp [Subtype.ext_iff])

/-- `arcD` (the arc `0 → 1`) is an arborescence with root `0`. -/
theorem isArborescence_arcD : IsArborescence arcD 0 := by
  refine ⟨by decide, (SimpleGraph.Iso.isTree_iff arcDIso).2 (SimpleGraph.isTree_pathGraph_add_one 1),
    by decide, ?_⟩
  intro y hy
  simp only [arcD_verts, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact LibCopy.Reachable.refl (by decide)
  · exact Reachable.of_arc (by decide)

/-- The subtree below the arc `0 → 1` of `arcD` is `{1}`. -/
theorem subtreeBelow_arcD : subtreeBelow arcD (0, 1) = {1} := by
  ext y
  simp only [subtreeBelow, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨_, Q, hQ, hs, he⟩
    rw [arcD_walk_from_one hQ.1 hs] at he
    exact (endsAt_singleton.1 he).symm
  · rintro rfl
    exact ⟨by decide, LibCopy.Reachable.refl (by decide)⟩

/-- `arcD` has an arboreal decomposition of width `0`, on the arborescence `arcD` itself, with
`Ω_y = {y}` and `Θ = ∅`; it has the arc `0 → 1`. -/
theorem isArborealDecomp_arcD : IsArborealDecomp arcD arcD (fun _ => ∅) (fun y => {y}) := by
  refine ⟨⟨0, isArborescence_arcD⟩, fun _ _ => by simp, fun y hy => ⟨by simp, by simpa using hy⟩,
    fun y _ y' _ hne => by simpa using hne, fun v hv => ⟨v, hv, by simp⟩, ?_⟩
  intro e he
  rw [arcD_arcs, Finset.mem_singleton] at he
  subst he
  rw [subtreeBelow_arcD, Finset.singleton_biUnion]
  exact isNormal_arcD

end MainAux


namespace MainAux

/-- The `2`-cycle has a cycle and `ν = 1`... at least `1`. -/
theorem one_le_nu_cycleD_two : 1 ≤ nu (cycleD 2) := one_le_nu_of_isCycle (isCycle_cycleD le_rfl)

/-- The two single vertices `{0}` and `{1}` of `twoPoints`. -/
def twoPointsPart (i : Fin 2) : Digraph ℕ := pointAt (i : ℕ)

theorem twoPointsPart_isSubgraph (i : Fin 2) : (twoPointsPart i).IsSubgraph twoPoints := by
  refine ⟨?_, by simp [twoPointsPart, pointAt]⟩
  intro x hx
  simp only [twoPointsPart, pointAt, Finset.mem_singleton] at hx
  subst hx
  simp only [twoPoints, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem twoPointsPart_disjoint (i j : Fin 2) (h : i ≠ j) :
    VDisjoint (twoPointsPart i) (twoPointsPart j) := by
  simp only [VDisjoint, twoPointsPart, pointAt, Finset.disjoint_singleton]
  exact fun h' => h (Fin.ext h')

/-- `twoPoints` contains two disjoint `pointD`-models. -/
theorem hasDisjointModels_twoPoints : HasDisjointModels pointD twoPoints 2 :=
  ⟨twoPointsPart, fun i => ⟨twoPointsPart_isSubgraph i, isButterflyMinor_pointD_pointAt _⟩,
    twoPointsPart_disjoint⟩

/-- Contracting `0 → 1` in the directed triangle is a butterfly contraction. -/
theorem isContractibleArc_triangle : IsContractibleArc (cycleD 3) 0 1 :=
  ⟨cycleD_three_mem, Or.inl (by decide)⟩

/-- The directed triangle contracts to the `2`-cycle on `{0, 2}`. -/
theorem butterflyContracts_triangle :
    ButterflyContracts (cycleD 3) (contract (cycleD 3) 0 1 cycleD_three_mem) :=
  ButterflyContracts.step _ _ 0 1 cycleD_three_mem isContractibleArc_triangle (.refl _)

/-- The `2`-cycle on `{0, 2}` is a butterfly minor of the directed triangle. -/
theorem isButterflyMinor_contract_triangle :
    IsButterflyMinor (contract (cycleD 3) 0 1 cycleD_three_mem) (cycleD 3) :=
  ⟨cycleD 3, _, isSubgraph_refl _, butterflyContracts_triangle, isIso_refl _⟩

theorem hasLongCyclePacking_contract_triangle :
    HasLongCyclePacking (contract (cycleD 3) 0 1 cycleD_three_mem) 1 2 :=
  hasLongCyclePacking_one isCycle_contract_triangle (by decide)

/-- In the `2`-cycle, deleting the vertex `0` leaves one vertex. -/
theorem cycleD_two_minus_zero :
    (((cycleD 2).induce (cycleD 2).verts).deleteVerts {0}).verts.card ≤ 1 := by decide

theorem cycleD_two_minus_zero' :
    ((cycleD 2).induce ((cycleD 2).verts \ (∅ ∪ {0}))).verts.card ≤ 1 := by decide

end MainAux

open MainAux

/-! ### Non-vacuity of the hypotheses: `Paper.Statements.Main`

Claims whose only hypotheses are type and instance binders (nothing to witness):
`sec_main.p_is_stage1_bound`, `lem_pk_degree.step_deg_stage3`, `thm_grid_main.step_deg`,
`def_nu_tau.nu_well_defined`, `def_nu_tau.nu_zero_iff_acyclic`, `sec_main_younger.tau_well_defined`,
`sec_main_younger.nu_le_tau`, `sec_main_younger.akkw_c2_weaker`, `sec_main_younger.c2_model_iff_cycle`,
`prop_cycle_packing`, `prop_cycle_packing.step_whole`, `cor_younger.step_nu_form`,
`cor_younger.step_degree`, `fig_strong_pattern_blocks` (closed). -/

/-- `lem_pk_degree`: the fourth conjunct has the hypothesis `k ≥ 2`. -/
theorem lem_pk_degree_hyps : ∃ k : ℕ, 2 ≤ k := ⟨2, le_rfl⟩

theorem lem_pk_degree_step_degree_rules_hyps :
    (∃ P Q : ℚ[X], P ≠ 0 ∧ Q ≠ 0) ∧ ∃ (P : ℚ[X]) (_c : ℚ), 0 < P.natDegree :=
  ⟨⟨X, X, X_ne_zero, X_ne_zero⟩, X, 0, by simp⟩

/-- The polynomials `pW3`, `pL3` of degrees `20`, `58` agree with `w₃`, `ℓ₃` at every `k ≥ 2`. -/
theorem lem_pk_degree_step_deg_wprime_hyps :
    ∃ P₃ L₃ : ℚ[X], P₃.natDegree = 20 ∧ L₃.natDegree = 58 ∧
      (∀ k : ℕ, 2 ≤ k → P₃.eval (k : ℚ) = (w₃ k : ℚ)) ∧ (∀ k : ℕ, 2 ≤ k → L₃.eval (k : ℚ) = (ℓ₃ k : ℚ)) :=
  ⟨pW3, pL3, natDegree_pW3, natDegree_pL3, fun _ hk => eval_pW3 hk, fun _ hk => eval_pL3 hk⟩

theorem lem_pk_degree_step_deg_lprime_hyps :
    ∃ P₃ L₃ : ℚ[X], P₃.natDegree = 20 ∧ L₃.natDegree = 58 ∧
      (∀ k : ℕ, 2 ≤ k → P₃.eval (k : ℚ) = (w₃ k : ℚ)) ∧ (∀ k : ℕ, 2 ≤ k → L₃.eval (k : ℚ) = (ℓ₃ k : ℚ)) :=
  lem_pk_degree_step_deg_wprime_hyps

/-- The polynomials `pWp`, `pLp` of degrees `2 320`, `1 852` agree with `w'`, `ℓ'` at every `k ≥ 2`. -/
theorem lem_pk_degree_step_deg_p_hyps :
    ∃ W' L' : ℚ[X], W'.natDegree = 2320 ∧ L'.natDegree = 1852 ∧
      (∀ k : ℕ, 2 ≤ k → W'.eval (k : ℚ) = (wPrime k : ℚ)) ∧
      (∀ k : ℕ, 2 ≤ k → L'.eval (k : ℚ) = (lPrime k : ℚ)) :=
  ⟨pWp, pLp, by rw [natDegree_pWp], by rw [natDegree_pLp], fun _ hk => eval_pWp hk,
    fun _ hk => eval_pLp hk⟩

theorem lem_pk_degree_step_pos_stage3_hyps : ∃ k : ℕ, 2 ≤ k := ⟨2, le_rfl⟩

theorem lem_pk_degree_step_positive_hyps : ∃ k : ℕ, 0 < w₃ k ∧ 0 < ℓ₃ k := ⟨2, w₃_pos 2, ℓ₃_pos 2⟩

theorem sec_main_closing_thresholds_met_hyps : ∃ k : ℕ, 2 ≤ k := ⟨2, le_rfl⟩

theorem thm_grid_main_step_wl_hyps : ∃ k : ℕ, 2 ≤ k := ⟨2, le_rfl⟩

theorem thm_grid_main_step_thresholds_hyps : ∃ k : ℕ, 2 ≤ k := ⟨2, le_rfl⟩

/-- `dtw(D) ≥ p(2)`: the bidirected complete digraph on `p(2) + 1` vertices. -/
theorem thm_grid_main_step_good_path_hyps :
    ∃ (k n : ℕ) (D : Digraph (Fin n)), 2 ≤ k ∧ (pk k : ℤ) ≤ dtw D :=
  ⟨2, pk 2 + 1, completeD (pk 2 + 1), le_rfl, le_dtw_completeD (pk 2)⟩

/-- A good path of well-linked sets of width `w'(2)` and length `ℓ'(2)`: in `H(w'(2), ℓ'(2))`. -/
theorem thm_grid_main_step_cycle_hyps :
    ∃ (k : ℕ) (D : Digraph WV), 2 ≤ k ∧ HasGoodWLPath D (wPrime k) (lPrime k) :=
  ⟨2, _, le_rfl, hasGoodWLPath_Hwl (wPrime_pos 2) (lPrime 2)⟩

/-- A cycle of well-linked sets of width `w₃(2)` and length `ℓ₃(2)`. -/
theorem thm_grid_main_step_grid_hyps :
    ∃ (k : ℕ) (D : Digraph WV), 2 ≤ k ∧ HasWLCycle D (w₃ k) (ℓ₃ k) :=
  ⟨2, _, le_rfl, hasWLCycle_wlCycleD (w₃_pos 2) (ℓ₃_pos 2)⟩

theorem sec_main_grid_main_p_hyps :
    ∃ (k n : ℕ) (D : Digraph (Fin n)), 2 ≤ k ∧ (pk k : ℤ) ≤ dtw D :=
  thm_grid_main_step_good_path_hyps

theorem prop_cycle_packing_step_empty_hyps : ∃ D : Digraph ℕ, D.verts = ∅ := ⟨emptyD, rfl⟩

/-- (1) `arcD` has a vertex; (2) its two-node decomposition and the node `0`. -/
theorem prop_cycle_packing_step_gamma_hyps :
    (∃ D : Digraph ℕ, D.verts.Nonempty) ∧
      ∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ),
        IsArborealDecomp D Y Θ Ω ∧ ∃ y, y ∈ Y.verts :=
  ⟨⟨arcD, 0, by decide⟩, arcD, arcD, _, _, isArborealDecomp_arcD, 0, by decide⟩

theorem prop_cycle_packing_step_induction_hyps :
    ∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ),
      IsArborealDecomp D Y Θ Ω ∧ ∃ S : Finset ℕ, S ⊆ D.verts :=
  ⟨arcD, arcD, _, _, isArborealDecomp_arcD, arcD.verts, subset_rfl⟩

theorem prop_cycle_packing_step_acyclic_hyps : ∃ D : Digraph ℕ, IsAcyclic D := ⟨arcD, isAcyclic_arcD⟩

theorem prop_cycle_packing_step_root_hyps :
    ∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ) (r : ℕ),
      IsArborealDecomp D Y Θ Ω ∧ IsArborescence Y r :=
  ⟨arcD, arcD, _, _, 0, isArborealDecomp_arcD, isArborescence_arcD⟩

/-- The arborescence `arcD` (the arc `0 → 1`) with root `0`, and its arc `0 → 1`. -/
theorem prop_cycle_packing_step_farther_hyps :
    ∃ (Y : Digraph ℕ) (r y z : ℕ), IsArborescence Y r ∧ (y, z) ∈ Y.arcs :=
  ⟨arcD, 0, 0, 1, isArborescence_arcD, by decide⟩

/-- The `2`-cycle with its one-node decomposition (root `0`) and `S = V(D)`. -/
theorem prop_cycle_packing_step_choose_y_hyps :
    ∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ) (S : Finset ℕ)
      (r : ℕ), IsArborealDecomp D Y Θ Ω ∧ IsArborescence Y r ∧ S ⊆ D.verts ∧
        ¬ IsAcyclic (D.induce S) :=
  ⟨cycleD 2, pointD, _, _, (cycleD 2).verts, 0, isArborealDecomp_point (cycleD 2) ⟨0, by simp⟩,
    isArborescence_pointD, subset_rfl,
    fun h => by rw [Digraph.induce_verts_self] at h; exact h _ (isCycle_cycleD le_rfl)⟩

/-- Evaluation of `arcDist` (the distance of line 9996) on `arcD`: the distance from `0` to `1` is `1`
(the path `[0, 1]`), and from `0` to `0` it is `0` (the trivial path). -/
theorem eval_arcDist_arcD : arcDist arcD 0 1 = 1 ∧ arcDist arcD 0 0 = 0 := by
  constructor
  · apply le_antisymm
    · exact Nat.sInf_le ⟨[0, 1], isPath_arcD, rfl, rfl, rfl⟩
    · refine le_csInf ⟨1, [0, 1], isPath_arcD, rfl, rfl, rfl⟩ ?_
      rintro n ⟨P, -, hs, he, hl⟩
      by_contra hn
      have hP : P.length = 1 := by omega
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hP
      simp [StartsAt, EndsAt] at hs he
      omega
  · refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨[0], ⟨⟨by simp, by simp [arcD], by simp⟩, by simp⟩,
      rfl, rfl, rfl⟩)

/-- `arcD` with its two-node decomposition, `S = V(D)`, `y = 0`. -/
theorem prop_cycle_packing_step_claim_hyps :
    ∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ) (S : Finset ℕ) (y : ℕ),
      IsArborealDecomp D Y Θ Ω ∧ S ⊆ D.verts ∧ y ∈ Y.verts ∧
        ∀ z, (y, z) ∈ Y.arcs → IsAcyclic (D.induce (S ∩ reachBags Y Ω z)) :=
  ⟨arcD, arcD, _, _, arcD.verts, 0, isArborealDecomp_arcD, subset_rfl, by decide,
    fun _ _ => IsAcyclic.anti (induce_isSubgraph _ _) isAcyclic_arcD⟩

theorem prop_cycle_packing_step_claim_decomp_hyps :
    ∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ) (y : ℕ),
      IsArborealDecomp D Y Θ Ω ∧ y ∈ Y.verts :=
  ⟨arcD, arcD, _, _, 0, isArborealDecomp_arcD, by decide⟩

/-- (1) the arc `0 → 1` of the two-node decomposition of `arcD`; (2) the `2`-cycle, `Θ = ∅`,
`Ω = {0, 1}`. -/
theorem prop_cycle_packing_step_claim_normal_hyps :
    (∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ) (e : ℕ × ℕ),
      IsArborealDecomp D Y Θ Ω ∧ e ∈ Y.arcs) ∧
    ∃ (D : Digraph ℕ) (Θ Ω : Finset ℕ) (C : List ℕ),
      IsNormal D Θ Ω ∧ IsCycle D C ∧ Disjoint C.toFinset Θ ∧ ¬ Disjoint C.toFinset Ω :=
  ⟨⟨arcD, arcD, _, _, (0, 1), isArborealDecomp_arcD, by decide⟩, cycleD 2, ∅, {0, 1}, List.range 2,
    isNormal_of_verts_subset (by simp) (by decide), isCycle_cycleD le_rfl, by simp, by decide⟩

theorem prop_cycle_packing_step_cycles_in_S'_hyps :
    ∃ (D : Digraph ℕ) (S Γ Vy : Finset ℕ),
      ∀ C, IsCycle ((D.induce S).deleteVerts Γ) C → Disjoint C.toFinset Vy :=
  ⟨cycleD 2, (cycleD 2).verts, ∅, ∅, fun _ _ => Finset.disjoint_empty_right _⟩

/-- The `2`-cycle, `S = V(D)`, `S' = ∅`, `C₀ = [0, 1]`. -/
theorem prop_cycle_packing_step_nu_drop_hyps :
    ∃ (D : Digraph ℕ) (S S' : Finset ℕ) (C₀ : List ℕ),
      S' ⊆ S ∧ IsCycle (D.induce S) C₀ ∧ Disjoint C₀.toFinset S' :=
  ⟨cycleD 2, (cycleD 2).verts, ∅, List.range 2, Finset.empty_subset _,
    by rw [Digraph.induce_verts_self]; exact isCycle_cycleD le_rfl, Finset.disjoint_empty_right _⟩

/-- The `2`-cycle, `S = V(D)`, `S' = ∅`, `w = 0`. -/
theorem prop_cycle_packing_step_IH_hyps :
    ∃ (D : Digraph ℕ) (S S' : Finset ℕ) (w : ℤ), 0 ≤ w + 1 ∧
      (tau (D.induce S') : ℤ) ≤ (w + 1) * (nu (D.induce S') : ℤ) ∧
      nu (D.induce S') + 1 ≤ nu (D.induce S) := by
  refine ⟨cycleD 2, (cycleD 2).verts, ∅, 0, by norm_num, ?_, ?_⟩
  · have := tau_le_card_verts ((cycleD 2).induce ∅)
    simp only [Digraph.induce_verts, Finset.inter_empty, Finset.card_empty, Nat.le_zero] at this
    rw [this]; simp
  · have := nu_le_card ((cycleD 2).induce ∅)
    simp only [Digraph.induce_verts, Finset.inter_empty, Finset.card_empty, Nat.le_zero] at this
    rw [this, Digraph.induce_verts_self]
    exact one_le_nu_cycleD_two

/-- The `2`-cycle, `S = V(D)`, `Γ = {0}`, `V_y = ∅`, `F = ∅`, `w = 0`. -/
theorem prop_cycle_packing_step_fvs_hyps :
    ∃ (D : Digraph ℕ) (S Γ Vy F : Finset ℕ) (w : ℤ), S ⊆ D.verts ∧ (Γ.card : ℤ) ≤ w + 1 ∧
      (∀ C, IsCycle ((D.induce S).deleteVerts Γ) C → IsCycle (D.induce (S \ (Vy ∪ Γ))) C) ∧
      IsFeedbackVertexSet (D.induce (S \ (Vy ∪ Γ))) F ∧
      (F.card : ℤ) ≤ (w + 1) * ((nu (D.induce S) : ℤ) - 1) := by
  refine ⟨cycleD 2, (cycleD 2).verts, {0}, ∅, ∅, 0, subset_rfl, by simp, ?_, ?_, ?_⟩
  · exact fun C hC => absurd hC (isAcyclic_of_card_le_one cycleD_two_minus_zero C)
  · refine ⟨Finset.empty_subset _, ?_⟩
    rw [Digraph.deleteVerts_empty]
    exact isAcyclic_of_card_le_one cycleD_two_minus_zero'
  · rw [Digraph.induce_verts_self]
    have := one_le_nu_cycleD_two
    simp only [Finset.card_empty, Nat.cast_zero, zero_add, one_mul, sub_nonneg]
    exact_mod_cast this

/-- `M` = the `2`-cycle obtained from the directed triangle by one butterfly contraction. -/
theorem lem_butterfly_cycles_hyps :
    ∃ (k ℓ : ℕ) (D M : Digraph ℕ), 1 ≤ k ∧ 2 ≤ ℓ ∧ IsButterflyMinor M D ∧ HasLongCyclePacking M k ℓ :=
  ⟨1, 2, cycleD 3, _, le_rfl, le_rfl, isButterflyMinor_contract_triangle,
    hasLongCyclePacking_contract_triangle⟩

theorem lem_butterfly_cycles_step_reduce_hyps :
    ∃ (k ℓ : ℕ) (F D : Digraph ℕ), F.IsSubgraph D ∧ HasLongCyclePacking F k ℓ :=
  ⟨1, 2, cycleD 2, cycleD 2, isSubgraph_refl _, hasLongCyclePacking_cycleD_two⟩

theorem lem_butterfly_cycles_step_iso_hyps :
    ∃ (k ℓ : ℕ) (G M : Digraph ℕ), IsIso G M ∧ HasLongCyclePacking M k ℓ :=
  ⟨1, 2, cycleD 2, cycleD 2, isIso_refl _, hasLongCyclePacking_cycleD_two⟩

/-- Contracting `0 → 1` in `arcPlusTwoCycle` leaves the cycle `[2, 3]`, which avoids `u = 0`. -/
theorem lem_butterfly_cycles_step_others_hyps :
    ∃ (F : Digraph ℕ) (u v : ℕ) (h : (u, v) ∈ F.arcs) (c : List ℕ),
      IsCycle (contract F u v h) c ∧ u ∉ c :=
  ⟨arcPlusTwoCycle, 0, 1, arcPlusTwoCycle_mem, [2, 3], isCycle_contract_arcPlusTwoCycle, by decide⟩

/-- The directed triangle, `uv = 01` (the only arc leaving `0`), the cycle `[0, 2]` through `u`. -/
theorem lem_butterfly_cycles_step_lift_out_hyps :
    ∃ (F : Digraph ℕ) (u v : ℕ) (h : (u, v) ∈ F.arcs), (∀ e ∈ F.arcs, e.1 = u → e = (u, v)) ∧
      ∃ c, IsCycle (contract F u v h) c ∧ u ∈ c :=
  ⟨cycleD 3, 0, 1, cycleD_three_mem, by decide, [0, 2], isCycle_contract_triangle, by decide⟩

/-- The directed triangle, `uv = 01` (the only arc entering `1`), the cycle `[0, 2]` through `u`. -/
theorem lem_butterfly_cycles_step_lift_in_hyps :
    ∃ (F : Digraph ℕ) (u v : ℕ) (h : (u, v) ∈ F.arcs), (∀ e ∈ F.arcs, e.2 = v → e = (u, v)) ∧
      ∃ c, IsCycle (contract F u v h) c ∧ u ∈ c :=
  ⟨cycleD 3, 0, 1, cycleD_three_mem, by decide, [0, 2], isCycle_contract_triangle, by decide⟩

theorem lem_butterfly_cycles_step_undo_hyps :
    ∃ (k ℓ : ℕ) (F : Digraph ℕ) (u v : ℕ) (h : (u, v) ∈ F.arcs),
      IsContractibleArc F u v ∧ HasLongCyclePacking (contract F u v h) k ℓ :=
  ⟨1, 2, cycleD 3, 0, 1, cycleD_three_mem, isContractibleArc_triangle,
    hasLongCyclePacking_contract_triangle⟩

theorem lem_butterfly_cycles_step_iterate_hyps :
    ∃ (k ℓ : ℕ) (F G : Digraph ℕ), ButterflyContracts F G ∧ HasLongCyclePacking G k ℓ :=
  ⟨1, 2, cycleD 3, _, butterflyContracts_triangle, hasLongCyclePacking_contract_triangle⟩

/-- `cor_younger` (first conjunct): `k = 2` and the `2`-cycle, which has no two disjoint cycles. -/
theorem cor_younger_hyps : ∃ (k : ℕ) (D : Digraph ℕ), 1 ≤ k ∧ ¬ HasCyclePacking D k :=
  ⟨2, cycleD 2, by norm_num, not_hasCyclePacking_of_lt (by simp)⟩

theorem cor_younger_i_hyps : ∃ (k : ℕ) (D : Digraph ℕ), 1 ≤ k ∧ ¬ HasCyclePacking D k :=
  cor_younger_hyps

theorem cor_younger_step_acyclic_hyps :
    (∃ (k : ℕ) (D : Digraph ℕ), 1 ≤ k ∧ IsAcyclic D) ∧ ∃ D : Digraph ℕ, ¬ HasCyclePacking D 1 :=
  ⟨⟨1, arcD, le_rfl, isAcyclic_arcD⟩, arcD, not_hasCyclePacking_of_isAcyclic isAcyclic_arcD le_rfl⟩

theorem cor_younger_step_k_ge_2_hyps :
    ∃ (k : ℕ) (D : Digraph ℕ), 1 ≤ k ∧ ¬ HasCyclePacking D k ∧ ¬ IsAcyclic D :=
  ⟨2, cycleD 2, by norm_num, not_hasCyclePacking_of_lt (by simp),
    fun h => h _ (isCycle_cycleD le_rfl)⟩

theorem cor_younger_step_no_grid_hyps : ∃ (k : ℕ) (D : Digraph ℕ), 2 ≤ k ∧ ¬ HasCyclePacking D k :=
  ⟨2, cycleD 2, le_rfl, not_hasCyclePacking_of_lt (by simp)⟩

theorem cor_younger_step_dtw_lt_hyps :
    ∃ (k : ℕ) (D : Digraph ℕ), 2 ≤ k ∧ ¬ IsButterflyMinor (cylGrid k) D :=
  ⟨2, emptyD, le_rfl, not_isButterflyMinor_of_verts_eq_empty ⟨(1, 1), by decide⟩ rfl⟩

/-- The `2`-cycle `completeD 2`: no two disjoint cycles, `dtw + 1 = 2 ≤ p(2)`. -/
theorem cor_younger_step_bound_hyps :
    ∃ (k : ℕ) (D : Digraph (Fin 2)), 2 ≤ k ∧ ¬ HasCyclePacking D k ∧ dtw D + 1 ≤ (pk k : ℤ) := by
  refine ⟨2, completeD 2, le_rfl, not_hasCyclePacking_of_lt (by simp), ?_⟩
  rw [dtw_completeD_two]
  have := six_le_pk 2
  omega

theorem cor_younger_step_grid_cycles_hyps : ∃ k : ℕ, 2 ≤ k := ⟨2, le_rfl⟩

/-- `cor_younger.step_nu_le`: the `2`-cycle has no two disjoint cycles. -/
theorem cor_younger_step_nu_le_hyps : ∃ (k : ℕ) (D : Digraph ℕ), 2 ≤ k ∧ ¬ HasCyclePacking D k :=
  ⟨2, cycleD 2, le_rfl, not_hasCyclePacking_of_lt (by simp)⟩

/-- `sec_main_younger.nu_le_tau.step_meets`: the `2`-cycle, its vertex set as feedback vertex set, and the
family of its one cycle. -/
theorem sec_main_younger_nu_le_tau_step_meets_hyps :
    ∃ (D : Digraph ℕ) (X : Finset ℕ) (C : Finset (List ℕ)) (c : List ℕ),
      IsFeedbackVertexSet D X ∧ IsCyclePacking D C ∧ c ∈ C :=
  ⟨cycleD 2, (cycleD 2).verts, {List.range 2}, List.range 2, isFeedbackVertexSet_verts _,
    ⟨by simpa using isCycle_cycleD (le_refl 2), by simp⟩, Finset.mem_singleton_self _⟩

theorem sec_main_patterns_hits_iff_hyps :
    ∃ (_H : Digraph ℕ) (D : Digraph ℕ) (X : Finset ℕ), X ⊆ D.verts :=
  ⟨pointD, cycleD 2, {0}, by decide⟩

/-- `H` = the single vertex, a strongly connected butterfly minor of `G_2`. -/
theorem sec_main_patterns_ep_polynomial_hyps :
    ∃ (H : Digraph ℕ) (s : ℕ), IsStronglyConnected H ∧ 2 ≤ s ∧ IsButterflyMinor H (cylGrid s) :=
  ⟨pointD, 2, isStronglyConnected_pointD, le_rfl, isButterflyMinor_pointD_cylGrid⟩

/-- `H` = the `2`-cycle, `k = 1`, `w = 1`, `D` = the `2`-cycle (`dtw = 1`). -/
theorem prop_akkw_hyps :
    ∃ (H : Digraph (Fin 2)) (k w : ℕ) (D : Digraph (Fin 2)),
      IsStronglyConnected H ∧ 1 ≤ k ∧ dtw D ≤ (w : ℤ) :=
  ⟨completeD 2, 1, 1, completeD 2, isStronglyConnected_completeD (by norm_num), le_rfl,
    by rw [dtw_completeD_two]; simp⟩

theorem sec_main_patterns_decomp_compat_hyps :
    (∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ),
      IsArborealDecomp D Y Θ Ω) ∧ (∃ D : Digraph ℕ, D.verts.Nonempty) ∧
    (∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ),
      IsArborealDecomp D Y Θ Ω) ∧ ∃ D : Digraph ℕ, D.verts.Nonempty :=
  ⟨⟨arcD, arcD, _, _, isArborealDecomp_arcD⟩, ⟨arcD, 0, by decide⟩,
    ⟨arcD, arcD, _, _, isArborealDecomp_arcD⟩, ⟨arcD, 0, by decide⟩⟩

theorem cor_strong_pattern_hyps :
    (∃ (H : Digraph ℕ) (s : ℕ), IsStronglyConnected H ∧ 2 ≤ s ∧ IsButterflyMinor H (cylGrid s) ∧
      ∃ k : ℕ, 1 ≤ k) ∧ ∃ s : ℕ, 2 ≤ s :=
  ⟨⟨pointD, 2, isStronglyConnected_pointD, le_rfl, isButterflyMinor_pointD_cylGrid, 1, le_rfl⟩,
    2, le_rfl⟩

/-- `dtw(D) ≥ p(sk)` with `s = 2`, `k = 1`: `completeD (p(2) + 1)`. -/
theorem cor_strong_pattern_step_grid_hyps :
    ∃ (s k n : ℕ) (D : Digraph (Fin n)), 2 ≤ s ∧ 1 ≤ k ∧ (pk (s * k) : ℤ) ≤ dtw D :=
  ⟨2, 1, pk (2 * 1) + 1, completeD _, le_rfl, le_rfl, le_dtw_completeD _⟩

theorem cor_strong_pattern_step_small_dtw_hyps :
    ∃ (s k : ℕ) (D : Digraph ℕ), 2 ≤ s ∧ 1 ≤ k ∧ ¬ (pk (s * k) : ℤ) ≤ dtw D := by
  refine ⟨2, 1, pointD, le_rfl, le_rfl, ?_⟩
  rw [dtw_pointD]
  have := six_le_pk (2 * 1)
  omega

theorem cor_strong_pattern_step_akkw_hyps :
    ∃ (H : Digraph (Fin 2)) (s k : ℕ) (D : Digraph (Fin 2)),
      IsStronglyConnected H ∧ 2 ≤ s ∧ 1 ≤ k ∧ dtw D ≤ (pk (s * k) : ℤ) - 1 := by
  refine ⟨completeD 2, 2, 1, completeD 2, isStronglyConnected_completeD (by norm_num), le_rfl, le_rfl, ?_⟩
  rw [dtw_completeD_two]
  have := six_le_pk (2 * 1)
  omega

theorem cor_strong_pattern_step_degree_hyps : ∃ s : ℕ, 2 ≤ s := ⟨2, le_rfl⟩

/-- `s = k = 2` and the vertex `v_{1,5}` of `G_4`. -/
theorem cor_strong_pattern_step_blocks_degrees_hyps :
    ∃ (s k : ℕ) (v : ℕ × ℕ), 2 ≤ s ∧ 1 ≤ k ∧ v ∈ (blockSubgraph s k).verts ∧ 2 * s < v.2 :=
  ⟨2, 2, (1, 5), le_rfl, by norm_num, by decide, by decide⟩

theorem cor_strong_pattern_step_blocks_hyps : ∃ s k : ℕ, 2 ≤ s ∧ 1 ≤ k := ⟨2, 1, le_rfl, le_rfl⟩

theorem cor_strong_pattern_step_models_hyps :
    ∃ (H : Digraph ℕ) (s k : ℕ), 2 ≤ s ∧ 1 ≤ k ∧ IsButterflyMinor H (cylGrid s) :=
  ⟨pointD, 2, 1, le_rfl, le_rfl, isButterflyMinor_pointD_cylGrid⟩

/-- `M = D` = two isolated vertices, `k = 2`, the two single vertices. -/
theorem cor_strong_pattern_step_preimages_hyps :
    ∃ (D M : Digraph ℕ) (k : ℕ) (Ms : Fin k → Digraph ℕ), IsButterflyMinor M D ∧
      (∀ i, (Ms i).IsSubgraph M) ∧ ∀ i j, i ≠ j → VDisjoint (Ms i) (Ms j) :=
  ⟨twoPoints, twoPoints, 2, twoPointsPart, isButterflyMinor_refl _, twoPointsPart_isSubgraph,
    twoPointsPart_disjoint⟩

/-- `H` = the single vertex, `M = D` = two isolated vertices, `k = 2`. -/
theorem cor_strong_pattern_step_lift_hyps :
    ∃ (H D M : Digraph ℕ) (k : ℕ), IsButterflyMinor M D ∧ HasDisjointModels H M k :=
  ⟨pointD, twoPoints, twoPoints, 2, isButterflyMinor_refl _, hasDisjointModels_twoPoints⟩

/-! ### Non-vacuity of the hypotheses: `Paper.Cited.Main` -/

/-- The `2`-cycle has a haven of order `2` and the one-node decomposition of [Johnson2001]. -/
theorem Johnson2001_3_1_hyps :
    ∃ (D : Digraph (Fin 2)) (w : ℕ) (R : Digraph ℕ) (X : ℕ × ℕ → Finset (Fin 2)) (W : ℕ → Finset (Fin 2)),
      HasHaven D w ∧ IsJRSTDecomp D R X W :=
  ⟨completeD 2, 2, pointD, _, _, hasHaven_completeD le_rfl, isJRSTDecomp_point _ ⟨0, by simp⟩⟩

theorem CLMS22_thm_2_19_hyps : ∃ D : Digraph ℕ, D.verts.Nonempty := ⟨pointD, 0, by simp⟩

/-- The inner hypotheses of `Johnson2001_4_8` (under its existential answer function): the single
vertex, its one-node decomposition (width `0 ≤ w - 1` for `w = 1`), `k = 1`, `s_1 = t_1 = 0`,
`M = {1}`. -/
theorem Johnson2001_4_8_hyps :
    ∃ (k w : ℕ) (D : Digraph ℕ) (R : Digraph ℕ) (X : ℕ × ℕ → Finset ℕ) (W : ℕ → Finset ℕ)
      (s t : Fin k → ℕ) (M : Finset ℕ), IsJRSTDecomp D R X W ∧ decompWidth R X W ≤ (w : ℤ) - 1 ∧
        (∀ i, s i ∈ D.verts ∧ t i ∈ D.verts) ∧ M ⊆ Finset.Icc 1 D.verts.card :=
  ⟨1, 1, pointD, pointD, _, _, fun _ => 0, fun _ => 0, {1}, isJRSTDecomp_point _ ⟨0, by simp⟩,
    by rw [decompWidth_point]; simp, fun _ => ⟨by simp, by simp⟩, by decide⟩

/-- `H` = the `2`-cycle; the inner hypothesis: the `2`-cycle has a decomposition of [Johnson2001] of
width `1 ≤ w = 1`. -/
theorem AKKW16_lem_4_2_hyps :
    ∃ (H : Digraph (Fin 2)) (w : ℕ) (G : Digraph (Fin 2)), IsStronglyConnected H ∧
      ∃ (R : Digraph ℕ) (X : ℕ × ℕ → Finset (Fin 2)) (W : ℕ → Finset (Fin 2)),
        IsJRSTDecomp G R X W ∧ decompWidth R X W ≤ (w : ℤ) :=
  ⟨completeD 2, 1, completeD 2, isStronglyConnected_completeD (by norm_num), pointD, _, _,
    isJRSTDecomp_point _ ⟨0, by simp⟩, by rw [decompWidth_point]; simp⟩

theorem AKKW16_lem_4_2_bound_hyps :
    ∃ (H : Digraph (Fin 2)) (w : ℕ) (G : Digraph (Fin 2)), IsStronglyConnected H ∧
      ∃ (R : Digraph ℕ) (X : ℕ × ℕ → Finset (Fin 2)) (W : ℕ → Finset (Fin 2)),
        IsJRSTDecomp G R X W ∧ decompWidth R X W ≤ (w : ℤ) :=
  AKKW16_lem_4_2_hyps

/-! ### The witnesses fit the claims

Each claim is applied to its witness, so that Lean checks that the hypotheses written in `X_hyps` are
exactly those of the claim. -/

section Fit

example (h : Paper.Statements.lem_pk_degree) : True := by
  obtain ⟨k, hk⟩ := lem_pk_degree_hyps
  have _ := h.2.2.2 k hk
  trivial

example (h : Paper.Statements.lem_pk_degree.step_degree_rules) : True := by
  obtain ⟨⟨P, Q, hP, hQ⟩, P', c, hP'⟩ := lem_pk_degree_step_degree_rules_hyps
  have _ := h.1 P Q hP hQ
  have _ := h.2.2 P' c hP'
  trivial

example (h : Paper.Statements.lem_pk_degree.step_deg_wprime) : True := by
  obtain ⟨P₃, L₃, h₁, h₂, h₃, h₄⟩ := lem_pk_degree_step_deg_wprime_hyps
  have _ := h P₃ L₃ h₁ h₂ h₃ h₄
  trivial

example (h : Paper.Statements.lem_pk_degree.step_deg_lprime) : True := by
  obtain ⟨P₃, L₃, h₁, h₂, h₃, h₄⟩ := lem_pk_degree_step_deg_lprime_hyps
  have _ := h P₃ L₃ h₁ h₂ h₃ h₄
  trivial

example (h : Paper.Statements.lem_pk_degree.step_deg_p) : True := by
  obtain ⟨W', L', h₁, h₂, h₃, h₄⟩ := lem_pk_degree_step_deg_p_hyps
  have _ := h W' L' h₁ h₂ h₃ h₄
  trivial

example (h : Paper.Statements.lem_pk_degree.step_pos_stage3) : True := by
  obtain ⟨k, hk⟩ := lem_pk_degree_step_pos_stage3_hyps
  have _ := h k hk
  trivial

example (h : Paper.Statements.lem_pk_degree.step_positive) : True := by
  obtain ⟨k, h₁, h₂⟩ := lem_pk_degree_step_positive_hyps
  have _ := h k h₁ h₂
  trivial

example (h : Paper.Statements.sec_main.closing_thresholds_met) : True := by
  obtain ⟨k, hk⟩ := sec_main_closing_thresholds_met_hyps
  have _ := h k hk
  trivial

example (h : Paper.Statements.thm_grid_main.step_wl) : True := by
  obtain ⟨k, hk⟩ := thm_grid_main_step_wl_hyps
  have _ := h k hk
  trivial

example (h : Paper.Statements.thm_grid_main.step_thresholds) : True := by
  obtain ⟨k, hk⟩ := thm_grid_main_step_thresholds_hyps
  have _ := h k hk
  trivial

example (h : Paper.Statements.thm_grid_main.step_good_path) : True := by
  obtain ⟨k, n, D, hk, hD⟩ := thm_grid_main_step_good_path_hyps
  have _ := h k hk (Fin n) D hD
  trivial

example (h : Paper.Statements.thm_grid_main.step_cycle) : True := by
  obtain ⟨k, D, hk, hD⟩ := thm_grid_main_step_cycle_hyps
  have _ := h k hk WV D hD
  trivial

example (h : Paper.Statements.thm_grid_main.step_grid) : True := by
  obtain ⟨k, D, hk, hD⟩ := thm_grid_main_step_grid_hyps
  have _ := h k hk WV D hD
  trivial

example (h : Paper.Statements.sec_main.grid_main_p) : True := by
  obtain ⟨k, n, D, hk, hD⟩ := sec_main_grid_main_p_hyps
  have _ := h k hk (Fin n) D hD
  trivial

example (h : Paper.Statements.prop_cycle_packing.step_empty) : True := by
  obtain ⟨D, hD⟩ := prop_cycle_packing_step_empty_hyps
  have _ := h ℕ D hD
  trivial

example (h : Paper.Statements.prop_cycle_packing.step_gamma) : True := by
  obtain ⟨⟨D, hD⟩, D', Y, Θ, Ω, hdec, y, hy⟩ := prop_cycle_packing_step_gamma_hyps
  have _ := (h ℕ D).1 hD
  have _ := (h ℕ D').2 Y Θ Ω hdec y hy
  trivial

example (h : Paper.Statements.prop_cycle_packing.step_induction) : True := by
  obtain ⟨D, Y, Θ, Ω, hdec, S, hS⟩ := prop_cycle_packing_step_induction_hyps
  have _ := h ℕ D Y Θ Ω hdec S hS
  trivial

example (h : Paper.Statements.prop_cycle_packing.step_acyclic) : True := by
  obtain ⟨D, hD⟩ := prop_cycle_packing_step_acyclic_hyps
  have _ := h ℕ D hD
  trivial

example (h : Paper.Statements.prop_cycle_packing.step_root) : True := by
  obtain ⟨D, Y, Θ, Ω, r, h₁, h₂⟩ := prop_cycle_packing_step_root_hyps
  have _ := h ℕ D Y Θ Ω r h₁ h₂
  trivial

example (h : Paper.Statements.prop_cycle_packing.step_farther) : True := by
  obtain ⟨Y, r, y, z, h₁, h₂⟩ := prop_cycle_packing_step_farther_hyps
  have _ := h Y r y z h₁ h₂
  trivial

example (h : Paper.Statements.prop_cycle_packing.step_choose_y) : True := by
  obtain ⟨D, Y, Θ, Ω, S, r, h₁, h₂, h₃, h₄⟩ := prop_cycle_packing_step_choose_y_hyps
  have _ := h ℕ D Y Θ Ω S r h₁ h₂ h₃ h₄
  trivial

example (h : Paper.Statements.prop_cycle_packing.step_claim) : True := by
  obtain ⟨D, Y, Θ, Ω, S, y, h₁, h₂, h₃, h₄⟩ := prop_cycle_packing_step_claim_hyps
  have _ := h ℕ D Y Θ Ω S y h₁ h₂ h₃ h₄
  trivial

example (h : Paper.Statements.prop_cycle_packing.step_claim_decomp) : True := by
  obtain ⟨D, Y, Θ, Ω, y, h₁, h₂⟩ := prop_cycle_packing_step_claim_decomp_hyps
  have _ := h ℕ D Y Θ Ω y h₁ h₂
  trivial

example (h : Paper.Statements.prop_cycle_packing.step_claim_normal) : True := by
  obtain ⟨⟨D, Y, Θ, Ω, e, h₁, h₂⟩, D', Θ', Ω', C, h₃, h₄, h₅, h₆⟩ :=
    prop_cycle_packing_step_claim_normal_hyps
  have _ := h.1 ℕ D Y Θ Ω e h₁ h₂
  have _ := h.2 ℕ D' Θ' Ω' C h₃ h₄ h₅ h₆
  trivial

example (h : Paper.Statements.prop_cycle_packing.step_cycles_in_S') : True := by
  obtain ⟨D, S, Γ, Vy, h₁⟩ := prop_cycle_packing_step_cycles_in_S'_hyps
  have _ := h ℕ D S Γ Vy h₁
  trivial

example (h : Paper.Statements.prop_cycle_packing.step_nu_drop) : True := by
  obtain ⟨D, S, S', C₀, h₁, h₂, h₃⟩ := prop_cycle_packing_step_nu_drop_hyps
  have _ := h ℕ D S S' C₀ h₁ h₂ h₃
  trivial

example (h : Paper.Statements.prop_cycle_packing.step_IH) : True := by
  obtain ⟨D, S, S', w, h₁, h₂, h₃⟩ := prop_cycle_packing_step_IH_hyps
  have _ := h ℕ D S S' w h₁ h₂ h₃
  trivial

example (h : Paper.Statements.prop_cycle_packing.step_fvs) : True := by
  obtain ⟨D, S, Γ, Vy, F, w, h₁, h₂, h₃, h₄, h₅⟩ := prop_cycle_packing_step_fvs_hyps
  have _ := h ℕ D S Γ Vy F w h₁ h₂ h₃ h₄ h₅
  trivial

example (h : Paper.Statements.lem_butterfly_cycles) : True := by
  obtain ⟨k, ℓ, D, M, hk, hℓ, h₁, h₂⟩ := lem_butterfly_cycles_hyps
  have _ := h k ℓ hk hℓ ℕ ℕ D M h₁ h₂
  trivial

example (h : Paper.Statements.lem_butterfly_cycles.step_reduce) : True := by
  obtain ⟨k, ℓ, F, D, h₁, h₂⟩ := lem_butterfly_cycles_step_reduce_hyps
  have _ := h ℕ k ℓ F D h₁ h₂
  trivial

example (h : Paper.Statements.lem_butterfly_cycles.step_iso) : True := by
  obtain ⟨k, ℓ, G, M, h₁, h₂⟩ := lem_butterfly_cycles_step_iso_hyps
  have _ := h ℕ ℕ k ℓ G M h₁ h₂
  trivial

example (h : Paper.Statements.lem_butterfly_cycles.step_others) : True := by
  obtain ⟨F, u, v, huv, c, h₁, h₂⟩ := lem_butterfly_cycles_step_others_hyps
  have _ := h ℕ F u v huv c h₁ h₂
  trivial

example (h : Paper.Statements.lem_butterfly_cycles.step_lift_out) : True := by
  obtain ⟨F, u, v, huv, h₁, c, h₂, h₃⟩ := lem_butterfly_cycles_step_lift_out_hyps
  have _ := h ℕ F u v huv h₁ c h₂ h₃
  trivial

example (h : Paper.Statements.lem_butterfly_cycles.step_lift_in) : True := by
  obtain ⟨F, u, v, huv, h₁, c, h₂, h₃⟩ := lem_butterfly_cycles_step_lift_in_hyps
  have _ := h ℕ F u v huv h₁ c h₂ h₃
  trivial

example (h : Paper.Statements.lem_butterfly_cycles.step_undo) : True := by
  obtain ⟨k, ℓ, F, u, v, huv, h₁, h₂⟩ := lem_butterfly_cycles_step_undo_hyps
  have _ := h ℕ k ℓ F u v huv h₁ h₂
  trivial

example (h : Paper.Statements.lem_butterfly_cycles.step_iterate) : True := by
  obtain ⟨k, ℓ, F, G, h₁, h₂⟩ := lem_butterfly_cycles_step_iterate_hyps
  have _ := h ℕ k ℓ F G h₁ h₂
  trivial

example (h : Paper.Statements.cor_younger) : True := by
  obtain ⟨k, D, hk, hD⟩ := cor_younger_hyps
  have _ := h.1 k hk ℕ D hD
  trivial

example (h : Paper.Statements.cor_younger.i) : True := by
  obtain ⟨k, D, hk, hD⟩ := cor_younger_i_hyps
  have _ := h k hk ℕ D hD
  trivial

example (h : Paper.Statements.cor_younger.step_acyclic) : True := by
  obtain ⟨⟨k, D, hk, hD⟩, D', hD'⟩ := cor_younger_step_acyclic_hyps
  have _ := h.1 k hk ℕ D hD
  have _ := h.2 ℕ D' hD'
  trivial

example (h : Paper.Statements.cor_younger.step_k_ge_2) : True := by
  obtain ⟨k, D, hk, h₁, h₂⟩ := cor_younger_step_k_ge_2_hyps
  have _ := h k hk ℕ D h₁ h₂
  trivial

example (h : Paper.Statements.cor_younger.step_no_grid) : True := by
  obtain ⟨k, D, hk, h₁⟩ := cor_younger_step_no_grid_hyps
  have _ := h k hk ℕ D h₁
  trivial

example (h : Paper.Statements.cor_younger.step_dtw_lt) : True := by
  obtain ⟨k, D, hk, h₁⟩ := cor_younger_step_dtw_lt_hyps
  have _ := h k hk ℕ D h₁
  trivial

example (h : Paper.Statements.cor_younger.step_bound) : True := by
  obtain ⟨k, D, hk, h₁, h₂⟩ := cor_younger_step_bound_hyps
  have _ := h k hk (Fin 2) D h₁ h₂
  trivial

example (h : Paper.Statements.cor_younger.step_grid_cycles) : True := by
  obtain ⟨k, hk⟩ := cor_younger_step_grid_cycles_hyps
  have _ := h k hk
  trivial

example (h : Paper.Statements.cor_younger.step_nu_le) : True := by
  obtain ⟨k, D, hk, h₁⟩ := cor_younger_step_nu_le_hyps
  have _ := h k hk ℕ D h₁
  trivial

example (h : Paper.Statements.sec_main_younger.nu_le_tau.step_meets) : True := by
  obtain ⟨D, X, C, c, h₁, h₂, h₃⟩ := sec_main_younger_nu_le_tau_step_meets_hyps
  have _ := h ℕ D X C h₁ h₂ c h₃
  trivial

example (h : Paper.Statements.sec_main_patterns.hits_iff) : True := by
  obtain ⟨H, D, X, hX⟩ := sec_main_patterns_hits_iff_hyps
  have _ := h ℕ H ℕ D X hX
  trivial

example (h : Paper.Statements.sec_main_patterns.ep_polynomial) : True := by
  obtain ⟨H, s, h₁, h₂, h₃⟩ := sec_main_patterns_ep_polynomial_hyps
  have _ := h ℕ H s h₁ h₂ h₃
  trivial

example (h : Paper.Statements.prop_akkw) : True := by
  obtain ⟨H, k, w, D, h₁, hk, hD⟩ := prop_akkw_hyps
  have _ := h (Fin 2) H h₁ k w hk (Fin 2) D hD
  trivial

example (h : Paper.Statements.sec_main_patterns.decomp_compat) : True := by
  obtain ⟨⟨D₁, Y₁, Θ₁, Ω₁, h₁⟩, ⟨D₂, h₂⟩, ⟨D₃, Y₃, Θ₃, Ω₃, h₃⟩, D₄, h₄⟩ :=
    sec_main_patterns_decomp_compat_hyps
  have _ := h.1 ℕ D₁ Y₁ Θ₁ Ω₁ h₁
  have _ := h.2.1 ℕ D₂ h₂
  have _ := h.2.2.1 ℕ D₃ Y₃ Θ₃ Ω₃ h₃
  have _ := h.2.2.2 ℕ D₄ h₄
  trivial

example (h : Paper.Statements.cor_strong_pattern) : True := by
  obtain ⟨⟨H, s, h₁, h₂, h₃, k, hk⟩, s', hs'⟩ := cor_strong_pattern_hyps
  have _ := h.1 ℕ H s h₁ h₂ h₃ k hk ℕ pointD
  have _ := h.2 s' hs'
  trivial

example (h : Paper.Statements.cor_strong_pattern.step_grid) : True := by
  obtain ⟨s, k, n, D, hs, hk, hD⟩ := cor_strong_pattern_step_grid_hyps
  have _ := h s k hs hk (Fin n) D hD
  trivial

example (h : Paper.Statements.cor_strong_pattern.step_small_dtw) : True := by
  obtain ⟨s, k, D, hs, hk, hD⟩ := cor_strong_pattern_step_small_dtw_hyps
  have _ := h s k hs hk ℕ D hD
  trivial

example (h : Paper.Statements.cor_strong_pattern.step_akkw) : True := by
  obtain ⟨H, s, k, D, h₁, hs, hk, hD⟩ := cor_strong_pattern_step_akkw_hyps
  have _ := h (Fin 2) H s h₁ hs k hk (Fin 2) D hD
  trivial

example (h : Paper.Statements.cor_strong_pattern.step_degree) : True := by
  obtain ⟨s, hs⟩ := cor_strong_pattern_step_degree_hyps
  have _ := h s hs
  trivial

example (h : Paper.Statements.cor_strong_pattern.step_blocks_degrees) : True := by
  obtain ⟨s, k, v, hs, hk, hv, h₁⟩ := cor_strong_pattern_step_blocks_degrees_hyps
  have _ := h s k hs hk v hv h₁
  trivial

example (h : Paper.Statements.cor_strong_pattern.step_blocks) : True := by
  obtain ⟨s, k, hs, hk⟩ := cor_strong_pattern_step_blocks_hyps
  have _ := h s k hs hk
  trivial

example (h : Paper.Statements.cor_strong_pattern.step_models) : True := by
  obtain ⟨H, s, k, hs, hk, h₁⟩ := cor_strong_pattern_step_models_hyps
  have _ := h ℕ H s k hs hk h₁
  trivial

example (h : Paper.Statements.cor_strong_pattern.step_preimages) : True := by
  obtain ⟨D, M, k, Ms, h₁, h₂, h₃⟩ := cor_strong_pattern_step_preimages_hyps
  have _ := h ℕ ℕ D M k Ms h₁ h₂ h₃
  trivial

example (h : Paper.Statements.cor_strong_pattern.step_lift) : True := by
  obtain ⟨H, D, M, k, h₁, h₂⟩ := cor_strong_pattern_step_lift_hyps
  have _ := h ℕ H ℕ ℕ D M k h₁ h₂
  trivial

example (h : Paper.Cited.Johnson2001_3_1) : True := by
  obtain ⟨D, w, R, X, W, h₁, h₂⟩ := Johnson2001_3_1_hyps
  have _ := h (Fin 2) D w h₁ R X W h₂
  trivial

example (h : Paper.Cited.CLMS22_thm_2_19) : True := by
  obtain ⟨D, hD⟩ := CLMS22_thm_2_19_hyps
  have _ := h ℕ D hD 1
  trivial

example (h : Paper.Cited.Johnson2001_4_8) : True := by
  obtain ⟨k, w, D, R, X, W, s, t, M, h₁, h₂, h₃, h₄⟩ := Johnson2001_4_8_hyps
  obtain ⟨ans, hans⟩ := h k w ℕ
  have _ := hans D R X W s t M h₁ h₂ h₃ h₄
  trivial

example (h : Paper.Cited.AKKW16_lem_4_2) : True := by
  obtain ⟨H, w, G, hH, R, X, W, h₁, h₂⟩ := AKKW16_lem_4_2_hyps
  obtain ⟨f, hf⟩ := h (Fin 2) H hH w
  have _ := hf 1 (Fin 2) G ⟨R, X, W, h₁, h₂⟩
  trivial

example (h : Paper.Cited.AKKW16_lem_4_2_bound) : True := by
  obtain ⟨H, w, G, hH, R, X, W, h₁, h₂⟩ := AKKW16_lem_4_2_bound_hyps
  have _ := h (Fin 2) H hH w 1 (Fin 2) G ⟨R, X, W, h₁, h₂⟩
  trivial

end Fit

/-! ### Evaluations of the definitions of Section 14 on small inputs

Computations with the definitions of `Paper.Defs.Main` used in Section 14 (nothing here is a claim of
the paper; the figure `fig:strong-pattern-blocks` is the claim `fig_strong_pattern_blocks` and is not
repeated). -/

section Eval

/-- The directed cycle of length two (`twoCycle`) is a cycle; it contains one cycle and not two
disjoint cycles. -/
theorem eval_twoCycle :
    IsCycle twoCycle [0, 1] ∧ HasCyclePacking twoCycle 1 ∧ ¬ HasCyclePacking twoCycle 2 := by
  have h : IsCycle twoCycle [0, 1] := ⟨by decide, by unfold IsPath IsWalk; decide, 1, 0, rfl, rfl, by decide⟩
  exact ⟨h, hasCyclePacking_one h, not_hasCyclePacking_of_lt (by decide)⟩

/-- The directed triangle contains a cycle of length at least `3`, and none of length at least `4`
(the length of a cycle is its number of vertices). -/
theorem eval_hasLongCyclePacking_triangle :
    HasLongCyclePacking (cycleD 3) 1 3 ∧ ¬ HasLongCyclePacking (cycleD 3) 1 4 := by
  refine ⟨hasLongCyclePacking_one (isCycle_cycleD (by norm_num)) (by simp), fun ⟨C, hC, hc, hl⟩ => ?_⟩
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hc
  have h1 := hl c (Finset.mem_singleton_self c)
  have h2 := IsPath.length_le (hC.1 c (Finset.mem_singleton_self c)).2.1
  simp only [cycleD_verts, Finset.card_range] at h2
  omega

/-- `n ↦ n²` is a polynomial of degree `2` in the sense of `IsPolynomialOfDegree`. -/
theorem eval_isPolynomialOfDegree : IsPolynomialOfDegree (fun n => n * n) 0 2 :=
  ⟨X ^ 2, by simp, fun k _ => by simp [sq]⟩

/-- The arcs contracted in the proof of `cor:strong-pattern` (`blockContractionArcs`): none for
`k = 1`; for `s = k = 2`, sixteen arcs (four on each of the four cycles), the first five being
`v_{1,8}v_{1,1}`, `v_{1,7}v_{1,8}`, `v_{1,6}v_{1,7}`, `v_{1,5}v_{1,6}`, `v_{2,8}v_{2,1}`; for `s = 3`,
`k = 2`, thirty-six arcs (six on each of the six cycles). -/
theorem eval_blockContractionArcs :
    blockContractionArcs 2 1 = [] ∧ (blockContractionArcs 2 2).length = 16 ∧
    (blockContractionArcs 2 2).take 5 =
      [((1, 8), (1, 1)), ((1, 7), (1, 8)), ((1, 6), (1, 7)), ((1, 5), (1, 6)), ((2, 8), (2, 1))] ∧
    (blockContractionArcs 3 2).length = 36 := by decide

/-- The map `blockIsoMap 2`: `v_{1,2} ↦ v_{1,2}` and `v_{2,5} ↦ v_{2,1}` in the first copy of `G_2`,
`v_{3,4} ↦ v_{1,4}` and `v_{4,5} ↦ v_{2,1}` in the second. -/
theorem eval_blockIsoMap :
    blockIsoMap 2 (1, 2) = (1, (1, 2)) ∧ blockIsoMap 2 (2, 5) = (1, (2, 1)) ∧
    blockIsoMap 2 (3, 4) = (2, (1, 4)) ∧ blockIsoMap 2 (4, 5) = (2, (2, 1)) := by decide

/-- Two disjoint copies of `G_2` have `16` vertices and `24` arcs. -/
theorem eval_disjCopies : (disjCopies 2 (cylGrid 2)).verts.card = 16 ∧
    (disjCopies 2 (cylGrid 2)).arcs.card = 24 := by decide

/-- The deletions of the proof of `cor:strong-pattern` (`blockSubgraph`): for `k = 1` nothing is
deleted; for `s = k = 2`, `40` of the `56` arcs of `G_4` remain (the `32` cycle arcs and `8` path
arcs); for `s = 3`, `k = 2`, `96` of the `132` arcs of `G_6` remain (`72` cycle arcs, `24` path
arcs). -/
theorem eval_blockSubgraph_one : (blockSubgraph 2 1).arcs = (cylGrid 2).arcs := by decide

set_option maxRecDepth 100000 in
theorem eval_blockSubgraph_two : (blockSubgraph 2 2).arcs.card = 40 := by decide

set_option maxRecDepth 100000 in
theorem eval_blockSubgraph_three : (blockSubgraph 3 2).arcs.card = 96 := by decide

/-- No digraph has a haven of order `|V(D)| + 1`: `β(V(D))` would be a strong component of the
digraph without vertices. -/
theorem eval_not_hasHaven_card_succ {V : Type} [DecidableEq V] (D : Digraph V) :
    ¬ HasHaven D (D.verts.card + 1) := by
  rintro ⟨β, h₁, -⟩
  obtain ⟨v, hv⟩ := (h₁ D.verts subset_rfl (by omega)).2.1.1
  simp at hv

/-- The bidirected complete digraph on three vertices has a haven of order `3`, and none of order
`4`. -/
theorem eval_haven_completeD_three : HasHaven (completeD 3) 3 ∧ ¬ HasHaven (completeD 3) 4 :=
  ⟨hasHaven_completeD le_rfl, by simpa using eval_not_hasHaven_card_succ (completeD 3)⟩

/-- The variant of line 10198 in which `β(Z)` may be empty when `D - Z` has no vertex
(`IsHavenEmptyAllowed`): the single vertex has such a "haven" of order `2`, but no haven of order
`2`. -/
theorem eval_havenEmptyAllowed_pointD :
    IsHavenEmptyAllowed pointD 2 (fun Z => if Z = ∅ then {0} else ∅) ∧ ¬ HasHaven pointD 2 := by
  refine ⟨⟨fun Z hZ _ => ?_, fun Z Z' hZ hZ' _ => ?_⟩, eval_not_hasHaven_card_succ pointD⟩
  · rcases Finset.subset_singleton_iff.1 hZ with rfl | rfl
    · left
      simp only [ite_true, Digraph.deleteVerts_empty]
      exact isStrongComponent_of_verts_eq_singleton rfl
    · right
      simp
  · rcases Finset.subset_singleton_iff.1 hZ with rfl | rfl
    · rw [Finset.subset_empty.1 hZ']
    · simp

end Eval

end Paper.Checks
