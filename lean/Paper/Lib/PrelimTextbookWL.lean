import Paper.Defs.Prelim
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-!
# Helpers for the proofs of Section 3.2 (textbook facts)

General facts about inversions of permutations of `Fin n` under right multiplication by an adjacent
transposition, and an elementary fact about real affine functions.
-/

namespace Paper.Lib.PrelimTextbookWL

open Paper.Defs

/-- The set of inversions of `π`, whose cardinality is `inversions π`. -/
def invSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ π p.2 < π p.1)

theorem inversions_eq_card {n : ℕ} (π : Equiv.Perm (Fin n)) : inversions π = (invSet π).card := rfl

theorem mem_invSet {n : ℕ} {π : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ invSet π ↔ p.1 < p.2 ∧ π p.2 < π p.1 := by
  simp [invSet]

/-- An adjacent transposition `swap i j` (`j = i + 1`) preserves the order of every pair `a < b`
other than `(i, j)`. -/
theorem swap_lt_swap {n : ℕ} {i j a b : Fin n} (hij : (j : ℕ) = i + 1) (hab : a < b)
    (hne : (a, b) ≠ (i, j)) : Equiv.swap i j a < Equiv.swap i j b := by
  have hab' : (a : ℕ) < b := hab
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  rw [Fin.lt_def]
  have hne' : ¬ ((a : ℕ) = i ∧ (b : ℕ) = j) := by
    rintro ⟨h1, h2⟩
    exact hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> simp only [Fin.ext_iff] at * <;> omega

/-- The effect of right multiplication by an adjacent transposition on the inversion count, away
from the pair `(i, j)`. -/
theorem card_invSet_erase_mul_swap {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : (j : ℕ) = i + 1) :
    ((invSet (π * Equiv.swap i j)).erase (i, j)).card = ((invSet π).erase (i, j)).card := by
  set s := Equiv.swap i j with hs
  have hss : ∀ x, s (s x) = x := fun x => Equiv.swap_apply_self i j x
  have hij' : i < j := by rw [Fin.lt_def]; omega
  let f : Fin n × Fin n → Fin n × Fin n := fun p => (s p.1, s p.2)
  -- `f (a, b) ≠ (i, j)` for `a < b`
  have hf_ne : ∀ a b : Fin n, a < b → (s a, s b) ≠ (i, j) := by
    intro a b hab h
    have ha : s a = i := (Prod.mk.inj h).1
    have hb : s b = j := (Prod.mk.inj h).2
    have ha' : a = j := by rw [← hss a, ha, hs, Equiv.swap_apply_left]
    have hb' : b = i := by rw [← hss b, hb, hs, Equiv.swap_apply_right]
    rw [ha', hb'] at hab
    exact absurd (lt_trans hab hij') (lt_irrefl _)
  refine Finset.card_nbij' f f ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff,
      mem_invSet] at hp ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    refine ⟨⟨swap_lt_swap hij h1 h3, ?_⟩, hf_ne _ _ h1⟩
    simpa [f, Equiv.Perm.mul_apply] using h2
  · intro p hp
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff,
      mem_invSet] at hp ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    refine ⟨⟨swap_lt_swap hij h1 h3, ?_⟩, hf_ne _ _ h1⟩
    simp only [f, Equiv.Perm.mul_apply, hss]
    exact h2
  · intro p _
    simp [f, hss]
  · intro p _
    simp [f, hss]

/-- Right multiplication by an adjacent transposition `swap i j` with `π j < π i` removes exactly one
inversion. -/
theorem inversions_mul_swap_of_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : (j : ℕ) = i + 1) (hlt : π j < π i) :
    inversions (π * Equiv.swap i j) + 1 = inversions π := by
  have hij' : i < j := by rw [Fin.lt_def]; omega
  have hmem : (i, j) ∈ invSet π := mem_invSet.2 ⟨hij', hlt⟩
  have hnmem : (i, j) ∉ invSet (π * Equiv.swap i j) := by
    rw [mem_invSet]
    rintro ⟨-, h⟩
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h
    exact lt_asymm h hlt
  rw [inversions_eq_card, inversions_eq_card, ← Finset.card_erase_add_one hmem,
    ← card_invSet_erase_mul_swap π hij, Finset.erase_eq_of_notMem hnmem]

/-- Right multiplication by an adjacent transposition `swap i j` with `π i < π j` adds exactly one
inversion. -/
theorem inversions_mul_swap_of_gt {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : (j : ℕ) = i + 1) (hlt : π i < π j) :
    inversions (π * Equiv.swap i j) = inversions π + 1 := by
  have h := inversions_mul_swap_of_lt (π * Equiv.swap i j) hij (by
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; exact hlt)
  rw [mul_assoc, Equiv.swap_mul_self, mul_one] at h
  exact h.symm

/-- Right multiplication by an adjacent transposition changes the inversion count by at most one. -/
theorem inversions_mul_swap_le {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : (j : ℕ) = i + 1) : inversions (π * Equiv.swap i j) ≤ inversions π + 1 := by
  have hne : π i ≠ π j := fun h => by
    have := π.injective h
    rw [Fin.ext_iff] at this
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact (inversions_mul_swap_of_gt π hij h).le
  · have := inversions_mul_swap_of_lt π hij h
    omega

/-- A permutation without inversions is strictly monotone. -/
theorem strictMono_of_inversions_eq_zero {n : ℕ} (π : Equiv.Perm (Fin n)) (h : inversions π = 0) :
    StrictMono π := by
  intro a b hab
  rw [inversions_eq_card, Finset.card_eq_zero] at h
  rcases lt_trichotomy (π a) (π b) with h1 | h1 | h1
  · exact h1
  · exact absurd (π.injective h1) (ne_of_lt hab)
  · have : (a, b) ∈ invSet π := mem_invSet.2 ⟨hab, h1⟩
    rw [h] at this
    exact absurd this (Finset.notMem_empty _)

/-- A strictly monotone permutation of `Fin n` is the identity. -/
theorem eq_one_of_strictMono {n : ℕ} (π : Equiv.Perm (Fin n)) (h : StrictMono π) : π = 1 := by
  ext x
  exact Fin.coe_orderIso_apply (StrictMono.orderIsoOfSurjective π h π.surjective) x

/-- The identity has no inversions. -/
theorem inversions_one (n : ℕ) : inversions (1 : Equiv.Perm (Fin n)) = 0 := by
  rw [inversions_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_invSet] at hp
  exact lt_asymm hp.1 hp.2

/-- A permutation of `Fin n` with an inversion has a descent `π (i+1) < π i`. -/
theorem exists_descent {n : ℕ} (π : Equiv.Perm (Fin n)) (h : inversions π ≠ 0) :
    ∃ i j : Fin n, (j : ℕ) = i + 1 ∧ π j < π i := by
  by_contra hcon
  push Not at hcon
  apply h
  rcases n with _ | n
  · rw [inversions_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p; exact p.1.elim0
  · have hmono : StrictMono π := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      have h1 := hcon i.castSucc i.succ (by simp)
      have hne : π i.castSucc ≠ π i.succ := fun he => by
        have := π.injective he
        rw [Fin.ext_iff] at this
        simp at this
      exact lt_of_le_of_ne h1 hne
    rw [inversions_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_invSet] at hp
    exact lt_asymm (hmono hp.1) hp.2

/-- The number of pairs `a < b` in `Fin n` is at most `n (n - 1) / 2`. -/
theorem card_lt_pairs_le (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card ≤ n * (n - 1) / 2 := by
  classical
  rw [← Nat.choose_two_right]
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
    (t := Finset.powersetCard 2 (Finset.univ : Finset (Fin n))) (fun p => ({p.1, p.2} : Finset (Fin n)))
    ?_ ?_
  · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h
    exact h
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    exact Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hp)⟩)
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    have hpq' : ({p.1, p.2} : Finset (Fin n)) = {q.1, q.2} := hpq
    have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := by rw [← hpq']; simp
    have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := by rw [← hpq']; simp
    have h3 : q.1 ∈ ({p.1, p.2} : Finset (Fin n)) := by rw [hpq']; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2 h3
    rw [Fin.lt_def] at hp hq
    apply Prod.ext <;> rw [Fin.ext_iff] <;> omega

open Matrix in
/-- A real affine function `x ↦ v ⬝ᵥ x + K` on `ℝⁿ` that is bounded below has `v = 0`. -/
theorem lin_bdd_below_eq_zero {n : ℕ} (v : Fin n → ℝ) (K a : ℝ) (h : ∀ x, a ≤ v ⬝ᵥ x + K) :
    v = 0 := by
  by_contra hv
  have hpos : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i)))
      (Ne.symm ((dotProduct_self_eq_zero (v := v)).not.2 hv))
  have := h (-((K - a + 1) / (v ⬝ᵥ v)) • v)
  rw [dotProduct_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hpos.ne'] at this
  linarith

end Paper.Lib.PrelimTextbookWL
