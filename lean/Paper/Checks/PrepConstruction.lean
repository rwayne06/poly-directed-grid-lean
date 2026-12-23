import Paper.Checks.Prep

/-!
# Partial checks for Sections 8.1, 8.2 and 8.4: the construction of segments, back-linkages, light blocks and ears

The standing assumptions of Sections 8.1-8.4 (`IsPrepStanding`) cannot be witnessed explicitly (see
`Paper.Checks.Prep`). This file checks the rest of the construction of Section 8.1 for satisfiability: in the
instance of `Paper.Checks.prep_standing_without_goodpath` (the complete digraph on `P = 0, 1, …, N-1`,
`A = V(P)`, `N = N_p(2,1,1,1) + 1`), which satisfies every standing assumption except "no good path", it
constructs choices `d` with `IsPrepData D I d`: the back-linkage of the segment `W_i` consists of the `2F`
arcs from the `k`-th vertex of `X_{i,K₁+1}` back to the `k`-th vertex of `X_{i,0}` (it is `𝓠*_i`-minimal,
since the start of a deleted arc has no other out-arc in `D(𝓛_i ∪ 𝓠*_i)`), every light block is
`X_{i,1}`, the chosen segments are `W_0, …, W_{r-1}`, and the ears of `W_t` are `F` of the arcs of its
back-linkage. The graph `Ξ` then has no edge (ears of distinct segments are disjoint).

Only the sizes are symbolic: the parameters `Σ`, `F`, `K₁`, `n_g`, `r` are never evaluated; the proofs
use only their defining relations and `γ₀, γ₁ ≥ 1` (`densGamma_ge_one`).

The partial witnesses below cover the statements of Sections 8.1 (`sec:prep-ears`), 8.2 (`sec:prep-conn`)
and 8.4 (`sec:prep-closed`). Since `Ξ` has no edge in this instance, it has no `q₀`-connected subgraph, and
the open setting of Section 8.3 (`sec:prep-open`) cannot hold in it (`lem_prep_conn_step_1_partial`); the
statements of Section 8.3 are witnessed, except for the same clause, in `Paper.Checks.PrepOpen`, on an
enlarged instance in which the back-linkages of four segments are rerouted so that their ears meet.
-/

namespace Paper.Checks

open Paper.Defs

namespace AnchorPrep

/-! ### Parameters -/

/-- `γ(w,L,δ) = 32K/ν = 32 a K² ≥ 1` for `w, L ≥ 1` and every `δ` (`a ≥ 2^{11} w L ≥ 1`). -/
theorem densGamma_ge_one {w L : ℕ} (hw : 1 ≤ w) (hL : 1 ≤ L) (δ : ℝ) : 1 ≤ densGamma w L δ := by
  have h1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have h2 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have ha : 1 ≤ densA w L δ := by
    unfold densA
    refine le_trans ?_ (le_max_right _ _)
    have : (1 : ℝ) ≤ (w : ℝ) * L := by nlinarith
    nlinarith
  have hK : 1 ≤ densK w L δ := by
    unfold densK
    have : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
    have : (1 : ℝ) ≤ (2 : ℝ) ^ 9 * (L : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hpos : 0 < densA w L δ := by linarith
  have hKpos : 0 < densK w L δ := by linarith
  unfold densGamma densNu densEps
  rw [show 32 * densK w L δ / (1 / densA w L δ / densK w L δ) =
      32 * densK w L δ * densK w L δ * densA w L δ by field_simp]
  have hKK : 1 ≤ densK w L δ * densK w L δ := by nlinarith
  have hKKa : 1 ≤ densK w L δ * densK w L δ * densA w L δ := by nlinarith
  linarith

theorem prepGamma0_pos {n w ℓ : ℕ} (hw : 1 ≤ w) : 1 ≤ prepGamma0 n w ℓ :=
  Nat.le_floor (by rw [Nat.cast_one]; exact densGamma_ge_one (by omega) (by omega) _)

theorem prepGamma1_pos {n g w ℓ : ℕ} (hw : 1 ≤ w) : 1 ≤ prepGamma1 n g w ℓ :=
  Nat.le_floor (by rw [Nat.cast_one]; exact densGamma_ge_one (by omega) (by omega) _)

theorem prepF_pos {n g w ℓ : ℕ} (hw : 1 ≤ w) : 1 ≤ prepF n g w ℓ := by
  unfold prepF
  have := prepGamma1_pos (n := n) (g := g) (ℓ := ℓ) hw
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by positivity))

theorem prepK1_pos {n g w ℓ : ℕ} (hw : 1 ≤ w) : 1 ≤ prepK1 n g w ℓ := by
  unfold prepK1
  have := prepGamma1_pos (n := n) (g := g) (ℓ := ℓ) hw
  have := prepF_pos (n := n) (g := g) (ℓ := ℓ) hw
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) (by omega)) (by omega))

theorem prepNI_pos {n g w ℓ : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) : 1 ≤ prepNI n g w ℓ := by
  unfold prepNI
  have := prepGamma0_pos (n := n) (ℓ := ℓ) hw
  have hm : 1 ≤ prepM n g w ℓ := by
    unfold prepM
    exact le_trans (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (by omega))
      (pow_ne_zero _ (by omega)))) (le_max_right _ _)
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num)
    (by omega)) (by omega)) (by omega))

theorem prepR_pos {n g w ℓ : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) : 1 ≤ prepR n g w ℓ := by
  unfold prepR prepQ0
  have := prepNI_pos (g := g) (ℓ := ℓ) hn hw
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) (by omega)) (by omega))

/-! ### Lists along `P = 0, 1, …, N-1` -/

theorem idxOf_range' (s t n : ℕ) (ht : t < n) : (List.range' s n).idxOf (s + t) = t := by
  induction n generalizing s t with
  | zero => omega
  | succ n ih =>
    rw [List.range'_succ]
    rcases t with _ | t
    · simp
    · rw [List.idxOf_cons_ne _ (by omega), show s + (t + 1) = (s + 1) + t by omega, ih _ _ (by omega)]

theorem idxOf_range (N k : ℕ) (hk : k < N) : (List.range N).idxOf k = k := by
  rw [List.range_eq_range']
  simpa using idxOf_range' 0 k N hk

theorem aAlong_range (N : ℕ) : aAlong (List.range N) (Finset.range N) = List.range N := by
  unfold aAlong
  rw [List.filter_eq_self]
  intro a ha
  simpa using ha

theorem subpath_range {N k k' : ℕ} (hkk : k ≤ k') (hk' : k' < N) :
    subpath (List.range N) k k' = List.range' k (k' + 1 - k) := by
  unfold subpath
  rw [idxOf_range N k (by omega), idxOf_range N k' hk', List.range_eq_range', List.drop_range',
    List.take_range'_of_length_ge (by omega)]
  simp

theorem spanA_range {N k k' : ℕ} (hkk : k ≤ k') (hk' : k' < N) :
    spanA (List.range N) (Finset.range N) k k' = List.range' k (k' + 1 - k) := by
  unfold spanA
  rw [aAlong_range, List.getElem?_range (by omega), List.getElem?_range hk']
  exact subpath_range hkk hk'

/-! ### Segments and blocks in the instance -/

section Construction

variable (I : PrepInput ℕ) (N : ℕ)

/-- The instance: `P = 0, …, N-1`, `A = V(P)`, with `N_p ≤ N` and `F, K₁ ≥ 1`. -/
structure RangeInput : Prop where
  hP : I.P = List.range N
  hA : I.A = Finset.range N
  hN : I.Np < N
  hF : 1 ≤ I.F
  hK : 1 ≤ I.K1

variable {I N}

theorem RangeInput.sigma_eq (_h : RangeInput I N) : I.Sigma = 2 * I.F * (I.K1 + 2) := rfl

theorem RangeInput.np_eq (_h : RangeInput I N) : I.Np = I.ng * I.Sigma := rfl

/-- The group `i < n_g` ends before `N`. -/
theorem RangeInput.group_lt (h : RangeInput I N) {i : ℕ} (hi : i < I.ng) :
    i * I.Sigma + I.Sigma ≤ N := by
  have h1 : (i + 1) * I.Sigma ≤ I.ng * I.Sigma := Nat.mul_le_mul_right _ hi
  have h2 := h.hN
  rw [h.np_eq] at h2
  rw [add_one_mul] at h1
  omega

theorem RangeInput.sigma_pos (h : RangeInput I N) : 4 * I.F + 2 * I.F * I.K1 = I.Sigma := by
  rw [h.sigma_eq]; ring

theorem RangeInput.seg_eq (h : RangeInput I N) {i : ℕ} (hi : i < I.ng) :
    I.seg i = List.range' (i * I.Sigma) I.Sigma := by
  have hg := h.group_lt hi
  have hs := h.sigma_pos
  have hF := h.hF
  unfold PrepInput.seg
  rw [h.hP, h.hA, add_one_mul]
  generalize i * I.Sigma = a at hg ⊢
  rw [spanA_range (by omega) (by omega)]
  congr 1; omega

theorem RangeInput.block_eq (h : RangeInput I N) {i j : ℕ} (hi : i < I.ng) (hj : j ≤ I.K1 + 1) :
    I.block i j = List.range' (i * I.Sigma + j * (2 * I.F)) (2 * I.F) := by
  have hg := h.group_lt hi
  have hs := h.sigma_eq
  have hF := h.hF
  have hjF : (j + 1) * (2 * I.F) ≤ 2 * I.F * (I.K1 + 2) := by
    rw [mul_comm (2 * I.F)]; exact Nat.mul_le_mul_right _ (by omega)
  unfold PrepInput.block
  rw [h.hP, h.hA, add_one_mul]
  rw [add_one_mul] at hjF
  generalize i * I.Sigma = a at hg ⊢
  generalize j * (2 * I.F) = b at hjF ⊢
  rw [spanA_range (by omega) (by omega)]
  congr 1; omega

end Construction

/-! ### The back-linkages -/

section BackLinkage

variable {I : PrepInput ℕ} {N : ℕ}

/-- Linear facts about the parameters: `b = (K₁+1)·2F` is the offset of the last block, `b + 2F = Σ`,
`b ≥ 4F`, `F ≥ 1`. -/
theorem RangeInput.offsets (h : RangeInput I N) :
    (I.K1 + 1) * (2 * I.F) + 2 * I.F = I.Sigma ∧ 4 * I.F ≤ (I.K1 + 1) * (2 * I.F) ∧ 1 ≤ I.F := by
  have hs := h.sigma_pos
  have hK := h.hK
  have h1 : 2 * I.F ≤ 2 * I.F * I.K1 := Nat.le_mul_of_pos_right _ hK
  refine ⟨?_, ?_, h.hF⟩
  · rw [← hs]; ring
  · have : (I.K1 + 1) * (2 * I.F) = 2 * I.F * I.K1 + 2 * I.F := by ring
    omega

/-- Two groups `i ≠ i'` occupy disjoint intervals of positions. -/
theorem RangeInput.group_disjoint (_h : RangeInput I N) {i i' x : ℕ} (hii : i ≠ i')
    (hx : i * I.Sigma ≤ x ∧ x < i * I.Sigma + I.Sigma) :
    ¬ (i' * I.Sigma ≤ x ∧ x < i' * I.Sigma + I.Sigma) := by
  rcases Nat.lt_or_gt_of_ne hii with hlt | hgt
  · have : (i + 1) * I.Sigma ≤ i' * I.Sigma := Nat.mul_le_mul_right _ hlt
    rw [add_one_mul] at this; omega
  · have : (i' + 1) * I.Sigma ≤ i * I.Sigma := Nat.mul_le_mul_right _ hgt
    rw [add_one_mul] at this; omega

variable (I) in
/-- The back-linkage of `W_i`: the `2F` arcs from the `k`-th vertex of `X_{i,K₁+1}` to the `k`-th vertex
of `X_{i,0}`. -/
noncomputable def backL (i : ℕ) : Finset (List ℕ) :=
  (Finset.range (2 * I.F)).image
    (fun k => [i * I.Sigma + (I.K1 + 1) * (2 * I.F) + k, i * I.Sigma + k])

theorem starts_pairs {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → ℕ) :
    starts (s.image fun k => [f k, g k]) = s.image f := by
  ext v; simp [Paper.Lib.mem_starts, StartsAt]

theorem ends_pairs {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → ℕ) :
    ends (s.image fun k => [f k, g k]) = s.image g := by
  ext v; simp [Paper.Lib.mem_ends, EndsAt]

theorem RangeInput.backL_linkage (h : RangeInput I N) {i : ℕ} (hi : i < I.ng) :
    IsLinkage (completeOn (Finset.range N)) (backL I i) ∧ (backL I i).card = 2 * I.F := by
  have hg := h.group_lt hi
  obtain ⟨h1, h2, h3⟩ := h.offsets
  unfold backL
  generalize i * I.Sigma = a at hg ⊢
  generalize (I.K1 + 1) * (2 * I.F) = b at h1 h2 ⊢
  have := pairLinkage (D := completeOn (Finset.range N)) (Finset.range (2 * I.F))
    (fun k => a + b + k) (fun k => a + k)
    (fun x _ y _ hxy => by simp only at hxy; omega) (fun x _ y _ hxy => by simp only at hxy; omega)
    (fun x hx y hy => by simp only [Finset.mem_range] at hx hy; omega)
    (fun x hx => by simp only [Finset.mem_range] at hx; simp only [mem_completeOn_arcs,
      Finset.mem_range]; omega)
  exact ⟨this.1, this.2.trans (Finset.card_range _)⟩

/-- No path of `𝓠*_i` contains a vertex of the last block `X_{i,K₁+1}`. -/
theorem RangeInput.not_mem_Qstar (h : RangeInput I N) {i : ℕ} (hi : i < I.ng) (x : ℕ)
    (hx : i * I.Sigma + (I.K1 + 1) * (2 * I.F) ≤ x ∧ x < i * I.Sigma + I.Sigma) :
    ∀ Q ∈ I.Qstar i, x ∉ Q := by
  intro Q hQ hxQ
  unfold PrepInput.Qstar at hQ
  rcases Finset.mem_union.1 hQ with hQ | hQ
  · obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨hne, hi'⟩ := Finset.mem_erase.1 hi'
    rw [h.seg_eq (Finset.mem_range.1 hi'), List.mem_range'_1] at hxQ
    exact h.group_disjoint (x := x) (Ne.symm hne) (by omega) (by omega)
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.1 hj
    rw [h.block_eq hi (by omega), List.mem_range'_1] at hxQ
    have : (j + 1) * (2 * I.F) ≤ (I.K1 + 1) * (2 * I.F) := Nat.mul_le_mul_right _ (by omega)
    rw [add_one_mul] at this
    omega

theorem RangeInput.backL_isBackLinkage (h : RangeInput I N) {i : ℕ} (hi : i < I.ng) :
    IsBackLinkage (completeOn (Finset.range N)) I i (backL I i) := by
  classical
  have hg := h.group_lt hi
  obtain ⟨h1, h2, h3⟩ := h.offsets
  obtain ⟨hL, hc⟩ := h.backL_linkage hi
  have hQ := h.not_mem_Qstar hi
  have hbK := h.block_eq hi (j := I.K1 + 1) le_rfl
  have hb0 := h.block_eq hi (j := 0) (by omega)
  have hA := h.hA
  unfold backL at hL hc ⊢
  unfold IsBackLinkage
  rw [hbK, hb0, hA]
  clear hbK hb0 hA
  generalize i * I.Sigma = a at hg hQ hL hc ⊢
  generalize hb : (I.K1 + 1) * (2 * I.F) = b at h1 h2 hQ hL hc ⊢
  refine ⟨hL, hc, ?_, ?_, ?_⟩
  · rw [starts_pairs]; ext v
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_inter, List.mem_toFinset,
      List.mem_range'_1]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · rintro ⟨-, h4, h5⟩; exact ⟨v - (a + b), by omega, by omega⟩
  · rw [ends_pairs]; ext v
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_inter, List.mem_toFinset,
      List.mem_range'_1, zero_mul, add_zero]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · rintro ⟨-, h4, h5⟩; exact ⟨v - a, by omega, by omega⟩
  · -- `𝓠*_i`-minimality: the start of a deleted arc has no other out-arc
    intro e he _ hL'
    obtain ⟨L', hL', hcard⟩ := hL'
    rw [Paper.Lib.mem_linkGraph_arcs] at he
    obtain ⟨Q, hQe, heQ⟩ := he
    obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.1 hQe
    rw [Finset.mem_range] at hk₀
    rw [Paper.Lib.mem_listGraph_arcs] at heQ
    simp only [Paper.Lib.listArcs_cons_cons, Paper.Lib.listArcs_singleton, List.mem_cons,
      List.not_mem_nil, or_false] at heQ
    obtain ⟨rfl, -⟩ := heQ
    -- the start `x₀` of the deleted arc is a start of `L'`
    have hst : starts L' = starts ((Finset.range (2 * I.F)).image (fun k => [a + b + k, a + k])) :=
      Paper.Checks.LibCopy.IsXYLinkage.starts_eq hL' (by rw [hcard, Paper.Checks.LibCopy.IsLinkage.card_starts hL])
    have hx₀ : a + b + k₀ ∈ starts L' := by
      rw [hst, starts_pairs]; exact Finset.mem_image.2 ⟨k₀, Finset.mem_range.2 hk₀, rfl⟩
    rw [Paper.Lib.mem_starts] at hx₀
    obtain ⟨P, hP, hPs⟩ := hx₀
    obtain ⟨-, ⟨y, hy, hPy⟩⟩ := hL'.2 P hP
    rw [ends_pairs] at hy
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_range] at hk₁
    have hPw := (hL'.1.1 P hP).1
    have hPe := Paper.Lib.StartsAt.eq_cons hPs
    rcases hPt : P.tail with _ | ⟨v, rest⟩
    · rw [hPt] at hPe
      rw [hPe] at hPy
      simp [EndsAt] at hPy
      omega
    · rw [hPt] at hPe
      have hch := hPw.2.2
      rw [hPe, List.isChain_cons_cons] at hch
      obtain ⟨hne, hin⟩ := Finset.mem_erase.1 hch.1
      simp only [linkUnion, Digraph.union, Finset.mem_union] at hin
      rcases hin with hin | hin
      · rw [Paper.Lib.mem_linkGraph_arcs] at hin
        obtain ⟨Q, hQ', hvQ⟩ := hin
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ'
        rw [Paper.Lib.mem_listGraph_arcs] at hvQ
        simp only [Paper.Lib.listArcs_cons_cons, Paper.Lib.listArcs_singleton, List.mem_cons,
          List.not_mem_nil, or_false, Prod.mk.injEq] at hvQ
        obtain ⟨⟨h4, rfl⟩, -⟩ := hvQ
        have : k = k₀ := by omega
        subst this
        exact hne rfl
      · rw [Paper.Lib.mem_linkGraph_arcs] at hin
        obtain ⟨Q, hQ', hvQ⟩ := hin
        rw [Paper.Lib.mem_listGraph_arcs] at hvQ
        exact hQ (a + b + k₀) (by omega) Q hQ' (Paper.Lib.fst_mem_of_mem_listArcs hvQ.1)

end BackLinkage

/-! ### Light blocks, chosen segments, ears -/

section Ears

variable {I : PrepInput ℕ} {N : ℕ}

/-- The light block of every segment is `X_{i,1}`: it meets no path of the back-linkage. -/
theorem RangeInput.meetCount_block_one (h : RangeInput I N) {i : ℕ} (hi : i < I.ng) :
    meetCount (I.block i 1) (backL I i) = 0 := by
  obtain ⟨h1, h2, h3⟩ := h.offsets
  unfold meetCount backL
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro Q hQ
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ
  rw [Finset.mem_range] at hk
  rw [h.block_eq hi (by omega)]
  generalize i * I.Sigma = a
  generalize (I.K1 + 1) * (2 * I.F) = b at h1 h2
  rintro ⟨v, hv, hvQ⟩
  simp only [List.mem_range'_1, one_mul] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvQ
  omega

/-- A segment other than `W_i` meets no path of the back-linkage of `W_i`. -/
theorem RangeInput.meetCount_seg (h : RangeInput I N) {s t : ℕ} (_hs : s < I.ng) (ht : t < I.ng)
    (hst : s ≠ t) : meetCount (I.seg t) (backL I s) = 0 := by
  obtain ⟨h1, h2, h3⟩ := h.offsets
  unfold meetCount backL
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro Q hQ
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ
  rw [Finset.mem_range] at hk
  rw [h.seg_eq ht]
  rintro ⟨v, hv, hvQ⟩
  rw [List.mem_range'_1] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvQ
  exact h.group_disjoint (x := v) hst (by omega) hv

theorem RangeInput.wminus_eq (h : RangeInput I N) {i : ℕ} (hi : i < I.ng) :
    I.Wminus i 1 = List.range' (i * I.Sigma) (2 * I.F) := by
  obtain ⟨h1, h2, h3⟩ := h.offsets
  unfold PrepInput.Wminus partBefore
  rw [h.block_eq hi (by omega), h.seg_eq hi, List.head?_range', one_mul]
  simp only [show 2 * I.F ≠ 0 by omega, ite_false]
  rw [idxOf_range' _ _ _ (by omega), List.take_range'_of_length_ge (by omega)]

theorem RangeInput.wplus_eq (h : RangeInput I N) {i : ℕ} (hi : i < I.ng) :
    I.Wplus i 1 = List.range' (i * I.Sigma + 4 * I.F) (I.Sigma - 4 * I.F) := by
  obtain ⟨h1, h2, h3⟩ := h.offsets
  unfold PrepInput.Wplus partAfter
  rw [h.block_eq hi (by omega), h.seg_eq hi, List.getLast?_range', one_mul]
  simp only [show 2 * I.F ≠ 0 by omega, ite_false]
  rw [show i * I.Sigma + 2 * I.F + 2 * I.F - 1 = i * I.Sigma + (4 * I.F - 1) by omega,
    idxOf_range' _ _ _ (by omega), List.drop_range']
  congr 1 <;> omega

/-- The trim of a single arc `[x,y]` from `S ∋ x` to `T ∋ y` (with `x ∉ T`, `y ∉ S`) is the arc. -/
theorem trim_pair {x y : ℕ} {S T : Finset ℕ} (hxy : x ≠ y) (hxS : x ∈ S) (hxT : x ∉ T)
    (hyS : y ∉ S) (hyT : y ∈ T) : trim [x, y] S T = [x, y] := by
  simp [trim, firstIn, lastIn, subpath, hxT, hyT, hxS, hyS, List.idxOf_cons_ne _ hxy]

variable (I) in
/-- The ears of the chosen segment `t`: the first `F` arcs of its back-linkage. -/
noncomputable def earsE (t : ℕ) : Finset (List ℕ) :=
  (Finset.range I.F).image
    (fun k => [t * I.Sigma + (I.K1 + 1) * (2 * I.F) + k, t * I.Sigma + k])

theorem RangeInput.ng_ge_r (_h : RangeInput I N) : I.r ≤ I.ng := by
  have : I.ng = 8 * I.r * I.K1 := rfl
  have hK := _h.hK
  rw [this]
  calc I.r = I.r * 1 := (mul_one _).symm
    _ ≤ 8 * I.r * I.K1 := by nlinarith

variable (I) in
/-- The choices of Section 8.1 in the instance: back-linkages `backL`, light blocks `X_{i,1}`, chosen
segments `W_0, …, W_{r-1}`, ears `earsE`. -/
noncomputable def prepData : PrepData ℕ := ⟨backL I, fun _ => 1, id, earsE I⟩

theorem RangeInput.isPrepData (h : RangeInput I N) :
    IsPrepData (completeOn (Finset.range N)) I (prepData I) := by
  obtain ⟨h1, h2, h3⟩ := h.offsets
  have hr := h.ng_ge_r
  refine ⟨fun i hi => h.backL_isBackLinkage hi, fun i hi => ⟨le_rfl, h.hK, ?_⟩,
    ⟨fun t ht => by simp only [prepData, id]; omega, fun s hs t ht hst => ⟨hst, ?_⟩⟩,
    fun t ht => ⟨?_, fun e he => ?_⟩⟩
  · simp only [prepData]
    rw [h.meetCount_block_one hi, mul_zero]; omega
  · intro hmem
    unfold PrepInput.badSet at hmem
    rw [Finset.mem_filter] at hmem
    have hle : I.F ≤ I.r * meetCount (I.seg t) (backL I s) := hmem.2
    rw [h.meetCount_seg (by omega) (by omega) hst, mul_zero] at hle; omega
  · simp only [prepData, earsE]
    rw [Finset.card_image_of_injective _ (fun a b hab => by simpa using hab), Finset.card_range]
  · simp only [prepData, id] at he ⊢
    unfold earsE at he
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
    rw [Finset.mem_range] at hk
    have htn : t < I.ng := by omega
    refine ⟨_, ?_, (trim_pair ?_ ?_ ?_ ?_ ?_).symm⟩
    · unfold PrepInput.remaining
      simp only [id_eq, Finset.mem_filter]
      refine ⟨Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩, ?_, fun s hs hst => ?_⟩
      · rw [h.block_eq htn (by omega), Finset.disjoint_left]
        intro v hv hv'
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_range'_1, one_mul] at hv hv'
        omega
      · rw [h.seg_eq (by omega), Finset.disjoint_left]
        intro v hv hv'
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_range'_1] at hv hv'
        exact h.group_disjoint (x := v) (Ne.symm hst) (by omega) hv'
    · omega
    · rw [h.wplus_eq htn, List.mem_toFinset, List.mem_range'_1]; omega
    · rw [h.wminus_eq htn, List.mem_toFinset, List.mem_range'_1]; omega
    · rw [h.wplus_eq htn, List.mem_toFinset, List.mem_range'_1]; omega
    · rw [h.wminus_eq htn, List.mem_toFinset, List.mem_range'_1]; omega

end Ears

/-! ### The graph `Ξ` of the instance has no edge -/

section Xi

variable {I : PrepInput ℕ} {N : ℕ}

/-- Ears of distinct chosen segments do not meet. -/
theorem RangeInput.meetPairs_earsE (h : RangeInput I N) {s t : ℕ} (_hs : s < I.ng) (_ht : t < I.ng)
    (hst : s ≠ t) : meetPairs (earsE I s) (earsE I t) = ∅ := by
  obtain ⟨h1, h2, h3⟩ := h.offsets
  unfold meetPairs earsE
  rw [Finset.filter_eq_empty_iff]
  intro pq hpq
  rw [Finset.mem_product] at hpq
  obtain ⟨hp, hq⟩ := hpq
  obtain ⟨k, hk, hk'⟩ := Finset.mem_image.1 hp
  obtain ⟨k', hk2, hk2'⟩ := Finset.mem_image.1 hq
  rw [Finset.mem_range] at hk hk2
  rintro ⟨v, hv, hv'⟩
  rw [← hk'] at hv
  rw [← hk2'] at hv'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hv'
  exact h.group_disjoint (x := v) hst (by omega) (by omega)

/-- `Ξ` has no edge: two ears of distinct segments never meet, so no pair of indices has
`ρ₀F² > 0` meeting pairs. -/
theorem RangeInput.xi_not_adj (h : RangeInput I N) (s t : Fin I.r) : ¬ ((prepData I).Xi I).Adj s t := by
  have hr := h.ng_ge_r
  have hF := h.hF
  unfold PrepData.Xi PrepInput.Xi
  rw [SimpleGraph.fromRel_adj]
  rintro ⟨hne, hrel | hrel⟩
  · have hst : s.val ≠ t.val := fun h' => hne (Fin.ext h')
    simp only [prepData] at hrel
    rw [h.meetPairs_earsE (by omega) (by omega) hst, Finset.card_empty, mul_zero] at hrel
    have : 1 ≤ I.F ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  · have hst : t.val ≠ s.val := fun h' => hne (Fin.ext h'.symm)
    simp only [prepData] at hrel
    rw [h.meetPairs_earsE (by omega) (by omega) hst, Finset.card_empty, mul_zero] at hrel
    have : 1 ≤ I.F ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega

end Xi

/-- A graph without edges has no `q`-connected subgraph (`q ≥ 1`): deleting nothing leaves a graph with more
than `q ≥ 1` vertices, which is not connected. -/
theorem not_isQConnected_of_no_adj {W : Type} {G : SimpleGraph W} (hG : ∀ a b, ¬ G.Adj a b) {q : ℕ}
    (hq : 1 ≤ q) (H : G.Subgraph) (hH : H.verts.Finite) : ¬ IsQConnected H q := by
  rintro ⟨hcard, hconn⟩
  have hc := hconn ∅ (Set.empty_subset _) (by simp; omega)
  rw [SimpleGraph.Subgraph.deleteVerts_empty] at hc
  obtain ⟨u, v, hu, hv, huv⟩ := (Set.one_lt_ncard_iff hH).1 (by omega)
  obtain ⟨p⟩ := hc.coe.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  cases p with
  | nil => exact huv rfl
  | cons hadj _ => exact hG _ _ (H.adj_sub hadj)

end AnchorPrep

namespace AnchorPrep

/-! ### The cycles `C_b` of the instance -/

/-- `y, y+1, …, y+n-1` together with the arc back to `y` is a cycle of the complete digraph on
`{0, …, N-1}`, and its subgraph is the union of the path and of the arc. -/
theorem range'_cycle {N y n : ℕ} (hn : 2 ≤ n) (hN : y + n ≤ N) :
    IsCycleSubgraph (completeOn (Finset.range N))
      ((listGraph (List.range' y n)).union (listGraph [y + n - 1, y])) := by
  refine ⟨List.range' y n, ⟨by simp; omega, ⟨⟨?_, ?_, ?_⟩, List.nodup_range'⟩, y + n - 1, y, ?_, ?_, ?_⟩,
    ?_⟩
  · simp only [ne_eq, List.range'_eq_nil_iff]; omega
  · intro v hv; rw [List.mem_range'_1] at hv; simp only [completeOn_verts, Finset.mem_range]; omega
  · refine (List.isChain_range' y n 1).imp_of_mem_imp (fun a b ha hb hab => ?_)
    rw [List.mem_range'_1] at ha hb
    simp only [mem_completeOn_arcs, Finset.mem_range]; omega
  · rw [List.getLast?_range']; simp; omega
  · rw [List.head?_range']; simp; omega
  · simp only [mem_completeOn_arcs, Finset.mem_range]; omega
  · have hC : (List.range' y n).take 1 = [y] := by
      rw [List.take_range'_of_length_ge (by omega)]; rfl
    unfold cycleGraph
    rw [hC]
    refine Paper.Lib.Digraph.ext' ?_ ?_
    · ext v
      simp only [listGraph, Digraph.union, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
        List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
      omega
    · ext e
      simp only [Digraph.union, Finset.mem_union]
      rw [Paper.Lib.mem_listGraph_arcs, Paper.Lib.mem_listGraph_arcs, Paper.Lib.mem_listGraph_arcs,
        Paper.Lib.mem_listArcs_append, List.getLast?_range', ite_eq_right_of_eq_false _ _ (by simp; omega)]
      simp only [Paper.Lib.listArcs_cons_cons, Paper.Lib.listArcs_singleton, List.mem_cons,
        List.not_mem_nil, or_false, List.head?_cons, Option.some.injEq]
      obtain ⟨e1, e2⟩ := e
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h | h | ⟨h1, h2⟩, hne⟩
        · exact Or.inl ⟨h, hne⟩
        · exact absurd h (by simp)
        · exact Or.inr ⟨⟨h1.symm, h2.symm⟩, hne⟩
      · rintro (⟨h, hne⟩ | ⟨⟨h1, h2⟩, hne⟩)
        · exact ⟨Or.inl h, hne⟩
        · exact ⟨Or.inr (Or.inr ⟨h1.symm, h2.symm⟩), hne⟩

end AnchorPrep

/-! ### Partial witnesses for the statements of Sections 8.1-8.4 -/

/-- The standing assumptions of Sections 8.1-8.4 without the clause "`D` contains no good path of
well-linked sets of width `w` and length `ℓ`". -/
def StandingButGood {V : Type} [DecidableEq V] (D : Digraph V) (I : PrepInput V)
    (J : Finset (Fin I.n × Fin I.n)) : Prop :=
  2 ≤ I.n ∧ 1 ≤ I.g ∧ 1 ≤ I.w ∧ 1 ≤ I.ℓ ∧ IsPrepPairSet I.n J ∧
    IsPath D I.P ∧ I.A ⊆ I.P.toFinset ∧ IsLinkedSet D I.A ∧ I.Np ≤ I.A.card

/-- `IsPrepStanding` is `StandingButGood` together with the clause "no good path". -/
theorem isPrepStanding_iff {V : Type} [DecidableEq V] (D : Digraph V) (I : PrepInput V)
    (J : Finset (Fin I.n × Fin I.n)) :
    IsPrepStanding D I J ↔ StandingButGood D I J ∧ ¬ HasGoodWLPath D I.w I.ℓ := by
  unfold IsPrepStanding StandingButGood
  tauto

namespace AnchorPrep

/-- The pair set `𝒥 = {(0,1)}` on the nodes `Fin 2`. -/
def prepJ : Finset (Fin prepI.n × Fin prepI.n) := ({(0, 1)} : Finset (Fin 2 × Fin 2))

theorem prepI_standing : StandingButGood prepD prepI prepJ :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, by unfold IsPrepPairSet prepJ; decide,
    range_isPath (by unfold prepN; omega), by intro x hx; simpa [prepI] using hx,
    isLinkedSet_completeOn subset_rfl,
    by simp only [prepI, PrepInput.Np, Finset.card_range]; unfold prepN; omega⟩

theorem prepI_range : RangeInput prepI prepN :=
  ⟨rfl, rfl, by show prepNp 2 1 1 1 < prepNp 2 1 1 1 + 1; omega,
    prepF_pos (n := 2) (g := 1) (ℓ := 1) le_rfl, prepK1_pos (n := 2) (g := 1) (ℓ := 1) le_rfl⟩

theorem prepI_r_pos : 1 ≤ prepI.r := prepR_pos (n := 2) (g := 1) (w := 1) (ℓ := 1) (by norm_num) le_rfl

theorem prepI_ng_pos : 1 ≤ prepI.ng := le_trans prepI_r_pos prepI_range.ng_ge_r

theorem prepI_NI_pos : 1 ≤ prepI.NI := prepNI_pos (n := 2) (g := 1) (w := 1) (ℓ := 1) (by norm_num) le_rfl

theorem prepI_two_NI_le_r : 2 * prepI.NI ≤ prepI.r := by
  show 2 * prepNI 2 1 1 1 ≤ 8 * prepQ0 2 1 * prepNI 2 1 1 1
  unfold prepQ0; omega

/-- The independent set `S = {0, …, 2N_I - 1}` of `Ξ`. -/
noncomputable def prepS : Finset (Fin prepI.r) :=
  (Finset.univ : Finset (Fin (2 * prepI.NI))).map (Fin.castLEEmb prepI_two_NI_le_r)

theorem prepS_card : prepS.card = 2 * prepI.NI := by
  rw [prepS, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem prepS_two : ∃ b ∈ prepS, ∃ c ∈ prepS, b ≠ c := by
  have h := prepI_NI_pos
  refine ⟨⟨0, by have := prepI_two_NI_le_r; omega⟩, ?_, ⟨1, by have := prepI_two_NI_le_r; omega⟩, ?_,
    by simp [Fin.ext_iff]⟩
  · exact Finset.mem_map.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_map.2 ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩

/-- The first ear of every chosen segment. -/
noncomputable def prepE (b : Fin prepI.r) : List ℕ :=
  [b.val * prepI.Sigma + (prepI.K1 + 1) * (2 * prepI.F) + 0, b.val * prepI.Sigma + 0]

theorem prepE_mem (b : Fin prepI.r) : prepE b ∈ (prepData prepI).ears b :=
  Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by have := prepI_range.hF; omega), rfl⟩

theorem prepE_disjoint (b c : Fin prepI.r) (hbc : b ≠ c) :
    Disjoint (prepE b).toFinset (prepE c).toFinset := by
  have h := prepI_range
  obtain ⟨h1, h2, h3⟩ := h.offsets
  have hst : b.val ≠ c.val := fun h' => hbc (Fin.ext h')
  rw [Finset.disjoint_left]
  intro v hv hv'
  simp only [prepE, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv hv'
  exact h.group_disjoint (x := v) hst (by omega) (by omega)

theorem prepE_cycle (b : Fin prepI.r) :
    IsCycleSubgraph prepD (earCycleGraph prepI.P (prepE b)) ∧
      (listGraph ((prepData prepI).lightBlock prepI b.val)).IsSubgraph
        (earCycleGraph prepI.P (prepE b)) ∧
      (earCycleGraph prepI.P (prepE b)).verts =
        (List.range' (b.val * prepI.Sigma) ((prepI.K1 + 1) * (2 * prepI.F) + 1)).toFinset := by
  have h := prepI_range
  obtain ⟨h1, h2, h3⟩ := h.offsets
  have hb : b.val < prepI.ng := lt_of_lt_of_le b.2 h.ng_ge_r
  have hg := h.group_lt hb
  have hblock := h.block_eq hb (j := 1) (by have := h.hK; omega)
  have hP := h.hP
  unfold earCycleGraph prepE
  simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton, add_zero]
  unfold PrepData.lightBlock
  simp only [prepData, id_eq]
  rw [hblock, hP, subpath_range (by omega) (by omega)]
  clear hblock hP
  generalize b.val * prepI.Sigma = a at hg ⊢
  generalize hB : (prepI.K1 + 1) * (2 * prepI.F) = B at h1 h2 ⊢
  have hn : a + B + 1 - a = B + 1 := by omega
  rw [hn]
  refine ⟨?_, ?_, ?_⟩
  · have := range'_cycle (N := prepN) (y := a) (n := B + 1) (by omega) (by omega)
    rwa [show a + (B + 1) - 1 = a + B by omega] at this
  · refine Paper.Lib.IsSubgraph.trans (Paper.Lib.listGraph_isSubgraph_of_infix ?_)
      (Paper.Lib.isSubgraph_union_left _ _)
    have : List.range' a (B + 1) = List.range' a (2 * prepI.F) ++
        List.range' (a + 2 * prepI.F) (2 * prepI.F) ++ List.range' (a + 4 * prepI.F) (B + 1 - 4 * prepI.F) := by
      have e1 := @List.range'_append a (2 * prepI.F) (2 * prepI.F) 1
      have e2 := @List.range'_append a (2 * prepI.F + 2 * prepI.F) (B + 1 - 4 * prepI.F) 1
      simp only [one_mul] at e1 e2
      rw [show a + (2 * prepI.F + 2 * prepI.F) = a + 4 * prepI.F by ring] at e2
      rw [e1, e2]
      congr 1; omega
    rw [this, one_mul]
    exact List.infix_append _ _ _
  · ext v
    simp only [Digraph.union, listGraph, Finset.mem_union, List.mem_toFinset, List.mem_range'_1,
      List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem prepE_cycles_disjoint (b c : Fin prepI.r) (hbc : b ≠ c) :
    VDisjoint (earCycleGraph prepI.P (prepE b)) (earCycleGraph prepI.P (prepE c)) := by
  have h := prepI_range
  obtain ⟨h1, h2, h3⟩ := h.offsets
  have hst : b.val ≠ c.val := fun h' => hbc (Fin.ext h')
  unfold VDisjoint
  rw [(prepE_cycle b).2.2, (prepE_cycle c).2.2, Finset.disjoint_left]
  intro v hv hv'
  simp only [List.mem_toFinset, List.mem_range'_1] at hv hv'
  exact h.group_disjoint (x := v) hst (by omega) (by omega)

end AnchorPrep

open AnchorPrep in
/-- Partial witness (all hypotheses except the clause `¬ HasGoodWLPath D w ℓ` of `IsPrepStanding`) for the
statements whose further hypotheses are `i < n_g` and a back-linkage `𝓛_i` of `W_i`:
`sec_prep_ears.dense_hypotheses`, `sec_prep_ears.few_heavy`, `sec_prep_ears.light_block`,
`sec_prep_ears.bad_small`. -/
theorem prep_backLinkage_partial :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)), StandingButGood D I J ∧
      ∃ i < I.ng, ∃ L, IsBackLinkage D I i L :=
  ⟨prepD, prepI, prepJ, prepI_standing, 0, by have := prepI_ng_pos; omega, backL prepI 0,
    prepI_range.backL_isBackLinkage (by have := prepI_ng_pos; omega)⟩

open AnchorPrep in
/-- Partial witness (all hypotheses except "no good path") for the statements with back-linkages of all
segments and a non-empty subgraph `H` of `Θ`: `par_prep_select.theta_sparse` (whose `H` is universally
quantified in the conclusion), `par_prep_select.theta_degenerate` (`H = Θ`, which has `n_g ≥ 1` vertices),
`par_prep_select.theta_independent`, `par_prep_select.choose`. -/
theorem prep_backLinkages_partial :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)), StandingButGood D I J ∧
      ∃ L : ℕ → Finset (List ℕ), I.IsBackLinkages D L ∧
        ∃ H : (I.Theta L).Subgraph, H.verts.Nonempty :=
  ⟨prepD, prepI, prepJ, prepI_standing, backL prepI, fun i hi => prepI_range.backL_isBackLinkage hi,
    ⊤, ⟨⟨0, by have := prepI_ng_pos; omega⟩, trivial⟩⟩

open AnchorPrep in
/-- Partial witness (all hypotheses except "no good path") for the statements with back-linkages, light
blocks and chosen segments: `par_prep_select.W_pm`, `sec_prep_ears.discard`, `sec_prep_ears.remaining_ends`,
`sec_prep_ears.ears_def`. -/
theorem prep_choices_partial :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)), StandingButGood D I J ∧
      ∃ (L : ℕ → Finset (List ℕ)) (lb σ : ℕ → ℕ),
        I.IsBackLinkages D L ∧ I.IsLightChoice L lb ∧ I.IsSegmentChoice L σ := by
  obtain ⟨h1, h2, h3, -⟩ := prepI_range.isPrepData
  exact ⟨prepD, prepI, prepJ, prepI_standing, _, _, _, h1, h2, h3⟩

open AnchorPrep in
/-- Partial witness (all hypotheses except "no good path") for the statements whose further hypothesis is
the construction `IsPrepData`: `sec_prep_ears.ears_disjoint`, `sec_prep_ears.ears_trim`,
`sec_prep_ears.ears_miss`, `eq_prep_ear`, `lem_prep_conn`. -/
theorem prep_data_partial :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ),
      StandingButGood D I J ∧ IsPrepData D I d :=
  ⟨prepD, prepI, prepJ, prepData prepI, prepI_standing, prepI_range.isPrepData⟩

open AnchorPrep in
/-- Partial witness (all hypotheses except "no good path") for `lem_prep_conn.step_1`: in the instance, `Ξ`
has no edge, hence no `q₀`-connected subgraph (`q₀ = 3`), and `Ξ` itself is a non-empty subgraph. -/
theorem lem_prep_conn_step_1_partial :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ),
      StandingButGood D I J ∧ IsPrepData D I d ∧
      (¬ ∃ H : (d.Xi I).Subgraph, IsQConnected H I.q0) ∧
      ∃ H : (d.Xi I).Subgraph, H.verts.Nonempty :=
  ⟨prepD, prepI, prepJ, prepData prepI, prepI_standing, prepI_range.isPrepData,
    fun ⟨H, hH⟩ => not_isQConnected_of_no_adj prepI_range.xi_not_adj (by decide) H (Set.toFinite _) hH,
    ⊤, ⟨⟨0, by have := prepI_r_pos; omega⟩, trivial⟩⟩

open AnchorPrep in
/-- Partial witness (all hypotheses except "no good path") for `lem_prep_conn.step_2`: `Ξ` has no edge, so
every vertex of every subgraph has degree `0 ≤ 4q₀ - 1`. -/
theorem lem_prep_conn_step_2_partial :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ),
      StandingButGood D I J ∧ IsPrepData D I d ∧
      ∀ H : (d.Xi I).Subgraph, H.verts.Nonempty →
        ∃ v ∈ H.verts, (H.neighborSet v).ncard ≤ 4 * I.q0 - 1 := by
  refine ⟨prepD, prepI, prepJ, prepData prepI, prepI_standing, prepI_range.isPrepData, ?_⟩
  intro H ⟨v, hv⟩
  refine ⟨v, hv, ?_⟩
  have : H.neighborSet v = ∅ := by
    ext x
    simp only [SimpleGraph.Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
    exact fun hadj => prepI_range.xi_not_adj _ _ (H.adj_sub hadj)
  rw [this, Set.ncard_empty]; omega

open AnchorPrep in
/-- Partial witness (all hypotheses except "no good path") for the statements with an independent set `S` of
`Ξ` of size `2N_I` (and two distinct indices `b ≠ c` in `S`): `lem_prep_cycles`, `lem_prep_cycles.step_1a`,
`lem_prep_cycles.step_1b`, `lem_prep_cycles.step_2`, `lem_prep_closed`, `lem_prep_closed.carriers`. -/
theorem prep_independent_partial :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ),
      StandingButGood D I J ∧ IsPrepData D I d ∧
      ∃ S : Finset (Fin I.r), (∀ a ∈ S, ∀ b ∈ S, ¬ (d.Xi I).Adj a b) ∧ S.card = 2 * I.NI ∧
        ∃ b ∈ S, ∃ c ∈ S, b ≠ c :=
  ⟨prepD, prepI, prepJ, prepData prepI, prepI_standing, prepI_range.isPrepData, prepS,
    fun a _ b _ => prepI_range.xi_not_adj a b, prepS_card, prepS_two⟩

open AnchorPrep in
/-- Partial witness (all hypotheses except "no good path") for `lem_prep_cycles.step_3` and
`lem_prep_cycles.step_4`: an independent set `S` of size `2N_I`, `S' = S`, and the first ear of every
segment (pairwise disjoint), with two distinct indices in `S'`. -/
theorem prep_ears_chosen_partial :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ),
      StandingButGood D I J ∧ IsPrepData D I d ∧
      ∃ S : Finset (Fin I.r), (∀ a ∈ S, ∀ b ∈ S, ¬ (d.Xi I).Adj a b) ∧ S.card = 2 * I.NI ∧
      ∃ S' ⊆ S, I.NI ≤ S'.card ∧ ∃ e : Fin I.r → List ℕ, (∀ b ∈ S', e b ∈ d.ears b) ∧
        (∀ b ∈ S', ∀ c ∈ S', b ≠ c → Disjoint (e b).toFinset (e c).toFinset) ∧
        ∃ b ∈ S', ∃ c ∈ S', b ≠ c :=
  ⟨prepD, prepI, prepJ, prepData prepI, prepI_standing, prepI_range.isPrepData, prepS,
    fun a _ b _ => prepI_range.xi_not_adj a b, prepS_card, prepS, subset_rfl,
    by rw [prepS_card]; omega, prepE, fun b _ => prepE_mem b,
    fun b _ c _ hbc => prepE_disjoint b c hbc, prepS_two⟩

/-- `IsClosedSetting` is `StandingButGood`, the clause "no good path", and the rest of the closed setting. -/
theorem isClosedSetting_iff {V : Type} [DecidableEq V] (D : Digraph V) (I : PrepInput V)
    (J : Finset (Fin I.n × Fin I.n)) (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V) :
    IsClosedSetting D I J d S S' e ↔
      (StandingButGood D I J ∧ ¬ HasGoodWLPath D I.w I.ℓ) ∧ IsPrepData D I d ∧
        (∀ a ∈ S, ∀ b ∈ S, ¬ (d.Xi I).Adj a b) ∧ S.card = 2 * I.NI ∧ S' ⊆ S ∧ I.NI ≤ S'.card ∧
        d.IsEarCycleFamily D I S' e := by
  unfold IsClosedSetting
  rw [isPrepStanding_iff]

open AnchorPrep in
/-- Partial witness for the closed setting (`IsClosedSetting` without the clause "no good path"), for the
statements whose further hypotheses are only an index `b ∈ S'` (or two): `lem_prep_closed.step_2`,
`lem_prep_closed.step_3`, `lem_prep_closed.step_4`, `lem_prep_closed.step_5`, `fig_prep_cut_cycle`. In the
instance, `C_b` is the cycle formed by the segment `W_b` from its first vertex to the start of the first arc
of its back-linkage, and that arc. -/
theorem prep_closed_setting_partial :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ)
      (S S' : Finset (Fin I.r)) (e : Fin I.r → List ℕ),
      StandingButGood D I J ∧ IsPrepData D I d ∧
        (∀ a ∈ S, ∀ b ∈ S, ¬ (d.Xi I).Adj a b) ∧ S.card = 2 * I.NI ∧ S' ⊆ S ∧ I.NI ≤ S'.card ∧
        d.IsEarCycleFamily D I S' e ∧ ∃ b ∈ S', ∃ c ∈ S', b ≠ c :=
  ⟨prepD, prepI, prepJ, prepData prepI, prepS, prepS, prepE, prepI_standing, prepI_range.isPrepData,
    fun a _ b _ => prepI_range.xi_not_adj a b, prepS_card, subset_rfl, by rw [prepS_card]; omega,
    ⟨fun b _ => ⟨prepE_mem b, (prepE_cycle b).1, (prepE_cycle b).2.1⟩,
      fun b _ c _ hbc => prepE_cycles_disjoint b c hbc⟩, prepS_two⟩

namespace AnchorPrep

/-- In `0, 1, …, N-1`, a vertex `x` with `0 < x < N` is immediately preceded by `x - 1`. -/
theorem infix_pair_range {N x : ℕ} (hx : 0 < x) (hxN : x < N) : [x - 1, x] <:+: List.range N := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, N = y + 2 + k := ⟨N - (y + 2), by omega⟩
  refine ⟨List.range y, List.range' (y + 2) k, ?_⟩
  have e : List.range (y + (2 + k)) = List.range' 0 y ++ List.range' y (2 + k) := by
    rw [List.range_eq_range']
    have := @List.range'_append_1 0 y (2 + k)
    simpa using this.symm
  rw [show y + 2 + k = y + (2 + k) by omega, e, show 2 + k = (k + 1) + 1 by omega, List.range'_succ,
    List.range'_succ, List.range_eq_range']
  simp

end AnchorPrep

open AnchorPrep in
/-- Partial witness (all the hypotheses of `lem_prep_closed.step_4_on_segment` except the clause "no good
path" of the closed setting, see `isClosedSetting_iff`): the instance of `prep_closed_setting_partial`, an
index `b ∈ S'`, the start `x = s_b` of the ear `e_b` and its predecessor `y = x - 1` on `P = 0, …, N-1`.
The `example` that applies the statement to it is in `Paper.Checks.PrepOpen` (which imports
`Paper.Statements.Prep`). -/
theorem lem_prep_closed_step_4_on_segment_hyps :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ)
      (S S' : Finset (Fin I.r)) (e : Fin I.r → List ℕ),
      StandingButGood D I J ∧ IsPrepData D I d ∧
        (∀ a ∈ S, ∀ b ∈ S, ¬ (d.Xi I).Adj a b) ∧ S.card = 2 * I.NI ∧ S' ⊆ S ∧ I.NI ≤ S'.card ∧
        d.IsEarCycleFamily D I S' e ∧ ∃ b ∈ S', ∃ x y, StartsAt (e b) x ∧ [y, x] <:+: I.P := by
  obtain ⟨b, hb, -⟩ := prepS_two
  refine ⟨prepD, prepI, prepJ, prepData prepI, prepS, prepS, prepE, prepI_standing,
    prepI_range.isPrepData, fun a _ b _ => prepI_range.xi_not_adj a b, prepS_card, subset_rfl,
    by rw [prepS_card]; omega,
    ⟨fun b _ => ⟨prepE_mem b, (prepE_cycle b).1, (prepE_cycle b).2.1⟩,
      fun b _ c _ hbc => prepE_cycles_disjoint b c hbc⟩, b, hb,
    b.val * prepI.Sigma + (prepI.K1 + 1) * (2 * prepI.F) + 0,
    b.val * prepI.Sigma + (prepI.K1 + 1) * (2 * prepI.F) + 0 - 1, rfl, ?_⟩
  have h := prepI_range
  obtain ⟨h1, h2, h3⟩ := h.offsets
  have hb' : b.val < prepI.ng := lt_of_lt_of_le b.2 h.ng_ge_r
  have hg := h.group_lt hb'
  rw [h.hP]
  exact infix_pair_range (by omega) (by omega)

/-! ### Portal sets, portal linkages, a selection without events -/

namespace AnchorPrep

/-- `γ(w,L,δ) = 32 (2^9 L²)² a³` with `a = a(w,L,δ) > 0`. -/
theorem densGamma_eq {w L : ℕ} (δ : ℝ) (ha : 0 < densA w L δ) (hL : 1 ≤ L) :
    densGamma w L δ = 32 * (2 ^ 9 * (L : ℝ) ^ 2) ^ 2 * densA w L δ ^ 3 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  unfold densGamma densNu densEps densK
  field_simp

/-- `γ₀ ≤ γ₁` in the instance: `a(4,δ₀) = 2^{11}·4·5 ≤ a(4,δ₁)`. -/
theorem prepI_gamma0_le_gamma1 : prepI.gamma0 ≤ prepI.gamma1 := by
  show prepGamma0 2 1 1 ≤ prepGamma1 2 1 1 1
  unfold prepGamma0 prepGamma1
  apply Nat.floor_mono
  have h0 : densA (4 * 1) (1 + 4) (prepDelta0 2) = 2 ^ 11 * ((4 * 1 : ℕ) : ℝ) * ((1 + 4 : ℕ) : ℝ) := by
    unfold densA prepDelta0
    rw [max_eq_right (by norm_num)]
  have h1 : 2 ^ 11 * ((4 * 1 : ℕ) : ℝ) * ((1 + 4 : ℕ) : ℝ) ≤ densA (4 * 1) (1 + 4) (prepDelta1 2 1 1 1) :=
    le_max_right _ _
  have hpos : (0 : ℝ) < 2 ^ 11 * ((4 * 1 : ℕ) : ℝ) * ((1 + 4 : ℕ) : ℝ) := by norm_num
  rw [densGamma_eq _ (by rw [h0]; exact hpos) (by norm_num),
    densGamma_eq _ (lt_of_lt_of_le hpos h1) (by norm_num), h0]
  gcongr

/-- `m ≤ 2F` in the instance (so that portal sets of size `m` fit in a light block). -/
theorem prepI_m_le : prepI.m ≤ 2 * prepI.F := by
  have h := prepI_gamma0_le_gamma1
  have h1 : 1 ≤ prepI.gamma1 := prepGamma1_pos (n := 2) (g := 1) (ℓ := 1) le_rfl
  show max (2 * 1) (1 ^ 2 * prepI.gamma0 ^ 2) ≤ 2 * (1 ^ 2 * prepI.gamma1 ^ 2)
  have h2 : prepI.gamma0 ^ 2 ≤ prepI.gamma1 ^ 2 := Nat.pow_le_pow_left h 2
  have h3 : 1 ≤ prepI.gamma1 ^ 2 := Nat.one_le_pow _ _ h1
  simp only [one_pow, one_mul, mul_one]
  exact max_le (by omega) (by omega)

theorem prepI_m_pos : 1 ≤ prepI.m := by
  show 1 ≤ max (2 * 1) (1 ^ 2 * prepI.gamma0 ^ 2)
  exact le_trans (by norm_num) (le_max_left _ _)

/-- The portal set on the cycle of `b`: the first `m` vertices of `A` on the light block `X_b`. -/
noncomputable def prepAb (b : Fin prepI.r) : Finset ℕ :=
  (List.range' (b.val * prepI.Sigma + 2 * prepI.F) prepI.m).toFinset

theorem prepAb_choice : (prepData prepI).IsPortalChoice prepI prepS prepAb := by
  intro b _
  have h := prepI_range
  have hb : b.val < prepI.ng := lt_of_lt_of_le b.2 h.ng_ge_r
  have hg := h.group_lt hb
  obtain ⟨h1, h2, h3⟩ := h.offsets
  have hm := prepI_m_le
  refine ⟨?_, ?_⟩
  · unfold PrepData.lightBlock
    simp only [prepData, id_eq]
    rw [h.block_eq hb (by have := h.hK; omega), h.hA, one_mul]
    intro v hv
    simp only [prepAb, List.mem_toFinset, List.mem_range'_1] at hv
    simp only [Finset.mem_inter, Finset.mem_range, List.mem_toFinset, List.mem_range'_1]
    omega
  · rw [prepAb, List.toFinset_card_of_nodup List.nodup_range', List.length_range']

/-- The portal linkage from `A_b` to `A_c`: the `m` arcs from the `k`-th vertex of `A_b` to the `k`-th
vertex of `A_c`. -/
noncomputable def prepRl (b c : Fin prepI.r) : Finset (List ℕ) :=
  (Finset.range prepI.m).image
    (fun k => [b.val * prepI.Sigma + 2 * prepI.F + k, c.val * prepI.Sigma + 2 * prepI.F + k])

/-- Every vertex of the cut cycle `X'_b` lies in the group of `b`. -/
theorem mem_cutCycle_prepE {b : Fin prepI.r} {v : ℕ} (hv : v ∈ cutCycle prepI.P (prepE b)) :
    b.val * prepI.Sigma ≤ v ∧ v < b.val * prepI.Sigma + prepI.Sigma := by
  have h := prepI_range
  have hb : b.val < prepI.ng := lt_of_lt_of_le b.2 h.ng_ge_r
  have hg := h.group_lt hb
  obtain ⟨h1, h2, h3⟩ := h.offsets
  unfold cutCycle prepE at hv
  simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton, add_zero] at hv
  rw [h.hP, subpath_range (by omega) (by omega)] at hv
  rcases List.mem_append.1 hv with hv | hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega
  · have := List.mem_range'_1.1 (List.dropLast_subset _ (List.mem_of_mem_tail hv))
    omega

theorem prepRl_portal : IsPortalLinkages prepD prepI prepS prepE prepAb prepRl := by
  classical
  intro b _ c _ hbc
  have h := prepI_range
  have hb : b.val < prepI.ng := lt_of_lt_of_le b.2 h.ng_ge_r
  have hc : c.val < prepI.ng := lt_of_lt_of_le c.2 h.ng_ge_r
  have hbc' : b.val ≠ c.val := fun h' => hbc (Fin.ext h')
  have hgb := h.group_lt hb
  have hgc := h.group_lt hc
  obtain ⟨h1, h2, h3⟩ := h.offsets
  have hm := prepI_m_le
  have hdisj : ∀ v, b.val * prepI.Sigma ≤ v ∧ v < b.val * prepI.Sigma + prepI.Sigma →
      ¬ (c.val * prepI.Sigma ≤ v ∧ v < c.val * prepI.Sigma + prepI.Sigma) :=
    fun v hv => h.group_disjoint hbc' hv
  have hdisj' : ∀ v, c.val * prepI.Sigma ≤ v ∧ v < c.val * prepI.Sigma + prepI.Sigma →
      ¬ (b.val * prepI.Sigma ≤ v ∧ v < b.val * prepI.Sigma + prepI.Sigma) :=
    fun v hv => h.group_disjoint (Ne.symm hbc') hv
  obtain ⟨hL, hcard⟩ := pairLinkage (D := prepD) (Finset.range prepI.m)
    (fun k => b.val * prepI.Sigma + 2 * prepI.F + k) (fun k => c.val * prepI.Sigma + 2 * prepI.F + k)
    (fun x _ y _ hxy => by simp only at hxy; omega) (fun x _ y _ hxy => by simp only at hxy; omega)
    (fun x hx y hy hxy => by
      simp only [Finset.mem_range] at hx hy
      exact hdisj (b.val * prepI.Sigma + 2 * prepI.F + x) (by omega) (by rw [hxy]; omega))
    (fun x hx => by
      simp only [Finset.mem_range] at hx
      simp only [prepD, mem_completeOn_arcs, Finset.mem_range]
      refine ⟨by omega, by omega, fun hxy =>
        hdisj (b.val * prepI.Sigma + 2 * prepI.F + x) (by omega) (by rw [hxy]; omega)⟩)
  refine ⟨⟨hL, fun Q hQ => ?_⟩, hcard.trans (Finset.card_range _), ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ
    rw [Finset.mem_range] at hk
    exact ⟨⟨b.val * prepI.Sigma + 2 * prepI.F + k,
        by simp only [prepAb, List.mem_toFinset, List.mem_range'_1]; omega, rfl⟩,
      ⟨c.val * prepI.Sigma + 2 * prepI.F + k,
        by simp only [prepAb, List.mem_toFinset, List.mem_range'_1]; omega, rfl⟩⟩
  · -- minimality with respect to the cut cycles `𝓩`
    intro e' he' _ hL'
    obtain ⟨L, hLL, hLc⟩ := hL'
    rw [Paper.Lib.mem_linkGraph_arcs] at he'
    obtain ⟨Q, hQe, heQ⟩ := he'
    obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.1 hQe
    rw [Finset.mem_range] at hk₀
    rw [Paper.Lib.mem_listGraph_arcs] at heQ
    simp only [Paper.Lib.listArcs_cons_cons, Paper.Lib.listArcs_singleton, List.mem_cons,
      List.not_mem_nil, or_false] at heQ
    obtain ⟨rfl, -⟩ := heQ
    have hst : starts L = starts (prepRl b c) :=
      Paper.Checks.LibCopy.IsXYLinkage.starts_eq hLL (by rw [hLc]; exact (Paper.Checks.LibCopy.IsLinkage.card_starts hL).symm)
    have hu : b.val * prepI.Sigma + 2 * prepI.F + k₀ ∈ starts L := by
      rw [hst, prepRl, starts_pairs]; exact Finset.mem_image.2 ⟨k₀, Finset.mem_range.2 hk₀, rfl⟩
    rw [Paper.Lib.mem_starts] at hu
    obtain ⟨P, hP, hPs⟩ := hu
    obtain ⟨-, ⟨y, hy, hPy⟩⟩ := hLL.2 P hP
    rw [prepRl, ends_pairs] at hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_range] at hj
    have hPw := (hLL.1.1 P hP).1
    obtain ⟨p, q, hpq, hp, hq, hp0, hq0⟩ :=
      exists_cross (fun x => if b.val * prepI.Sigma ≤ x ∧ x < b.val * prepI.Sigma + prepI.Sigma then 0 else 1)
        0 _ P _ _ hPw.2.2 hPs hPy (by split_ifs with hcond <;> omega)
        (by
          split_ifs with hcond
          · exact absurd hcond (hdisj' (c.val * prepI.Sigma + 2 * prepI.F + j) (by omega))
          · omega)
    have hpin : b.val * prepI.Sigma ≤ p ∧ p < b.val * prepI.Sigma + prepI.Sigma := by
      by_contra hcon; simp only [hcon, ite_false] at hp0; omega
    have hqout : ¬ (b.val * prepI.Sigma ≤ q ∧ q < b.val * prepI.Sigma + prepI.Sigma) := by
      intro hcon; simp only [hcon, and_self, ite_true] at hq0; omega
    obtain ⟨hne, hin⟩ := Finset.mem_erase.1 hpq
    simp only [linkUnion, Digraph.union, Finset.mem_union] at hin
    rcases hin with hin | hin
    · rw [Paper.Lib.mem_linkGraph_arcs] at hin
      obtain ⟨Q, hQ', hvQ⟩ := hin
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ'
      rw [Finset.mem_range] at hk
      rw [Paper.Lib.mem_listGraph_arcs] at hvQ
      simp only [Paper.Lib.listArcs_cons_cons, Paper.Lib.listArcs_singleton, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at hvQ
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hvQ
      by_cases hkk : k = k₀
      · subst hkk; exact hne rfl
      · have hu' : b.val * prepI.Sigma + 2 * prepI.F + k ∈ starts L := by
          rw [hst, prepRl, starts_pairs]; exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩
        rw [Paper.Lib.mem_starts] at hu'
        obtain ⟨P', hP', hP's⟩ := hu'
        have hPP : P = P' := Paper.Lib.IsLinkage.eq_of_mem hLL.1 hP hP' hp
          (Paper.Lib.StartsAt.mem hP's)
        subst hPP
        have := Paper.Lib.StartsAt.unique hPs hP's
        omega
    · rw [Paper.Lib.mem_linkGraph_arcs] at hin
      obtain ⟨Q, hQ', hvQ⟩ := hin
      unfold zLink at hQ'
      obtain ⟨b', -, rfl⟩ := Finset.mem_image.1 hQ'
      rw [Paper.Lib.mem_listGraph_arcs] at hvQ
      have hp' := mem_cutCycle_prepE (Paper.Lib.fst_mem_of_mem_listArcs hvQ.1)
      have hq' := mem_cutCycle_prepE (Paper.Lib.snd_mem_of_mem_listArcs hvQ.1)
      simp only at hp' hq'
      by_cases hbb : b'.val = b.val
      · rw [hbb] at hq'; exact hqout hq'
      · exact h.group_disjoint hbb hp' hpin

/-- A selection `π` of two distinct indices of `S'`, with no collision (and no heavy event: with `n = 2`,
no node lies outside a pair of `𝒥`). -/
noncomputable def prepPi : Fin prepI.n → prepS :=
  fun i => if i.val = 0 then ⟨prepS_two.choose, prepS_two.choose_spec.1⟩
    else ⟨prepS_two.choose_spec.2.choose, prepS_two.choose_spec.2.choose_spec.1⟩

/-- The nodes `0` and `1` of `Fin prepI.n = Fin 2`. -/
def node0 : Fin prepI.n := ⟨0, by decide⟩

/-- See `node0`. -/
def node1 : Fin prepI.n := ⟨1, by decide⟩

theorem prepPi_no_event (H : Fin prepI.r → Fin prepI.r → Finset (Fin prepI.r)) :
    ∀ E ∈ prepEventLabels prepI.n prepJ, prepPi ∉ prepEventSet prepS H E := by
  have hlab : prepEventLabels prepI.n prepJ = {(node0, node1, none)} := by
    unfold prepJ node0 node1; decide
  rw [hlab]
  intro E hE
  rw [Finset.mem_singleton] at hE
  subst hE
  simp only [prepEventSet, Set.mem_ofPred_eq, prepPi, node0, node1]
  intro heq
  simp only [one_ne_zero, ite_true, ite_false, Subtype.mk.injEq] at heq
  exact prepS_two.choose_spec.2.choose_spec.2 heq

end AnchorPrep

open AnchorPrep in
/-- Partial witness for the closed setting with portal sets, portal linkages, a selection without events
and a set `Ret` of `g` retained paths (all hypotheses except the clause "no good path"), for the
statements `lem_prep_closed.step_6` (portal sets and `b ≠ c` in `S'`), `lem_prep_closed.dense_hypotheses`,
`eq_prep_heavy_cycles`, `lem_prep_closed.step_8`, `lem_prep_closed.step_9`, `lem_prep_closed.step_9_indep`,
`lem_prep_closed.step_10`, `lem_prep_closed.step_11`, `lem_prep_closed.step_12`, `lem_prep_closed.step_13`,
`lem_prep_closed.step_14`. The portal linkages consist of single arcs between the light blocks; they are
`𝓩`-minimal, since after the deletion of an arc `uv` a path from `u` would have to leave the cycle of `u`
through the arc of another portal, which starts another path of the linkage. -/
theorem prep_closed_portal_partial :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ)
      (S S' : Finset (Fin I.r)) (e : Fin I.r → List ℕ),
      StandingButGood D I J ∧ IsPrepData D I d ∧
        (∀ a ∈ S, ∀ b ∈ S, ¬ (d.Xi I).Adj a b) ∧ S.card = 2 * I.NI ∧ S' ⊆ S ∧ I.NI ≤ S'.card ∧
        d.IsEarCycleFamily D I S' e ∧
      ∃ (Ab : Fin I.r → Finset ℕ) (Rl : Fin I.r → Fin I.r → Finset (List ℕ)),
        d.IsPortalChoice I S' Ab ∧ IsPortalLinkages D I S' e Ab Rl ∧ (∃ b ∈ S', ∃ c ∈ S', b ≠ c) ∧
        ∃ π : Fin I.n → S', (∀ E ∈ prepEventLabels I.n J, π ∉ prepEventSet S' (I.heavySet S' e Rl) E) ∧
          ∃ ij ∈ J, ∃ Ret : Finset (List ℕ),
            Ret ⊆ Rl (π ij.1).1 (π ij.2).1 \
              I.closedDeleted e (fun k => (π k).1) (Rl (π ij.1).1 (π ij.2).1) ij.1 ij.2 ∧
            Ret.card = I.g := by
  refine ⟨prepD, prepI, prepJ, prepData prepI, prepS, prepS, prepE, prepI_standing, prepI_range.isPrepData,
    fun a _ b _ => prepI_range.xi_not_adj a b, prepS_card, subset_rfl, by rw [prepS_card]; omega,
    ⟨fun b _ => ⟨prepE_mem b, (prepE_cycle b).1, (prepE_cycle b).2.1⟩,
      fun b _ c _ hbc => prepE_cycles_disjoint b c hbc⟩,
    prepAb, prepRl, prepAb_choice, prepRl_portal, prepS_two, prepPi, prepPi_no_event _,
    (node0, node1), Finset.mem_singleton_self ((0 : Fin 2), (1 : Fin 2)), ?_⟩
  refine ⟨{[(prepPi node0).1.val * prepI.Sigma + 2 * prepI.F + 0,
    (prepPi node1).1.val * prepI.Sigma + 2 * prepI.F + 0]}, ?_, Finset.card_singleton _⟩
  intro Q hQ
  rw [Finset.mem_singleton] at hQ
  subst hQ
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by have := prepI_m_pos; omega), rfl⟩, ?_⟩
  unfold PrepInput.closedDeleted
  rw [Finset.mem_filter]
  rintro ⟨-, k, hk0, hk1, -⟩
  revert k
  unfold node0 node1
  decide

/-! ### A positive check of `Ξ` and of `q`-connectedness at the parameters of the instance -/

namespace AnchorPrep

/-- Sets of `F` lists that all contain the vertex `0` (not ears of a construction; used only to evaluate
the definition of `Ξ`). -/
noncomputable def starE (_t : ℕ) : Finset (List ℕ) := (Finset.range prepI.F).image (fun k => [0, k + 1])

theorem starE_meetPairs (s t : ℕ) : (meetPairs (starE s) (starE t)).card = prepI.F ^ 2 := by
  have hcard : (starE 0).card = prepI.F := by
    rw [starE, Finset.card_image_of_injective _ (fun a b hab => by simpa using hab), Finset.card_range]
  unfold meetPairs
  rw [Finset.filter_true_of_mem, Finset.card_product]
  · unfold starE at hcard ⊢; rw [hcard, sq]
  · intro pq hpq
    rw [Finset.mem_product] at hpq
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hpq.1
    obtain ⟨k', -, hk'⟩ := Finset.mem_image.1 hpq.2
    exact ⟨0, by rw [← hk]; simp, by rw [← hk']; simp⟩

end AnchorPrep

open AnchorPrep in
/-- The graph `Ξ` (`par:prep-ear-graph`) evaluated at the parameters of the instance: for families of `F`
lists that pairwise meet (all through one vertex), any two distinct indices are adjacent (`F² ≤ 4N_I·F²`),
and `Ξ` (the complete graph on `r ≥ 24` vertices) is `q₀`-connected (`q₀ = 3`). This checks that the
adjacency of `Ξ` and the notion `IsQConnected` can hold at these parameters; the instance of
`prep_data_partial` has ears of distinct segments that never meet, so its `Ξ` has no edge. -/
theorem xi_adjacent_example :
    (∀ s t : Fin prepI.r, s ≠ t → (prepI.Xi starE).Adj s t) ∧
      IsQConnected (⊤ : (prepI.Xi starE).Subgraph) prepI.q0 := by
  have hNI := prepI_NI_pos
  have hr : prepI.r = 8 * 3 * prepI.NI := rfl
  have hq : prepI.q0 = 3 := rfl
  have hadj : ∀ s t : Fin prepI.r, s ≠ t → (prepI.Xi starE).Adj s t := by
    intro s t hst
    unfold PrepInput.Xi
    rw [SimpleGraph.fromRel_adj]
    refine ⟨hst, Or.inl ?_⟩
    rw [starE_meetPairs]
    have : 1 ≤ 4 * prepI.NI := by omega
    calc prepI.F ^ 2 = 1 * prepI.F ^ 2 := (one_mul _).symm
      _ ≤ 4 * prepI.NI * prepI.F ^ 2 := Nat.mul_le_mul_right _ this
  refine ⟨hadj, ?_, fun X _ hX => ?_⟩
  · rw [SimpleGraph.Subgraph.verts_top, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, hq]
    omega
  · rw [hq] at hX
    rw [SimpleGraph.Subgraph.connected_iff]
    refine ⟨⟨fun u v => ?_⟩, ?_⟩
    · by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl _
      · refine SimpleGraph.Adj.reachable ?_
        rw [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj]
        refine ⟨Set.mem_univ _, (u.2 : u.1 ∈ _).2, Set.mem_univ _, (v.2 : v.1 ∈ _).2, ?_⟩
        exact hadj _ _ (fun h => huv (Subtype.ext h))
    · rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
      have hXne : X ≠ Set.univ := by
        intro hXu
        rw [hXu, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hX
        omega
      obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem X).1 hXne
      exact ⟨x, Set.mem_univ _, hx⟩

end Paper.Checks
