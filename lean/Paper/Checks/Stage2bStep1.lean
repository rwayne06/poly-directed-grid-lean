import Paper.Checks.Stage2bHole
import Paper.Checks.LibCopy

/-!
# Non-vacuity witnesses for the proof of `thm:closing` (Section 12, `sec:stage2-proof`)

In the instance of `Paper.Checks.Stage2bSetting` (`w = 1`, `ℓ = 2`, `w₀ = 3`), this file builds:
* a path of well-linked sets `(𝓢'',𝓟'')` of width `w₀` with clusters `S''₁, S''₂` (the clusters `perN + 1`
  and `perN + 2` of the base path, restricted to the slots `0, 1, 2`), inside the slab, entered along the
  retained forward paths (and along the lines of the hole, and along `𝓥`) and missed by the good rows (and
  by `𝓡₂^-`, and by `𝓒^-`): the alternative `side = false` of `clm:stage2-step1`;
* the labels `b_j`, `c_j`, the chosen paths `X_j = X'_j` (forward paths) and `Y_j` (rows), and the terminals
  `x_j, y_j` in the bands of `U = W^∘` and `y'_j, x'_j` in the bands of `U' = W₀`;
* the linkages `𝓜` inside `D₀[W^∘]` and `𝓜'` inside `D₀[W₀]` of order `w₀`;
* a family of `w₀` return walks for `thm_closing.step_close`: from `b_j` forward to `ℓ'`, back along a row,
  and forward again to `c_j`.
-/

namespace Paper.Checks.S2b

open Paper.Defs Paper.Lib

/-! ## Forward segments -/

/-- The position of a vertex along the forward paths: `2·(index) + (side)`. -/
def keyN (v : V3) : ℕ := 2 * v.1 + (if v.2.2 then 1 else 0)


/-- The forward segment of slot `t` from `(a, t, A)` through `n` further clusters to `(a + n, t, A)`. -/
def gseg (t a : ℕ) : ℕ → List V3
  | 0 => [(a, t, false)]
  | n + 1 => gseg t a n ++ [(a + n, t, true), (a + n + 1, t, false)]

theorem mem_gseg {t a n : ℕ} {v : V3} (hv : v ∈ gseg t a n) :
    a ≤ v.1 ∧ v.1 ≤ a + n ∧ v.2.1 = t ∧ keyN v ≤ 2 * (a + n) := by
  induction n with
  | zero => simp [gseg] at hv; subst hv; simp [keyN]
  | succ n ih =>
    simp only [gseg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with hv | rfl | rfl
    · have := ih hv; omega
    · simp [keyN]
    · simp [keyN]; omega

theorem gseg_head (t a n : ℕ) : StartsAt (gseg t a n) (a, t, false) := by
  induction n with
  | zero => rfl
  | succ n ih => exact StartsAt.append ih _

theorem gseg_last (t a n : ℕ) : EndsAt (gseg t a n) (a + n, t, false) := by
  cases n with
  | zero => rfl
  | succ n => simp [gseg, EndsAt]; omega

theorem gseg_ne_nil (t a n : ℕ) : gseg t a n ≠ [] := StartsAt.ne_nil (gseg_head t a n)

theorem isPath_gseg {t a lo hi : ℕ} (ht : t < WN) (hlo : lo ≤ a) :
    ∀ n, a + n ≤ hi → IsPath ((baseD WN 0).part lo hi) (gseg t a n)
  | 0, h => by
    show IsPath _ [(a, t, false)]
    rw [Paper.Checks.LibCopy.isPath_singleton_iff, mem_part_verts]; simp; omega
  | n + 1, h => by
    rw [gseg]
    refine IsPath.append (isPath_gseg ht hlo n (by omega)) ?_ (gseg_last t a n) rfl ?_ ?_
    · rw [isPath_pair, mem_part_arcs]
      exact Or.inr ⟨a + n, by omega, by omega, t, ht, by simp⟩
    · rw [mem_part_arcs]
      exact Or.inl ⟨a + n, by omega, by omega, by rw [mem_clV]; simp [ht],
        by rw [mem_clV]; simp [ht], by simp⟩
    · intro v hv hv'
      have := mem_gseg hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl <;> simp [keyN] at this

/-! ## The path `(𝓢'',𝓟'')` -/

/-- The path of well-linked sets of `clm:stage2-step1` in the instance (clusters `S''₁`, `S''₂` at the
indices `perN + 1`, `perN + 2`, width `3`). -/
abbrev pN : WLData V3 := baseD 3 perN

theorem pN_part_verts {v : V3} :
    v ∈ (pN.part 1 2).verts ↔ 1 + perN ≤ v.1 ∧ v.1 ≤ 2 + perN ∧ v.2.1 < 3 := mem_part_verts

theorem three_lt_WN : 3 < WN := by have := hN_ge; have := hN_lt_WN; omegaN

theorem perN_two_le : perN + 2 < LpN := by have := perN_ge; rw [LpN_eq]; omega

theorem pN_sub_D0N : (pN.part 1 2).IsSubgraph D0N := by
  have h3 := three_lt_WN; have hL := perN_two_le
  constructor
  · intro v hv; rw [pN_part_verts] at hv; rw [mem_D0N_verts]
    refine ⟨?_, ?_⟩ <;> omegaN
  · intro e he
    rw [D0N, mem_part_arcs]
    rcases mem_part_arcs.1 he with ⟨i, h1, h2, ha, hb, hne⟩ | ⟨i, h1, h2, j, hj, rfl⟩
    · rw [mem_clV] at ha hb
      refine Or.inl ⟨i + perN, Nat.zero_le _, by omegaN, ?_, ?_, hne⟩ <;>
        · rw [mem_clV]; simp only [Nat.add_zero]; constructor <;> omegaN
    · refine Or.inr ⟨i + perN, Nat.zero_le _, by omegaN, j, by omegaN, by simp⟩

theorem isWLPath_pN : IsWLPath slabN.Dbar pN 3 1 2 :=
  isWLPath_baseD (by norm_num) (by norm_num) (IsSubgraph.trans pN_sub_D0N (isSubgraph_union_right _ _))

theorem pN_slab : (pN.part 1 2).verts ⊆ slabN.slab := by
  intro v hv
  rw [pN_part_verts] at hv; rw [mem_slabN]
  have h3 := three_lt_WN; have hL := perN_two_le; have := perN_eq; have := sN_ge
  unfold mN
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omegaN

/-! ## Entered and missed -/

theorem fwdL_key (n j : ℕ) : (fwdL n j).Pairwise (fun u v => keyN u < keyN v) := by
  induction n with
  | zero => simp [fwdL]
  | succ n ih =>
    rw [fwdL, List.pairwise_append]
    refine ⟨ih, by simp [keyN], fun u hu v hv => ?_⟩
    have := (mem_fwdL.1 hu).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    unfold keyN; split <;> rcases hv with rfl | rfl <;> simp <;> omega

theorem precedes_key {l : List V3} (hl : l.Pairwise (fun u v => keyN u < keyN v)) {u v : V3}
    (h : Precedes l u v) : keyN u < keyN v := by
  obtain ⟨-, i, j, hij, hi, hj⟩ := h
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
  exact List.pairwise_iff_getElem.1 hl i j hi' hj' hij

theorem lineN_key (j : ℕ) : (lineN j).Pairwise (fun u v => keyN u < keyN v) :=
  (fwdL_key _ j).sublist (List.filter_sublist)

theorem enteredD2_of {X : Finset (List V3)}
    (hX : ∀ P ∈ X, P.Pairwise (fun u v => keyN u < keyN v)) : EnteredD2 pN 1 2 X := by
  constructor
  · intro P hP c hc u hu hpart
    have hk := precedes_key (hX P hP) hu
    rw [baseD_A, mem_clA] at hc; rw [pN_part_verts] at hpart
    unfold keyN at hk; rw [hc.2.2] at hk; simp at hk
    split at hk <;> omega
  · intro P hP c hc u hu hpart
    have hk := precedes_key (hX P hP) hu
    rw [baseD_B, mem_clB] at hc; rw [pN_part_verts] at hpart
    unfold keyN at hk; rw [hc.2.2] at hk; simp at hk
    split at hk <;> omega

theorem fwd_inter_A {j : ℕ} (hj : j < 3) :
    (fwdL (LpN + 1) j).toFinset ∩ pN.A 1 = {(1 + perN, j, false)} := by
  have hL := perN_two_le
  ext v
  rw [Finset.mem_inter, List.mem_toFinset, mem_fwdL, baseD_A, mem_clA, Finset.mem_singleton]
  obtain ⟨a, b, c⟩ := v
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨⟨-, rfl⟩, h1, -, h3⟩; exact ⟨h1, rfl, h3⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨⟨by omega, rfl⟩, rfl, hj, rfl⟩

theorem fwd_inter_B {j : ℕ} (hj : j < 3) :
    (fwdL (LpN + 1) j).toFinset ∩ pN.B 2 = {(2 + perN, j, true)} := by
  have hL := perN_two_le
  ext v
  rw [Finset.mem_inter, List.mem_toFinset, mem_fwdL, baseD_B, mem_clB, Finset.mem_singleton]
  obtain ⟨a, b, c⟩ := v
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨⟨-, rfl⟩, h1, -, h3⟩; exact ⟨h1, rfl, h3⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨⟨by omega, rfl⟩, rfl, hj, rfl⟩

theorem lineN_slab_range {j i : ℕ} (hi1 : 1 + perN ≤ i) (hi2 : i ≤ 2 + perN) (hj : j < 3) (s : Bool) :
    (i, j, s) ∈ lineN j := by
  rw [mem_lineN]
  have h3 := three_lt_WN; have hL := perN_two_le; have := perN_eq; have := sN_ge
  unfold mN
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp only <;> omegaN

theorem line_inter_A {j : ℕ} (hj : j < 3) : (lineN j).toFinset ∩ pN.A 1 = {(1 + perN, j, false)} := by
  ext v
  rw [Finset.mem_inter, List.mem_toFinset, baseD_A, mem_clA, Finset.mem_singleton]
  constructor
  · rintro ⟨hv, h1, -, h3⟩
    have := (mem_lineN.1 hv).1
    obtain ⟨a, b, c⟩ := v; simp only at h1 h3 this ⊢; subst h1 h3 this; rfl
  · rintro rfl; exact ⟨lineN_slab_range (by omega) (by omega) hj _, rfl, hj, rfl⟩

theorem line_inter_B {j : ℕ} (hj : j < 3) : (lineN j).toFinset ∩ pN.B 2 = {(2 + perN, j, true)} := by
  ext v
  rw [Finset.mem_inter, List.mem_toFinset, baseD_B, mem_clB, Finset.mem_singleton]
  constructor
  · rintro ⟨hv, h1, -, h3⟩
    have := (mem_lineN.1 hv).1
    obtain ⟨a, b, c⟩ := v; simp only at h1 h3 this ⊢; subst h1 h3 this; rfl
  · rintro rfl; exact ⟨lineN_slab_range (by omega) (by omega) hj _, rfl, hj, rfl⟩

theorem enteredD1_of {X : Finset (List V3)} (P : ℕ → List V3) (hP : ∀ j < 3, P j ∈ X)
    (hinj : ∀ j < 3, ∀ j' < 3, P j = P j' → j = j')
    (hA : ∀ j < 3, ((P j).toFinset ∩ pN.A 1).card = 1)
    (hB : ∀ j < 3, ((P j).toFinset ∩ pN.B 2).card = 1) : EnteredD1 pN 3 1 2 X := by
  have hsub : (Finset.range 3).image P ⊆ X := by
    intro Q hQ; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hQ; exact hP j (Finset.mem_range.1 hj)
  have hcard : ((Finset.range 3).image P).card = 3 := by
    rw [Finset.card_image_of_injOn (fun j hj j' hj' h => hinj j (by simpa using hj) j'
      (by simpa using hj') h), Finset.card_range]
  refine ⟨⟨_, hsub, hcard, fun Q hQ => ?_⟩, ⟨_, hsub, hcard, fun Q hQ => ?_⟩⟩ <;>
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hQ
    first | exact hA j (Finset.mem_range.1 hj) | exact hB j (Finset.mem_range.1 hj)

theorem missedD3_of {Y Z' : Finset (List V3)} (hZ : Z' ⊆ Y) (hc : 3 ≤ Z'.card)
    (hd : ∀ z ∈ Z', Disjoint z.toFinset (pN.part 1 2).verts) : MissedD3 pN 3 1 2 Y :=
  hc.trans (Finset.card_le_card fun z hz => Finset.mem_filter.2 ⟨hZ hz, hd z hz⟩)

theorem row_disjoint_pN {j : ℕ} (hj : hN ≤ j) : Disjoint (rowN j).toFinset (pN.part 1 2).verts := by
  have := hN_ge
  rw [Finset.disjoint_left]; intro v hv hv'
  rw [List.mem_toFinset] at hv; rw [pN_part_verts] at hv'
  have := (rowN_le hv).2; omegaN

/-- Three rows of the hole. -/
@[irreducible] def Z3 : Finset (List V3) := (Finset.Ico hN (hN + 3)).image rowN

theorem mem_Z3 {a : List V3} : a ∈ Z3 ↔ ∃ j, hN ≤ j ∧ j < hN + 3 ∧ rowN j = a := by
  unfold Z3; simp [and_assoc]

theorem card_Z3 : Z3.card = 3 := by
  unfold Z3; rw [Finset.card_image_of_injective _ rowN_injective, Nat.card_Ico]; omegaN

theorem Z3_sub_goodRows : Z3 ⊆ slabN.goodRows := by
  intro a ha; obtain ⟨j, h1, h2, rfl⟩ := mem_Z3.1 ha
  exact rowN_mem_goodRows h1 (by have := hN_lt_WN; omegaN)

/-- `(𝓢'',𝓟'')` is the path of the alternative `side = false` of `clm:stage2-step1` (entered along
`𝓕_ret`, missed by `𝓒`). -/
theorem isStep1Path_pN : slabN.IsStep1Path pN false := by
  refine ⟨isWLPath_pN, pN_slab, ?_, enteredD2_of ?_, ?_⟩
  · refine enteredD1_of (fun j => fwdL (LpN + 1) j) (fun j hj => fwdL_mem_Fret ?_) ?_ ?_ ?_
    · have := hN_ge; omegaN
    · intro j hj j' hj' h; exact fwdL_injective _ h
    · intro j hj; rw [fwd_inter_A hj]; rfl
    · intro j hj; rw [fwd_inter_B hj]; rfl
  · intro P hP
    rw [show slabN.Xfam false = slabN.Fret from rfl, FretN] at hP
    obtain ⟨j, -, rfl⟩ := mem_FN.1 hP; exact fwdL_key _ _
  · refine missedD3_of Z3_sub_goodRows (by rw [card_Z3]) fun z hz => ?_
    obtain ⟨j, h1, -, rfl⟩ := mem_Z3.1 hz; exact row_disjoint_pN h1

/-! ## The return choice and the terminals -/

/-- The labels `b_j = (perN+2, j-1, B)`, `c_j = (perN+1, j-1, A)`, the paths `X_j = X'_j` (the forward
path of slot `j - 1`) and `Y_j` (the row of slot `w₂' + j - 1`). -/
def cN : ReturnChoice V3 :=
  ⟨fun j => (2 + perN, j - 1, true), fun j => (1 + perN, j - 1, false),
    fun j => fwdL (LpN + 1) (j - 1), fun j => fwdL (LpN + 1) (j - 1), fun j => rowN (hN + (j - 1))⟩

/-- The terminals: `x_j`, `y_j` in the bands `j` and `3 + j` of `W^∘`, `y'_j`, `x'_j` in the bands `j`
and `3 + j` of `W₀`. -/
def tmN : Terminals V3 :=
  ⟨fun j => (769 * perN + (j - 1) * 3 + 1, j - 1, false),
    fun j => (769 * perN + (3 + j - 1) * 3 + 1, hN + (j - 1), false),
    fun j => ((j - 1) * 3 + 1, hN + (j - 1), false),
    fun j => ((3 + j - 1) * 3 + 1, j - 1, false)⟩

theorem Icc13 {j : ℕ} (hj : j ∈ (Finset.Icc 1 3 : Set ℕ)) : 1 ≤ j ∧ j ≤ 3 := by
  simpa using hj

theorem fwd_mem_of {j : ℕ} {v : V3} (h1 : v.1 ≤ LpN) (h2 : v.2.1 = j) : v ∈ fwdL (LpN + 1) j :=
  mem_fwdL.2 ⟨by omega, h2⟩

theorem isReturnChoiceN : slabN.IsReturnChoice pN false cN := by
  have hW := hN_lt_WN; have hh := hN_ge; have hL := perN_two_le
  change Set.BijOn cN.bv (Finset.Icc 1 3 : Set ℕ) (clB 3 (2 + perN) : Set V3) ∧
    Set.BijOn cN.cv (Finset.Icc 1 3 : Set ℕ) (clA 3 (1 + perN) : Set V3) ∧
    (∀ j ∈ Finset.Icc 1 3, cN.X j ∈ slabN.Fret ∧ cN.bv j ∈ cN.X j) ∧
    Set.InjOn cN.X (Finset.Icc 1 3 : Set ℕ) ∧
    (∀ j ∈ Finset.Icc 1 3, cN.X' j ∈ slabN.Fret ∧ cN.cv j ∈ cN.X' j) ∧
    Set.InjOn cN.X' (Finset.Icc 1 3 : Set ℕ) ∧
    (∀ j ∈ Finset.Icc 1 3, cN.Y j ∈ slabN.goodRows ∧
      Disjoint (cN.Y j).toFinset (pN.part 1 2).verts) ∧
    Set.InjOn cN.Y (Finset.Icc 1 3 : Set ℕ)
  simp only [Finset.coe_Icc, Finset.mem_Icc]
  refine ⟨⟨fun j hj => ?_, fun j hj j' hj' h => ?_, fun v hv => ?_⟩,
    ⟨fun j hj => ?_, fun j hj j' hj' h => ?_, fun v hv => ?_⟩,
    fun j hj => ⟨?_, ?_⟩, fun j hj j' hj' h => ?_, fun j hj => ⟨?_, ?_⟩, fun j hj j' hj' h => ?_,
    fun j hj => ⟨?_, ?_⟩, fun j hj j' hj' h => ?_⟩
  · rw [Finset.mem_coe, mem_clB]; rw [Set.mem_Icc] at hj
    exact ⟨rfl, show j - 1 < 3 by omega, rfl⟩
  · rw [Set.mem_Icc] at hj hj'; simp only [cN, Prod.mk.injEq] at h; omega
  · rw [Finset.mem_coe, mem_clB] at hv
    refine ⟨v.2.1 + 1, by simp only [Set.mem_Icc]; omega, ?_⟩
    obtain ⟨a, b, c⟩ := v; simp only at hv; simp [cN, hv.1, hv.2.2]
  · rw [Finset.mem_coe, mem_clA]; rw [Set.mem_Icc] at hj
    exact ⟨rfl, show j - 1 < 3 by omega, rfl⟩
  · rw [Set.mem_Icc] at hj hj'; simp only [cN, Prod.mk.injEq] at h; omega
  · rw [Finset.mem_coe, mem_clA] at hv
    refine ⟨v.2.1 + 1, by simp only [Set.mem_Icc]; omega, ?_⟩
    obtain ⟨a, b, c⟩ := v; simp only at hv; simp [cN, hv.1, hv.2.2]
  · exact fwdL_mem_Fret (show j - 1 < hN by omegaN)
  · exact fwd_mem_of (show 2 + perN ≤ LpN by omegaN) rfl
  · rw [Set.mem_Icc] at hj hj'; simp only [cN] at h
    have := @fwdL_injective LpN (j - 1) (j' - 1) h; omega
  · exact fwdL_mem_Fret (show j - 1 < hN by omegaN)
  · exact fwd_mem_of (show 1 + perN ≤ LpN by omegaN) rfl
  · rw [Set.mem_Icc] at hj hj'; simp only [cN] at h
    have := @fwdL_injective LpN (j - 1) (j' - 1) h; omega
  · exact rowN_mem_goodRows (Nat.le_add_right _ _) (show hN + (j - 1) < WN by omegaN)
  · exact row_disjoint_pN (Nat.le_add_right _ _)
  · rw [Set.mem_Icc] at hj hj'; simp only [cN] at h
    have := @rowN_injective (hN + (j - 1)) (hN + (j' - 1)) h; omegaN

theorem slabN_BU (p : ℕ) :
    slabN.BU false p = (769 * perN + (p - 1) * 3 + 1, 769 * perN + (p - 1) * 3 + 2) := by
  show slabN.layout.band (slabN.cP + 1) 0 p = _
  rw [slabN_layout, slabN_cP, layN_band]; simp

theorem slabN_BU' (p : ℕ) : slabN.BU' false p = ((p - 1) * 3 + 1, (p - 1) * 3 + 2) := by
  show slabN.layout.band 0 0 p = _
  rw [slabN_layout, layN_band]; simp

theorem isTerminalsN : slabN.IsTerminals false cN tmN := by
  intro j hj
  have hj' : 1 ≤ j ∧ j ≤ 3 := Finset.mem_Icc.1 hj
  have hW := hN_lt_WN; have hh := hN_ge; have hL := LpN_gt; have h3 := three_lt_WN
  rw [show slabN.w0 = 3 from rfl, slabN_BU, slabN_BU, slabN_BU', slabN_BU']
  simp only [cN, tmN, slabN_liesIn]
  refine ⟨⟨fwd_mem_of (by omega) rfl, ⟨by omega, by omegaN⟩, by omega, by omega⟩,
    ⟨?_, ⟨by omega, by omegaN⟩, by omega, by omega⟩,
    ⟨?_, ⟨by omega, by omegaN⟩, by omega, by omega⟩,
    ⟨fwd_mem_of (by omega) rfl, ⟨by omega, by omegaN⟩, by omega, by omega⟩⟩
  · rw [mem_rowN]; right; refine ⟨_, ?_, rfl⟩
    rcases hj' with ⟨h1, h2⟩; interval_cases j <;> simp [rowIdx]
  · rw [mem_rowN]; right; refine ⟨_, ?_, rfl⟩
    rcases hj' with ⟨h1, h2⟩; interval_cases j <;> simp [rowIdx]

/-! ## The linkages `𝓜` and `𝓜'` -/

/-- The path of `𝓜` from `x_j` to `y_j` inside `D₀[W^∘]`: from `x_j` to the vertex of slot `w₂'+j-1` in
the same cluster, then forward along that slot. -/
def Mj (j : ℕ) : List V3 :=
  (769 * perN + (j - 1) * 3 + 1, j - 1, false) :: gseg (hN + (j - 1)) (769 * perN + (j - 1) * 3 + 1) 9

/-- The path of `𝓜'` from `y'_j` to `x'_j` inside `D₀[W₀]`. -/
def Mj' (j : ℕ) : List V3 :=
  gseg (hN + (j - 1)) ((j - 1) * 3 + 1) 9 ++ [((j - 1) * 3 + 1 + 9, j - 1, false)]

def MN : Finset (List V3) := (Finset.Icc 1 3).image Mj

def MN' : Finset (List V3) := (Finset.Icc 1 3).image Mj'

theorem slabN_U : slabN.U false = (769 * perN + 1, 769 * perN + 27648) := by
  show slabN.layout.window (slabN.cP + 1) 0 = _
  rw [slabN_layout, slabN_cP, layN_window]

theorem slabN_U' : slabN.U' false = (1, 27648) := by
  show slabN.layout.window 0 0 = _
  rw [slabN_layout, layN_window]; simp

theorem slot_Mj {j : ℕ} {v : V3} (hv : v ∈ Mj j) : v.2.1 = j - 1 ∨ v.2.1 = hN + (j - 1) := by
  rcases List.mem_cons.1 hv with rfl | hv
  · left; rfl
  · right; exact (mem_gseg hv).2.2.1

theorem slot_Mj' {j : ℕ} {v : V3} (hv : v ∈ Mj' j) : v.2.1 = j - 1 ∨ v.2.1 = hN + (j - 1) := by
  rcases List.mem_append.1 hv with hv | hv
  · right; exact (mem_gseg hv).2.2.1
  · rw [List.mem_singleton] at hv; subst hv; exact Or.inl rfl

theorem isXYLinkage_MN : IsXYLinkage (slabN.D0On (slabN.U false)) ((Finset.Icc 1 slabN.w0).image tmN.x)
    ((Finset.Icc 1 slabN.w0).image tmN.y) MN := by
  have hW := hN_lt_WN; have hh := hN_ge; have hL := LpN_gt
  rw [slabN_U, Stage2Normal.D0On]
  refine ⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, fun Q hQ => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hQ
    have hj' := Finset.mem_Icc.1 hj
    show IsPath ((baseD WN 0).part (769 * perN + 1) (769 * perN + 27648)) _
    refine IsPath.cons (isPath_gseg (t := hN + (j - 1)) (a := 769 * perN + (j - 1) * 3 + 1)
      (lo := 769 * perN + 1) (hi := 769 * perN + 27648) (by omegaN) (by omegaN) 9 (by omegaN))
      (gseg_head _ _ _) ?_ ?_
    · rw [mem_part_arcs]
      refine Or.inl ⟨769 * perN + (j - 1) * 3 + 1, by omegaN, by omegaN, ?_, ?_, ?_⟩
      · rw [mem_clV]; simp; omegaN
      · rw [mem_clV]; simp; omegaN
      · simp; omegaN
    · intro h; have := (mem_gseg h).2.2.1; simp at this; omegaN
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨j', hj'', rfl⟩ := Finset.mem_image.1 hQ'
    have h1 := Finset.mem_Icc.1 hj; have h2 := Finset.mem_Icc.1 hj''
    have hjj : j ≠ j' := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]; intro v hv hv'
    rw [List.mem_toFinset] at hv hv'
    rcases slot_Mj hv with e | e <;> rcases slot_Mj hv' with e' | e' <;> omegaN
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hQ
    refine ⟨⟨_, Finset.mem_image.2 ⟨j, by rwa [show slabN.w0 = 3 from rfl], rfl⟩, rfl⟩,
      ⟨_, Finset.mem_image.2 ⟨j, by rwa [show slabN.w0 = 3 from rfl], rfl⟩, ?_⟩⟩
    have hj' := Finset.mem_Icc.1 hj
    rw [Mj, endsAt_cons_of_ne_nil (gseg_ne_nil _ _ _)]
    have : tmN.y j = (769 * perN + (j - 1) * 3 + 1 + 9, hN + (j - 1), false) := by
      simp only [tmN, Prod.mk.injEq, and_true]; omegaN
    rw [this]; exact gseg_last _ _ _

theorem card_MN : MN.card = 3 := by
  rw [MN, Finset.card_image_of_injOn, Nat.card_Icc]
  intro j hj j' hj' h
  have h1 := Finset.mem_Icc.1 hj; have h2 := Finset.mem_Icc.1 hj'
  simp only [Mj, List.cons.injEq, Prod.mk.injEq] at h; omegaN

theorem isXYLinkage_MN' : IsXYLinkage (slabN.D0On (slabN.U' false))
    ((Finset.Icc 1 slabN.w0).image tmN.y') ((Finset.Icc 1 slabN.w0).image tmN.x') MN' := by
  have hW := hN_lt_WN; have hh := hN_ge
  rw [slabN_U', Stage2Normal.D0On]
  refine ⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, fun Q hQ => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hQ
    have hj' := Finset.mem_Icc.1 hj
    show IsPath ((baseD WN 0).part 1 27648) _
    refine IsPath.append (isPath_gseg (t := hN + (j - 1)) (a := (j - 1) * 3 + 1) (lo := 1)
      (hi := 27648) (by omegaN) (by omegaN) 9 (by omegaN)) ?_
      (gseg_last _ _ _) rfl ?_ ?_
    · rw [Paper.Checks.LibCopy.isPath_singleton_iff, mem_part_verts]; simp; omegaN
    · rw [mem_part_arcs]
      refine Or.inl ⟨(j - 1) * 3 + 1 + 9, by omegaN, by omegaN, ?_, ?_, ?_⟩
      · rw [mem_clV]; simp; omegaN
      · rw [mem_clV]; simp; omegaN
      · simp; omegaN
    · intro v hv hv'; simp at hv'; subst hv'; have := (mem_gseg hv).2.2.1; simp at this; omegaN
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨j', hj'', rfl⟩ := Finset.mem_image.1 hQ'
    have h1 := Finset.mem_Icc.1 hj; have h2 := Finset.mem_Icc.1 hj''
    have hjj : j ≠ j' := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]; intro v hv hv'
    rw [List.mem_toFinset] at hv hv'
    rcases slot_Mj' hv with e | e <;> rcases slot_Mj' hv' with e' | e' <;> omegaN
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hQ
    have hj' := Finset.mem_Icc.1 hj
    refine ⟨⟨_, Finset.mem_image.2 ⟨j, by rwa [show slabN.w0 = 3 from rfl], rfl⟩, ?_⟩,
      ⟨_, Finset.mem_image.2 ⟨j, by rwa [show slabN.w0 = 3 from rfl], rfl⟩, ?_⟩⟩
    · exact StartsAt.append (gseg_head _ _ _) _
    · show EndsAt (_ ++ [_]) _
      simp only [tmN, EndsAt, List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.some.injEq, Prod.mk.injEq, and_true]
      omegaN

theorem card_MN' : MN'.card = 3 := by
  rw [MN', Finset.card_image_of_injOn, Nat.card_Icc]
  intro j hj j' hj' h
  have h1 := Finset.mem_Icc.1 hj; have h2 := Finset.mem_Icc.1 hj'
  have := congrArg List.head? h
  rw [show (Mj' j).head? = some ((j - 1) * 3 + 1, hN + (j - 1), false) from
      StartsAt.append (gseg_head _ _ _) _,
    show (Mj' j').head? = some ((j' - 1) * 3 + 1, hN + (j' - 1), false) from
      StartsAt.append (gseg_head _ _ _) _] at this
  simp at this; omegaN

/-! ## Return walks for `thm_closing.step_close` -/

/-- The return walk of `j ∈ [1,3]`: from `b_j = (perN+2, j-1, B)` forward along the slot `j - 1` to the
cluster `ℓ'`, to the start of the row of slot `w₂' + j - 1`, back along this row to the cluster `0`,
forward along the slot of the row to the cluster `perN + 1`, and to `c_j = (perN+1, j-1, A)`. -/
def LamN (j : ℕ) : List V3 :=
  (2 + perN, j - 1, true) :: (gseg (j - 1) (3 + perN) (LpN - (3 + perN)) ++
    (concat (rowN (hN + (j - 1))) (gseg (hN + (j - 1)) 0 (1 + perN)) ++ [(1 + perN, j - 1, false)]))

theorem getElem?_first_of_not_mem {b : V3} {rest : List V3} (hb : b ∉ rest) {k : ℕ}
    (h : (b :: rest)[k]? = some b) : k = 0 := by
  rcases k with _ | k
  · rfl
  · rw [List.getElem?_cons_succ] at h; exact absurd (List.mem_of_getElem? h) hb

theorem getElem?_last_of_not_mem {c : V3} {pre : List V3} (hc : c ∉ pre) {k : ℕ}
    (h : (pre ++ [c])[k]? = some c) : k + 1 = (pre ++ [c]).length := by
  have hk : k < (pre ++ [c]).length := (List.getElem?_eq_some_iff.1 h).1
  by_cases hk' : k < pre.length
  · rw [List.getElem?_append_left hk'] at h; exact absurd (List.mem_of_getElem? h) hc
  · simp at hk ⊢; omega

theorem Dbar_arc {e : V3 × V3} (he : e ∈ D0N.arcs) : e ∈ slabN.Dbar.arcs :=
  Finset.mem_union_right _ he

theorem D0N_cluster_arc {i s s' : ℕ} {b b' : Bool} (hi : i ≤ LpN) (hs : s < WN) (hs' : s' < WN)
    (hne : (i, s, b) ≠ (i, s', b')) : ((i, s, b), (i, s', b')) ∈ D0N.arcs := by
  rw [D0N, mem_part_arcs]
  exact Or.inl ⟨i, Nat.zero_le _, hi, by rw [mem_clV]; exact ⟨by simp, hs⟩,
    by rw [mem_clV]; exact ⟨by simp, hs'⟩, hne⟩

theorem lamN_props {j : ℕ} (hj : 1 ≤ j ∧ j ≤ 3) :
    IsWalk slabN.Dbar (LamN j) ∧ StartsAt (LamN j) (2 + perN, j - 1, true) ∧
      EndsAt (LamN j) (1 + perN, j - 1, false) ∧ VisitsOnlyAtEnds (LamN j) (pN.part 1 2).verts := by
  have hW := hN_lt_WN; have hh := hN_ge; have hL := perN_two_le; have h3 := three_lt_WN
  set s := j - 1 with hs
  set t := hN + (j - 1) with ht
  have hsW : s < WN := by omegaN
  have htW : t < WN := by omegaN
  have hA : IsPath D0N (gseg s (3 + perN) (LpN - (3 + perN))) :=
    isPath_gseg hsW (Nat.zero_le _) _ (by omegaN)
  have hC : IsPath D0N (gseg t 0 (1 + perN)) := isPath_gseg htW le_rfl _ (by omegaN)
  have hrow : rowN t ∈ R0N := mem_R0N.2 ⟨t, by omegaN, htW, rfl⟩
  have hB : IsWalk slabN.Dbar (rowN t) :=
    IsWalk.mono (isSubgraph_union_left _ _) (isLinkage_R0N.1 _ hrow).1
  have hBC : IsWalk slabN.Dbar (concat (rowN t) (gseg t 0 (1 + perN))) :=
    Paper.Checks.LibCopy.IsWalk.concat hB (IsWalk.mono (isSubgraph_union_right _ _) hC.1) (rowN_last t)
      (gseg_head t 0 _)
  have hBCe : EndsAt (concat (rowN t) (gseg t 0 (1 + perN))) (1 + perN, t, false) := by
    have := Paper.Checks.LibCopy.EndsAt.concat (rowN_last t) (gseg_head t 0 (1 + perN))
      (gseg_last t 0 (1 + perN))
    simpa using this
  have hBCs : StartsAt (concat (rowN t) (gseg t 0 (1 + perN))) (LpN, t, true) :=
    Paper.Checks.LibCopy.StartsAt.concat (rowN_head t) _
  have hc : (1 + perN, s, false) ∈ slabN.Dbar.verts :=
    Finset.mem_union_right _ (mem_D0N_verts.2 ⟨by omegaN, hsW⟩)
  have hX : IsWalk slabN.Dbar (concat (rowN t) (gseg t 0 (1 + perN)) ++ [(1 + perN, s, false)]) :=
    IsWalk.append hBC (isWalk_singleton hc) hBCe rfl
      (Dbar_arc (D0N_cluster_arc (by omegaN) htW hsW (by simp; omegaN)))
  have hAe : EndsAt (gseg s (3 + perN) (LpN - (3 + perN))) (LpN, s, false) := by
    have := gseg_last s (3 + perN) (LpN - (3 + perN))
    rwa [show 3 + perN + (LpN - (3 + perN)) = LpN by omegaN] at this
  have hAll : IsWalk slabN.Dbar (gseg s (3 + perN) (LpN - (3 + perN)) ++
      (concat (rowN t) (gseg t 0 (1 + perN)) ++ [(1 + perN, s, false)])) :=
    IsWalk.append (IsWalk.mono (isSubgraph_union_right _ _) hA.1) hX hAe (StartsAt.append hBCs _)
      (Dbar_arc (D0N_cluster_arc le_rfl hsW htW (by simp)))
  -- memberships
  have memA : ∀ v ∈ gseg s (3 + perN) (LpN - (3 + perN)), 3 + perN ≤ v.1 := fun v hv =>
    (mem_gseg hv).1
  have memBC : ∀ v ∈ concat (rowN t) (gseg t 0 (1 + perN)), v.2.1 = t := by
    intro v hv
    rcases (mem_concat (rowN_last t) (gseg_head t 0 _)).1 hv with hv | hv
    · exact (rowN_le hv).2
    · exact (mem_gseg hv).2.2.1
  refine ⟨IsWalk.cons hAll (StartsAt.append (gseg_head _ _ _) _)
      (Dbar_arc ?_), rfl, ?_, ?_⟩
  · rw [D0N, mem_part_arcs]
    exact Or.inr ⟨2 + perN, Nat.zero_le _, by omegaN, s, hsW, by simp; omegaN⟩
  · rw [LamN, endsAt_cons_of_ne_nil (by simp)]
    have hcE : EndsAt [(1 + perN, j - 1, false)] (1 + perN, j - 1, false) := rfl
    exact EndsAt.append (EndsAt.append hcE _) _
  · intro k v hk hv
    rw [pN_part_verts] at hv
    have hvm := List.mem_of_getElem? hk
    rw [LamN, List.mem_cons, List.mem_append, List.mem_append, List.mem_singleton] at hvm
    rcases hvm with rfl | hvA | hvBC | rfl
    · left
      refine getElem?_first_of_not_mem ?_ hk
      intro hb
      rw [List.mem_append, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | hb | hb
      · have := memA _ hb; simp at this
      · have := memBC _ hb; simp at this; omegaN
      · simp at hb
    · have := memA _ hvA; omegaN
    · have := memBC _ hvBC; omegaN
    · right
      have heq : LamN j = ((2 + perN, s, true) :: (gseg s (3 + perN) (LpN - (3 + perN)) ++
          concat (rowN t) (gseg t 0 (1 + perN)))) ++ [(1 + perN, s, false)] := by
        simp only [LamN, List.cons_append, List.append_assoc]; rfl
      rw [heq] at hk ⊢
      refine getElem?_last_of_not_mem ?_ hk
      intro hc'
      rw [List.mem_cons, List.mem_append] at hc'
      rcases hc' with hc' | hc' | hc'
      · simp at hc'
      · have := memA _ hc'; simp at this
      · have := memBC _ hc'; simp at this; omegaN

/-- The family of the three return walks. -/
def WN3 : Finset (List V3) := (Finset.Icc 1 3).image LamN

theorem LamN_head (j : ℕ) : (LamN j).head? = some (2 + perN, j - 1, true) := rfl

theorem card_WN3 : WN3.card = 3 := by
  rw [WN3, Finset.card_image_of_injOn, Nat.card_Icc]
  intro j hj j' hj' h
  have h1 := Finset.mem_Icc.1 hj; have h2 := Finset.mem_Icc.1 hj'
  have := congrArg List.head? h
  rw [LamN_head, LamN_head] at this
  simp at this; omega

end Paper.Checks.S2b

/-! ## The witnesses -/

namespace Paper.Checks

open Paper.Defs Paper.Lib Paper.Checks.S2b

/-- Hypotheses of `thm_closing.step_choose_paths`: the path of `clm:stage2-step1` (alternative
`side = false`). -/
theorem thm_closing_step_choose_paths_hyps :
    ∃ (τ : Stage2Slab V3) (p : WLData V3) (side : Bool), τ.IsStep1Path p side :=
  ⟨slabN, pN, false, isStep1Path_pN⟩

/-- Hypotheses of `thm_closing.step_terminals`: the path, the chosen paths and the terminals. -/
theorem thm_closing_step_terminals_hyps :
    ∃ (τ : Stage2Slab V3) (p : WLData V3) (side : Bool) (c : ReturnChoice V3) (tm : Terminals V3),
      τ.IsStep1Path p side ∧ τ.IsReturnChoice p side c ∧ τ.IsTerminals side c tm :=
  ⟨slabN, pN, false, cN, tmN, isStep1Path_pN, isReturnChoiceN, isTerminalsN⟩

/-- Hypotheses of `thm_closing.step_routing` (as for `thm_closing.step_terminals`). -/
theorem thm_closing_step_routing_hyps :
    ∃ (τ : Stage2Slab V3) (p : WLData V3) (side : Bool) (c : ReturnChoice V3) (tm : Terminals V3),
      τ.IsStep1Path p side ∧ τ.IsReturnChoice p side c ∧ τ.IsTerminals side c tm :=
  thm_closing_step_terminals_hyps

/-- The hypotheses shared by `thm_closing.step_walks`, `.step_visit_ends`, `.step_congestion` and
`.step_in_barD`: the path, the choices, the terminals and the linkages `𝓜`, `𝓜'` of order `w₀`. -/
theorem stage2b_closing_walk_hyps :
    ∃ (τ : Stage2Slab V3) (p : WLData V3) (side : Bool) (c : ReturnChoice V3) (tm : Terminals V3)
      (M M' : Finset (List V3)),
      τ.IsStep1Path p side ∧ τ.IsReturnChoice p side c ∧ τ.IsTerminals side c tm ∧
      IsXYLinkage (τ.D0On (τ.U side)) ((Finset.Icc 1 τ.w0).image tm.x)
        ((Finset.Icc 1 τ.w0).image tm.y) M ∧ M.card = τ.w0 ∧
      IsXYLinkage (τ.D0On (τ.U' side)) ((Finset.Icc 1 τ.w0).image tm.y')
        ((Finset.Icc 1 τ.w0).image tm.x') M' ∧ M'.card = τ.w0 :=
  ⟨slabN, pN, false, cN, tmN, MN, MN', isStep1Path_pN, isReturnChoiceN, isTerminalsN,
    isXYLinkage_MN, card_MN, isXYLinkage_MN', card_MN'⟩

/-- Hypotheses of `thm_closing.step_walks`. -/
theorem thm_closing_step_walks_hyps :
    ∃ (τ : Stage2Slab V3) (p : WLData V3) (side : Bool) (c : ReturnChoice V3) (tm : Terminals V3)
      (M M' : Finset (List V3)),
      τ.IsStep1Path p side ∧ τ.IsReturnChoice p side c ∧ τ.IsTerminals side c tm ∧
      IsXYLinkage (τ.D0On (τ.U side)) ((Finset.Icc 1 τ.w0).image tm.x)
        ((Finset.Icc 1 τ.w0).image tm.y) M ∧ M.card = τ.w0 ∧
      IsXYLinkage (τ.D0On (τ.U' side)) ((Finset.Icc 1 τ.w0).image tm.y')
        ((Finset.Icc 1 τ.w0).image tm.x') M' ∧ M'.card = τ.w0 := stage2b_closing_walk_hyps

/-- Hypotheses of `thm_closing.step_visit_ends`. -/
theorem thm_closing_step_visit_ends_hyps :
    ∃ (τ : Stage2Slab V3) (p : WLData V3) (side : Bool) (c : ReturnChoice V3) (tm : Terminals V3)
      (M M' : Finset (List V3)),
      τ.IsStep1Path p side ∧ τ.IsReturnChoice p side c ∧ τ.IsTerminals side c tm ∧
      IsXYLinkage (τ.D0On (τ.U side)) ((Finset.Icc 1 τ.w0).image tm.x)
        ((Finset.Icc 1 τ.w0).image tm.y) M ∧ M.card = τ.w0 ∧
      IsXYLinkage (τ.D0On (τ.U' side)) ((Finset.Icc 1 τ.w0).image tm.y')
        ((Finset.Icc 1 τ.w0).image tm.x') M' ∧ M'.card = τ.w0 := stage2b_closing_walk_hyps

/-- Hypotheses of `thm_closing.step_congestion`. -/
theorem thm_closing_step_congestion_hyps :
    ∃ (τ : Stage2Slab V3) (p : WLData V3) (side : Bool) (c : ReturnChoice V3) (tm : Terminals V3)
      (M M' : Finset (List V3)),
      τ.IsStep1Path p side ∧ τ.IsReturnChoice p side c ∧ τ.IsTerminals side c tm ∧
      IsXYLinkage (τ.D0On (τ.U side)) ((Finset.Icc 1 τ.w0).image tm.x)
        ((Finset.Icc 1 τ.w0).image tm.y) M ∧ M.card = τ.w0 ∧
      IsXYLinkage (τ.D0On (τ.U' side)) ((Finset.Icc 1 τ.w0).image tm.y')
        ((Finset.Icc 1 τ.w0).image tm.x') M' ∧ M'.card = τ.w0 := stage2b_closing_walk_hyps

/-- Hypotheses of `thm_closing.step_in_barD`. -/
theorem thm_closing_step_in_barD_hyps :
    ∃ (τ : Stage2Slab V3) (p : WLData V3) (side : Bool) (c : ReturnChoice V3) (tm : Terminals V3)
      (M M' : Finset (List V3)),
      τ.IsStep1Path p side ∧ τ.IsReturnChoice p side c ∧ τ.IsTerminals side c tm ∧
      IsXYLinkage (τ.D0On (τ.U side)) ((Finset.Icc 1 τ.w0).image tm.x)
        ((Finset.Icc 1 τ.w0).image tm.y) M ∧ M.card = τ.w0 ∧
      IsXYLinkage (τ.D0On (τ.U' side)) ((Finset.Icc 1 τ.w0).image tm.y')
        ((Finset.Icc 1 τ.w0).image tm.x') M' ∧ M'.card = τ.w0 := stage2b_closing_walk_hyps

/-- Hypotheses of `thm_closing.step_close`: the path of `clm:stage2-step1` and a family of `w₀` walks of
`D̄` from distinct vertices of `B(S''_ℓ)` to distinct vertices of `A(S''₁)`, of congestion at most `3`,
visiting `D''` only at their ends. -/
theorem thm_closing_step_close_hyps :
    ∃ (τ : Stage2Slab V3) (p : WLData V3) (side : Bool) (W : Finset (List V3)),
      τ.IsStep1Path p side ∧ W.card = τ.w0 ∧ (∀ Λ ∈ W, IsWalk τ.Dbar Λ) ∧
      (∀ Λ ∈ W, ∃ b ∈ p.B τ.ℓ, StartsAt Λ b) ∧ Set.InjOn List.head? (W : Set (List V3)) ∧
      (∀ Λ ∈ W, ∃ a ∈ p.A 1, EndsAt Λ a) ∧ Set.InjOn List.getLast? (W : Set (List V3)) ∧
      CongestionAtMost W 3 ∧ (∀ Λ ∈ W, VisitsOnlyAtEnds Λ (p.part 1 τ.ℓ).verts) := by
  refine ⟨slabN, pN, false, WN3, isStep1Path_pN, card_WN3, fun Λ hΛ => ?_, fun Λ hΛ => ?_,
    fun Λ hΛ Λ' hΛ' h => ?_, fun Λ hΛ => ?_, fun Λ hΛ Λ' hΛ' h => ?_, fun v => ?_, fun Λ hΛ => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hΛ; exact (lamN_props (Finset.mem_Icc.1 hj)).1
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hΛ
    have hj' := Finset.mem_Icc.1 hj
    refine ⟨_, ?_, (lamN_props hj').2.1⟩
    show _ ∈ clB 3 (2 + perN); rw [mem_clB]; exact ⟨rfl, show j - 1 < 3 by omega, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hΛ)
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hΛ')
    have h1 := Finset.mem_Icc.1 hj; have h2 := Finset.mem_Icc.1 hj'
    rw [LamN_head, LamN_head] at h; simp at h
    rw [show j = j' by omega]
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hΛ
    have hj' := Finset.mem_Icc.1 hj
    refine ⟨_, ?_, (lamN_props hj').2.2.1⟩
    show _ ∈ clA 3 (1 + perN); rw [mem_clA]; exact ⟨rfl, show j - 1 < 3 by omega, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hΛ)
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hΛ')
    have h1 := Finset.mem_Icc.1 hj; have h2 := Finset.mem_Icc.1 hj'
    rw [(lamN_props h1).2.2.1, (lamN_props h2).2.2.1] at h; simp at h
    rw [show j = j' by omega]
  · exact (Finset.card_filter_le _ _).trans (by rw [card_WN3])
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hΛ; exact (lamN_props (Finset.mem_Icc.1 hj)).2.2.2

/-- The lines of the slots `0, 1, 2` enter `(𝓢'',𝓟'')` along a family `X` that contains them and
whose paths follow the order of the forward paths. -/
theorem stage2b_entered_lines {X : Finset (List V3)} (hX : ∀ j < 3, lineN j ∈ X)
    (hkey : ∀ P ∈ X, P.Pairwise (fun u v => keyN u < keyN v)) :
    EnteredD1 pN 3 1 2 X ∧ EnteredD2 pN 1 2 X := by
  refine ⟨enteredD1_of lineN hX (fun j hj j' hj' h => lineN_injOn' (by omega) (by omega) h)
    (fun j hj => by rw [line_inter_A hj]; rfl) (fun j hj => by rw [line_inter_B hj]; rfl),
    enteredD2_of hkey⟩

theorem stage2b_ZN_disjoint {z : List V3} (hz : z ∈ ZN) : Disjoint z.toFinset (pN.part 1 2).verts := by
  obtain ⟨j, h1, -, rfl⟩ := mem_ZN.1 hz
  exact Finset.disjoint_of_subset_left (fun v hv => List.mem_toFinset.2
    (mem_slabSub.1 (List.mem_toFinset.1 hv)).1) (row_disjoint_pN h1)

/-- Hypotheses of `clm_stage2_step1.step_superset`, first case: the hole `(𝓛, 𝓡₂)` and a path of
well-linked sets entered along `𝓛` and missed by `𝓡₂^-`. -/
theorem clm_stage2_step1_step_superset_hyps :
    ∃ (τ : Stage2Slab V3) (p : WLData V3),
      (∃ Lc R2, τ.IsHole Lc R2 ∧ IsWLPath τ.Dbar p τ.w0 1 τ.ℓ ∧ (p.part 1 τ.ℓ).verts ⊆ τ.slab ∧
        (IsEnteredMissed p τ.w0 1 τ.ℓ Lc (τ.slabSubs R2) ∨
          IsEnteredMissed p τ.w0 1 τ.ℓ (τ.slabSubs R2) Lc)) ∨
      (∃ T ⊆ τ.Cminus, IsWLPath (linkGraph (T ∪ τ.Vcal)) p τ.w0 1 τ.ℓ ∧
        (IsEnteredMissed p τ.w0 1 τ.ℓ T τ.Vcal ∨ IsEnteredMissed p τ.w0 1 τ.ℓ τ.Vcal T)) := by
  refine ⟨slabN, pN, Or.inl ⟨LcN, R2N, isHoleN, isWLPath_pN, pN_slab, Or.inl ?_⟩⟩
  have he := stage2b_entered_lines (X := LcN) (fun j hj => mem_LcN.2 ⟨j, by omega, rfl⟩)
    (fun P hP => by obtain ⟨j, -, rfl⟩ := mem_LcN.1 hP; exact lineN_key j)
  refine ⟨he.1, he.2, missedD3_of (Z' := ZN) (fun z hz => ?_) (by rw [card_ZN]) fun z hz =>
    stage2b_ZN_disjoint hz⟩
  obtain ⟨j, h1, h2, rfl⟩ := mem_ZN.1 hz
  exact Finset.mem_image.2 ⟨rowN j, mem_R2N.2 ⟨j, h1, by omegaN, rfl⟩, rfl⟩

/-- Hypotheses of `clm_stage2_step1.step_extension`: a path of well-linked sets of `D̄` inside the slab,
entered along `𝓥` and missed by `𝓒^-`. -/
theorem clm_stage2_step1_step_extension_hyps :
    ∃ (τ : Stage2Slab V3) (p : WLData V3), IsWLPath τ.Dbar p τ.w0 1 τ.ℓ ∧
      (p.part 1 τ.ℓ).verts ⊆ τ.slab ∧
      (IsEnteredMissed p τ.w0 1 τ.ℓ τ.Cminus τ.Vcal ∨ IsEnteredMissed p τ.w0 1 τ.ℓ τ.Vcal τ.Cminus) := by
  refine ⟨slabN, pN, isWLPath_pN, pN_slab, Or.inr ?_⟩
  have he := stage2b_entered_lines (X := slabN.Vcal)
    (fun j hj => by rw [VcalN]; exact Finset.mem_image.2 ⟨_, mem_FN.2 ⟨j, by have := hN_ge; omegaN,
      rfl⟩, rfl⟩)
    (fun P hP => by
      rw [VcalN] at hP; obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨j, -, rfl⟩ := mem_FN.1 hF; exact lineN_key j)
  refine ⟨he.1, he.2, missedD3_of (Z' := ZN) (fun z hz => ?_) (by rw [card_ZN]) fun z hz =>
    stage2b_ZN_disjoint hz⟩
  obtain ⟨j, h1, h2, rfl⟩ := mem_ZN.1 hz
  exact Finset.mem_image.2 ⟨rowN j, rowN_mem_goodRows h1 (by have := hN_lt_WN; omegaN), rfl⟩

end Paper.Checks
