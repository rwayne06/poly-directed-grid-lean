import Paper.Checks.Stage2bSetting

/-!
# Non-vacuity witnesses for `thm:hole` and its steps (Section 12, `sec:stage2-hole`)

In the instance of `Paper.Checks.Stage2bSetting` (`w = 1`, `ℓ = 2`, so `w₀ = 3`, `h₀ = 9216`,
`K₂ = 192`, `m₁ = 9437184`, `n₁ = 110592`, `L = 3`), this file builds:
* a hole `(𝓛, 𝓡₂)`: the slab subpaths of the forward paths of the slots `0, …, n₁-1` (the lines
  `lineN j`) and the rows of the slots `w₂', …, w₂'+n₁-1`, which use other slots;
* a kept family of sweeps of forward type: in the `k`-th middle stretch `T_k` (`1 ≤ k ≤ K₂`), one sweep in
  each of the first `m₁` windows, the path `swp c` through the vertices `(c, i, A)`, `i < h₀`, of the first
  cluster `c` of the window (clusters are complete digraphs); it meets exactly the lines of the slots
  `i < h₀`, in the order of the slots, and no row;
* the group `𝓩` of three slab subpaths of rows;
* the chains `(k, swp, {lines of the slots < h₀})` of the windowed web, and a sequence of four states with
  the choices `U_i` of the construction before `lem:seqpath`.
-/

namespace Paper.Checks.S2b

open Paper.Defs Paper.Lib Paper.Defs.WindowedWeb

/-! ## The hole -/

/-- The line of slot `j`: the slab subpath of the forward path of slot `j`. -/
def lineN (j : ℕ) : List V3 := slabN.slabSub (fwdL (LpN + 1) j)

theorem hN_lt_WN : hN + 110592 ≤ WN := by have := rN_ge; rw [WN_def]; omegaN

theorem mem_lineN {j : ℕ} {v : V3} :
    v ∈ lineN j ↔ v.2.1 = j ∧ v.2.1 < WN ∧ mN 0 + 1 ≤ v.1 ∧ v.1 < mN 768 + 1 := by
  rw [lineN, mem_slabSub, mem_fwdL, mem_slabN]
  have := perN_eq; have := LpN_eq; have := sN_ge
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩; exact ⟨h2, h4, h5, h6⟩
  · rintro ⟨h2, h4, h5, h6⟩
    unfold mN at h6
    have : v.1 ≤ LpN := by generalize v.1 = x at *; omegaN
    exact ⟨⟨by omegaN, h2⟩, this, h4, h5, h6⟩

theorem lineN_injOn : Set.InjOn lineN {j | j < WN} := fun _ hj _ _ h => slabSub_fwd_injective hj h

/-- The `n₁` lines of the hole. -/
@[irreducible] def LcN : Finset (List V3) := (Finset.range 110592).image lineN

/-- The `n₁` rows of the hole. -/
@[irreducible] def R2N : Finset (List V3) := (Finset.Ico hN (hN + 110592)).image rowN

theorem mem_LcN {x : List V3} : x ∈ LcN ↔ ∃ j < 110592, lineN j = x := by unfold LcN; simp

theorem mem_R2N {a : List V3} : a ∈ R2N ↔ ∃ j, hN ≤ j ∧ j < hN + 110592 ∧ rowN j = a := by
  unfold R2N; simp [and_assoc]

theorem card_LcN : LcN.card = 110592 := by
  unfold LcN
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro j hj j' hj' h
  have := hN_lt_WN; have := hN_ge
  exact lineN_injOn (show j < WN by simp at hj; omegaN) (show j' < WN by simp at hj'; omegaN) h

theorem slot_of_mem_slabSub_row {j : ℕ} {v : V3} (hv : v ∈ slabN.slabSub (rowN j)) : v.2.1 = j :=
  (rowN_le (mem_slabSub.1 hv).1).2

theorem slabN_cN1 : slabN.cN1 = 110592 := σN_cN1

theorem isHoleN : slabN.IsHole LcN R2N := by
  have hW := hN_lt_WN; have hh := hN_ge
  refine ⟨fun x hx => ?_, fun a ha => ?_, ?_, ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_LcN.1 hx
    rw [VcalN]; exact Finset.mem_image.2 ⟨_, mem_FN.2 ⟨j, by omegaN, rfl⟩, rfl⟩
  · obtain ⟨j, hj1, hj2, rfl⟩ := mem_R2N.1 ha
    exact rowN_mem_goodRows hj1 (by omegaN)
  · rw [card_LcN, slabN_cN1]
  · unfold R2N
    rw [Finset.card_image_of_injective _ rowN_injective, Nat.card_Ico, slabN_cN1]; omegaN
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨x, hx, hvx⟩ := mem_linkVerts.1 hv
    obtain ⟨j, hj, rfl⟩ := mem_LcN.1 hx
    obtain ⟨y, hy, hvy⟩ := mem_linkVerts.1 hv'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j', hj'1, hj'2, rfl⟩ := mem_R2N.1 ha
    have h1 := (mem_lineN.1 hvx).1; have h2 := slot_of_mem_slabSub_row hvy
    omegaN

/-! ## Sweeps -/

/-- The sweep through the vertices `(c, i, A)`, `i < h₀`, of the cluster `c`. -/
@[irreducible] def swp (c : ℕ) : List V3 := (List.range 9216).map (fun i => (c, i, false))

theorem mem_swp {c : ℕ} {v : V3} : v ∈ swp c ↔ v.1 = c ∧ v.2.1 < 9216 ∧ v.2.2 = false := by
  obtain ⟨a, b, d⟩ := v
  unfold swp
  simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl, rfl⟩; exact ⟨rfl, hi, rfl⟩
  · rintro ⟨rfl, hb, rfl⟩; exact ⟨b, hb, rfl, rfl, rfl⟩

theorem swp_nodup (c : ℕ) : (swp c).Nodup := by
  unfold swp; exact (List.nodup_range).map (fun i j h => by simpa using h)

theorem swp_getElem? {c i : ℕ} (hi : i < 9216) : (swp c)[i]? = some (c, i, false) := by
  unfold swp; rw [List.getElem?_map, List.getElem?_range hi]; rfl

theorem swp_getElem?_eq {c i : ℕ} {v : V3} (h : (swp c)[i]? = some v) : i < 9216 ∧ v = (c, i, false) := by
  unfold swp at h; rw [List.getElem?_map] at h
  have hi : i < 9216 := by
    by_contra hc; rw [List.getElem?_eq_none (by simp; omegaN)] at h; simp at h
  rw [List.getElem?_range hi] at h
  exact ⟨hi, (Option.some.inj h).symm⟩

/-- A list without repetitions inside one cluster of the base path is a path of every part of the base
path that contains that cluster. -/
theorem isPath_in_cluster {l : List V3} {c lo hi : ℕ} (hl : ∀ v ∈ l, v.1 = c ∧ v.2.1 < WN)
    (hnd : l.Nodup) (hne : l ≠ []) (hlo : lo ≤ c) (hhi : c ≤ hi) :
    IsPath ((baseD WN 0).part lo hi) l := by
  refine ⟨isWalk_iff_listArcs.2 ⟨hne, fun v hv => ?_, fun e he => ?_⟩, hnd⟩
  · rw [mem_part_verts]; have := hl v hv; omegaN
  · rw [mem_part_arcs]
    have h1 := hl _ (fst_mem_of_mem_listArcs he); have h2 := hl _ (snd_mem_of_mem_listArcs he)
    have hne' : e.1 ≠ e.2 := by
      have := List.Nodup.sublist (mem_listArcs.1 he).sublist hnd; simpa using this
    exact Or.inl ⟨c, hlo, hhi, by rw [mem_clV]; simp [h1], by rw [mem_clV]; simp [h2], hne'⟩

theorem isPath_swp {c lo hi : ℕ} (hlo : lo ≤ c) (hhi : c ≤ hi) :
    IsPath ((baseD WN 0).part lo hi) (swp c) := by
  have := hN_ge; have := hN_lt_WN
  refine isPath_in_cluster (fun v hv => ?_) (swp_nodup c) (by unfold swp; simp) hlo hhi
  have := mem_swp.1 hv; exact ⟨this.1, by omegaN⟩

/-- The first index of the window `kk` of the stretch `T_k`. -/
def wstart (k kk : ℕ) : ℕ := k * perN + kk * 27648 + 1

theorem wstart_slab {k kk : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 768) (hkk : kk < bN) :
    mN 0 + 1 ≤ wstart k kk ∧ wstart k kk < mN 768 + 1 := by
  have h1 : 1 * perN ≤ k * perN := Nat.mul_le_mul_right _ hk1
  have h2 : k * perN ≤ 768 * perN := Nat.mul_le_mul_right _ hk
  have h3 : (kk + 1) * 27648 ≤ bN * 27648 := Nat.mul_le_mul_right _ hkk
  have := perN_eq; have := sN_ge
  unfold wstart mN
  generalize k * perN = A at *
  constructor <;> omegaN

theorem lineN_mem_swp_iff {c j : ℕ} (hc0 : mN 0 + 1 ≤ c) (hc1 : c < mN 768 + 1) (hj : j < 9216)
    {v : V3} (hv : v ∈ swp c) : v ∈ lineN j ↔ v.2.1 = j := by
  have := hN_ge; have := hN_lt_WN
  have hv' := mem_swp.1 hv
  rw [mem_lineN]
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, by omegaN, by omegaN, by omegaN⟩

/-- The sweeps kept in the `k`-th kept stretch `T_k`: one in each of the first `m₁` windows. -/
@[irreducible] def QsN (k : ℕ) : Finset (List V3) := (Finset.range 9437184).image (fun kk => swp (wstart k kk))

/-- The group `𝓩`: the slab subpaths of three rows of the hole. -/
@[irreducible] def ZN : Finset (List V3) := (Finset.Ico hN (hN + 3)).image (fun j => slabN.slabSub (rowN j))

theorem numMet_LcN_swp {c : ℕ} (hc0 : mN 0 + 1 ≤ c) (hc1 : c < mN 768 + 1) :
    numMet LcN (swp c) = 9216 := by
  have hfil : LcN.filter (fun x => ∃ v ∈ swp c, v ∈ x) = (Finset.range 9216).image lineN := by
    ext x
    rw [Finset.mem_filter, mem_LcN]
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, v, hv, hvx⟩
      have hjv := (mem_lineN.1 hvx).1
      exact ⟨j, by have := (mem_swp.1 hv).2.1; omegaN, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨j, by omegaN, rfl⟩, (c, j, false), mem_swp.2 ⟨rfl, hj, rfl⟩, ?_⟩
      exact (lineN_mem_swp_iff hc0 hc1 hj (mem_swp.2 ⟨rfl, hj, rfl⟩)).2 rfl
  rw [numMet, hfil, Finset.card_image_of_injOn, Finset.card_range]
  intro j hj j' hj' h
  have := hN_ge; have := hN_lt_WN
  exact lineN_injOn (show j < WN by simp at hj; omegaN) (show j' < WN by simp at hj'; omegaN) h

theorem disjoint_swp_rowSub {c j : ℕ} (hj : hN ≤ j) :
    Disjoint (swp c).toFinset (slabN.slabSub (rowN j)).toFinset := by
  have := hN_ge
  rw [Finset.disjoint_left]; intro v hv hv'
  rw [List.mem_toFinset] at hv hv'
  have h1 := (mem_swp.1 hv).2.1; have h2 := slot_of_mem_slabSub_row hv'
  omegaN

theorem numMet_rows_swp (c : ℕ) : numMet (slabN.slabSubs R2N) (swp c) = 0 := by
  rw [numMet, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro x hx ⟨v, hv, hvx⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨j, hj1, -, rfl⟩ := mem_R2N.1 ha
  exact Finset.disjoint_left.1 (disjoint_swp_rowSub hj1) (List.mem_toFinset.2 hv)
    (List.mem_toFinset.2 hvx)

theorem swp_injective : Function.Injective swp := by
  intro c c' h
  have : (c, 0, false) ∈ swp c' := h ▸ mem_swp.2 ⟨rfl, show 0 < 9216 by norm_num, rfl⟩
  exact (mem_swp.1 this).1

theorem wstart_injective (k : ℕ) : Function.Injective (wstart k) := by
  intro kk kk' h; unfold wstart at h; omegaN

theorem mem_QsN {k : ℕ} {q : List V3} : q ∈ QsN k ↔ ∃ kk < 9437184, swp (wstart k kk) = q := by
  unfold QsN; simp

theorem card_QsN (k : ℕ) : (QsN k).card = 9437184 := by
  unfold QsN
  rw [Finset.card_image_of_injective _ (f := fun kk => swp (wstart k kk))
    (swp_injective.comp (wstart_injective k)), Finset.card_range]

theorem wstart_le {k kk : ℕ} (hk : k ≤ 768) (hkk : kk < bN) : wstart k kk + 27648 ≤ LpN := by
  have h2 : k * perN ≤ 768 * perN := Nat.mul_le_mul_right _ hk
  have h3 : (kk + 1) * 27648 ≤ bN * 27648 := Nat.mul_le_mul_right _ hkk
  have := perN_eq; have := sN_ge; have := LpN_eq
  unfold wstart; generalize k * perN = A at *; omegaN

theorem m1_lt_bN {kk : ℕ} (h : kk < 9437184) : kk < bN := by have := bN_ge; omegaN

theorem isLinkage_QsN {k : ℕ} (hk : k ≤ 768) : IsLinkage slabN.D (QsN k) := by
  refine ⟨fun q hq => ?_, fun q hq q' hq' hne => ?_⟩
  · obtain ⟨kk, hkk, rfl⟩ := mem_QsN.1 hq
    show IsPath (D0N.union (linkGraph R0N)) _
    refine IsPath.mono (isSubgraph_union_left _ _) ?_
    have := wstart_le hk (m1_lt_bN hkk)
    exact isPath_swp (Nat.zero_le _) (by omegaN)
  · obtain ⟨kk, -, rfl⟩ := mem_QsN.1 hq
    obtain ⟨kk', -, rfl⟩ := mem_QsN.1 hq'
    have hne' : wstart k kk ≠ wstart k kk' := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]; intro v hv hv'
    rw [List.mem_toFinset] at hv hv'
    exact hne' ((mem_swp.1 hv).1.symm.trans (mem_swp.1 hv').1)

theorem mem_ZN {z : List V3} : z ∈ ZN ↔ ∃ j, hN ≤ j ∧ j < hN + 3 ∧ slabN.slabSub (rowN j) = z := by
  unfold ZN; simp [and_assoc]

theorem row_slab_vertex {j : ℕ} (hj : j < WN) : (perN + 1, j, false) ∈ slabN.slabSub (rowN j) := by
  rw [mem_slabSub, mem_rowN, mem_slabN]
  have := perN_ge; have := LpN_gt; have := perN_eq; have := sN_ge
  unfold mN
  refine ⟨Or.inr ⟨perN + 1, by simp [rowIdx], rfl⟩, ?_, hj, ?_, ?_⟩ <;> simp only <;> omegaN

theorem card_ZN : ZN.card = 3 := by
  unfold ZN
  rw [Finset.card_image_of_injOn, Nat.card_Ico]
  · omegaN
  intro j hj j' hj' h
  have hjW : j < WN := by have := hN_lt_WN; simp at hj; omegaN
  have := row_slab_vertex hjW
  simp only at h; rw [h] at this
  exact (slot_of_mem_slabSub_row this)

theorem slabN_cK2 : slabN.cK2 = 192 := σN_cK2

theorem slabN_cM1 : slabN.cM1 = 9437184 := σN_cM1

theorem slabN_cH0 : slabN.cH0 = 9216 := σN_cH0

theorem slabN_w0 : slabN.w0 = 3 := rfl

theorem wstart_in_slab {k kk : ℕ} (hk : k ∈ Finset.Icc 1 192) (hkk : kk < 9437184) :
    mN 0 + 1 ≤ wstart k kk ∧ wstart k kk < mN 768 + 1 := by
  rw [Finset.mem_Icc] at hk
  exact wstart_slab hk.1 (by omega) (m1_lt_bN hkk)

/-- The kept family: forward type, kept stretches `T_k`, `1 ≤ k ≤ K₂`, sweeps `QsN k`, group `ZN`. -/
theorem isKeptN : slabN.IsKeptFamily LcN R2N true ZN (fun k => k) QsN := by
  refine ⟨fun k hk => ?_, fun k _ k' _ hkk => ?_, fun k hk => ⟨?_, ?_, fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩,
    ?_, ?_⟩
  · rw [slabN_cK2, Finset.mem_Icc] at hk; rw [slabN_cP]; dsimp only; omega
  · simpa using hkk
  · rw [card_QsN, slabN_cM1]
  · rw [slabN_cK2, Finset.mem_Icc] at hk; exact isLinkage_QsN (show k ≤ 768 by omega)
  · rw [slabN_cK2] at hk
    obtain ⟨kk, hkk, rfl⟩ := mem_QsN.1 hq
    have hk' := Finset.mem_Icc.1 hk
    dsimp only
    refine ⟨kk, goodN (j := k) (by omega) (m1_lt_bN hkk), ?_⟩
    rw [Stage2Normal.D0On, slabN_layout, layN_window]
    exact isPath_swp le_rfl (by unfold wstart; omega)
  · rw [slabN_cK2] at hk
    obtain ⟨kk, hkk, rfl⟩ := mem_QsN.1 hq
    rw [slabN_cH0]
    exact numMet_LcN_swp (wstart_in_slab hk hkk).1 (wstart_in_slab hk hkk).2
  · obtain ⟨kk, hkk, rfl⟩ := mem_QsN.1 hq
    rw [slabN_cH0]
    show numMet (slabN.slabSubs R2N) _ < 9216
    rw [numMet_rows_swp]; norm_num
  · intro z hz
    obtain ⟨kk, hkk, rfl⟩ := mem_QsN.1 hq
    obtain ⟨j, hj, -, rfl⟩ := mem_ZN.1 hz
    exact disjoint_swp_rowSub hj
  · intro z hz
    obtain ⟨j, hj1, hj2, rfl⟩ := mem_ZN.1 hz
    show _ ∈ slabN.slabSubs R2N
    exact Finset.mem_image.2 ⟨rowN j, mem_R2N.2 ⟨j, hj1, by omegaN, rfl⟩, rfl⟩
  · rw [card_ZN]; rfl

/-! ## Chains and sequences of the windowed web -/

theorem length_swp (c : ℕ) : (swp c).length = 9216 := by unfold swp; simp

theorem swp_getElem {c t : ℕ} (h : t < (swp c).length) : (swp c)[t] = (c, t, false) := by
  have h1 := swp_getElem? (c := c) (show t < 9216 by rw [length_swp] at h; exact h)
  rw [List.getElem?_eq_getElem h] at h1
  exact Option.some.inj h1

theorem firstOn_swp {c : ℕ} (hc0 : mN 0 + 1 ≤ c) (hc1 : c < mN 768 + 1) {i : ℕ} (hi : i < 9216) :
    firstOn (swp c) (lineN i) = some (c, i, false) := by
  rw [firstOn, List.find?_eq_some_iff_getElem]
  refine ⟨?_, i, by rw [length_swp]; exact hi, swp_getElem _, fun j hj => ?_⟩
  · simp only [decide_eq_true_eq]
    exact (lineN_mem_swp_iff hc0 hc1 hi (mem_swp.2 ⟨rfl, hi, rfl⟩)).2 rfl
  · rw [swp_getElem]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    intro h
    have := (lineN_mem_swp_iff hc0 hc1 hi (mem_swp.2 ⟨rfl, show j < 9216 by omega, rfl⟩)).1 h
    simp at this; omega

theorem precedes_swp {c i i' : ℕ} (hi : i < 9216) (hi' : i' < 9216) :
    Precedes (swp c) (c, i, false) (c, i', false) ↔ i < i' := by
  constructor
  · rintro ⟨-, p1, p2, hlt, h1, h2⟩
    obtain ⟨-, e1⟩ := swp_getElem?_eq h1; obtain ⟨-, e2⟩ := swp_getElem?_eq h2
    simp only [Prod.mk.injEq] at e1 e2; omega
  · intro h
    exact ⟨by simp; omega, i, i', h, swp_getElem? hi, swp_getElem? hi'⟩

theorem sees_swp {c : ℕ} (hc0 : mN 0 + 1 ≤ c) (hc1 : c < mN 768 + 1) {i i' : ℕ} (hi : i < 9216)
    (hi' : i' < 9216) : Sees (swp c) (lineN i) (lineN i') ↔ i < i' := by
  rw [Sees, firstOn_swp hc0 hc1 hi, firstOn_swp hc0 hc1 hi']
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
  exact precedes_swp hi hi'

/-- The lines of the slots `< h₀`, met by every kept sweep. -/
@[irreducible] def YN : Finset (List V3) := (Finset.range 9216).image lineN

theorem mem_YN {a : List V3} : a ∈ YN ↔ ∃ t < 9216, lineN t = a := by unfold YN; simp

theorem lineN_injOn' {t t' : ℕ} (ht : t < 9216) (ht' : t' < 9216) (h : lineN t = lineN t') : t = t' :=
  lineN_injOn (show t < WN by have := hN_ge; have := hN_lt_WN; omegaN)
    (show t' < WN by have := hN_ge; have := hN_lt_WN; omegaN) h

theorem card_YN : YN.card = 9216 := by
  unfold YN
  rw [Finset.card_image_of_injOn (fun t ht t' ht' h => lineN_injOn' (by simpa using ht)
    (by simpa using ht') h), Finset.card_range]

/-- The windowed web of the hole (`thm_hole.step_windowed_web`). -/
abbrev webN : WindowedWeb V3 := holeWeb (slabN.linesOf true LcN R2N) slabN.cK2 QsN

/-- The chain of the `k`-th web window: the sweep of its first window and the lines of the slots
`< h₀`. -/
def chainN (k : ℕ) : WebChain V3 := ⟨k, swp (wstart k 0), YN⟩

theorem YN_sub_LcN : YN ⊆ LcN := by
  intro a ha
  obtain ⟨t, ht, rfl⟩ := mem_YN.1 ha
  exact mem_LcN.2 ⟨t, by omega, rfl⟩

theorem sees_chainN {k : ℕ} (hk : k ∈ Finset.Icc 1 192) {q : List V3} (hq : q ∈ QsN k) {t t' : ℕ}
    (ht : t < 9216) (ht' : t' < 9216) : Sees q (lineN t) (lineN t') ↔ t < t' := by
  obtain ⟨kk, hkk, rfl⟩ := mem_QsN.1 hq
  exact sees_swp (wstart_in_slab hk hkk).1 (wstart_in_slab hk hkk).2 ht ht'

theorem isChain_chainN {k : ℕ} (hk : k ∈ Finset.Icc 1 192) : webN.IsChain 3 (chainN k) := by
  have hq : swp (wstart k 0) ∈ QsN k := mem_QsN.2 ⟨0, by norm_num, rfl⟩
  refine ⟨by show k ∈ Finset.Icc 1 slabN.cK2; rw [slabN_cK2]; exact hk, hq, YN_sub_LcN,
    fun a ha => ?_, fun a ha b hb hs => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := mem_YN.1 ha
    refine ⟨(wstart k 0, t, false), mem_swp.2 ⟨rfl, ht, rfl⟩, ?_⟩
    have := wstart_in_slab hk (show 0 < 9437184 by norm_num)
    exact (lineN_mem_swp_iff this.1 this.2 ht (mem_swp.2 ⟨rfl, ht, rfl⟩)).2 rfl
  · obtain ⟨t, ht, rfl⟩ := mem_YN.1 ha
    obtain ⟨t', ht', rfl⟩ := mem_YN.1 hb
    have hlt := (sees_chainN hk hq ht ht').1 hs
    show 3 ≤ ((QsN k).filter (fun q' => Sees q' (lineN t) (lineN t'))).card
    rw [Finset.filter_true_of_mem (fun q' hq' => (sees_chainN hk hq' ht ht').2 hlt), card_QsN]
    norm_num

theorem rank_chainN {k t : ℕ} (hk : k ∈ Finset.Icc 1 192) (ht : t < 9216) :
    (chainN k).rank (lineN t) = t := by
  have hq : swp (wstart k 0) ∈ QsN k := mem_QsN.2 ⟨0, by norm_num, rfl⟩
  have : (YN.filter (fun b => Sees (swp (wstart k 0)) b (lineN t))) = (Finset.range t).image lineN := by
    ext b
    rw [Finset.mem_filter, mem_YN]
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨t', ht', rfl⟩, hs⟩; exact ⟨t', (sees_chainN hk hq ht' ht).1 hs, rfl⟩
    · rintro ⟨t', ht', rfl⟩; exact ⟨⟨t', by omega, rfl⟩, (sees_chainN hk hq (by omega) ht).2 ht'⟩
  show (YN.filter (fun b => Sees (swp (wstart k 0)) b (lineN t))).card = t
  rw [this, Finset.card_image_of_injOn (fun a ha b hb h => lineN_injOn' (by simp at ha; omega)
    (by simp at hb; omega) h), Finset.card_range]

theorem mem_low_chainN {k t x : ℕ} (hk : k ∈ Finset.Icc 1 192) (ht : t < 9216) :
    lineN t ∈ (chainN k).low x ↔ t < x := by
  rw [WebChain.low, Finset.mem_filter, rank_chainN hk ht]
  exact ⟨fun h => h.2, fun h => ⟨mem_YN.2 ⟨t, ht, rfl⟩, h⟩⟩

theorem mem_up_chainN {k t x : ℕ} (hk : k ∈ Finset.Icc 1 192) (ht : t < 9216) :
    lineN t ∈ (chainN k).up x ↔ x ≤ t := by
  rw [WebChain.up, Finset.mem_sdiff, mem_low_chainN hk ht]
  exact ⟨fun h => by omega, fun h => ⟨mem_YN.2 ⟨t, ht, rfl⟩, by omega⟩⟩

/-- The states `(c_i, x_i) = (chainN (i+1), 3i)`, `0 ≤ i ≤ L = 3`. -/
def stN (i : ℕ) : WebState V3 := ⟨chainN (i + 1), 3 * i⟩

/-- The choices `U_i = {lines of the slots 3(i-1), 3(i-1)+1, 3(i-1)+2}`, `1 ≤ i ≤ L`. -/
def UN (i : ℕ) : Finset (List V3) := (Finset.Ico (3 * (i - 1)) (3 * i)).image lineN

theorem UN_sub {i : ℕ} (hi : i ∈ Finset.Icc 1 3) : UN i ⊆ (stN (i - 1)).up ∩ (stN i).low := by
  rw [Finset.mem_Icc] at hi
  intro a ha
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ha
  rw [Finset.mem_Ico] at ht
  rw [Finset.mem_inter, WebState.up, WebState.low, stN, stN]
  simp only
  refine ⟨(mem_up_chainN (by simp; omega) (by omega)).2 (by omega),
    (mem_low_chainN (by simp; omega) (by omega)).2 (by omega)⟩

theorem card_UN {i : ℕ} (hi : i ∈ Finset.Icc 1 3) : (UN i).card = 3 := by
  rw [Finset.mem_Icc] at hi
  rw [UN, Finset.card_image_of_injOn (fun a ha b hb h => lineN_injOn' (by simp at ha; omega)
    (by simp at hb; omega) h), Nat.card_Ico]
  omega

theorem isState_stN {i : ℕ} (hi : i ≤ 3) : webN.IsState 3 (stN i) :=
  ⟨isChain_chainN (by simp; omega), by show 3 * i ≤ YN.card; rw [card_YN]; omega⟩

theorem legal_stN {i : ℕ} (hi : i < 3) : WebState.Legal 3 (stN i) (stN (i + 1)) := by
  refine ⟨by show i + 1 < i + 1 + 1; omega, ?_⟩
  have h := UN_sub (i := i + 1) (by simp; omega)
  have hc := card_UN (i := i + 1) (by simp; omega)
  simp only [Nat.add_sub_cancel] at h
  rw [← hc]; exact Finset.card_le_card h

theorem isSeqConstructionN : webN.IsSeqConstruction 3 slabN.cL stN UN := by
  have hL : slabN.cL = 3 := rfl
  rw [hL]
  refine ⟨⟨fun st hst => ?_, ?_⟩, fun i hi => ⟨UN_sub hi, card_UN hi⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hst
    exact isState_stN (by simp at hi; omega)
  · show List.IsChain _ [stN 0, stN 1, stN 2, stN 3]
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨legal_stN (by norm_num), legal_stN (by norm_num), legal_stN (by norm_num)⟩

theorem chainN_injective : Function.Injective chainN := by
  intro k k' h; simp only [chainN, WebChain.mk.injEq] at h; exact h.1

end Paper.Checks.S2b

/-! ## The witnesses -/

namespace Paper.Checks

open Paper.Defs Paper.Lib Paper.Checks.S2b

/-- Hypotheses of `thm_hole`: a hole. -/
theorem thm_hole_hyps : ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)), τ.IsHole Lc R2 :=
  ⟨slabN, LcN, R2N, isHoleN⟩

/-- Hypotheses of `thm_hole.step_families`. -/
theorem thm_hole_step_families_hyps :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)), τ.IsHole Lc R2 := thm_hole_hyps

/-- Hypotheses of `thm_hole.step_sweeps_slab_disjoint`. -/
theorem thm_hole_step_sweeps_slab_disjoint_hyps :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)), τ.IsHole Lc R2 := thm_hole_hyps

/-- Hypotheses of `thm_hole.step_lines_meet_clusters`. -/
theorem thm_hole_step_lines_meet_clusters_hyps :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)) (j k : ℕ),
      τ.IsHole Lc R2 ∧ 1 ≤ j ∧ j ≤ τ.cP ∧ τ.IsGoodWindow j k :=
  ⟨slabN, LcN, R2N, 1, 0, isHoleN, le_rfl, by rw [slabN_cP]; omega, goodN (by omega) bN_pos⟩

/-- Hypotheses of `thm_hole.step_choose`: the distinct lines `F_p^+` of the slots `p - 1`, `p ∈ [h₀]`. -/
theorem thm_hole_step_choose_hyps :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)) (Fs : ℕ → List V3) (j k : ℕ),
      τ.IsHole Lc R2 ∧ (∀ p ∈ Finset.Icc 1 τ.cH0, Fs p ∈ Lc) ∧
      Set.InjOn Fs (Finset.Icc 1 τ.cH0 : Set ℕ) ∧ 1 ≤ j ∧ j ≤ τ.cP ∧ τ.IsGoodWindow j k := by
  refine ⟨slabN, LcN, R2N, fun p => lineN (p - 1), 1, 0, isHoleN, fun p hp => ?_, fun p hp p' hp' h => ?_,
    le_rfl, by rw [slabN_cP]; omega, goodN (by omega) bN_pos⟩
  · rw [slabN_cH0, Finset.mem_Icc] at hp
    exact mem_LcN.2 ⟨p - 1, by omega, rfl⟩
  · simp only [slabN_cH0, Finset.coe_Icc, Set.mem_Icc] at hp hp'
    have := lineN_injOn' (by omega) (by omega) h
    omega

/-- Hypotheses of `thm_hole.step_sweep`: a path meeting `h₀` lines (a kept sweep). -/
theorem thm_hole_step_sweep_hyps :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)) (Q : List V3),
      τ.IsHole Lc R2 ∧ τ.cH0 ≤ numMet Lc Q := by
  have h := wstart_in_slab (k := 1) (kk := 0) (by simp) (by norm_num)
  exact ⟨slabN, LcN, R2N, swp (wstart 1 0), isHoleN, by rw [slabN_cH0, numMet_LcN_swp h.1 h.2]⟩

/-- Hypotheses of `thm_hole.step_sweep_exists`: the distinct lines `F_p^+` of the slots `p - 1`
(`p ∈ [h₀]`) and the path `Q` through the vertices `u_p = (c, p - 1, -)` of the cluster `c` of the first
window of `T₁` (the path of a kept sweep of the instance). -/
theorem thm_hole_step_sweep_exists_hyps :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)) (Fs : ℕ → List V3) (Q : List V3) (u : ℕ → V3),
      τ.IsHole Lc R2 ∧ (∀ p ∈ Finset.Icc 1 τ.cH0, Fs p ∈ Lc) ∧
      Set.InjOn Fs (Finset.Icc 1 τ.cH0 : Set ℕ) ∧
      (∀ p ∈ Finset.Icc 1 τ.cH0, u p ∈ Fs p ∧ u p ∈ Q) := by
  have h := wstart_in_slab (k := 1) (kk := 0) (by simp) (by norm_num)
  refine ⟨slabN, LcN, R2N, fun p => lineN (p - 1), swp (wstart 1 0),
    fun p => (wstart 1 0, p - 1, false), isHoleN, fun p hp => ?_, fun p hp p' hp' he => ?_,
    fun p hp => ?_⟩
  · rw [slabN_cH0, Finset.mem_Icc] at hp
    exact mem_LcN.2 ⟨p - 1, by omega, rfl⟩
  · simp only [slabN_cH0, Finset.coe_Icc, Set.mem_Icc] at hp hp'
    have := lineN_injOn' (by omega) (by omega) he
    omega
  · rw [slabN_cH0, Finset.mem_Icc] at hp
    have hW : p - 1 < WN := by have := hN_ge; have := hN_lt_WN; omegaN
    exact ⟨mem_lineN.2 ⟨rfl, hW, h.1, h.2⟩, mem_swp.2 ⟨rfl, by simp only; omega, rfl⟩⟩

/-- `thm_hole.step_sweep_exists` applied to its witness. -/
example (h : Paper.Statements.thm_hole.step_sweep_exists) :
    ∃ (τ : Stage2Slab V3) (Lc : Finset (List V3)) (Q : List V3), τ.cH0 ≤ numMet Lc Q := by
  obtain ⟨τ, Lc, R2, Fs, Q, u, hh, hFs, hinj, hu⟩ := thm_hole_step_sweep_exists_hyps
  exact ⟨τ, Lc, Q, h V3 τ Lc R2 hh Fs hFs hinj Q u hu⟩

/-- Hypotheses of `thm_hole.step_common_type`: the path of a kept sweep (it meets `h₀` lines), with the
type `fwd` of its sweep (`fwd = true` iff the sweep is of forward type). -/
theorem thm_hole_step_common_type_hyps :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)) (Q : List V3) (fwd : Bool),
      τ.IsHole Lc R2 ∧ τ.cH0 ≤ numMet Lc Q ∧
      (IsForwardType Lc τ.cH0 (sweep Lc (τ.slabSubs R2) τ.cH0 Q) ↔ fwd = true) := by
  obtain ⟨τ, Lc, R2, Q, hh, hQ⟩ := thm_hole_step_sweep_hyps
  refine ⟨τ, Lc, R2, Q, decide (τ.cH0 ≤ numMet Lc (sweep Lc (τ.slabSubs R2) τ.cH0 Q)), hh, hQ, ?_⟩
  unfold IsForwardType
  exact decide_eq_true_iff.symm

/-- `thm_hole.step_common_type` applied to its witness. -/
example (h : Paper.Statements.thm_hole.step_common_type) :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)) (Q : List V3) (fwd : Bool),
      numMet (τ.linesOf fwd Lc R2) (sweep Lc (τ.slabSubs R2) τ.cH0 Q) = τ.cH0 ∧
      numMet (τ.missedOf fwd Lc R2) (sweep Lc (τ.slabSubs R2) τ.cH0 Q) < τ.cH0 := by
  obtain ⟨τ, Lc, R2, Q, fwd, hh, hQ, ht⟩ := thm_hole_step_common_type_hyps
  exact ⟨τ, Lc, R2, Q, fwd, h V3 τ Lc R2 hh Q fwd hQ ht⟩

/-- The hole and the kept family of the instance. -/
theorem stage2b_hole_kept :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)) (fwd : Bool) (Z : Finset (List V3))
      (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V3)),
      τ.IsHole Lc R2 ∧ τ.IsKeptFamily Lc R2 fwd Z ts Qs :=
  ⟨slabN, LcN, R2N, true, ZN, fun k => k, QsN, isHoleN, isKeptN⟩

/-- Hypotheses of `thm_hole.step_order`: a line, two kept stretches `k = 1 < k' = 2`, and its vertices
on the sweeps of their first windows. -/
theorem thm_hole_step_order_hyps :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)) (fwd : Bool) (Z : Finset (List V3))
      (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V3)) (x : List V3) (k k' : ℕ) (u v : V3),
      τ.IsHole Lc R2 ∧ τ.IsKeptFamily Lc R2 fwd Z ts Qs ∧ x ∈ τ.linesOf fwd Lc R2 ∧
      k ∈ Finset.Icc 1 τ.cK2 ∧ k' ∈ Finset.Icc 1 τ.cK2 ∧ k < k' ∧ u ∈ x ∧
      u ∈ linkVerts (Qs k) ∧ v ∈ x ∧ v ∈ linkVerts (Qs k') := by
  have h1 := wstart_in_slab (k := 1) (kk := 0) (by simp) (by norm_num)
  have h2 := wstart_in_slab (k := 2) (kk := 0) (by simp) (by norm_num)
  have hu : (wstart 1 0, 0, false) ∈ swp (wstart 1 0) := mem_swp.2 ⟨rfl, by norm_num, rfl⟩
  have hv : (wstart 2 0, 0, false) ∈ swp (wstart 2 0) := mem_swp.2 ⟨rfl, by norm_num, rfl⟩
  refine ⟨slabN, LcN, R2N, true, ZN, fun k => k, QsN, lineN 0, 1, 2, (wstart 1 0, 0, false),
    (wstart 2 0, 0, false), isHoleN, isKeptN, mem_LcN.2 ⟨0, by norm_num, rfl⟩,
    by rw [slabN_cK2]; simp, by rw [slabN_cK2]; simp, by norm_num,
    (lineN_mem_swp_iff h1.1 h1.2 (by norm_num) hu).2 rfl,
    mem_linkVerts.2 ⟨_, mem_QsN.2 ⟨0, by norm_num, rfl⟩, hu⟩,
    (lineN_mem_swp_iff h2.1 h2.2 (by norm_num) hv).2 rfl,
    mem_linkVerts.2 ⟨_, mem_QsN.2 ⟨0, by norm_num, rfl⟩, hv⟩⟩

/-- Hypotheses of `thm_hole.step_pieces`: a hole, a kept family and a line. -/
theorem thm_hole_step_pieces_hyps :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)) (fwd : Bool) (Z : Finset (List V3))
      (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V3)) (x : List V3),
      τ.IsHole Lc R2 ∧ τ.IsKeptFamily Lc R2 fwd Z ts Qs ∧ x ∈ τ.linesOf fwd Lc R2 :=
  ⟨slabN, LcN, R2N, true, ZN, fun k => k, QsN, lineN 0, isHoleN, isKeptN,
    mem_LcN.2 ⟨0, by norm_num, rfl⟩⟩

/-- Hypotheses of `thm_hole.step_windows_disjoint`. -/
theorem thm_hole_step_windows_disjoint_hyps :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)) (fwd : Bool) (Z : Finset (List V3))
      (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V3)),
      τ.IsHole Lc R2 ∧ τ.IsKeptFamily Lc R2 fwd Z ts Qs := stage2b_hole_kept

/-- Hypotheses of `thm_hole.step_windowed_web`. -/
theorem thm_hole_step_windowed_web_hyps :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)) (fwd : Bool) (Z : Finset (List V3))
      (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V3)),
      τ.IsHole Lc R2 ∧ τ.IsKeptFamily Lc R2 fwd Z ts Qs := stage2b_hole_kept

/-- Hypotheses of `thm_hole.step_pairs_prune`. -/
theorem thm_hole_step_pairs_prune_hyps :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)) (fwd : Bool) (Z : Finset (List V3))
      (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V3)),
      τ.IsHole Lc R2 ∧ τ.IsKeptFamily Lc R2 fwd Z ts Qs := stage2b_hole_kept

/-- Hypotheses of `thm_hole.step_sum`: one chain in each web window, with `h₀ > h₀/2` lines. -/
theorem thm_hole_step_sum_hyps :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)) (fwd : Bool) (Z : Finset (List V3))
      (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V3)) (c : ℕ → WebChain V3),
      τ.IsHole Lc R2 ∧ τ.IsKeptFamily Lc R2 fwd Z ts Qs ∧
      ∀ k ∈ Finset.Icc 1 τ.cK2, (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).IsChain τ.w0 (c k) ∧
        (c k).k = k ∧ τ.cH0 < 2 * (c k).Y.card := by
  refine ⟨slabN, LcN, R2N, true, ZN, fun k => k, QsN, chainN, isHoleN, isKeptN, fun k hk => ?_⟩
  rw [slabN_cK2] at hk
  refine ⟨isChain_chainN hk, rfl, ?_⟩
  rw [slabN_cH0]; show 9216 < 2 * YN.card; rw [card_YN]; norm_num

/-- The chains of the instance, one per web window. -/
def stage2b_chains : Finset (WebChain V3) := (Finset.Icc 1 192).image chainN

/-- Hypotheses of `thm_hole.step_levels`: the `K₂` chains `chainN k`, with `Σ = K₂h₀ > K₂h₀/2`. -/
theorem thm_hole_step_levels_hyps :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)) (fwd : Bool) (Z : Finset (List V3))
      (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V3)) (C : Finset (WebChain V3)),
      τ.IsHole Lc R2 ∧ τ.IsKeptFamily Lc R2 fwd Z ts Qs ∧
      (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).IsLevelsInput τ.w0 C (τ.linesOf fwd Lc R2)
        (τ.cN1 : ℝ) ∧
      C.card = τ.cK2 ∧ (τ.cK2 : ℝ) * τ.cH0 / 2 < (WindowedWeb.chainSizeSum C : ℝ) := by
  have hsum : WindowedWeb.chainSizeSum stage2b_chains = 192 * 9216 := by
    rw [WindowedWeb.chainSizeSum, stage2b_chains, Finset.sum_image (fun k _ k' _ h => chainN_injective h)]
    simp [chainN, card_YN]
  refine ⟨slabN, LcN, R2N, true, ZN, fun k => k, QsN, stage2b_chains, isHoleN, isKeptN,
    ⟨fun c hc => ?_, subset_rfl, ?_, fun c hc => ?_, fun c hc c' hc' hk _ _ _ => ?_⟩, ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc; exact isChain_chainN hk
  · show (LcN.card : ℝ) ≤ (slabN.cN1 : ℝ); rw [card_LcN, slabN_cN1]
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc; exact YN_sub_LcN
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hc'
    simp only [chainN] at hk; rw [hk]
  · rw [stage2b_chains, Finset.card_image_of_injective _ chainN_injective, slabN_cK2]; rfl
  · rw [hsum, slabN_cK2, slabN_cH0]; norm_num

/-- Hypotheses of `thm_hole.step_seqpath`: a sequence of `L + 1 = 4` states and the choices `U_i`. -/
theorem thm_hole_step_seqpath_hyps :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)) (fwd : Bool) (Z : Finset (List V3))
      (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V3)) (s : ℕ → WebState V3) (U : ℕ → Finset (List V3)),
      τ.IsHole Lc R2 ∧ τ.IsKeptFamily Lc R2 fwd Z ts Qs ∧
      (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).IsSeqConstruction τ.w0 τ.cL s U :=
  ⟨slabN, LcN, R2N, true, ZN, fun k => k, QsN, stN, UN, isHoleN, isKeptN, isSeqConstructionN⟩

/-- Hypotheses of `thm_hole.step_D1D2` (as for `thm_hole.step_seqpath`). -/
theorem thm_hole_step_D1D2_hyps :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)) (fwd : Bool) (Z : Finset (List V3))
      (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V3)) (s : ℕ → WebState V3) (U : ℕ → Finset (List V3)),
      τ.IsHole Lc R2 ∧ τ.IsKeptFamily Lc R2 fwd Z ts Qs ∧
      (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).IsSeqConstruction τ.w0 τ.cL s U :=
  thm_hole_step_seqpath_hyps

/-- Hypotheses of `thm_hole.step_D3` (as for `thm_hole.step_seqpath`). -/
theorem thm_hole_step_D3_hyps :
    ∃ (τ : Stage2Slab V3) (Lc R2 : Finset (List V3)) (fwd : Bool) (Z : Finset (List V3))
      (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V3)) (s : ℕ → WebState V3) (U : ℕ → Finset (List V3)),
      τ.IsHole Lc R2 ∧ τ.IsKeptFamily Lc R2 fwd Z ts Qs ∧
      (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).IsSeqConstruction τ.w0 τ.cL s U :=
  thm_hole_step_seqpath_hyps

/-- Hypotheses of `clm_stage2_step1.step_hole_case`: `n₁` good rows whose slab subpaths meet no path of
`𝓥` (`|𝓥| = w₂' ≥ 2n₁`). -/
theorem clm_stage2_step1_step_hole_case_hyps :
    ∃ (τ : Stage2Slab V3) (R2 : Finset (List V3)), 2 * (τ.cN1 : ℝ) ≤ (τ.Vcal.card : ℝ) ∧
      R2 ⊆ τ.goodRows ∧ R2.card = τ.cN1 ∧
      ∀ a ∈ R2, (numMet τ.Vcal (τ.slabSub a) : ℝ) < closingDelta τ.w τ.ℓ * τ.Vcal.card := by
  refine ⟨slabN, R2N, ?_, isHoleN.2.1, isHoleN.2.2.2.1, fun a ha => ?_⟩
  · rw [card_VcalN, slabN_cN1]
    exact_mod_cast (show 2 * 110592 ≤ hN by rw [hN_def]; norm_num)
  · obtain ⟨j, hj1, -, rfl⟩ := mem_R2N.1 ha
    have h0 : numMet slabN.Vcal (slabN.slabSub (rowN j)) = 0 := by
      rw [numMet, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro x hx ⟨v, hv, hvx⟩
      rw [VcalN] at hx
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j', hj', rfl⟩ := mem_FN.1 hF
      have h1 := slot_of_mem_slabSub_row hv; have h2 := slabSub_fwd_slot hvx
      omegaN
    rw [h0, card_VcalN]
    show (0 : ℝ) < closingDelta 1 2 * hN
    rw [closingDelta_one_two]
    have : (0 : ℝ) < hN := by exact_mod_cast (show 0 < hN by have := hN_ge; omegaN)
    positivity

end Paper.Checks
