import Paper.Checks.Stage3bSetting

/-!
# Non-vacuity checks for the statements of Section 13 (second part) in the setting of
`def:s3-oneshift-refs`

For the statements `X` of `Paper.Statements.Stage3b` that quantify over a setting (`S3Refs.IsSetting`)
or over a path or cycle of well-linked sets, the theorem `X_hyps` shows that the hypotheses can all be
satisfied by an explicit instance, with these exceptions:

* `lem_s3_growth`: this file has only `lem_s3_growth_hyps_except_bound`, all hypotheses but the last
  (`b ≤ p!/2`), which fails in the settings below (every bijection is realized). The full witness
  `lem_s3_growth_hyps` is in `Paper.Checks.Stage3bGrowth`, on a setting with `p = 3` built for it;
* `thm_s3_extraction.step_growth`: `thm_s3_extraction_step_growth_hyps_except_bound`, all hypotheses but
  the last, which contradicts the others (the step is the contradiction hypothesis of a proof by
  contradiction);
* `lem_anchored_grid.step_restrict`: `lem_anchored_grid_step_restrict_hyps_second`, the hypotheses of its
  second part (the first hypothesis, the conclusion of `lem_anchored_grid.grid` for width `W(K)`, is not
  witnessed);
* `lem_anchored_grid.step_join_and_assemble` is witnessed in `Paper.Checks.Stage3bAssemble`, and
  `thm_stage3.step_return_linkage` and `thm_stage3.step_close` in `Paper.Checks.Stage3bCycleGrid`;
* `sec_s3_pairing.inverse_not_realized` has no hypotheses (an existential statement).

The statements about a path or cycle of well-linked sets use the complete bipartite cycle
`hD N n`, `hData N n` of `Paper.Checks.Stage3bInst`. The other instances of this file are the settings
`S3bAux.hSetting N m σ` of `Paper.Checks.Stage3bSetting` (complete bipartite clusters, references through
the labels, local orders given by involutions `σ_i`):

* `s0 = hSetting 4 5 id`: width `4`, five clusters, all local orders natural; `(F, j) = ([1,5], 1)` has no
  long pair, and `lem:s3-window` applies with `p = w = 2` (`N = 4(4p-7)(w-1) = 4`, `|F| = 4p-3 = 5`);
* `sTouch = hSetting 40 9 σ` with `σ_2 = (1 2)`: `lem:s3-window` with `p = w = 3`, `N = 40`, `|F| = 9`, no
  long pair, and an edge `{1,3}` of the path of `<_2` between labels that are not consecutive in `<_1`;
* `sLong = hSetting 4 2 σ` with `σ_2 = (2 3)`: the labels `1, 3` form a long pair of `([1,2], 1)` for
  `p = 2`;
* `sExt = hSetting N (2Q) id` with `N = bufferN 2 2`, `Q = bufferQ 2`: the setting of the proof of
  `thm:s3-extraction` for `p = w = 2` (`19206` clusters, built parametrically);
* `sAlt = hSetting N (2Q) σ` with `σ_i = (2 3)` for even `i`: the same, where every block `F_i` of both
  halves has a long pair.
-/

namespace Paper.Checks

open Paper.Defs S3bAux

namespace S3bAux

/-! ### Small helpers -/

theorem eq_of_mem_singleton_eq {A : Finset ℕ} {a : ℕ} (hA : A = {a}) (x : ↥A) : (x : ℕ) = a := by
  obtain ⟨y, hy⟩ := x
  subst hA
  simpa using hy

/-- The bijection between two singletons. -/
def singleEquiv {A B : Finset ℕ} {a b : ℕ} (hA : A = {a}) (hB : B = {b}) : ↥A ≃ ↥B where
  toFun _ := ⟨b, by rw [hB]; exact Finset.mem_singleton_self b⟩
  invFun _ := ⟨a, by rw [hA]; exact Finset.mem_singleton_self a⟩
  left_inv x := Subtype.ext (eq_of_mem_singleton_eq hA x).symm
  right_inv y := Subtype.ext (eq_of_mem_singleton_eq hB y).symm

theorem singleEquiv_apply {A B : Finset ℕ} {a b : ℕ} (hA : A = {a}) (hB : B = {b}) (x : ↥A) :
    (singleEquiv hA hB x : ℕ) = b := rfl

/-- The bijection `insert u T → insert v T` that maps `u` to `v` and fixes `T` (for `u, v ∉ T`). -/
def moveEquiv (T : Finset ℕ) (u v : ℕ) (hu : u ∉ T) (hv : v ∉ T) : ↥(insert u T) ≃ ↥(insert v T) :=
  (Equiv.swap u v).subtypeEquiv (fun a => by
    rw [Finset.mem_insert, Finset.mem_insert, Equiv.swap_apply_def]
    by_cases h1 : a = u
    · rw [ite_eq_left h1]
      exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl h1⟩
    · by_cases h2 : a = v
      · rw [ite_eq_right h1, ite_eq_left h2]
        constructor
        · rintro (h | h)
          · exact absurd h h1
          · exact absurd (h2 ▸ h) hv
        · rintro (h | h)
          · exact absurd (h2.trans h.symm) h1
          · exact absurd h hu
      · rw [ite_eq_right h1, ite_eq_right h2]
        simp [h1, h2])

theorem moveEquiv_apply (T : Finset ℕ) (u v : ℕ) (hu : u ∉ T) (hv : v ∉ T) (x : ↥(insert u T)) :
    (moveEquiv T u v hu hv x : ℕ) = Equiv.swap u v x := rfl

/-- A word of length one from a realized bijection. -/
theorem isWord_one {V : Type} [DecidableEq V] [Inhabited V] (s : S3Refs V) {p g h : ℕ} {X Y : Finset ℕ}
    (hX : IsPSet s.N p X) (hY : IsPSet s.N p Y) (e : ↥X ≃ ↥Y) (he : s.IsRealized g h e) :
    s.IsWord p g h X Y e 1 := by
  have := S3Refs.IsWord.snoc (Equiv.refl _) 0 e (S3Refs.IsWord.nil X hX) hY (Or.inl he)
  simpa using this

theorem isPSet_pair {N a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ N) : IsPSet N 2 {a, b} :=
  ⟨by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp; omega,
    Finset.card_pair (by omega)⟩

/-! ### The instances -/

/-- Natural local orders. -/
def sIdσ : ℕ → ℕ → ℕ := fun _ c => c

/-- `σ_2 = (1 2)`, the other orders natural. -/
def sTouchσ : ℕ → ℕ → ℕ := fun i c => if i = 2 ∧ c = 1 then 2 else if i = 2 ∧ c = 2 then 1 else c

/-- `σ_2 = (2 3)`, the other orders natural. -/
def sLongσ : ℕ → ℕ → ℕ := fun i c => if i = 2 ∧ c = 2 then 3 else if i = 2 ∧ c = 3 then 2 else c

/-- `σ_i = (2 3)` for even `i`, the other orders natural. -/
def sAltσ : ℕ → ℕ → ℕ := fun i c =>
  if i % 2 = 0 ∧ c = 2 then 3 else if i % 2 = 0 ∧ c = 3 then 2 else c

theorem isInvol_sId (N : ℕ) : IsInvol N sIdσ := isInvol_id N

theorem isInvol_sTouch {N : ℕ} (hN : 2 ≤ N) : IsInvol N sTouchσ :=
  ⟨fun i c => by unfold sTouchσ; split_ifs <;> omega,
    fun i c h1 h2 => by unfold sTouchσ; split_ifs <;> omega⟩

theorem isInvol_sLong {N : ℕ} (hN : 3 ≤ N) : IsInvol N sLongσ :=
  ⟨fun i c => by unfold sLongσ; split_ifs <;> omega,
    fun i c h1 h2 => by unfold sLongσ; split_ifs <;> omega⟩

theorem isInvol_sAlt {N : ℕ} (hN : 3 ≤ N) : IsInvol N sAltσ :=
  ⟨fun i c => by unfold sAltσ; split_ifs <;> omega,
    fun i c h1 h2 => by unfold sAltσ; split_ifs <;> omega⟩

/-- `s0`: width `4`, clusters `S_1, …, S_5`, natural orders. -/
abbrev s0 : S3Refs SV := hSetting 4 5 sIdσ

theorem s0_isSetting : s0.IsSetting := hSetting_isSetting (isInvol_sId 4) (by norm_num) (by norm_num)

theorem s0_pos {i x : ℕ} (hi : 1 ≤ i ∧ i ≤ 5) (hx : 1 ≤ x ∧ x ≤ 4) : s0.pos i x = x :=
  hSetting_pos (isInvol_sId 4) hi hx

theorem s0_realized {g h : ℕ} (hg : 1 ≤ g) (hgh : g ≤ h) (hh : h ≤ 5) {X Y : Finset ℕ}
    (hX : X ⊆ Finset.Icc 1 4) (hY : Y ⊆ Finset.Icc 1 4) (φ : ↥X ≃ ↥Y) : s0.IsRealized g h φ :=
  hSetting_isRealized (isInvol_sId 4) hg hgh hh hX hY φ

theorem s0_mem_fiber {g h : ℕ} (hg : 1 ≤ g) (hgh : g ≤ h) (hh : h ≤ 5) {X Y : Finset ℕ}
    (hX : X ⊆ Finset.Icc 1 4) (hY : Y ⊆ Finset.Icc 1 4) (φ : ↥X ≃ ↥Y) : φ ∈ s0.fiber g h X Y := by
  rw [hSetting_fiber (isInvol_sId 4) hg hgh hh hX hY]; exact Finset.mem_univ _

theorem subset_Icc_of {X : Finset ℕ} {N : ℕ} (h : ∀ x ∈ X, 1 ≤ x ∧ x ≤ N) : X ⊆ Finset.Icc 1 N :=
  fun x hx => Finset.mem_Icc.2 (h x hx)

theorem pair_subset {N a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ N) (hab : a ≤ b) :
    ({a, b} : Finset ℕ) ⊆ Finset.Icc 1 N := by
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp; omega

/-- In a setting with natural local orders, no interval has a long pair. -/
theorem noLongPair_id {N m p g h j : ℕ} (hg : 1 ≤ g) (hh : h ≤ m) (hj : 1 ≤ j ∧ j ≤ m) :
    ¬ (hSetting N m sIdσ).HasLongPair p g h j := by
  rintro ⟨x, y, hx, hy, ⟨i, hgi, hih, hc⟩, -, h2, -⟩
  have hx' := Finset.mem_Icc.1 hx
  have hy' := Finset.mem_Icc.1 hy
  rw [hSetting_pos (isInvol_sId N) hj hx', hSetting_pos (isInvol_sId N) hj hy'] at h2
  unfold S3Refs.Consec at hc
  rw [hSetting_pos (isInvol_sId N) ⟨by omega, by omega⟩ hx',
    hSetting_pos (isInvol_sId N) ⟨by omega, by omega⟩ hy'] at hc
  simp only [sIdσ] at hc h2
  omega

end S3bAux

/-! ### `def:s3-oneshift-refs` and `sec:s3-pairing` -/

/-- `def_s3_oneshift_refs.identity_exists`: ordered interfaces with one-shift routing (a complete
bipartite cluster of width `4`). -/
theorem def_s3_oneshift_refs_identity_exists_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (F : Digraph V) (a b : List V), HasOneShiftRouting F a b :=
  ⟨SV, inferInstance, hS 4 1, _, _, (hSetting_cluster (N := 4) (isInvol_sId 4) 1).2.2.1⟩

/-- `def_s3_oneshift_refs.local_order`. -/
theorem def_s3_oneshift_refs_local_order_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ i, i ∈ Finset.Icc 1 s.m :=
  ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 1, by decide⟩

/-- `sec_s3_pairing.refs_bijective`. -/
theorem sec_s3_pairing_refs_bijective_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ i, i ∈ Finset.Icc 1 s.m :=
  ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 1, by decide⟩

/-- `sec_s3_pairing.pos_formula`. -/
theorem sec_s3_pairing_pos_formula_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ i x, i ∈ Finset.Icc 1 s.m ∧ x ∈ Finset.Icc 1 s.N :=
  ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, 3, by decide, by decide⟩

/-- `sec_s3_pairing.refs_pass` (`m ≥ 2`). -/
theorem sec_s3_pairing_refs_pass_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ x i, x ∈ Finset.Icc 1 s.N ∧ 1 ≤ i ∧ i < s.m :=
  ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, 3, by decide, by decide, by decide⟩

/-- `sec_s3_pairing.refs_disjoint` (with two distinct labels for its second part). -/
theorem sec_s3_pairing_refs_disjoint_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ x y, x ∈ Finset.Icc 1 s.N ∧ y ∈ Finset.Icc 1 s.N ∧ x ≠ y :=
  ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 1, 2, by decide, by decide, by decide⟩

/-- `sec_s3_pairing.refs_in_part`. -/
theorem sec_s3_pairing_refs_in_part_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ x g h, x ∈ Finset.Icc 1 s.N ∧ 1 ≤ g ∧ g ≤ h ∧ h ≤ s.m :=
  ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, 2, 4, by decide, by decide, by decide,
    by decide⟩

/-- The forward move `1 ↦ 2` of the token set `{1,3}` (the token `3` stays). -/
def s3bOsMove : ↥({1, 3} : Finset ℕ) ≃ ↥({2, 3} : Finset ℕ) :=
  moveEquiv {3} 1 2 (by decide) (by decide)

theorem s3bOsMove_apply (x : ↥({1, 3} : Finset ℕ)) :
    (s3bOsMove x : ℕ) = if (x : ℕ) = 1 then 2 else (x : ℕ) := by
  rw [s3bOsMove, moveEquiv_apply, Equiv.swap_apply_def]
  obtain ⟨x, hx⟩ := x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp

/-- The hypotheses of (OS) for the move `1 ↦ 2` of `{1,3}` in the cluster `S_1` of `s0`. -/
theorem s3b_os_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ i ∈ Finset.Icc 1 s.m, ∃ X Y : Finset ℕ, X ⊆ Finset.Icc 1 s.N ∧ Y ⊆ Finset.Icc 1 s.N ∧
      ∃ (x₀ : ↥X) (ψ : ↥X ≃ ↥Y), (∀ x : ↥X, x ≠ x₀ → (ψ x : ℕ) = x) ∧
        s.pos i x₀ ≤ s.pos i (ψ x₀) ∧
        (∀ x : ↥X, x ≠ x₀ → s.pos i x < s.pos i x₀ ∨ s.pos i (ψ x₀) < s.pos i x) := by
  refine ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 1, by decide, {1, 3}, {2, 3},
    pair_subset (N := 4) (by norm_num) (by norm_num) (by norm_num),
    pair_subset (N := 4) (by norm_num) (by norm_num) (by norm_num), ⟨1, by decide⟩, s3bOsMove, ?_, ?_, ?_⟩
  · intro x hx
    rw [s3bOsMove_apply, ite_eq_right]
    intro h; exact hx (Subtype.ext h)
  · have e1 : (s3bOsMove ⟨1, by decide⟩ : ℕ) = 2 := by rw [s3bOsMove_apply]; rfl
    show s0.pos 1 1 ≤ s0.pos 1 (s3bOsMove ⟨1, by decide⟩ : ℕ)
    rw [e1, s0_pos (i := 1) (x := 1) (by norm_num) (by norm_num),
      s0_pos (i := 1) (x := 2) (by norm_num) (by norm_num)]
    norm_num
  · intro x hx
    have hx3 : (x : ℕ) = 3 := by
      obtain ⟨x, hx'⟩ := x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl
      · exact absurd rfl hx
      · rfl
    have e1 : (s3bOsMove ⟨1, by decide⟩ : ℕ) = 2 := by rw [s3bOsMove_apply]; rfl
    right
    show s0.pos 1 (s3bOsMove ⟨1, by decide⟩ : ℕ) < s0.pos 1 (x : ℕ)
    rw [e1, hx3, s0_pos (i := 1) (x := 2) (by norm_num) (by norm_num),
      s0_pos (i := 1) (x := 3) (by norm_num) (by norm_num)]
    norm_num

/-- `item_s3_OS`. -/
theorem item_s3_OS_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ i ∈ Finset.Icc 1 s.m, ∃ X Y : Finset ℕ, X ⊆ Finset.Icc 1 s.N ∧ Y ⊆ Finset.Icc 1 s.N ∧
      ∃ (x₀ : ↥X) (ψ : ↥X ≃ ↥Y), (∀ x : ↥X, x ≠ x₀ → (ψ x : ℕ) = x) ∧
        s.pos i x₀ ≤ s.pos i (ψ x₀) ∧
        (∀ x : ↥X, x ≠ x₀ → s.pos i x < s.pos i x₀ ∨ s.pos i (ψ x₀) < s.pos i x) := s3b_os_hyps

/-- `item_s3_OS.step_matching`. -/
theorem item_s3_OS_step_matching_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ i ∈ Finset.Icc 1 s.m, ∃ X Y : Finset ℕ, X ⊆ Finset.Icc 1 s.N ∧ Y ⊆ Finset.Icc 1 s.N ∧
      ∃ (x₀ : ↥X) (ψ : ↥X ≃ ↥Y), (∀ x : ↥X, x ≠ x₀ → (ψ x : ℕ) = x) ∧
        s.pos i x₀ ≤ s.pos i (ψ x₀) ∧
        (∀ x : ↥X, x ≠ x₀ → s.pos i x < s.pos i x₀ ∨ s.pos i (ψ x₀) < s.pos i x) := s3b_os_hyps

/-- `item_s3_join_id`. -/
theorem item_s3_join_id_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ (X : Finset ℕ) (g h : ℕ), X ⊆ Finset.Icc 1 s.N ∧ s.IsInterval g h :=
  ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, {1, 2}, 1, 5,
    pair_subset (N := 4) (by norm_num) (by norm_num) (by norm_num), ⟨le_refl _, by norm_num, le_refl _⟩⟩

/-- `item_s3_join_comp`: `X = {1,2}`, `Y = {2,3}`, `Z = {3,4}`, `[g,h] = [1,2]`, `h' = 5`. -/
theorem item_s3_join_comp_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ X Y Z : Finset ℕ, X ⊆ Finset.Icc 1 s.N ∧ Y ⊆ Finset.Icc 1 s.N ∧ Z ⊆ Finset.Icc 1 s.N ∧
      X.card = Y.card ∧ Y.card = Z.card ∧ ∃ g h h' : ℕ, 1 ≤ g ∧ g ≤ h ∧ h < h' ∧ h' ≤ s.m ∧
      ∃ (φ : ↥X ≃ ↥Y) (ψ : ↥Y ≃ ↥Z), φ ∈ s.fiber g h X Y ∧ ψ ∈ s.fiber (h + 1) h' Y Z := by
  have hX : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 4 := pair_subset (N := 4) (by norm_num) (by norm_num) (by norm_num)
  have hY : ({2, 3} : Finset ℕ) ⊆ Finset.Icc 1 4 := pair_subset (N := 4) (by norm_num) (by norm_num) (by norm_num)
  have hZ : ({3, 4} : Finset ℕ) ⊆ Finset.Icc 1 4 := pair_subset (N := 4) (by norm_num) (by norm_num) (by norm_num)
  have c1 : ({1, 2} : Finset ℕ).card = ({2, 3} : Finset ℕ).card := by decide
  have c2 : ({2, 3} : Finset ℕ).card = ({3, 4} : Finset ℕ).card := by decide
  exact ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, {1, 2}, {2, 3}, {3, 4}, hX, hY, hZ, c1, c2,
    1, 2, 5, le_refl _, by norm_num, by norm_num, le_refl _, Finset.equivOfCardEq c1,
    Finset.equivOfCardEq c2, s0_mem_fiber (by norm_num) (by norm_num) (by norm_num) hX hY _,
    s0_mem_fiber (by norm_num) (by norm_num) (by norm_num) hY hZ _⟩

/-- `item_s3_join_ext`: `[g,h] = [2,3] ⊆ [g',h'] = [1,5]`. -/
theorem item_s3_join_ext_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ X Y : Finset ℕ, X ⊆ Finset.Icc 1 s.N ∧ Y ⊆ Finset.Icc 1 s.N ∧ X.card = Y.card ∧
      ∃ g' g h h' : ℕ, 1 ≤ g' ∧ g' ≤ g ∧ g ≤ h ∧ h ≤ h' ∧ h' ≤ s.m :=
  ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, {1, 2}, {2, 4},
    pair_subset (N := 4) (by norm_num) (by norm_num) (by norm_num),
    pair_subset (N := 4) (by norm_num) (by norm_num) (by norm_num), by decide, 1, 2, 3, 5,
    by norm_num, by norm_num, by norm_num, by norm_num, le_refl _⟩

theorem s3b_equivImage_refl_one :
    equivImage (Equiv.refl ↥({1, 2} : Finset ℕ)) {1} = {1} := by
  ext y
  simp only [equivImage, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
    Equiv.refl_apply, Finset.mem_singleton, Subtype.exists, Finset.mem_insert]
  constructor
  · rintro ⟨a, _, ha, rfl⟩; exact ha
  · rintro rfl; exact ⟨1, Or.inl rfl, rfl, rfl⟩

/-- `item_s3_join_restr`: the restriction of the identity of `{1,2}` to `{1}`. -/
theorem item_s3_join_restr_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ X Y : Finset ℕ, X ⊆ Finset.Icc 1 s.N ∧ Y ⊆ Finset.Icc 1 s.N ∧ X.card = Y.card ∧
      ∃ g h, s.IsInterval g h ∧ ∃ φ ∈ s.fiber g h X Y, ∃ X' : Finset ℕ, X' ⊆ X ∧
      ∃ ψ : ↥X' ≃ ↥(equivImage φ X'), ∀ (x : ↥X') (y : ↥X), (x : ℕ) = y → (ψ x : ℕ) = φ y := by
  have hX : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 4 := pair_subset (N := 4) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, {1, 2}, {1, 2}, hX, hX, rfl, 1, 1,
    ⟨le_refl _, le_refl _, by decide⟩, Equiv.refl _,
    s0_mem_fiber (le_refl _) (le_refl _) (by norm_num) hX hX _, {1}, by decide,
    Equiv.subtypeEquivRight (fun x => by rw [s3b_equivImage_refl_one]), ?_⟩
  intro x y hxy
  simpa using hxy

/-- `item_s3_join_size`. -/
theorem item_s3_join_size_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ X Y : Finset ℕ, X ⊆ Finset.Icc 1 s.N ∧ Y ⊆ Finset.Icc 1 s.N ∧ X.card = Y.card ∧
      ∃ g h, s.IsInterval g h :=
  ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, {1, 2}, {2, 4},
    pair_subset (N := 4) (by norm_num) (by norm_num) (by norm_num),
    pair_subset (N := 4) (by norm_num) (by norm_num) (by norm_num), by decide, 1, 5,
    ⟨le_refl _, by norm_num, le_refl _⟩⟩

/-- `item_s3_join_size.step_linkage`: the same hypotheses as `item_s3_join_size`. -/
theorem item_s3_join_size_step_linkage_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ X Y : Finset ℕ, X ⊆ Finset.Icc 1 s.N ∧ Y ⊆ Finset.Icc 1 s.N ∧ X.card = Y.card ∧
      ∃ g h, s.IsInterval g h := item_s3_join_size_hyps

example (h : Paper.Statements.item_s3_join_size.step_linkage) :
    ∃ R : Finset (List SV), IsXYLinkage (s0.P.part 1 5) (s0.aSet 1 {1, 2}) (s0.bSet 5 {2, 4}) R ∧
      R.card = ({1, 2} : Finset ℕ).card ∧
      ∃ (φ : ↥({1, 2} : Finset ℕ) ≃ ↥({2, 4} : Finset ℕ)) (Q : ↥({1, 2} : Finset ℕ) → List SV),
        (∀ x, Q x ∈ R ∧ StartsAt (Q x) (s0.a 1 x) ∧ EndsAt (Q x) (s0.b 5 (φ x))) ∧
        ∀ x x', x ≠ x' → Q x ≠ Q x' :=
  h SV s0 s0_isSetting {1, 2} {2, 4} (pair_subset (N := 4) (by norm_num) (by norm_num) (by norm_num))
    (pair_subset (N := 4) (by norm_num) (by norm_num) (by norm_num)) (by decide) 1 5
    ⟨le_refl _, by norm_num, le_refl _⟩

/-! ### Words -/

/-- Two words of length one, `{1,2} → {2,3} → {1,4}`, in `[1,5]`. -/
theorem s3b_words_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p, 1 ≤ p ∧ p ≤ s.N ∧ ∃ g h, s.IsInterval g h ∧
      ∃ (X Y Z : Finset ℕ) (f : ↥X ≃ ↥Y) (f' : ↥Y ≃ ↥Z) (l l' : ℕ),
        s.IsWord p g h X Y f l ∧ s.IsWord p g h Y Z f' l' := by
  have hX : IsPSet 4 2 {1, 2} := isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num)
  have hY : IsPSet 4 2 {2, 3} := isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num)
  have hZ : IsPSet 4 2 {1, 4} := isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num)
  have c1 : ({1, 2} : Finset ℕ).card = ({2, 3} : Finset ℕ).card := by decide
  have c2 : ({2, 3} : Finset ℕ).card = ({1, 4} : Finset ℕ).card := by decide
  exact ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, by norm_num, by decide, 1, 5,
    ⟨le_refl _, by norm_num, le_refl _⟩, {1, 2}, {2, 3}, {1, 4}, Finset.equivOfCardEq c1,
    Finset.equivOfCardEq c2, 1, 1,
    isWord_one s0 hX hY _ (s0_realized (le_refl _) (by norm_num) (le_refl _) hX.1 hY.1 _),
    isWord_one s0 hY hZ _ (s0_realized (le_refl _) (by norm_num) (le_refl _) hY.1 hZ.1 _)⟩

/-- `sec_s3_pairing.word_compose`. -/
theorem sec_s3_pairing_word_compose_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p, 1 ≤ p ∧ p ≤ s.N ∧ ∃ g h, s.IsInterval g h ∧
      ∃ (X Y Z : Finset ℕ) (f : ↥X ≃ ↥Y) (f' : ↥Y ≃ ↥Z) (l l' : ℕ),
        s.IsWord p g h X Y f l ∧ s.IsWord p g h Y Z f' l' := s3b_words_hyps

/-- `sec_s3_pairing.word_inverse`. -/
theorem sec_s3_pairing_word_inverse_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p, 1 ≤ p ∧ p ≤ s.N ∧ ∃ g h, s.IsInterval g h ∧
      ∃ (X Y : Finset ℕ) (f : ↥X ≃ ↥Y) (l : ℕ), s.IsWord p g h X Y f l := by
  obtain ⟨V, i1, i2, s, hs, p, hp1, hp2, g, h, hgh, X, Y, _, f, _, l, _, hf, _⟩ := s3b_words_hyps
  exact ⟨V, i1, i2, s, hs, p, hp1, hp2, g, h, hgh, X, Y, f, l, hf⟩

/-! ### `lem:s3-normalization` -/

namespace S3bAux

theorem s0_lastLabels {j : ℕ} (hj : 1 ≤ j ∧ j ≤ 5) : s0.lastLabels j 2 = {3, 4} := by
  unfold S3Refs.lastLabels
  rw [Finset.filter_congr (q := fun x => 4 < x + 2)
    (fun x hx => by rw [s0_pos hj (Finset.mem_Icc.1 hx)]; rfl)]
  decide

end S3bAux

/-- `lem_s3_normalization`: `p = 2`, `F = [1,5]`, `j = 2`, the identity of `{1,2}`. -/
theorem lem_s3_normalization_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p, 1 ≤ p ∧ p ≤ s.N ∧ ∃ g h, s.IsInterval g h ∧ ∃ j, g ≤ j ∧ j ≤ h ∧
      ∃ X Y : Finset ℕ, IsPSet s.N p X ∧ IsPSet s.N p Y ∧ ∃ f : ↥X ≃ ↥Y, IsIncrBy (s.pos j) f :=
  ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, by norm_num, by decide, 1, 5,
    ⟨le_refl _, by norm_num, by decide⟩, 2, by norm_num, by norm_num, {1, 2}, {1, 2},
    isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num),
    isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num), Equiv.refl _, fun _ _ h => h⟩

/-- `lem_s3_normalization.increasing_unique`. -/
theorem lem_s3_normalization_increasing_unique_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ j ∈ Finset.Icc 1 s.m, ∃ p, ∃ X Y : Finset ℕ, IsPSet s.N p X ∧ IsPSet s.N p Y :=
  ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, by decide, 2, {1, 2}, {3, 4},
    isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num),
    isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num)⟩

/-- The hypotheses of `lem_s3_normalization.step_move`: the free forward move `1 ↦ 2` of `{1,3}` in
`<_1`, `p = 2`, `F = [1,5]`, `j = 1`. -/
theorem lem_s3_normalization_step_move_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p, 1 ≤ p ∧ p ≤ s.N ∧ ∃ g h, s.IsInterval g h ∧ ∃ j, g ≤ j ∧ j ≤ h ∧
      ∃ X Y : Finset ℕ, IsPSet s.N p X ∧ IsPSet s.N p Y ∧
      ∃ (x₀ : ↥X) (ψ : ↥X ≃ ↥Y), (∀ x : ↥X, x ≠ x₀ → (ψ x : ℕ) = x) ∧
        s.pos j x₀ ≤ s.pos j (ψ x₀) ∧
        (∀ x : ↥X, x ≠ x₀ → s.pos j x < s.pos j x₀ ∨ s.pos j (ψ x₀) < s.pos j x) := by
  refine ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, by norm_num, by decide, 1, 5,
    ⟨le_refl _, by norm_num, by decide⟩, 1, le_refl _, by norm_num, {1, 3}, {2, 3},
    isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num),
    isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num), ⟨1, by decide⟩, s3bOsMove, ?_⟩
  refine ⟨fun x hx => ?_, ?_, fun x hx => ?_⟩
  · rw [s3bOsMove_apply, ite_eq_right]
    intro h; exact hx (Subtype.ext h)
  · have e1 : (s3bOsMove ⟨1, by decide⟩ : ℕ) = 2 := by rw [s3bOsMove_apply]; rfl
    show s0.pos 1 1 ≤ s0.pos 1 (s3bOsMove ⟨1, by decide⟩ : ℕ)
    rw [e1, s0_pos (i := 1) (x := 1) (by norm_num) (by norm_num),
      s0_pos (i := 1) (x := 2) (by norm_num) (by norm_num)]
    norm_num
  · have hx3 : (x : ℕ) = 3 := by
      obtain ⟨x, hx'⟩ := x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl
      · exact absurd rfl hx
      · rfl
    have e1 : (s3bOsMove ⟨1, by decide⟩ : ℕ) = 2 := by rw [s3bOsMove_apply]; rfl
    right
    show s0.pos 1 (s3bOsMove ⟨1, by decide⟩ : ℕ) < s0.pos 1 (x : ℕ)
    rw [e1, hx3, s0_pos (i := 1) (x := 2) (by norm_num) (by norm_num),
      s0_pos (i := 1) (x := 3) (by norm_num) (by norm_num)]
    norm_num

/-- `lem_s3_normalization.step_pack`. -/
theorem lem_s3_normalization_step_pack_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p, 1 ≤ p ∧ p ≤ s.N ∧ ∃ g h, s.IsInterval g h ∧ ∃ j, g ≤ j ∧ j ≤ h ∧
      ∃ X : Finset ℕ, IsPSet s.N p X :=
  ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, by norm_num, by decide, 1, 5,
    ⟨le_refl _, by norm_num, by decide⟩, 2, by norm_num, by norm_num, {1, 3},
    isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num)⟩

/-- `lem_s3_normalization.step_compose`: `X = Y` is the set `{3,4}` of the last `p = 2` positions of
`<_2`, the packing words and the increasing bijection are identities. -/
theorem lem_s3_normalization_step_compose_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p, 1 ≤ p ∧ p ≤ s.N ∧ ∃ g h, s.IsInterval g h ∧ ∃ j, g ≤ j ∧ j ≤ h ∧
      ∃ X Y : Finset ℕ, IsPSet s.N p X ∧ IsPSet s.N p Y ∧
      ∃ (fX : ↥X ≃ ↥(s.lastLabels j p)) (fY : ↥Y ≃ ↥(s.lastLabels j p)),
        IsIncrBy (s.pos j) fX ∧ IsIncrBy (s.pos j) fY ∧ s.IsWordLE p g h fX p ∧
        s.IsWordLE p g h fY p ∧ ∃ f : ↥X ≃ ↥Y, IsIncrBy (s.pos j) f := by
  have hP : IsPSet s0.N 2 (s0.lastLabels 2 2) := by
    rw [s0_lastLabels (by norm_num)]
    exact isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, by norm_num, by decide, 1, 5,
    ⟨le_refl _, by norm_num, by decide⟩, 2, by norm_num, by norm_num, _, _, hP, hP,
    Equiv.refl _, Equiv.refl _, fun _ _ h => h, fun _ _ h => h,
    ⟨0, by norm_num, S3Refs.IsWord.nil _ hP⟩, ⟨0, by norm_num, S3Refs.IsWord.nil _ hP⟩,
    Equiv.refl _, fun _ _ h => h⟩

/-- `sec_s3_proper.long_pair_restatement`: the labels `1, 2`, consecutive in every local order of `s0`. -/
theorem sec_s3_proper_long_pair_restatement_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p, 2 ≤ p ∧ ∃ g h, s.IsInterval g h ∧ ∃ j, g ≤ j ∧ j ≤ h ∧
      ∃ x ∈ Finset.Icc 1 s.N, ∃ y ∈ Finset.Icc 1 s.N, x ≠ y ∧ ∃ i, g ≤ i ∧ i ≤ h ∧ s.Consec i x y := by
  refine ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, le_refl _, 1, 5,
    ⟨le_refl _, by norm_num, by decide⟩, 1, le_refl _, by norm_num, 1, by decide, 2, by decide,
    by norm_num, 3, by norm_num, by norm_num, Or.inl ?_⟩
  rw [s0_pos (i := 3) (x := 1) (by norm_num) (by norm_num),
    s0_pos (i := 3) (x := 2) (by norm_num) (by norm_num)]

/-! ### `lem:s3-window` -/

namespace S3bAux

theorem s0_windowHyp : s0.WindowHyp 2 2 1 5 1 :=
  ⟨le_refl _, le_refl _, by decide, ⟨le_refl _, by norm_num, by decide⟩, by norm_num, le_refl _,
    by norm_num, noLongPair_id (le_refl _) (le_refl _) ⟨le_refl _, by norm_num⟩⟩

/-- `sTouch`: width `40`, clusters `S_1, …, S_9`, `σ_2 = (1 2)`. -/
abbrev sTouch : S3Refs SV := hSetting 40 9 sTouchσ

theorem sTouch_isSetting : sTouch.IsSetting :=
  hSetting_isSetting (isInvol_sTouch (by norm_num)) (by norm_num) (by norm_num)

theorem sTouch_pos {i x : ℕ} (hi : 1 ≤ i ∧ i ≤ 9) (hx : 1 ≤ x ∧ x ≤ 40) : sTouch.pos i x = sTouchσ i x :=
  hSetting_pos (isInvol_sTouch (by norm_num)) hi hx

theorem sTouch_noLongPair : ¬ sTouch.HasLongPair 3 1 9 1 := by
  rintro ⟨x, y, hx, hy, ⟨i, hgi, hih, hc⟩, h1, h2, h3⟩
  have hx' : 1 ≤ x ∧ x ≤ 40 := Finset.mem_Icc.1 hx
  have hy' : 1 ≤ y ∧ y ≤ 40 := Finset.mem_Icc.1 hy
  have hN : sTouch.N = 40 := rfl
  rw [sTouch_pos ⟨le_refl _, by norm_num⟩ hx'] at h1 h2
  rw [sTouch_pos ⟨le_refl _, by norm_num⟩ hy'] at h2 h3
  unfold S3Refs.Consec at hc
  rw [sTouch_pos ⟨hgi, hih⟩ hx', sTouch_pos ⟨hgi, hih⟩ hy'] at hc
  rw [hN] at h3
  simp only [sTouchσ] at h1 h2 h3 hc
  split_ifs at h1 h2 h3 hc <;> omega

theorem sTouch_windowHyp : sTouch.WindowHyp 3 3 1 9 1 :=
  ⟨by norm_num, le_refl _, by decide, ⟨le_refl _, by norm_num, by decide⟩, by norm_num, le_refl _,
    by norm_num, sTouch_noLongPair⟩

theorem orderPathEdges_congr {N : ℕ} {k1 k2 : ℕ → ℕ} (h : ∀ x ∈ Finset.Icc 1 N, k1 x = k2 x) :
    orderPathEdges N k1 = orderPathEdges N k2 := by
  unfold orderPathEdges
  congr 1
  apply Finset.filter_congr
  intro e he
  rw [Finset.mem_product] at he
  rw [h _ he.1, h _ he.2]

theorem segEdges_subset (N : ℕ) (key : ℕ → ℕ) (c w : ℕ) : segEdges N key c w ⊆ orderPathEdges N key := by
  unfold segEdges orderPathEdges
  apply Finset.image_subset_image
  intro e he
  rw [Finset.mem_filter] at he ⊢
  exact ⟨he.1, he.2.1⟩

theorem winTok_zero : winTok id (fun _ => 1) (fun _ => 3) 1 0 = {1} := by decide

theorem winTok_one : winTok id (fun _ => 1) (fun _ => 3) 1 1 = {3} := by decide

theorem s0_windowClusters : s0.IsWindowClusters 2 2 1 5 id id := by
  refine ⟨strictMono_id.strictMonoOn _, fun e he => ?_, fun e he t ht => ?_⟩
  · simp only [Finset.mem_Icc] at he; simp only [id]; omega
  · simp only [Finset.mem_Icc] at he ht
    simp only [id]
    rw [s0_pos ⟨by omega, by omega⟩ ⟨by omega, by omega⟩, s0_pos ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]

theorem s0_windowLabels : s0.IsWindowLabels 2 id :=
  ⟨fun t ht => by
      simp only [Finset.mem_Icc] at ht ⊢; simp only [id]; exact ⟨ht.1, show t ≤ 4 by omega⟩,
    fun _ _ _ _ h => h⟩

theorem windowIndices_one : IsWindowIndices 2 1 (fun _ => 1) (fun _ => 3) :=
  ⟨fun a ha b hb h => by simp at ha hb; omega, fun a ha b hb h => by simp at ha hb; omega,
    fun e _ => by norm_num⟩

end S3bAux

/-- `lem_s3_window`: `p = w = 2`, `N = 4`, `F = [1,5]`, `j = 1`. -/
theorem lem_s3_window_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ w p g h j, s.WindowHyp w p g h j :=
  ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, 2, 1, 5, 1, s0_windowHyp⟩

/-- `lem_s3_window.step_touch`: in `sTouch` (`p = w = 3`, `N = 40`, `F = [1,9]`, `j = 1`), the labels
`1, 3` are adjacent in `<_2` and not consecutive in `<_1`. -/
theorem lem_s3_window_step_touch_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ w p g h j, s.WindowHyp w p g h j ∧ ∃ j', g ≤ j' ∧ j' ≤ h ∧
      ∃ x ∈ Finset.Icc 1 s.N, ∃ y ∈ Finset.Icc 1 s.N, s.pos j' y = s.pos j' x + 1 ∧ ¬ s.Consec j x y := by
  refine ⟨SV, inferInstance, inferInstance, sTouch, sTouch_isSetting, 3, 3, 1, 9, 1, sTouch_windowHyp,
    2, by norm_num, by norm_num, 1, by decide, 3, by decide, ?_, ?_⟩
  · rw [sTouch_pos (i := 2) (x := 3) (by norm_num) (by norm_num),
      sTouch_pos (i := 2) (x := 1) (by norm_num) (by norm_num)]
    decide
  · unfold S3Refs.Consec
    rw [sTouch_pos (i := 1) (x := 3) (by norm_num) (by norm_num),
      sTouch_pos (i := 1) (x := 1) (by norm_num) (by norm_num)]
    decide

/-- The hypotheses `WindowHyp` and `j' ∈ F` (for `step_few_chords`, `step_missing_edges`,
`step_failing_segments`). -/
theorem s3b_window_j'_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ w p g h j, s.WindowHyp w p g h j ∧ ∃ j', g ≤ j' ∧ j' ≤ h :=
  ⟨SV, inferInstance, inferInstance, sTouch, sTouch_isSetting, 3, 3, 1, 9, 1, sTouch_windowHyp,
    2, by norm_num, by norm_num⟩

/-- `lem_s3_window.step_few_chords` (in `sTouch`, `j' = 2`). -/
theorem lem_s3_window_step_few_chords_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ w p g h j, s.WindowHyp w p g h j ∧ ∃ j', g ≤ j' ∧ j' ≤ h := s3b_window_j'_hyps

/-- `lem_s3_window.step_missing_edges` (in `sTouch`, `j' = 2`). -/
theorem lem_s3_window_step_missing_edges_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ w p g h j, s.WindowHyp w p g h j ∧ ∃ j', g ≤ j' ∧ j' ≤ h := s3b_window_j'_hyps

/-- `lem_s3_window.step_failing_segments` (in `sTouch`, `j' = 2`). -/
theorem lem_s3_window_step_failing_segments_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ w p g h j, s.WindowHyp w p g h j ∧ ∃ j', g ≤ j' ∧ j' ≤ h := s3b_window_j'_hyps

/-- `lem_s3_window.step_averaging`. -/
theorem lem_s3_window_step_averaging_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ w p g h j, s.WindowHyp w p g h j :=
  ⟨SV, inferInstance, inferInstance, sTouch, sTouch_isSetting, 3, 3, 1, 9, 1, sTouch_windowHyp⟩

/-- `lem_s3_window.step_direction`: in `s0`, the segment `c = 1` (labels `1, 2, 3`) is a subpath of the
paths of all five local orders. -/
theorem lem_s3_window_step_direction_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ w p g h j, s.WindowHyp w p g h j ∧ ∃ c, 1 ≤ c ∧ c + 2 * w ≤ s.N + 2 ∧
        2 * p - 1 ≤ ((Finset.Icc g h).filter
          (fun i => segEdges s.N (s.pos j) c w ⊆ orderPathEdges s.N (s.pos i))).card := by
  refine ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, 2, 1, 5, 1, s0_windowHyp, 1,
    le_refl _, by decide, ?_⟩
  rw [Finset.filter_true_of_mem]
  · simp
  · intro i hi
    have hi' := Finset.mem_Icc.1 hi
    refine (segEdges_subset _ _ _ _).trans (le_of_eq (orderPathEdges_congr (fun x hx => ?_)))
    have hx' := Finset.mem_Icc.1 hx
    rw [s0_pos ⟨le_refl _, by norm_num⟩ hx', s0_pos hi' hx']

/-- The hypotheses of `lem_s3_window.step_moves` (`r = k = 1`: the token `λ_1 = 1` moves to `λ_3 = 3`). -/
theorem lem_s3_window_step_moves_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ w p g h j, s.WindowHyp w p g h j ∧ ∃ lam js : ℕ → ℕ, s.IsWindowLabels w lam ∧
      s.IsWindowClusters w p g h lam js ∧ ∃ r, 1 ≤ r ∧ r ≤ p ∧ ∃ ι o : ℕ → ℕ, IsWindowIndices w r ι o ∧
      ∃ k ∈ Finset.Icc 1 r, ∃ ψ : ↥(winTok lam ι o r (k - 1)) ≃ ↥(winTok lam ι o r k),
        (∀ x : ↥(winTok lam ι o r (k - 1)), (x : ℕ) = lam (ι (r + 1 - k)) →
          (ψ x : ℕ) = lam (o (r + 1 - k))) ∧
        (∀ x : ↥(winTok lam ι o r (k - 1)), (x : ℕ) ≠ lam (ι (r + 1 - k)) → (ψ x : ℕ) = x) := by
  refine ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, 2, 1, 5, 1, s0_windowHyp, id, id,
    s0_windowLabels, s0_windowClusters, 1, le_refl _, by norm_num, fun _ => 1, fun _ => 3,
    windowIndices_one, 1, by decide, singleEquiv winTok_zero winTok_one, fun x _ => rfl, ?_⟩
  intro x hx
  exact absurd (eq_of_mem_singleton_eq winTok_zero x) hx

theorem s3b_image_one_one : (Finset.Icc 1 1).image (fun e => id ((fun _ => 1 : ℕ → ℕ) e)) = {1} := by decide

theorem s3b_image_one_three : (Finset.Icc 1 1).image (fun e => id ((fun _ => 3 : ℕ → ℕ) e)) = {3} := by decide

/-- The hypotheses of `lem_s3_window.step_compose` (`r = 1`; the hypothesis on the moves holds since every
bijection is realized in `s0`). -/
theorem lem_s3_window_step_compose_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ w p g h j, s.WindowHyp w p g h j ∧ ∃ lam js : ℕ → ℕ, s.IsWindowLabels w lam ∧
      s.IsWindowClusters w p g h lam js ∧ ∃ r ≤ p, ∃ ι o : ℕ → ℕ, IsWindowIndices w r ι o ∧
      (∀ k ∈ Finset.Icc 1 r, ∀ ψ : ↥(winTok lam ι o r (k - 1)) ≃ ↥(winTok lam ι o r k),
        (∀ x : ↥(winTok lam ι o r (k - 1)), (x : ℕ) = lam (ι (r + 1 - k)) →
          (ψ x : ℕ) = lam (o (r + 1 - k))) →
        (∀ x : ↥(winTok lam ι o r (k - 1)), (x : ℕ) ≠ lam (ι (r + 1 - k)) → (ψ x : ℕ) = x) →
        s.IsRealized (js k) (js k) ψ) ∧
      ∃ φ : ↥((Finset.Icc 1 r).image (fun e => lam (ι e))) ≃
          ↥((Finset.Icc 1 r).image (fun e => lam (o e))),
        ∀ (x : ↥((Finset.Icc 1 r).image (fun e => lam (ι e)))), ∀ e ∈ Finset.Icc 1 r,
          (x : ℕ) = lam (ι e) → (φ x : ℕ) = lam (o e) := by
  refine ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, 2, 1, 5, 1, s0_windowHyp, id, id,
    s0_windowLabels, s0_windowClusters, 1, by norm_num, fun _ => 1, fun _ => 3, windowIndices_one, ?_,
    singleEquiv s3b_image_one_one s3b_image_one_three, fun x e _ _ => rfl⟩
  intro k hk ψ _ _
  have hk1 : k = 1 := by simpa using hk
  subst hk1
  have h0 : winTok id (fun _ => 1) (fun _ => 3) 1 (1 - 1) ⊆ Finset.Icc 1 4 := by decide
  have h1 : winTok id (fun _ => 1) (fun _ => 3) 1 1 ⊆ Finset.Icc 1 4 := by decide
  exact s0_realized (le_refl _) (le_refl _) (by norm_num) h0 h1 ψ

/-! ### `lem:s3-short-words` -/

namespace S3bAux

theorem isPSet_pair' {N a b : ℕ} (ha : 1 ≤ a ∧ a ≤ N) (hb : 1 ≤ b ∧ b ≤ N) (hab : a ≠ b) :
    IsPSet N 2 {a, b} :=
  ⟨by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp; omega,
    Finset.card_pair hab⟩

/-- A listing of a two-element set `{a, b}` in increasing order of a key with `key a < key b` lists
`a` first. -/
theorem listing_pair {X : Finset ℕ} {a b : ℕ} (hX : X = {a, b}) {key : ℕ → ℕ} (hk : key a < key b)
    (e : Fin 2 ≃ ↥X) (he : IsListingBy key e) : (e 0 : ℕ) = a ∧ (e 1 : ℕ) = b := by
  have h01 : key (e 0) < key (e 1) := he (show (0 : Fin 2) < 1 by decide)
  have hne : (e 0 : ℕ) ≠ e 1 := fun h => absurd (e.injective (Subtype.ext h)) (by decide)
  have m0 : (e 0 : ℕ) ∈ ({a, b} : Finset ℕ) := by rw [← hX]; exact (e 0).2
  have m1 : (e 1 : ℕ) ∈ ({a, b} : Finset ℕ) := by rw [← hX]; exact (e 1).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at m0 m1
  rcases m0 with h0 | h0 <;> rcases m1 with h1 | h1 <;> rw [h0, h1] at h01 <;> rw [h0, h1] at hne
  · exact absurd rfl hne
  · exact ⟨h0, h1⟩
  · exact absurd (h01.trans hk) (lt_irrefl _)
  · exact absurd rfl hne

theorem fin_two_cases : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide

theorem adjTransp_two_one : adjTransp 2 1 = Equiv.swap 0 1 := by
  unfold adjTransp
  rw [dite_eq_left ⟨le_refl _, by norm_num⟩]
  rfl

/-- The bijection `h_1 : {1,2} → {3,2}`, `1 ↦ 3`, `2 ↦ 2`, of the proof of `lem:s3-short-words` for
`p = 2` (`u = 1`, `v = 3`, the label `2` between them). -/
abbrev hsOne : ↥(insert 1 {2} : Finset ℕ) ≃ ↥(insert 3 {2} : Finset ℕ) :=
  moveEquiv {2} 1 3 (by decide) (by decide)

/-- `pat_{<_1}(h_1) = (1 2)` in `s0`. -/
theorem hsOne_pattern : IsPatBy (s0.pos 1) hsOne (adjTransp 2 1) := by
  intro ex ey hex hey
  have k12 : s0.pos 1 1 < s0.pos 1 2 := by
    rw [s0_pos (x := 1) (by norm_num) (by norm_num), s0_pos (x := 2) (by norm_num) (by norm_num)]
    norm_num
  have k23 : s0.pos 1 2 < s0.pos 1 3 := by
    rw [s0_pos (x := 2) (by norm_num) (by norm_num), s0_pos (x := 3) (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨ex0, ex1⟩ := listing_pair (X := insert 1 {2}) (a := 1) (b := 2) rfl k12 ex hex
  obtain ⟨ey0, ey1⟩ := listing_pair (X := insert 3 {2}) (a := 2) (b := 3) (by decide) k23 ey hey
  rw [adjTransp_two_one]
  refine Equiv.ext (fun c => ?_)
  simp only [pat, Equiv.trans_apply]
  rw [Equiv.symm_apply_eq]
  apply Subtype.ext
  rw [moveEquiv_apply, Equiv.swap_apply_def]
  rcases fin_two_cases c with rfl | rfl
  · rw [Equiv.swap_apply_left, ey1, ex0]; rfl
  · rw [Equiv.swap_apply_right, ey0, ex1]; rfl

/-- `pat_{<_1}(id_{{1,2}}) = ι` in `s0`. -/
theorem refl_pattern : IsPatBy (s0.pos 1) (Equiv.refl ↥({1, 2} : Finset ℕ)) (1 : Equiv.Perm (Fin 2)) := by
  intro ex ey hex hey
  have k12 : s0.pos 1 1 < s0.pos 1 2 := by
    rw [s0_pos (x := 1) (by norm_num) (by norm_num), s0_pos (x := 2) (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨ex0, ex1⟩ := listing_pair (X := {1, 2}) rfl k12 ex hex
  obtain ⟨ey0, ey1⟩ := listing_pair (X := {1, 2}) rfl k12 ey hey
  refine Equiv.ext (fun c => ?_)
  simp only [pat, Equiv.trans_apply, Equiv.refl_apply, Equiv.Perm.coe_one, id]
  rw [Equiv.symm_apply_eq]
  apply Subtype.ext
  rcases fin_two_cases c with rfl | rfl
  · rw [ex0, ey0]
  · rw [ex1, ey1]

/-- `sLong`: width `4`, clusters `S_1, S_2`, `σ_2 = (2 3)`. -/
abbrev sLong : S3Refs SV := hSetting 4 2 sLongσ

theorem sLong_isSetting : sLong.IsSetting :=
  hSetting_isSetting (isInvol_sLong (by norm_num)) (by norm_num) (by norm_num)

theorem sLong_pos {i x : ℕ} (hi : 1 ≤ i ∧ i ≤ 2) (hx : 1 ≤ x ∧ x ≤ 4) : sLong.pos i x = sLongσ i x :=
  hSetting_pos (isInvol_sLong (by norm_num)) hi hx

/-- The labels `1, 3` (consecutive in `<_2 = 1, 3, 2, 4`) form a long pair of `([1,2], 1)` for `p = 2`. -/
theorem sLong_longPair : sLong.IsLongPair 2 1 2 1 1 3 := by
  refine ⟨by decide, by decide, ⟨2, by norm_num, le_refl _, Or.inl ?_⟩, ?_, ?_, ?_⟩
  · rw [sLong_pos (i := 2) (x := 1) (by norm_num) (by norm_num),
      sLong_pos (i := 2) (x := 3) (by norm_num) (by norm_num)]
    decide
  · rw [sLong_pos (i := 1) (x := 1) (by norm_num) (by norm_num)]; decide
  · rw [sLong_pos (i := 1) (x := 1) (by norm_num) (by norm_num),
      sLong_pos (i := 1) (x := 3) (by norm_num) (by norm_num)]
    decide
  · rw [sLong_pos (i := 1) (x := 3) (by norm_num) (by norm_num)]; decide

/-- The bijection `h_1` of `step_hs_word` for `u = 1`, `v = 3`, `m = 2`, `Lo = Hi = ∅`. -/
abbrev hsLong : ↥(insert 1 (insert 2 (∅ ∪ ∅)) : Finset ℕ) ≃ ↥(insert 3 (insert 2 (∅ ∪ ∅)) : Finset ℕ) :=
  moveEquiv (insert 2 (∅ ∪ ∅)) 1 3 (by decide) (by decide)

end S3bAux

/-- `lem_s3_short_words`: `sLong`, `p = 2`, `F = [1,2]`, `j = 1`, `Y = {1,2}`. -/
theorem lem_s3_short_words_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p, 2 ≤ p ∧ ∃ g h, s.IsInterval g h ∧ ∃ j, g ≤ j ∧ j ≤ h ∧ s.HasLongPair p g h j ∧
      ∃ Y : Finset ℕ, IsPSet s.N p Y ∧ ∃ _ : Equiv.Perm ↥Y, True :=
  ⟨SV, inferInstance, inferInstance, sLong, sLong_isSetting, 2, le_refl _, 1, 2,
    ⟨le_refl _, by norm_num, by decide⟩, 1, le_refl _, by norm_num, ⟨1, 3, sLong_longPair⟩, {1, 2},
    isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num), Equiv.refl _, trivial⟩

/-- `lem_s3_short_words.step_N`. -/
theorem lem_s3_short_words_step_N_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p, 2 ≤ p ∧ ∃ g h j x y, s.IsLongPair p g h j x y :=
  ⟨SV, inferInstance, inferInstance, sLong, sLong_isSetting, 2, le_refl _, 1, 2, 1, 1, 3, sLong_longPair⟩

/-- `lem_s3_short_words.step_select` (`t = 1 ∈ [p-1]`). -/
theorem lem_s3_short_words_step_select_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p, 2 ≤ p ∧ ∃ g h, s.IsInterval g h ∧ ∃ j, g ≤ j ∧ j ≤ h ∧
      ∃ u v, s.IsLongPair p g h j u v ∧ ∃ t, t ∈ Finset.Icc 1 (p - 1) :=
  ⟨SV, inferInstance, inferInstance, sLong, sLong_isSetting, 2, le_refl _, 1, 2,
    ⟨le_refl _, by norm_num, by decide⟩, 1, le_refl _, by norm_num, 1, 3, sLong_longPair, 1, by decide⟩

/-- The hypotheses of `lem_s3_short_words.step_hs_word` and `.step_hs_pattern`: `u = 1`, `v = 3`, `m = 2`,
`Lo = Hi = ∅`, and `h_1 = hsLong`. -/
theorem s3b_short_words_hs_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p, 2 ≤ p ∧ ∃ g h, s.IsInterval g h ∧ ∃ j, g ≤ j ∧ j ≤ h ∧
      ∃ u v, s.IsLongPair p g h j u v ∧ ∃ t ∈ Finset.Icc 1 (p - 1),
      ∃ m ∈ Finset.Icc 1 s.N, s.pos j u < s.pos j m ∧ s.pos j m < s.pos j v ∧
      ∃ Lo ⊆ Finset.Icc 1 s.N, Lo.card = t - 1 ∧ (∀ z ∈ Lo, s.pos j z < s.pos j u) ∧
      ∃ Hi ⊆ Finset.Icc 1 s.N, Hi.card = p - t - 1 ∧ (∀ z ∈ Hi, s.pos j v < s.pos j z) ∧
      ∃ hs : ↥(insert u (insert m (Lo ∪ Hi))) ≃ ↥(insert v (insert m (Lo ∪ Hi))),
        (∀ z : ↥(insert u (insert m (Lo ∪ Hi))), (z : ℕ) = u → (hs z : ℕ) = v) ∧
        (∀ z : ↥(insert u (insert m (Lo ∪ Hi))), (z : ℕ) ≠ u → (hs z : ℕ) = z) := by
  refine ⟨SV, inferInstance, inferInstance, sLong, sLong_isSetting, 2, le_refl _, 1, 2,
    ⟨le_refl _, by norm_num, by decide⟩, 1, le_refl _, by norm_num, 1, 3, sLong_longPair, 1, by decide,
    2, by decide, ?_, ?_, ∅, Finset.empty_subset _, rfl, fun z hz => absurd hz (Finset.notMem_empty z),
    ∅, Finset.empty_subset _, rfl, fun z hz => absurd hz (Finset.notMem_empty z), hsLong, ?_, ?_⟩
  · rw [sLong_pos (i := 1) (x := 1) (by norm_num) (by norm_num),
      sLong_pos (i := 1) (x := 2) (by norm_num) (by norm_num)]
    decide
  · rw [sLong_pos (i := 1) (x := 2) (by norm_num) (by norm_num),
      sLong_pos (i := 1) (x := 3) (by norm_num) (by norm_num)]
    decide
  · intro z hz
    rw [moveEquiv_apply, hz]
    rfl
  · intro z hz
    rw [moveEquiv_apply, Equiv.swap_apply_of_ne_of_ne hz]
    obtain ⟨z, hz'⟩ := z
    simp only [Finset.mem_insert, Finset.empty_union, Finset.notMem_empty, or_false] at hz'
    simp only at hz ⊢
    omega

/-- `lem_s3_short_words.step_hs_word`. -/
theorem lem_s3_short_words_step_hs_word_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p, 2 ≤ p ∧ ∃ g h, s.IsInterval g h ∧ ∃ j, g ≤ j ∧ j ≤ h ∧
      ∃ u v, s.IsLongPair p g h j u v ∧ ∃ t ∈ Finset.Icc 1 (p - 1),
      ∃ m ∈ Finset.Icc 1 s.N, s.pos j u < s.pos j m ∧ s.pos j m < s.pos j v ∧
      ∃ Lo ⊆ Finset.Icc 1 s.N, Lo.card = t - 1 ∧ (∀ z ∈ Lo, s.pos j z < s.pos j u) ∧
      ∃ Hi ⊆ Finset.Icc 1 s.N, Hi.card = p - t - 1 ∧ (∀ z ∈ Hi, s.pos j v < s.pos j z) ∧
      ∃ hs : ↥(insert u (insert m (Lo ∪ Hi))) ≃ ↥(insert v (insert m (Lo ∪ Hi))),
        (∀ z : ↥(insert u (insert m (Lo ∪ Hi))), (z : ℕ) = u → (hs z : ℕ) = v) ∧
        (∀ z : ↥(insert u (insert m (Lo ∪ Hi))), (z : ℕ) ≠ u → (hs z : ℕ) = z) := s3b_short_words_hs_hyps

/-- `lem_s3_short_words.step_hs_pattern`. -/
theorem lem_s3_short_words_step_hs_pattern_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p, 2 ≤ p ∧ ∃ g h, s.IsInterval g h ∧ ∃ j, g ≤ j ∧ j ≤ h ∧
      ∃ u v, s.IsLongPair p g h j u v ∧ ∃ t ∈ Finset.Icc 1 (p - 1),
      ∃ m ∈ Finset.Icc 1 s.N, s.pos j u < s.pos j m ∧ s.pos j m < s.pos j v ∧
      ∃ Lo ⊆ Finset.Icc 1 s.N, Lo.card = t - 1 ∧ (∀ z ∈ Lo, s.pos j z < s.pos j u) ∧
      ∃ Hi ⊆ Finset.Icc 1 s.N, Hi.card = p - t - 1 ∧ (∀ z ∈ Hi, s.pos j v < s.pos j z) ∧
      ∃ hs : ↥(insert u (insert m (Lo ∪ Hi))) ≃ ↥(insert v (insert m (Lo ∪ Hi))),
        (∀ z : ↥(insert u (insert m (Lo ∪ Hi))), (z : ℕ) = u → (hs z : ℕ) = v) ∧
        (∀ z : ↥(insert u (insert m (Lo ∪ Hi))), (z : ℕ) ≠ u → (hs z : ℕ) = z) := s3b_short_words_hs_hyps

/-- `lem_s3_short_words.step_compose`: in `s0` with `p = 2`, `F = [1,5]`, `j = 1`: the word
`h_1 : {1,2} → {3,2}` of length one with pattern `(1 2)`, and the permutation `γ = id` of `{1,2}` with
pattern `ι` (the empty product, `ts = []`). -/
theorem lem_s3_short_words_step_compose_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p, 2 ≤ p ∧ p ≤ s.N ∧ ∃ g h, s.IsInterval g h ∧ ∃ j, g ≤ j ∧ j ≤ h ∧
      ∃ (D I : ℕ → Finset ℕ) (hs : ∀ t, ↥(D t) ≃ ↥(I t)),
        (∀ t ∈ Finset.Icc 1 (p - 1), IsPSet s.N p (D t) ∧ IsPSet s.N p (I t) ∧
          s.IsWord p g h (D t) (I t) (hs t) 1 ∧ IsPatBy (s.pos j) (hs t) (adjTransp p t)) ∧
      ∃ Y : Finset ℕ, IsPSet s.N p Y ∧ ∃ (γ : Equiv.Perm ↥Y) (ts : List ℕ),
        (∀ t ∈ ts, 1 ≤ t ∧ t < p) ∧ IsPatBy (s.pos j) γ ((ts.map (adjTransp p)).prod) := by
  have hD : IsPSet 4 2 (insert 1 {2}) := isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num)
  have hI : IsPSet 4 2 (insert 3 {2}) := isPSet_pair' (N := 4) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, le_refl _, by decide, 1, 5,
    ⟨le_refl _, by norm_num, by decide⟩, 1, le_refl _, by norm_num, fun _ => insert 1 {2},
    fun _ => insert 3 {2}, fun _ => hsOne, ?_, {1, 2},
    isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num), Equiv.refl _, [], by simp, ?_⟩
  · intro t ht
    have ht1 : t = 1 := by simpa using ht
    subst ht1
    exact ⟨hD, hI, isWord_one s0 hD hI _ (s0_realized (le_refl _) (by norm_num) (le_refl _) hD.1 hI.1 _),
      hsOne_pattern⟩
  · simpa using refl_pattern

/-! ### `lem:s3-growth` -/

namespace S3bAux

theorem s0_words {Y : Finset ℕ} (hY : IsPSet s0.N 2 Y) (γ : Equiv.Perm ↥Y) : s0.IsWordLE 2 2 2 γ 1 :=
  ⟨1, le_refl _, isWord_one s0 hY hY γ (s0_realized (by norm_num) (le_refl _) (by norm_num) hY.1 hY.1 γ)⟩

theorem s0_growthHyp : s0.GrowthHyp 2 1 1 2 1 1 {1, 2} := by
  refine ⟨by norm_num, by decide, le_refl _, le_refl _, by norm_num, by decide, le_refl _,
    fun Y hY γ => s0_words hY γ, le_refl _, isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num),
    fun Y hY => ?_⟩
  rw [hSetting_fiber_card (isInvol_sId 4) (le_refl _) (le_refl _) (by norm_num)
    (isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num)).1 hY.1
    (by rw [hY.2]; decide)]
  norm_num [Nat.factorial]

end S3bAux

/-- `lem_s3_growth`, all hypotheses except the last (`b ≤ p!/2`): `s0`, `p = 2`, `[g,h] = [1,1]`,
`h' = 2`, `L = 1`, `a = 1`, `X = {1,2}`. The last hypothesis fails in `s0`, where every fiber has `p!`
elements. The full witness is `lem_s3_growth_hyps` in `Paper.Checks.Stage3bGrowth`, with `p = 3` and a
setting in which only three bijections of `{1,2,3}` are realized in `[1,2]` (and only the identity in
`S₁`). For `p ≤ 2` the hypotheses of `lem_s3_growth` are contradictory (`b ≥ 1` always, while the
conclusion gives `b ≥ a(1 + 1/(2L)) > 1 ≥ p!/2`). -/
theorem lem_s3_growth_hyps_except_bound :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p, 1 ≤ p ∧ p ≤ s.N ∧ ∃ g h h', 1 ≤ g ∧ g ≤ h ∧ h < h' ∧ h' ≤ s.m ∧
      ∃ L : ℕ, 1 ≤ L ∧
      (∀ Y : Finset ℕ, IsPSet s.N p Y → ∀ γ : Equiv.Perm ↥Y, s.IsWordLE p (h + 1) h' γ L) ∧
      ∃ a : ℝ, 1 ≤ a ∧
      ∃ X : Finset ℕ, IsPSet s.N p X ∧ ∀ Y : Finset ℕ, IsPSet s.N p Y → a ≤ ((s.fiber g h X Y).card : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := s0_growthHyp
  exact ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, h1, h2, 1, 1, 2, h3, h4, h5, h6, 1, h7, h8,
    1, h9, {1, 2}, h10, h11⟩

/-- `lem_s3_growth.step_bounds`. -/
theorem lem_s3_growth_step_bounds_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p g h h' L a X, s.GrowthHyp p g h h' L a X ∧ ∃ Y : Finset ℕ, IsPSet s.N p Y :=
  ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, 1, 1, 2, 1, 1, {1, 2}, s0_growthHyp, {2, 4},
    isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num)⟩

/-- `lem_s3_growth.step_letter`: `β : {1,2} → {2,4}` realized in `[2,2]`. -/
theorem lem_s3_growth_step_letter_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p g h h' L a X, s.GrowthHyp p g h h' L a X ∧ ∃ Y Z : Finset ℕ, IsPSet s.N p Y ∧ IsPSet s.N p Z ∧
      ∃ β : ↥Y ≃ ↥Z, s.IsRealized (h + 1) h' β := by
  have hY : IsPSet 4 2 {1, 2} := isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num)
  have hZ : IsPSet 4 2 {2, 4} := isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, 1, 1, 2, 1, 1, {1, 2}, s0_growthHyp,
    {1, 2}, {2, 4}, hY, hZ, Finset.equivOfCardEq (by decide),
    s0_realized (by norm_num) (le_refl _) (by norm_num) hY.1 hZ.1 _⟩

/-- `lem_s3_growth.step_word`: a word of length one in `[2,2]`. -/
theorem lem_s3_growth_step_word_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p g h h' L a X, s.GrowthHyp p g h h' L a X ∧
      ∃ (Y Z : Finset ℕ) (f : ↥Y ≃ ↥Z) (l : ℕ), s.IsWord p (h + 1) h' Y Z f l := by
  have hY : IsPSet 4 2 {1, 2} := isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num)
  have hZ : IsPSet 4 2 {2, 4} := isPSet_pair (N := 4) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨SV, inferInstance, inferInstance, s0, s0_isSetting, 2, 1, 1, 2, 1, 1, {1, 2}, s0_growthHyp,
    {1, 2}, {2, 4}, Finset.equivOfCardEq (by decide), 1,
    isWord_one s0 hY hZ _ (s0_realized (by norm_num) (le_refl _) (by norm_num) hY.1 hZ.1 _)⟩

/-- `lem_s3_growth.step_expectation_upper`. -/
theorem lem_s3_growth_step_expectation_upper_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p g h h' L a X, s.GrowthHyp p g h h' L a X ∧ ∃ Y : Finset ℕ, IsPSet s.N p Y :=
  lem_s3_growth_step_bounds_hyps

/-! ### `thm:s3-extraction` (`p = w = 2`: `N = 4`, `T = 5`, `M = 1600`, `Q = 9603`) -/

namespace S3bAux

theorem bufferN_two : bufferN 2 2 = 4 := by norm_num [bufferN]
theorem bufferT_two : bufferT 2 = 5 := by norm_num [bufferT]
theorem bufferM_two : bufferM 2 = 1600 := by norm_num [bufferM, bufferL]
theorem bufferQ_two : bufferQ 2 = 9603 := by norm_num [bufferQ, bufferM, bufferL, bufferT]

/-- The setting of the proof of `thm:s3-extraction` for `p = w = 2`, natural local orders. -/
abbrev sExt : S3Refs SV := hSetting (bufferN 2 2) (2 * bufferQ 2) sIdσ

theorem sExt_isSetting : sExt.IsSetting :=
  hSetting_isSetting (isInvol_sId _) (by rw [bufferN_two]; norm_num) (by rw [bufferQ_two]; norm_num)

theorem sExt_extrHyp : sExt.ExtrHyp 2 2 := ⟨le_refl _, le_refl _, rfl, rfl⟩

theorem sExt_realized {g h : ℕ} (hg : 1 ≤ g) (hgh : g ≤ h) (hh : h ≤ 2 * bufferQ 2) {X Y : Finset ℕ}
    (hX : X ⊆ Finset.Icc 1 sExt.N) (hY : Y ⊆ Finset.Icc 1 sExt.N) (φ : ↥X ≃ ↥Y) :
    sExt.IsRealized g h φ :=
  hSetting_isRealized (isInvol_sId _) hg hgh hh hX hY φ

theorem sExt_pair : IsPSet sExt.N 2 {1, 2} := by
  show IsPSet (bufferN 2 2) 2 {1, 2}
  rw [bufferN_two]; exact isPSet_pair (by norm_num) (by norm_num) (by norm_num)

theorem sExt_fiber_card {g h : ℕ} (hg : 1 ≤ g) (hgh : g ≤ h) (hh : h ≤ 2 * bufferQ 2) :
    (sExt.fiber g h {1, 2} {1, 2}).card = 2 :=
  hSetting_fiber_card (isInvol_sId _) hg hgh hh sExt_pair.1 sExt_pair.1 rfl

/-- `sAlt`: as `sExt`, with `σ_i = (2 3)` for even `i`. -/
abbrev sAlt : S3Refs SV := hSetting (bufferN 2 2) (2 * bufferQ 2) sAltσ

theorem sAlt_isSetting : sAlt.IsSetting :=
  hSetting_isSetting (isInvol_sAlt (by rw [bufferN_two]; norm_num)) (by rw [bufferN_two]; norm_num)
    (by rw [bufferQ_two]; norm_num)

theorem sAlt_extrHyp : sAlt.ExtrHyp 2 2 := ⟨le_refl _, le_refl _, rfl, rfl⟩

/-- In `sAlt`, an interval `[j, e]` with `j` even and `e ≥ j + 1` has the long pair `1, 2` for `j`
(consecutive in the natural order of `S_{j+1}`, at positions `1` and `3` of `<_j = 1, 3, 2, 4`). -/
theorem sAlt_hasLongPair {j e : ℕ} (hj : 1 ≤ j) (hje : j + 1 ≤ e) (hem : e ≤ 2 * bufferQ 2)
    (hpar : j % 2 = 0) : sAlt.HasLongPair 2 j e j := by
  have hσ := isInvol_sAlt (N := bufferN 2 2) (by rw [bufferN_two]; norm_num)
  have hpos : ∀ i x, 1 ≤ i → i ≤ 2 * bufferQ 2 → 1 ≤ x → x ≤ 4 → sAlt.pos i x = sAltσ i x :=
    fun i x h1 h2 h3 h4 => hSetting_pos hσ ⟨h1, h2⟩ ⟨h3, by rw [bufferN_two]; exact h4⟩
  have hN : sAlt.N = 4 := bufferN_two
  have hpar1 : (j + 1) % 2 = 1 := by omega
  refine ⟨1, 2, ?_, ?_, ⟨j + 1, by omega, hje, Or.inl ?_⟩, ?_, ?_, ?_⟩
  · rw [hN]; decide
  · rw [hN]; decide
  · rw [hpos (j + 1) 1 (by omega) (by omega) (by norm_num) (by norm_num),
      hpos (j + 1) 2 (by omega) (by omega) (by norm_num) (by norm_num)]
    simp [sAltσ, hpar1]
  · rw [hpos j 1 hj (by omega) (by norm_num) (by norm_num)]
    simp [sAltσ]
  · rw [hpos j 1 hj (by omega) (by norm_num) (by norm_num),
      hpos j 2 hj (by omega) (by norm_num) (by norm_num)]
    simp [sAltσ, hpar]
  · rw [hpos j 2 hj (by omega) (by norm_num) (by norm_num), hN]
    simp [sAltσ, hpar]

/-- In `sAlt`, every block `(F_i, j_i)` of the first half (`g = 1`) has a long pair. -/
theorem sAlt_blocks : ∀ i ∈ Finset.Icc 1 (bufferM 2),
    sAlt.HasLongPair 2 (extJEnd 1 (bufferT 2) (i - 1) + 2) (extJEnd 1 (bufferT 2) i)
      (extJEnd 1 (bufferT 2) (i - 1) + 2) := by
  intro i hi
  have hi' := Finset.mem_Icc.1 hi
  rw [bufferM_two] at hi'
  apply sAlt_hasLongPair <;> simp only [extJEnd, bufferT_two, bufferQ_two] <;> omega

end S3bAux

/-- `thm_s3_extraction.step_case_no_long_pair`: in `sExt` (natural orders), the block `F_1 = [4,8]` of
the first half has no long pair. -/
theorem thm_s3_extraction_step_case_no_long_pair_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧ ∃ w p, s.ExtrHyp w p ∧
      ∃ g : ℕ, (g = 1 ∨ g = bufferQ p + 1) ∧ ∃ i ∈ Finset.Icc 1 (bufferM p),
      ¬ s.HasLongPair p (extJEnd g (bufferT p) (i - 1) + 2) (extJEnd g (bufferT p) i)
          (extJEnd g (bufferT p) (i - 1) + 2) := by
  refine ⟨SV, inferInstance, inferInstance, sExt, sExt_isSetting, 2, 2, sExt_extrHyp, 1, Or.inl rfl, 1,
    by rw [bufferM_two]; decide, ?_⟩
  apply noLongPair_id <;> simp only [extJEnd, bufferT_two, bufferQ_two] <;> omega

/-- `thm_s3_extraction.step_words_L`. -/
theorem thm_s3_extraction_step_words_L_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧ ∃ w p, s.ExtrHyp w p :=
  ⟨SV, inferInstance, inferInstance, sExt, sExt_isSetting, 2, 2, sExt_extrHyp⟩

/-- `thm_s3_extraction.step_eta`: `g = 1`, `i = 1`, `X_1 = Y_1 = {1,2}` (a maximum fiber of
`J_0 = [2,2]`). -/
theorem thm_s3_extraction_step_eta_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧ ∃ w p, s.ExtrHyp w p ∧
      ∃ g : ℕ, (g = 1 ∨ g = bufferQ p + 1) ∧ ∃ i ∈ Finset.Icc 1 (bufferM p),
      ∃ Xi Yi : Finset ℕ, IsPSet s.N p Xi ∧ IsPSet s.N p Yi ∧
      (s.fiber (g + 1) (extJEnd g (bufferT p) (i - 1)) Xi Yi).card =
        s.maxFiber (g + 1) (extJEnd g (bufferT p) (i - 1)) p := by
  refine ⟨SV, inferInstance, inferInstance, sExt, sExt_isSetting, 2, 2, sExt_extrHyp, 1, Or.inl rfl, 1,
    by rw [bufferM_two]; decide, {1, 2}, {1, 2}, sExt_pair, sExt_pair, ?_⟩
  have e : extJEnd 1 (bufferT 2) (1 - 1) = 2 := by simp [extJEnd]
  rw [e, sExt_fiber_card (by norm_num) (le_refl _) (by rw [bufferQ_two]; norm_num),
    hSetting_maxFiber (isInvol_sId _) (by norm_num) (le_refl _) (by rw [bufferQ_two]; norm_num)
      (by rw [bufferN_two]; norm_num)]
  rfl

/-- `thm_s3_extraction.step_growth`, all hypotheses except the last (`m_M ≤ p!/2`): `sAlt`, `g = 1`,
every block of the first half has a long pair. The last hypothesis contradicts the others: the conclusion
of the step, `m_0 ≥ 1` (`item_s3_join_size`) and `thm_s3_extraction.step_contradiction` give
`m_M > p!/2`. The step is the contradiction hypothesis of the proof by contradiction of lines 9417-9429,
so it holds vacuously. -/
theorem thm_s3_extraction_step_growth_hyps_except_bound :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧ ∃ w p, s.ExtrHyp w p ∧
      ∃ g : ℕ, (g = 1 ∨ g = bufferQ p + 1) ∧
      ∀ i ∈ Finset.Icc 1 (bufferM p),
        s.HasLongPair p (extJEnd g (bufferT p) (i - 1) + 2) (extJEnd g (bufferT p) i)
          (extJEnd g (bufferT p) (i - 1) + 2) :=
  ⟨SV, inferInstance, inferInstance, sAlt, sAlt_isSetting, 2, 2, sAlt_extrHyp, 1, Or.inl rfl, sAlt_blocks⟩

/-- `thm_s3_extraction.step_large_fiber`: `sAlt`, `g = 1`, every block of the first half has a long
pair. -/
theorem thm_s3_extraction_step_large_fiber_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧ ∃ w p, s.ExtrHyp w p ∧
      ∃ g : ℕ, (g = 1 ∨ g = bufferQ p + 1) ∧
      ∀ i ∈ Finset.Icc 1 (bufferM p),
        s.HasLongPair p (extJEnd g (bufferT p) (i - 1) + 2) (extJEnd g (bufferT p) i)
          (extJEnd g (bufferT p) (i - 1) + 2) :=
  thm_s3_extraction_step_growth_hyps_except_bound

/-- `thm_s3_extraction.step_all_bijections`: `U₁ = V₁ = U₂ = V₂ = {1,2}`, whose fibers in `sExt` have
`2 = p! > p!/2` elements. -/
theorem thm_s3_extraction_step_all_bijections_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧ ∃ w p, s.ExtrHyp w p ∧
      ∃ U₁ V₁ U₂ V₂ : Finset ℕ, IsPSet s.N p U₁ ∧ IsPSet s.N p V₁ ∧ IsPSet s.N p U₂ ∧
      IsPSet s.N p V₂ ∧
      (p.factorial : ℝ) / 2 < ((s.fiber 2 (bufferQ p - 1) U₁ V₁).card : ℝ) ∧
      (p.factorial : ℝ) / 2 < ((s.fiber (bufferQ p + 2) (2 * bufferQ p - 1) U₂ V₂).card : ℝ) := by
  refine ⟨SV, inferInstance, inferInstance, sExt, sExt_isSetting, 2, 2, sExt_extrHyp, {1, 2}, {1, 2},
    {1, 2}, {1, 2}, sExt_pair, sExt_pair, sExt_pair, sExt_pair, ?_, ?_⟩
  · rw [sExt_fiber_card (by norm_num) (by rw [bufferQ_two]; norm_num) (by rw [bufferQ_two]; norm_num)]
    norm_num [Nat.factorial]
  · rw [sExt_fiber_card (by norm_num) (by rw [bufferQ_two]; norm_num) (by rw [bufferQ_two]; norm_num)]
    norm_num [Nat.factorial]

/-- `thm_s3_extraction.step_smaller_rank`: every bijection is realized in `sExt`. -/
theorem thm_s3_extraction_step_smaller_rank_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧ ∃ w p, s.ExtrHyp w p ∧
      ∀ X Y : Finset ℕ, IsPSet s.N p X → IsPSet s.N p Y → ∀ φ : ↥X ≃ ↥Y,
        s.IsRealized 1 (2 * bufferQ p) φ :=
  ⟨SV, inferInstance, inferInstance, sExt, sExt_isSetting, 2, 2, sExt_extrHyp,
    fun _ _ hX hY φ => sExt_realized (le_refl _) (by rw [bufferQ_two]; norm_num) (le_refl _) hX.1 hY.1 φ⟩

/-- `thm_s3_extraction.step_final`: every bijection is realized in `sExt`. -/
theorem thm_s3_extraction_step_final_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧ ∃ w p, s.ExtrHyp w p ∧
      ∀ X Y : Finset ℕ, X ⊆ Finset.Icc 1 s.N → Y ⊆ Finset.Icc 1 s.N → X.card = Y.card → X.card ≤ p →
        ∀ φ : ↥X ≃ ↥Y, s.IsRealized 1 (2 * bufferQ p) φ :=
  ⟨SV, inferInstance, inferInstance, sExt, sExt_isSetting, 2, 2, sExt_extrHyp,
    fun _ _ hX hY _ _ φ => sExt_realized (le_refl _) (by rw [bufferQ_two]; norm_num) (le_refl _) hX hY φ⟩

/-! ### Statements about paths and cycles of well-linked sets -/

/-- `thm_s3_extraction`: the complete bipartite path of width `N = bufferN 2 2` with `2Q` clusters
`S_1, …, S_{2Q}`, each with one-shift routing. -/
theorem thm_s3_extraction_hyps :
    ∃ (w p : ℕ) (V : Type) (_ : DecidableEq V) (D : Digraph V) (P : WLData V), 2 ≤ p ∧ p ≤ w ∧
      IsWLPath D P (bufferN p w) 1 (2 * bufferQ p) ∧
      ∀ i ∈ Finset.Icc 1 (2 * bufferQ p), ClusterHasOneShiftRouting P i := by
  refine ⟨2, 2, SV, inferInstance, hD (bufferN 2 2) (2 * bufferQ 2 + 1), hData (bufferN 2 2) (2 * bufferQ 2 + 1),
    le_refl _, le_refl _, hData_isWLPath (by rw [bufferN_two]; norm_num) (by rw [bufferQ_two]; norm_num)
      (by omega), fun i _ => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := hSetting_cluster (N := bufferN 2 2) (isInvol_sId _) i
  exact ⟨_, _, h1, h2, h3⟩

/-- `thm_s3_extraction.step_wl`. -/
theorem thm_s3_extraction_step_wl_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (D : Digraph V) (P : WLData V) (N m : ℕ), IsWLPath D P N 1 m :=
  ⟨SV, inferInstance, hD 4 6, hData 4 6, 4, 5, hData_isWLPath (by norm_num) (by norm_num) (by norm_num)⟩

namespace S3bAux

theorem one_le_anchorW (K : ℕ) : 1 ≤ anchorW K := Nat.le_add_left 1 _

end S3bAux

/-- `lem_anchored_grid.grid`: `K = 2`, the complete bipartite path of width `W(2)` with clusters
`S_0, …, S_{C(2)}` (no value is computed). -/
theorem lem_anchored_grid_grid_hyps :
    ∃ K : ℕ, 2 ≤ K ∧ ∃ (V : Type) (_ : DecidableEq V) (D : Digraph V) (P : WLData V) (w a b : ℕ),
      IsWLPath D P w a b ∧ anchorW K ≤ w ∧ anchorC K ≤ b + 1 - a :=
  ⟨2, le_refl _, SV, inferInstance, hD (anchorW 2) (anchorC 2 + 1), hData (anchorW 2) (anchorC 2 + 1),
    anchorW 2, 0, anchorC 2, hData_isWLPath (one_le_anchorW 2) (Nat.zero_le _) (by omega), le_refl _,
    by omega⟩

/-- `lem_anchored_grid.step_restrict`, the hypotheses of the second part (a path of width at least
`W(K)` with at least `C(K)` clusters). The first hypothesis (every path of width exactly `W(K)` contains
a rooted grid) is the conclusion of `lem_anchored_grid.grid` for width `W(K)`; it is not witnessed here. -/
theorem lem_anchored_grid_step_restrict_hyps_second :
    ∃ K : ℕ, 2 ≤ K ∧ ∃ (V : Type) (_ : DecidableEq V) (D : Digraph V) (P : WLData V) (w ℓ : ℕ),
      IsWLPath D P w 0 ℓ ∧ anchorW K ≤ w ∧ anchorC K ≤ ℓ + 1 :=
  ⟨2, le_refl _, SV, inferInstance, hD (anchorW 2) (anchorC 2 + 1), hData (anchorW 2) (anchorC 2 + 1),
    anchorW 2, anchorC 2, hData_isWLPath (one_le_anchorW 2) (Nat.zero_le _) (by omega), le_refl _,
    by omega⟩

/-- `lem_anchored_grid.step_buffers`: a buffer block `S_0, …, S_{ℓ_B}` of width `W(2)`. -/
theorem lem_anchored_grid_step_buffers_hyps :
    ∃ K : ℕ, 2 ≤ K ∧ ∃ (V : Type) (_ : DecidableEq V) (D : Digraph V) (P : WLData V) (α β : ℕ),
      IsWLPath D P (anchorW K) α β ∧ anchorLB K ≤ β + 1 - α :=
  ⟨2, le_refl _, SV, inferInstance, hD (anchorW 2) (anchorLB 2 + 1), hData (anchorW 2) (anchorLB 2 + 1),
    0, anchorLB 2, hData_isWLPath (one_le_anchorW 2) (Nat.zero_le _) (by omega), by omega⟩

/-- `lem_anchored_grid.step_actives`: an active block `S_0, …, S_{ℓ_A}` of width `W(2)`. -/
theorem lem_anchored_grid_step_actives_hyps :
    ∃ K : ℕ, 2 ≤ K ∧ ∃ (V : Type) (_ : DecidableEq V) (D : Digraph V) (P : WLData V) (α β : ℕ),
      IsWLPath D P (anchorW K) α β ∧ anchorLA K ≤ β + 1 - α :=
  ⟨2, le_refl _, SV, inferInstance, hD (anchorW 2) (anchorLA 2 + 1), hData (anchorW 2) (anchorLA 2 + 1),
    0, anchorLA 2, hData_isWLPath (one_le_anchorW 2) (Nat.zero_le _) (by omega), by omega⟩

/-- `thm_stage3.step_path_and_grid`: `k = 2`, the complete bipartite cycle of width `w₃(2)` and length
`ℓ₃(2)` (no value is computed). -/
theorem thm_stage3_step_path_and_grid_hyps :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ (V : Type) (_ : DecidableEq V) (D : Digraph V) (P : WLData V) (w ℓ : ℕ),
      IsWLCycle D P w ℓ ∧ w₃ k ≤ w ∧ ℓ₃ k ≤ ℓ :=
  ⟨2, le_refl _, SV, inferInstance, hD (w₃ 2) (ℓ₃ 2), hData (w₃ 2) (ℓ₃ 2), w₃ 2, ℓ₃ 2,
    hData_isWLCycle (one_le_anchorW _) (Nat.le_add_left 1 _), le_refl _, le_refl _⟩

/-! ### Evaluations of the definitions of the setting on small inputs and edge cases -/

namespace S3bAux

/-- In `s0`, `pos_i` is the natural order on `[4]` (`pos_i(x) = x`). -/
example : s0.pos 3 1 = 1 ∧ s0.pos 3 4 = 4 :=
  ⟨s0_pos (by norm_num) (by norm_num), s0_pos (by norm_num) (by norm_num)⟩

/-- In `sLong`, `<_2` lists `1, 3, 2, 4`. -/
example : sLong.pos 2 1 = 1 ∧ sLong.pos 2 3 = 2 ∧ sLong.pos 2 2 = 3 ∧ sLong.pos 2 4 = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [sLong_pos (by norm_num) (by norm_num)] <;> decide

/-- Junk value: for a label outside `[N]` the segment is empty and `a_i(λ)` is the default vertex. -/
theorem s0_a_outside : s0.a 1 5 = default := by
  have h : s0.seg 5 1 = [] := by
    show (hRef 5 5).filter (fun v => decide (v ∈ (hS 4 1).verts)) = []
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hv
    simp only [decide_eq_true_eq, mem_hS_verts]
    omega
  simp [S3Refs.a, h]

/-- Every fiber of `s0` between `2`-sets has `2! = 2` elements, so the maximum is `2`. -/
theorem s0_maxFiber_two : s0.maxFiber 1 5 2 = 2 :=
  hSetting_maxFiber (isInvol_sId 4) (le_refl _) (by norm_num) (le_refl _) (by norm_num)

/-- Junk value: with no `p`-set (`p > N`), the maximum fiber size is `0`. -/
theorem s0_maxFiber_empty : s0.maxFiber 1 5 5 = 0 := by
  unfold S3Refs.maxFiber
  have h : (Finset.Icc 1 s0.N).powersetCard 5 = ∅ :=
    Finset.powersetCard_eq_empty.2 (by show (Finset.Icc 1 4).card < 5; simp)
  rw [h, Finset.empty_product, Finset.sup_empty]
  rfl

/-- The fiber of `[1,1]` from `{1,2}` to `{3,4}` in `s0` consists of both bijections. -/
theorem s0_fiber_card : (s0.fiber 1 1 {1, 2} {3, 4}).card = 2 :=
  hSetting_fiber_card (isInvol_sId 4) (le_refl _) (le_refl _) (by norm_num)
    (pair_subset (N := 4) (by norm_num) (by norm_num) (by norm_num))
    (pair_subset (N := 4) (by norm_num) (by norm_num) (by norm_num)) rfl

/-- With natural local orders there is no long pair (here `p = 2`, `F = [1,5]`, `j = 3`). -/
theorem s0_noLongPair : ¬ s0.HasLongPair 2 1 5 3 :=
  noLongPair_id (le_refl _) (le_refl _) ⟨by norm_num, by norm_num⟩

end S3bAux

end Paper.Checks
