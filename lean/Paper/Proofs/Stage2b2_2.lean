import Paper.Statements.Stage2b
import Paper.Statements.Stage2a
import Paper.Statements.Chains
import Paper.Statements.PrelimWL
import Paper.Lib.Stage2b2

/-!
# Proofs of Section 12, second half, part 2: the windowed web of a hole (proof of `thm:hole`)

One theorem `Paper.Proofs.X` for each claim `Paper.Statements.X` among the steps of the proof of
`thm:hole` from line 7720 on (the pieces, the web windows, the windowed web, the chains, the sequence
of states and the path of well-linked sets), whose hypotheses are the claims that the paper's proof
of `X` uses.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib.Stage2b2

/-- The lines of a hole form a linkage (from `thm_hole.step_families`). -/
private theorem lines_linkage {V : Type} [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V))
    (fwd : Bool) (h1 : IsLinkage τ.D Lc) (h2 : IsLinkage τ.D (τ.slabSubs R2)) :
    IsLinkage τ.D (τ.linesOf fwd Lc R2) := by
  unfold Stage2Slab.linesOf; cases fwd <;> simpa

/-- Proof of `thm:hole` (lines 7720-7724). The lines are paths (`thm_hole.step_families`), which the
paper uses tacitly: the pieces of a line are compared along it by the positions of their vertices. -/
theorem thm_hole.step_pieces (hord : Paper.Statements.thm_hole.step_order)
    (hfam : Paper.Statements.thm_hole.step_families) :
    Paper.Statements.thm_hole.step_pieces := by
  intro V _ τ Lc R2 fwd Z ts Qs hH hK x hx
  obtain ⟨hL1, hL2, -⟩ := hfam V τ Lc R2 hH
  have hnd : x.Nodup := ((lines_linkage τ Lc R2 fwd hL1 hL2).1 x hx).2
  have ho := hord V τ Lc R2 fwd Z ts Qs hH hK x hx
  -- the first and the last entry of a non-empty piece
  have hlastex : ∀ S : Finset V, ∀ u ∈ holePiece x S, ∃ t, (holePiece x S).getLast? = some t := by
    intro S u hu
    cases h : (holePiece x S).getLast? with
    | none => rw [List.getLast?_eq_none_iff] at h; rw [h] at hu; simp at hu
    | some t => exact ⟨t, rfl⟩
  have hheadex : ∀ S : Finset V, ∀ u ∈ holePiece x S, ∃ t, (holePiece x S).head? = some t := by
    intro S u hu
    cases h : (holePiece x S).head? with
    | none => rw [List.head?_eq_none_iff] at h; rw [h] at hu; simp at hu
    | some t => exact ⟨t, rfl⟩
  constructor
  · intro k hk k' hk' hkk u hu v hv
    obtain ⟨A, B, hx1, -, -, -, hlast⟩ := holePiece_decomp x (linkVerts (Qs k))
    obtain ⟨A', B', hx2, -, -, hhd', -⟩ := holePiece_decomp x (linkVerts (Qs k'))
    obtain ⟨t, ht⟩ := hlastex _ u hu
    obtain ⟨h', hh'⟩ := hheadex _ v hv
    have htP := List.mem_of_getLast? ht
    have hh'P := List.mem_of_head? hh'
    have hsub1 : List.Sublist (holePiece x (linkVerts (Qs k))) x := by
      have := (List.infix_append A (holePiece x (linkVerts (Qs k))) B).sublist
      rwa [← hx1] at this
    have hP1 : (holePiece x (linkVerts (Qs k))).Nodup := hnd.sublist hsub1
    have hmem1 : ∀ y ∈ holePiece x (linkVerts (Qs k)), y ∈ x := fun y hy => hsub1.subset hy
    have hsub2 : List.Sublist (holePiece x (linkVerts (Qs k'))) x := by
      have := (List.infix_append A' (holePiece x (linkVerts (Qs k'))) B').sublist
      rwa [← hx2] at this
    have hmem2 : ∀ y ∈ holePiece x (linkVerts (Qs k')), y ∈ x := fun y hy => hsub2.subset hy
    have hpre := ho k hk k' hk' hkk t (hmem1 t htP) (hlast t ht) h' (hmem2 h' hh'P) (hhd' h' hh')
    rw [precedes_iff_idxOf hnd] at hpre ⊢
    have i1 : x.idxOf u ≤ x.idxOf t := by
      rw [idxOf_middle hx1 hnd hu, idxOf_middle hx1 hnd htP]
      have := idxOf_le_of_getLast hP1 hu ht
      omega
    have i2 : x.idxOf h' ≤ x.idxOf v := by
      rw [idxOf_middle hx2 hnd hh'P, idxOf_middle hx2 hnd hv, idxOf_of_head hh']
      omega
    exact ⟨hmem1 u hu, hmem2 v hv, by omega⟩
  · intro k hk k' hk' hkk
    rw [Finset.disjoint_left]
    intro v hv hvS'
    rw [List.mem_toFinset] at hv
    obtain ⟨A, B, hx1, -, -, hhd, hlast⟩ := holePiece_decomp x (linkVerts (Qs k))
    have hsub1 : List.Sublist (holePiece x (linkVerts (Qs k))) x := by
      have := (List.infix_append A (holePiece x (linkVerts (Qs k))) B).sublist
      rwa [← hx1] at this
    have hP1 : (holePiece x (linkVerts (Qs k))).Nodup := hnd.sublist hsub1
    have hmem1 : ∀ y ∈ holePiece x (linkVerts (Qs k)), y ∈ x := fun y hy => hsub1.subset hy
    rcases lt_or_gt_of_ne hkk with hlt | hgt
    · obtain ⟨t, ht⟩ := hlastex _ v hv
      have htP := List.mem_of_getLast? ht
      have hpre := ho k hk k' hk' hlt t (hmem1 t htP) (hlast t ht) v (hmem1 v hv) hvS'
      rw [precedes_iff_idxOf hnd] at hpre
      have i1 : x.idxOf v ≤ x.idxOf t := by
        rw [idxOf_middle hx1 hnd hv, idxOf_middle hx1 hnd htP]
        have := idxOf_le_of_getLast hP1 hv ht
        omega
      omega
    · obtain ⟨h, hh⟩ := hheadex _ v hv
      have hhP := List.mem_of_head? hh
      have hpre := ho k' hk' k hk hgt v (hmem1 v hv) hvS' h (hmem1 h hhP) (hhd h hh)
      rw [precedes_iff_idxOf hnd] at hpre
      have i2 : x.idxOf h ≤ x.idxOf v := by
        rw [idxOf_middle hx1 hnd hhP, idxOf_middle hx1 hnd hv, idxOf_of_head hh]
        omega
      omega

/-- The windows of the layout are non-empty intervals of `[1, ℓ']` (from `sec_stage2_slab.layout_bounds`:
the layout ends before `ℓ₂' ≤ ℓ'`). -/
private theorem window_bounds {V : Type} [DecidableEq V] (τ : Stage2Slab V)
    (hlb : Paper.Statements.sec_stage2_slab.layout_bounds) (t k : ℕ) (ht : t ≤ τ.cP + 1)
    (hk : k < τ.b) :
    (τ.layout.window t k).1 ≤ (τ.layout.window t k).2 ∧ (τ.layout.window t k).2 ≤ τ.ℓ' := by
  obtain ⟨h1, h2, -⟩ := hlb V τ.toStage2Setting
  have hg : τ.layout.g = τ.cG := by
    simp only [Stage2Setting.layout, LayoutParams.g, Stage2Setting.cG, closingG, closingL]
  have hper : τ.layout.period = τ.b * τ.cG + τ.s := by
    simp only [LayoutParams.period, hg]; rfl
  have hG1 : 1 ≤ τ.cG := by
    have := τ.hw
    unfold Stage2Setting.cG closingG closingH0 closingL
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hbnd : ((τ.cP + 2) * τ.b * τ.cG + (τ.cP + 1) * τ.s : ℕ) < τ.ℓ' := by
    have : (((τ.cP + 2) * τ.b * τ.cG + (τ.cP + 1) * τ.s : ℕ) : ℝ) < τ.ℓ' := by
      push_cast; linarith
    exact_mod_cast this
  simp only [LayoutParams.window, hper, hg]
  constructor
  · nlinarith
  · have e1 : t * (τ.b * τ.cG + τ.s) ≤ (τ.cP + 1) * (τ.b * τ.cG + τ.s) := Nat.mul_le_mul_right _ ht
    have e2 : (k + 1) * τ.cG ≤ τ.b * τ.cG := Nat.mul_le_mul_right _ hk
    have e3 : (τ.cP + 1) * (τ.b * τ.cG + τ.s) + τ.b * τ.cG =
        (τ.cP + 2) * τ.b * τ.cG + (τ.cP + 1) * τ.s := by ring
    omega

/-- Proof of `thm:hole` (line 7725). Besides the claims cited in the paper's proof, the proof uses that
the windows of the layout are non-empty intervals of `[1, ℓ']` (`sec_stage2_slab.layout_bounds`, line 7405),
so that `sec_stage2_base.part_disjoint` applies to them: this is how "the sweeps of distinct stretches"
are disjoint (line 7664).

The paper's sentence cites line 7664 ("sweeps of distinct windows are disjoint",
`thm_hole.step_sweeps_slab_disjoint`). That statement is about the sweeps `sweep 𝓛 𝓡₂^- h₀ Q_W` of paths
`Q_W` of `D₀[W]`, whereas the kept family (`Stage2Slab.IsKeptFamily`) records a kept crosser only as a
path of `D₀[W]` for a good window `W` of its stretch, so it cannot be applied here. The proof uses
instead the premises from which line 7664 follows (`windows_disjoint` and `part_disjoint`, which are
also the hypotheses of `thm_hole.step_sweeps_slab_disjoint`): the same dependency, one step shorter. -/
theorem thm_hole.step_windows_disjoint (hpcs : Paper.Statements.thm_hole.step_pieces)
    (hfam : Paper.Statements.thm_hole.step_families)
    (hwd : Paper.Statements.sec_stage2_slab.windows_disjoint)
    (hpd : Paper.Statements.sec_stage2_base.part_disjoint)
    (hlb : Paper.Statements.sec_stage2_slab.layout_bounds) :
    Paper.Statements.thm_hole.step_windows_disjoint := by
  intro V _ τ Lc R2 fwd Z ts Qs hH hK
  have hp := hpcs V τ Lc R2 fwd Z ts Qs hH hK
  obtain ⟨hL1, hL2, -⟩ := hfam V τ Lc R2 hH
  have hlink := lines_linkage τ Lc R2 fwd hL1 hL2
  obtain ⟨-, hmono, hQ, -, -⟩ := hK
  have hqv : ∀ k ∈ Finset.Icc 1 τ.cK2, ∀ q ∈ Qs k, ∃ kk, τ.IsGoodWindow (ts k) kk ∧
      ∀ v ∈ q, v ∈ (τ.D0On (τ.layout.window (ts k) kk)).verts := by
    intro k hk q hq
    obtain ⟨kk, hgw, hpath⟩ := ((hQ k hk).2.2 q hq).1
    exact ⟨kk, hgw, hpath.1.2.1⟩
  have hQdisj : ∀ k ∈ Finset.Icc 1 τ.cK2, ∀ k' ∈ Finset.Icc 1 τ.cK2, k ≠ k' →
      Disjoint (linkVerts (Qs k)) (linkVerts (Qs k')) := by
    intro k hk k' hk' hne
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [linkVerts, Finset.mem_biUnion, List.mem_toFinset] at hv hv'
    obtain ⟨q, hq, hvq⟩ := hv
    obtain ⟨q', hq', hvq'⟩ := hv'
    obtain ⟨kk, hgw, hqin⟩ := hqv k hk q hq
    obtain ⟨kk', hgw', hqin'⟩ := hqv k' hk' q' hq'
    have hts : ts k ≠ ts k' := by
      rcases lt_or_gt_of_ne hne with h | h
      · have := hmono k hk k' hk' h
        cases fwd <;> simp at this <;> omega
      · have := hmono k' hk' k hk h
        cases fwd <;> simp at this <;> omega
    have hW := hwd V τ.toStage2Setting (ts k) kk (ts k') kk' hgw.1 hgw.2.1 hgw'.1 hgw'.2.1
      (by intro e; simp only [Prod.mk.injEq] at e; exact hts e.1)
    obtain ⟨b1, b2⟩ := window_bounds τ hlb (ts k) kk hgw.1 hgw.2.1
    obtain ⟨b1', b2'⟩ := window_bounds τ hlb (ts k') kk' hgw'.1 hgw'.2.1
    have hPD := hpd V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal _ _ _ _ b1 b2 b1' b2' hW
    exact Finset.disjoint_left.mp hPD (hqin v hvq) (hqin' v hvq')
  refine ⟨?_, ?_⟩
  · intro k hk k' hk' hne
    rw [Finset.disjoint_left]
    intro v hv hv'
    unfold holeWebWindow at hv hv'
    simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset] at hv hv'
    rcases hv with hv | ⟨x, hx, hvx⟩ <;> rcases hv' with hv' | ⟨y, hy, hvy⟩
    · exact Finset.disjoint_left.mp (hQdisj k hk k' hk' hne) hv hv'
    · exact Finset.disjoint_left.mp ((hp y hy).2 k' hk' k hk (Ne.symm hne))
        (List.mem_toFinset.mpr hvy) hv
    · exact Finset.disjoint_left.mp ((hp x hx).2 k hk k' hk' hne) (List.mem_toFinset.mpr hvx) hv'
    · by_cases hxy : x = y
      · subst hxy
        rcases lt_or_gt_of_ne hne with h | h
        · exact ((hp x hx).1 k hk k' hk' h v hvx v hvy).1 rfl
        · exact ((hp x hx).1 k' hk' k hk h v hvy v hvx).1 rfl
      · exact Finset.disjoint_left.mp (hlink.2 hx hy hxy)
          (List.mem_toFinset.mpr ((holePiece_sublist _ _).subset hvx))
          (List.mem_toFinset.mpr ((holePiece_sublist _ _).subset hvy))
  · intro x hx k hk
    ext v
    simp only [Finset.mem_inter, List.mem_toFinset, holeWebWindow, Finset.mem_union,
      Finset.mem_biUnion]
    constructor
    · rintro ⟨hvx, hv | ⟨y, hy, hvy⟩⟩
      · exact mem_holePiece_of_mem hvx hv
      · by_cases hxy : x = y
        · subst hxy; exact hvy
        · exact absurd (List.mem_toFinset.mpr ((holePiece_sublist _ _).subset hvy))
            (Finset.disjoint_left.mp (hlink.2 hx hy hxy) (List.mem_toFinset.mpr hvx))
    · intro hv
      exact ⟨(holePiece_sublist _ _).subset hv, Or.inr ⟨x, hx, hv⟩⟩

/-- Proof of `thm:hole` (line 7726). -/
theorem thm_hole.step_windowed_web (hwin : Paper.Statements.thm_hole.step_windows_disjoint)
    (hpcs : Paper.Statements.thm_hole.step_pieces)
    (hfam : Paper.Statements.thm_hole.step_families) :
    Paper.Statements.thm_hole.step_windowed_web := by
  intro V _ τ Lc R2 fwd Z ts Qs hH hK
  have hp := hpcs V τ Lc R2 fwd Z ts Qs hH hK
  obtain ⟨hwd, hwx⟩ := hwin V τ Lc R2 fwd Z ts Qs hH hK
  obtain ⟨hL1, hL2, -⟩ := hfam V τ Lc R2 hH
  have hlink := lines_linkage τ Lc R2 fwd hL1 hL2
  obtain ⟨-, -, hQ, -, -⟩ := hK
  -- the piece `a[k]` of the windowed web is the segment `holePiece`
  have hpiece : ∀ a ∈ τ.linesOf fwd Lc R2, ∀ k ∈ Finset.Icc 1 τ.cK2,
      (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).piece a k = holePiece a (linkVerts (Qs k)) := by
    intro a ha k hk
    obtain ⟨A, B, hx, -⟩ := holePiece_decomp a (linkVerts (Qs k))
    exact filter_eq_middle hx ((hlink.1 a ha).2) _ (hwx a ha k hk)
  refine ⟨hlink, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk v hv
    change v ∈ holeWebWindow (τ.linesOf fwd Lc R2) (Qs k) at hv
    unfold holeWebWindow at hv
    simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, linkVerts] at hv
    rcases hv with ⟨q, hq, hvq⟩ | ⟨x, hx, hvx⟩
    · exact ((hQ k hk).2.1.1 q hq).1.2.1 v hvq
    · exact (hlink.1 x hx).1.2.1 v ((holePiece_sublist _ _).subset hvx)
  · exact hwd
  · intro k hk
    refine ⟨(hQ k hk).2.1, fun q hq v hv => ?_⟩
    change v ∈ holeWebWindow (τ.linesOf fwd Lc R2) (Qs k)
    unfold holeWebWindow
    simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, linkVerts]
    exact Or.inl ⟨q, hq, hv⟩
  · intro a ha k hk
    rw [hpiece a ha k hk]
    exact holePiece_infix a _
  · intro a ha k hk k' hk' hkk u hu v hv
    change u ∈ (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).piece a k at hu
    change v ∈ (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).piece a k' at hv
    rw [hpiece a ha k hk] at hu
    rw [hpiece a ha k' hk'] at hv
    exact (hp a ha).1 k hk k' hk' hkk u hu v hv

/-- The lines of a hole are `n₁` paths (from `thm_hole.step_families`). -/
private theorem lines_card {V : Type} [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V))
    (fwd : Bool) (h1 : Lc.card = τ.cN1) (h2 : (τ.slabSubs R2).card = τ.cN1) :
    (τ.linesOf fwd Lc R2).card = τ.cN1 := by
  unfold Stage2Slab.linesOf; cases fwd <;> simpa

/-- `numMet` and the set `Y(q)` of `lem:prune` count the same lines. -/
private theorem card_metLines {V : Type} [DecidableEq V] (A : Finset (List V)) (q : List V) :
    (WindowedWeb.metLines A q).card = numMet A q := by
  unfold WindowedWeb.metLines numMet WindowedWeb.Meets
  congr 1

/-- Proof of `thm:hole` (lines 7827-7831). -/
theorem thm_hole.step_pairs_prune (hww : Paper.Statements.thm_hole.step_windowed_web)
    (hpr : Paper.Statements.lem_prune) (hm1 : Paper.Statements.eq_stage2_hole_reserves.m1_gt)
    (hfam : Paper.Statements.thm_hole.step_families) :
    Paper.Statements.thm_hole.step_pairs_prune := by
  intro V _ τ Lc R2 fwd Z ts Qs hH hK k hk
  have hW := hww V τ Lc R2 fwd Z ts Qs hH hK
  set W := holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs with hWdef
  have hw0 : 1 ≤ τ.w0 := by
    have := τ.hw; unfold Stage2Setting.w0 closingW0; omega
  obtain ⟨hchain, hsum⟩ := hpr V τ.D W τ.w0 hW hw0 k hk W.A subset_rfl
  obtain ⟨-, -, hQ, -, -⟩ := hK
  obtain ⟨-, -, -, hLc, hRc, -⟩ := hfam V τ Lc R2 hH
  have hlines : W.A.card = τ.cN1 := lines_card τ Lc R2 fwd hLc hRc
  have hsplit : ∀ q ∈ W.Q k, (W.pruned τ.w0 k W.A q).card +
      (WindowedWeb.metLines W.A q \ W.pruned τ.w0 k W.A q).card = τ.cH0 := by
    intro q hq
    have hs : W.pruned τ.w0 k W.A q ⊆ WindowedWeb.metLines W.A q := Finset.filter_subset _ _
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hs, card_metLines]
    exact ((hQ k hk).2.2 q hq).2.1
  have hQc : (W.Q k).card = τ.cM1 := (hQ k hk).1
  have hm : 2 * ((τ.w0 - 1) * τ.cN1 ^ 2) < τ.cM1 * τ.cH0 := by
    have h := hm1 τ.w τ.ℓ τ.hw τ.hℓ
    have hH0 : (0 : ℝ) < closingH0 τ.w τ.ℓ := by
      have := τ.hw
      have : 0 < closingH0 τ.w τ.ℓ := by unfold closingH0 closingL; positivity
      exact_mod_cast this
    rw [div_lt_iff₀ hH0] at h
    have hc : (((2 * ((τ.w0 - 1) * τ.cN1 ^ 2) : ℕ)) : ℝ) =
        2 * ((closingW0 τ.w : ℝ) - 1) * (closingN1 τ.w τ.ℓ : ℝ) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hw0]
      simp only [Stage2Setting.w0, Stage2Setting.cN1]
      push_cast; ring
    have : (((2 * ((τ.w0 - 1) * τ.cN1 ^ 2) : ℕ)) : ℝ) < ((τ.cM1 * τ.cH0 : ℕ) : ℝ) := by
      rw [hc]; push_cast; exact h
    exact_mod_cast this
  have key : ∑ q ∈ W.Q k, τ.cH0 < ∑ q ∈ W.Q k, 2 * (W.pruned τ.w0 k W.A q).card := by
    rw [Finset.sum_const, hQc, smul_eq_mul, ← Finset.mul_sum]
    have h1 : ∑ q ∈ W.Q k, ((W.pruned τ.w0 k W.A q).card +
        (WindowedWeb.metLines W.A q \ W.pruned τ.w0 k W.A q).card) = ∑ q ∈ W.Q k, τ.cH0 :=
      Finset.sum_congr rfl hsplit
    rw [Finset.sum_add_distrib, Finset.sum_const, hQc, smul_eq_mul] at h1
    rw [hlines] at hsum
    generalize τ.cM1 * τ.cH0 = A at *
    generalize (τ.w0 - 1) * τ.cN1 ^ 2 = B at *
    omega
  obtain ⟨q, hq, hlt⟩ := Finset.exists_lt_of_sum_lt key
  exact ⟨⟨k, q, W.pruned τ.w0 k W.A q⟩, hchain q hq, rfl, hlt⟩

/-- Proof of `thm:hole` (lines 7832-7833). The step uses only the sizes of the lines
(`thm_hole.step_families`); that the web is a windowed web is not needed for this count. -/
theorem thm_hole.step_sum (hfam : Paper.Statements.thm_hole.step_families) :
    Paper.Statements.thm_hole.step_sum := by
  intro V _ τ Lc R2 fwd Z ts Qs hH hK c hc
  obtain ⟨-, -, -, hLc, hRc, -⟩ := hfam V τ Lc R2 hH
  have hlines := lines_card τ Lc R2 fwd hLc hRc
  have hinj : Set.InjOn c (Finset.Icc 1 τ.cK2 : Set ℕ) := by
    intro k hk k' hk' he
    have h1 := (hc k hk).2.1
    have h2 := (hc k' hk').2.1
    rw [he] at h1
    exact h1.symm.trans h2
  have hK1 : 1 ≤ τ.cK2 := by
    have := τ.hw
    unfold Stage2Setting.cK2 closingK2 closingL
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨⟨?_, subset_rfl, ?_, ?_, ?_⟩, by rw [Finset.card_image_of_injOn hinj]; simp, ?_⟩
  · intro c' hc'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc'
    exact (hc k hk).1
  · rw [hlines]
  · intro c' hc'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc'
    exact (hc k hk).1.2.2.1
  · intro c1 hc1 c2 hc2 hkk a ha1 ha2
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc1
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hc2
    rw [(hc k hk).2.1, (hc k' hk').2.1] at hkk
    rw [hkk]
  · unfold WindowedWeb.chainSizeSum
    rw [Finset.sum_image hinj]
    have hlt : ∑ k ∈ Finset.Icc 1 τ.cK2, τ.cH0 < ∑ k ∈ Finset.Icc 1 τ.cK2, 2 * (c k).Y.card :=
      Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩⟩
        (fun k hk => (hc k hk).2.2)
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, ← Finset.mul_sum] at hlt
    have hlt' : ((τ.cK2 * τ.cH0 : ℕ) : ℝ) < ((2 * ∑ k ∈ Finset.Icc 1 τ.cK2, (c k).Y.card : ℕ) : ℝ) := by
      exact_mod_cast (show τ.cK2 + 1 - 1 = τ.cK2 by omega) ▸ hlt
    push_cast at hlt' ⊢
    linarith

/-- Proof of `thm:hole` (line 7838). The bounds `w₀ ≥ 1` and `L ≥ 3` of `lem:levels` follow from
`w ≥ 1` and `ℓ ≥ 2` (as in `step_seqpath`). -/
theorem thm_hole.step_levels (hlev : Paper.Statements.lem_levels)
    (hres : Paper.Statements.thm_hole.step_reserve_ineqs)
    (hww : Paper.Statements.thm_hole.step_windowed_web) :
    Paper.Statements.thm_hole.step_levels := by
  intro V _ τ Lc R2 fwd Z ts Qs hH hK C hC hCc hsum
  have hW := hww V τ Lc R2 fwd Z ts Qs hH hK
  have hw0 : 1 ≤ closingW0 τ.w := by have := τ.hw; unfold closingW0; omega
  have hL3 : 3 ≤ closingL τ.ℓ := by have := τ.hℓ; unfold closingL; omega
  obtain ⟨r1, r2⟩ := hres τ.w τ.ℓ τ.hw τ.hℓ
  have hpos : (0 : ℝ) ≤ (τ.cK2 : ℝ) * τ.cH0 / 2 := by positivity
  refine hlev V τ.D _ τ.w0 τ.cL hW hw0 hL3 C (τ.linesOf fwd Lc R2) (τ.cN1 : ℝ) τ.cK2
    (WindowedWeb.chainSizeSum C) hC hCc rfl ?_ ?_
  · have : 2 * (closingL τ.ℓ : ℝ) * closingN1 τ.w τ.ℓ < (closingK2 τ.w τ.ℓ : ℝ) * closingH0 τ.w τ.ℓ / 2 :=
      r1
    change 2 * (closingL τ.ℓ : ℝ) * closingN1 τ.w τ.ℓ ≤ _
    change (closingK2 τ.w τ.ℓ : ℝ) * closingH0 τ.w τ.ℓ / 2 < _ at hsum
    linarith
  · change (closingK2 τ.w τ.ℓ : ℝ) * closingH0 τ.w τ.ℓ / 2 < _ at hsum
    change (0 : ℝ) ≤ (closingK2 τ.w τ.ℓ : ℝ) * closingH0 τ.w τ.ℓ / 2 at hpos
    change 2 * (closingW0 τ.w : ℝ) * (closingL τ.ℓ : ℝ) ^ 2 * closingN1 τ.w τ.ℓ *
      (closingK2 τ.w τ.ℓ : ℝ) ^ 2 < _
    have := mul_lt_mul'' hsum hsum hpos hpos
    nlinarith

/-- `(L - 1) = ℓ` for `L = ℓ + 1`. -/
private theorem cL_sub_one {V : Type} [DecidableEq V] (τ : Stage2Slab V) : τ.cL - 1 = τ.ℓ := by
  unfold Stage2Setting.cL closingL; omega

/-- The states of a sequence of the construction before `lem:seqpath` are states (`IsState`). -/
private theorem seq_state {V : Type} [DecidableEq V] {W : WindowedWeb V} {w₀ L : ℕ}
    {s : ℕ → WebState V} {U : ℕ → Finset (List V)} (h : W.IsSeqConstruction w₀ L s U) {i : ℕ}
    (hi : i ≤ L) : W.IsState w₀ (s i) :=
  h.1.1 (s i) (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)

/-- Proof of `thm:hole` (line 7841). -/
theorem thm_hole.step_D1D2 (hsp : Paper.Statements.lem_seqpath)
    (hww : Paper.Statements.thm_hole.step_windowed_web)
    (hfam : Paper.Statements.thm_hole.step_families) :
    Paper.Statements.thm_hole.step_D1D2 := by
  intro V _ τ Lc R2 fwd Z ts Qs hH hK s U hSC
  have hW := hww V τ Lc R2 fwd Z ts Qs hH hK
  obtain ⟨hL1, hL2, -⟩ := hfam V τ Lc R2 hH
  have hlink := lines_linkage τ Lc R2 fwd hL1 hL2
  have hw0 : 1 ≤ τ.w0 := by have := τ.hw; unfold Stage2Setting.w0 closingW0; omega
  have hL3 : 3 ≤ τ.cL := by have := τ.hℓ; unfold Stage2Setting.cL closingL; omega
  have h := hsp V τ.D _ τ.w0 τ.cL hW hw0 hL3 s U hSC
  simp only [cL_sub_one] at h
  obtain ⟨-, -, -, hA1, hBL, hpre, hpost⟩ := h
  set W := holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs with hWdef
  set p := W.seqPathData s U with hp
  have hLℓ : τ.cL = τ.ℓ + 1 := by unfold Stage2Setting.cL closingL; rfl
  -- the sets `U 1` and `U L` consist of lines
  have hU1 : U 1 ⊆ τ.linesOf fwd Lc R2 := by
    intro a ha
    have h1 := ((hSC.2 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).1 ha)
    have h2 : a ∈ (s 1).c.Y := by
      have := (Finset.mem_inter.mp h1).2
      exact (Finset.mem_filter.mp this).1
    exact (seq_state hSC (by omega)).1.2.2.1 h2
  have hUL : U τ.cL ⊆ τ.linesOf fwd Lc R2 := by
    intro a ha
    have h1 := ((hSC.2 τ.cL (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).1 ha)
    have h2 : a ∈ (s τ.cL).c.Y := by
      have := (Finset.mem_inter.mp h1).2
      exact (Finset.mem_filter.mp this).1
    exact (seq_state hSC le_rfl).1.2.2.1 h2
  have hU1c : (U 1).card = τ.w0 := (hSC.2 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).2
  have hULc : (U τ.cL).card = τ.w0 := (hSC.2 τ.cL (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).2
  have hinter : ∀ (P : List V) (X : Finset V), P.toFinset ∩ X = X.filter (fun x => x ∈ P) := by
    intro P X; ext x; simp [and_comm]
  have hBidx : p.B τ.ℓ = W.clusterB s U τ.ℓ := rfl
  have hUℓ : U (τ.ℓ + 1) = U τ.cL := by rw [hLℓ]
  refine ⟨⟨⟨U 1, hU1, hU1c, fun P hP => ?_⟩, ⟨U τ.cL, hUL, hULc, fun P hP => ?_⟩⟩, ?_, ?_⟩
  · obtain ⟨v, -, hv⟩ := hA1 P hP
    rw [hinter, hv, Finset.card_singleton]
  · obtain ⟨v, -, hv⟩ := hBL P hP
    rw [hinter, hv, Finset.card_singleton]
  · intro P hP c hc u hpre'
    have hcA : c ∈ W.clusterA s U 1 := hc
    unfold WindowedWeb.clusterA at hcA
    simp only [Finset.mem_biUnion, Option.mem_toFinset, Option.mem_def] at hcA
    obtain ⟨a, ha, hca⟩ := hcA
    have hcP : c ∈ P := Paper.Lib.Precedes.mem_right hpre'
    have hca' : c ∈ a := List.mem_of_mem_filter (List.mem_of_head? hca)
    have hPa : P = a := Paper.Lib.IsLinkage.eq_of_mem hlink hP (hU1 ha) hcP hca'
    subst hPa
    exact hpre P ha c u hca hpre'
  · intro P hP c hc u hpost'
    have hcB : c ∈ W.clusterB s U τ.ℓ := hc
    unfold WindowedWeb.clusterB at hcB
    simp only [Finset.mem_biUnion, Option.mem_toFinset, Option.mem_def] at hcB
    obtain ⟨a, ha, hca⟩ := hcB
    rw [hUℓ] at ha
    have hcP : c ∈ P := Paper.Lib.Precedes.mem_left hpost'
    have hca' : c ∈ a := List.mem_of_mem_filter (List.mem_of_getLast? hca)
    have hPa : P = a := Paper.Lib.IsLinkage.eq_of_mem hlink hP (hUL ha) hcP hca'
    subst hPa
    exact hpost P ha c u hca hpost'

/-- Proof of `thm:hole` (lines 7842-7843). -/
theorem thm_hole.step_D3 (hsp : Paper.Statements.lem_seqpath)
    (hww : Paper.Statements.thm_hole.step_windowed_web)
    (hfam : Paper.Statements.thm_hole.step_families) :
    Paper.Statements.thm_hole.step_D3 := by
  intro V _ τ Lc R2 fwd Z ts Qs hH hK s U hSC
  have hW := hww V τ Lc R2 fwd Z ts Qs hH hK
  obtain ⟨-, -, hdisj, -⟩ := hfam V τ Lc R2 hH
  have hw0 : 1 ≤ τ.w0 := by have := τ.hw; unfold Stage2Setting.w0 closingW0; omega
  have hL3 : 3 ≤ τ.cL := by have := τ.hℓ; unfold Stage2Setting.cL closingL; omega
  have h := hsp V τ.D _ τ.w0 τ.cL hW hw0 hL3 s U hSC
  simp only [cL_sub_one] at h
  obtain ⟨hU, -⟩ := h
  have hsub := part_verts_subset hU
  obtain ⟨-, -, hQ, hZm, hZc⟩ := hK
  -- lines and missed paths are disjoint
  have hLM : Disjoint (linkVerts (τ.linesOf fwd Lc R2)) (linkVerts (τ.missedOf fwd Lc R2)) := by
    unfold Stage2Slab.linesOf Stage2Slab.missedOf; cases fwd
    · exact hdisj.symm
    · exact hdisj
  unfold MissedD3
  rw [← hZc]
  apply Finset.card_le_card
  intro z hz
  refine Finset.mem_filter.mpr ⟨hZm hz, ?_⟩
  rw [Finset.disjoint_left]
  intro v hvz hvp
  have hv := hsub hvp
  simp only [WindowedWeb.unionGraph, Paper.Lib.linkGraph_verts, Paper.Lib.mem_linkVerts,
    Finset.mem_union, Finset.mem_biUnion] at hv
  obtain ⟨Q, hQ', hvQ⟩ := hv
  rcases hQ' with hQl | ⟨k, hk, hQk⟩
  · exact Finset.disjoint_left.mp hLM (Paper.Lib.mem_linkVerts_of_mem hQl hvQ)
      (Paper.Lib.mem_linkVerts_of_mem (hZm hz) (List.mem_toFinset.mp hvz))
  · have := ((hQ k hk).2.2 Q hQk).2.2.2 z hz
    exact Finset.disjoint_left.mp this (List.mem_toFinset.mpr hvQ) hvz

/-- Proof of `thm:hole` (lines 7839-7840). "Hence in `D̄`": the lines are subpaths of good rows or of
retained forward paths (`lem:ordered-middle` (iv), (v)), the rows lie in `D(𝓡₀ ∪ D₀) ⊆ D̄`
(`sec_stage2_linkages.rows_order`), and the crossers lie in parts `D₀[W]` of `D₀` for windows `W` of the
layout, which lie in `[0, ℓ']` (`sec_stage2_slab.layout_bounds`, tacit). "Within `Slab`": the lines consist
of vertices of `Slab` by definition, and the crossers lie in good windows of middle stretches
(`lem:ordered-middle` (iii)). The bounds `w₀ ≥ 1`, `L ≥ 3` of `lem:seqpath` follow from `w ≥ 1`, `ℓ ≥ 2`.
Further tacit uses: the slab subpaths are paths (`sec_prelim_digraphs.subpath_wd`), and the union of the
lines and the crossers, paths of `D̄`, is a subgraph of `D̄` (`sec_prelim_digraphs.path_subgraph`).

The paper's justification of "within `Slab`" for the crossers is line 7652 (good windows of middle
stretches lie in `Slab`, `lem:ordered-middle` (iii)), applied here to the kept crossers. The step of line
7664 (`thm_hole.step_sweeps_slab_disjoint`, stated for the sweeps `sweep 𝓛 𝓡₂^- h₀ Q_W`) is not applied:
the kept family (`Stage2Slab.IsKeptFamily`) records a kept crosser only as a path of `D₀[W]` for a good
window `W`, and `om_slab` is the premise from which line 7664 itself follows. -/
theorem thm_hole.step_seqpath (hsp : Paper.Statements.lem_seqpath)
    (hww : Paper.Statements.thm_hole.step_windowed_web)
    (hro : Paper.Statements.sec_stage2_linkages.rows_order)
    (hwl : Paper.Statements.obs_wl_basic.iii)
    (hrow : Paper.Statements.lem_ordered_middle.om_row)
    (hfwd : Paper.Statements.lem_ordered_middle.om_forward)
    (hslab : Paper.Statements.lem_ordered_middle.om_slab)
    (hlb : Paper.Statements.sec_stage2_slab.layout_bounds)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (hswd : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.thm_hole.step_seqpath := by
  intro V _ τ Lc R2 fwd Z ts Qs hH hK s U hSC
  have hW := hww V τ Lc R2 fwd Z ts Qs hH hK
  have hw0 : 1 ≤ τ.w0 := by have := τ.hw; unfold Stage2Setting.w0 closingW0; omega
  have hL3 : 3 ≤ τ.cL := by have := τ.hℓ; unfold Stage2Setting.cL closingL; omega
  have h := hsp V τ.D _ τ.w0 τ.cL hW hw0 hL3 s U hSC
  simp only [cL_sub_one] at h
  obtain ⟨hU, -⟩ := h
  obtain ⟨-, -, -, hRlink, hRD⟩ := hro V τ.toStage2Rows
  have hD0 : τ.D0.IsSubgraph τ.Dbar :=
    Paper.Lib.IsSubgraph.trans (Paper.Lib.isSubgraph_union_right _ _) hRD
  obtain ⟨hLV, hRG, -, -, -⟩ := hH
  obtain ⟨hts, -, hQ, -, -⟩ := hK
  -- the lines are walks of `D̄` and consist of vertices of `Slab`
  have hslabSub : ∀ Q : List V, ∀ v ∈ τ.slabSub Q, v ∈ τ.slab := by
    intro Q v hv
    have := (List.mem_filter.mp hv).2
    simpa using this
  have hline : ∀ Q ∈ τ.linesOf fwd Lc R2, IsPath τ.Dbar Q ∧ ∀ v ∈ Q, v ∈ τ.slab := by
    intro Q hQl
    unfold Stage2Slab.linesOf at hQl
    cases fwd
    · simp only [Bool.false_eq_true, ↓reduceIte, Stage2Slab.slabSubs, Finset.mem_image] at hQl
      obtain ⟨a, ha, rfl⟩ := hQl
      have hag := hRG ha
      obtain ⟨-, ⟨u, v, hu, huv, he⟩, -, -⟩ := (hrow V τ a hag).1
      have haR : a ∈ τ.R := by
        have := hag; simp only [Stage2Slab.goodRows, Finset.mem_filter] at this; exact this.1
      have hpa := Paper.Lib.IsPath.subpath hswd (hRlink.1 a haR) hu huv
      rw [← he] at hpa
      exact ⟨Paper.Lib.IsPath.mono hRD hpa, hslabSub a⟩
    · simp only [↓reduceIte] at hQl
      have hQV := hLV hQl
      simp only [Stage2Slab.Vcal, Finset.mem_image] at hQV
      obtain ⟨F, hF, rfl⟩ := hQV
      obtain ⟨-, ⟨u, v, hu, huv, he⟩, -, -⟩ := (hfwd V τ F hF).1
      have hFF : F ∈ τ.F := by
        have := hF; simp only [Stage2Slab.Fret, Finset.mem_filter] at this; exact this.1
      have hpF := Paper.Lib.IsPath.subpath hswd (τ.hF.1.1 F hFF) hu huv
      rw [← he] at hpF
      exact ⟨Paper.Lib.IsPath.mono hD0 hpF, hslabSub F⟩
  -- the crossers are walks of `D̄` and consist of vertices of `Slab`
  have hcross : ∀ k ∈ Finset.Icc 1 τ.cK2, ∀ q ∈ Qs k, IsPath τ.Dbar q ∧ ∀ v ∈ q, v ∈ τ.slab := by
    intro k hk q hq
    obtain ⟨kk, hgw, hpath⟩ := ((hQ k hk).2.2 q hq).1
    obtain ⟨-, b2⟩ := window_bounds τ hlb (ts k) kk hgw.1 hgw.2.1
    have hsub : (τ.D0On (τ.layout.window (ts k) kk)).IsSubgraph τ.Dbar :=
      Paper.Lib.IsSubgraph.trans (part_mono τ.nf (Nat.zero_le _) b2) hD0
    refine ⟨Paper.Lib.IsPath.mono hsub hpath, fun v hv => ?_⟩
    exact (hslab V τ).1 (ts k) kk (hts k hk).1 (hts k hk).2 hgw (hpath.1.2.1 v hv)
  have hall : ∀ Q ∈ (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).A ∪
      (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).windows.biUnion
        (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).Q, IsPath τ.Dbar Q ∧ ∀ v ∈ Q, v ∈ τ.slab := by
    intro Q hQ'
    rcases Finset.mem_union.mp hQ' with hQl | hQc
    · exact hline Q hQl
    · obtain ⟨k, hk, hQk⟩ := Finset.mem_biUnion.mp hQc
      exact hcross k hk Q hQk
  have hUD : (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).unionGraph.IsSubgraph τ.Dbar :=
    Paper.Lib.linkGraph_isSubgraph hps (fun Q hQ' => (hall Q hQ').1)
  refine ⟨(hwl V τ.Dbar _ _ τ.w0 1 τ.ℓ hUD).1 hU, ?_⟩
  intro v hv
  have hv' := part_verts_subset hU hv
  simp only [WindowedWeb.unionGraph, Paper.Lib.linkGraph_verts, Paper.Lib.mem_linkVerts] at hv'
  obtain ⟨Q, hQ', hvQ⟩ := hv'
  exact (hall Q hQ').2 v hvQ

end Paper.Proofs
