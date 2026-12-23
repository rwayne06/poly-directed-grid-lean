import Paper.Statements.Stage3a
import Paper.Statements.PrelimWL
import Paper.Statements.PrelimDigraphs
import Paper.Lib.Stage3a2

/-!
# Proofs of Section 13, first part: `obs:s3-blocks` and `lem:s3-clean-columns`

One theorem `Paper.Proofs.X` for each claim `Paper.Statements.X`, whose hypotheses are the claims
that the paper's proof of `X` uses.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib Paper.Lib.Stage3a2


theorem obs_s3_blocks.step_disjoint_blocks (hparts : Paper.Statements.lem_s3_parts.i) :
    Paper.Statements.obs_s3_blocks.step_disjoint_blocks := by
  intro V _ D p w ℓ τ α β hp hb ν hν ν' hν' hne
  rw [Finset.mem_Icc] at hν hν'
  have h1 := blocks_le hb ν hν.1 hν.2
  have h2 := blocks_le hb ν' hν'.1 hν'.2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := blocks_gap hb ν ν' hν.1 hlt hν'.2
    exact (hparts V D p w 0 ℓ hp).1 _ _ _ _ (Nat.zero_le _) h1.1 h1.2 (Nat.zero_le _) h2.1 h2.2
      (Or.inl (by omega))
  · have := blocks_gap hb ν' ν hν'.1 hlt hν.2
    exact (hparts V D p w 0 ℓ hp).1 _ _ _ _ (Nat.zero_le _) h1.1 h1.2 (Nat.zero_le _) h2.1 h2.2
      (Or.inr (by omega))

theorem obs_s3_blocks.step_interfaces (hcons : Paper.Statements.lem_consecutive)
    (hlinked : Paper.Statements.obs_linked.i) :
    Paper.Statements.obs_s3_blocks.step_interfaces := by
  intro V _ D p w ℓ τ α β hp hb ν hν A'' B'' hA hB
  rw [Finset.mem_Icc] at hν
  have h1 := blocks_le hb ν hν.1 hν.2
  have hcα := hp.2.2.2.2.1 (α ν) (Nat.zero_le _) (by omega)
  have hcβ := hp.2.2.2.2.1 (β ν) (Nat.zero_le _) h1.2
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_or_lt_of_le h1.1 with heq | hlt
    · rw [← heq] at hB
      exact Finset.disjoint_of_subset_left hA (Finset.disjoint_of_subset_right hB hcα.2.2.1)
    · have := hp.2.2.2.1 (α ν) (β ν) (Nat.zero_le _) (by omega) (Nat.zero_le _) h1.2 (by omega)
      exact Finset.disjoint_of_subset_left (hA.trans hcα.1)
        (Finset.disjoint_of_subset_right (hB.trans hcβ.2.1) this)
  · have hAs : p.A (α ν) ⊆ (p.part (α ν) (β ν)).verts :=
      hcα.1.trans (S_isSubgraph_part p le_rfl h1.1).1
    have hBs : p.B (β ν) ⊆ (p.part (α ν) (β ν)).verts :=
      hcβ.2.1.trans (S_isSubgraph_part p h1.1 le_rfl).1
    exact (hlinked V _ _ _ hAs hBs).1 (hcons V D p w 0 ℓ hp (α ν) (β ν) (Nat.zero_le _) h1.1 h1.2)
      A'' hA B'' hB

theorem obs_s3_blocks.step_avoid_other_blocks (hparts : Paper.Statements.lem_s3_parts.i) :
    Paper.Statements.obs_s3_blocks.step_avoid_other_blocks := by
  intro V _ D p w ℓ τ α β hp hb ν hν1 hντ X Y C hC Q hQ
  obtain ⟨-, -, -, hCl, -, hmeet⟩ := hC
  have hQp := IsXYLinkage.isPath hCl hQ
  obtain ⟨hst, hen⟩ := hmeet Q hQ
  have hb1 := blocks_le hb ν hν1 (by omega)
  have hb2 := blocks_le hb (ν + 1) (by omega) (by omega)
  have hgap := hb.2.2.2.2 ν hν1 hντ
  refine ⟨?_, ?_, fun μ hμ hμ1 hμ2 => ?_⟩
  · rw [internallyDisjoint_iff hQp.2]
    exact fun x hx hxD => Or.inl (hst x hx hxD)
  · rw [internallyDisjoint_iff hQp.2]
    exact fun x hx hxD => Or.inr (hen x hx hxD)
  · rw [Finset.mem_Icc] at hμ
    have hbμ := blocks_le hb μ hμ.1 hμ.2
    have hdisj : VDisjoint (p.part (β ν) (α (ν + 1))) (p.part (α μ) (β μ)) := by
      rcases Nat.lt_or_gt_of_ne hμ1 with hlt | hlt
      · have := blocks_gap hb μ ν hμ.1 hlt (by omega)
        exact (hparts V D p w 0 ℓ hp).1 _ _ _ _ (Nat.zero_le _) (by omega) (by omega)
          (Nat.zero_le _) hbμ.1 hbμ.2 (Or.inr (by omega))
      · have := blocks_gap hb (ν + 1) μ (by omega) (by omega) hμ.2
        exact (hparts V D p w 0 ℓ hp).1 _ _ _ _ (Nat.zero_le _) (by omega) (by omega)
          (Nat.zero_le _) hbμ.1 hbμ.2 (Or.inl (by omega))
    exact Finset.disjoint_of_subset_left (fun x hx => IsPath.mem_verts hQp (List.mem_toFinset.1 hx)) hdisj

theorem obs_s3_blocks.step_joint_parts (hparts : Paper.Statements.lem_s3_parts.i) :
    Paper.Statements.obs_s3_blocks.step_joint_parts := by
  intro V _ D p w ℓ τ α β hp hb ν hν hντ
  have hb0 := blocks_le hb ν hν (by omega)
  have hb1 := blocks_le hb (ν + 1) (by omega) (by omega)
  have hg := hb.2.2.2.2 ν hν hντ
  refine ⟨fun μ hμ hμτ => ?_, fun hν1 => ?_⟩
  · -- the index intervals `[β_ν, α_{ν+1}]` and `[β_μ, α_{μ+1}]` are disjoint
    have hbμ := blocks_le hb μ (by omega) (by omega)
    have hbμ1 := blocks_le hb (μ + 1) (by omega) (by omega)
    have hgμ := hb.2.2.2.2 μ (by omega) hμτ
    have hgap := blocks_gap hb (ν + 1) μ (by omega) (by omega) (by omega)
    exact (hparts V D p w 0 ℓ hp).1 _ _ _ _ (Nat.zero_le _) (by omega) (by omega) (Nat.zero_le _)
      (by omega) (by omega) (Or.inl (by omega))
  · have hg1 := hb.2.2.2.2 (ν + 1) (by omega) hν1
    have hb2 := blocks_le hb (ν + 1 + 1) (by omega) (by omega)
    rw [show ν + 2 = ν + 1 + 1 from rfl]
    intro x hx
    rcases Nat.eq_or_lt_of_le hb1.1 with heq | hlt
    · -- block `ν+1` is the single cluster `S_j`, `j = α_{ν+1} = β_{ν+1}`: the intersection is `V(S_j)`
      have := (hparts V D p w 0 ℓ hp).2 (β ν) (α (ν + 1)) (α (ν + 1 + 1)) (Nat.zero_le _)
        (by omega) (by omega) (by omega)
      have hx' : x ∈ (p.S (α (ν + 1))).verts := by
        rw [← this]; rw [← heq] at hx; exact hx
      rw [← heq]
      exact (S_isSubgraph_part p le_rfl le_rfl).1 hx'
    · -- otherwise the two index intervals are disjoint
      have := (hparts V D p w 0 ℓ hp).1 (β ν) (α (ν + 1)) (β (ν + 1)) (α (ν + 1 + 1)) (Nat.zero_le _)
        (by omega) (by omega) (Nat.zero_le _) (by omega) (by omega) (Or.inl hlt)
      exact absurd (Finset.mem_inter.1 hx).2 (Finset.disjoint_left.1 this (Finset.mem_inter.1 hx).1)

theorem obs_s3_blocks.step_meet_blocks : Paper.Statements.obs_s3_blocks.step_meet_blocks := by
  intro V _ D p w ℓ τ α β hp hb ν hν hντ X Y C hC Q hQ
  obtain ⟨-, -, -, hCl, -, hmeet⟩ := hC
  obtain ⟨hst, hen⟩ := hmeet Q hQ
  exact ⟨fun v hv hvD => IsXYPath.endsAt_mem (IsXYLinkage.isXYPath hCl hQ) (hen v hv hvD),
    fun v hv hvD => IsXYPath.startsAt_mem (IsXYLinkage.isXYPath hCl hQ) (hst v hv hvD)⟩

/-- The paper's argument (lines 8548-8550): the joint parts of non-consecutive joint linkages are disjoint
and those of consecutive ones meet only in the block between them (`step_joint_parts`, by
`lem:s3-parts`(i)); a joint linkage meets that block only in its ends, resp. starts (`step_meet_blocks`),
which lie in the interfaces `A(S_{α_{ν+1}})` and `B(S_{β_{ν+1}})` of the block, and these are disjoint
(`step_interfaces`). -/
theorem obs_s3_blocks.step_linkages_disjoint (hjp : Paper.Statements.obs_s3_blocks.step_joint_parts)
    (hmb : Paper.Statements.obs_s3_blocks.step_meet_blocks)
    (hint : Paper.Statements.obs_s3_blocks.step_interfaces) :
    Paper.Statements.obs_s3_blocks.step_linkages_disjoint := by
  -- the statement for `ν < ν'`
  have key : ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ τ : ℕ) (α β : ℕ → ℕ),
      IsWLPath D p w 0 ℓ → IsBlockIntervals ℓ τ α β → ∀ ν ν', 1 ≤ ν → ν < ν' → ν' < τ →
      ∀ (X Y X' Y' : Finset V) (C C' : Finset (List V)),
        IsJointLinkage p α β ν X Y C → IsJointLinkage p α β ν' X' Y' C' →
        Disjoint (linkVerts C) (linkVerts C') := by
    intro V _ D p w ℓ τ α β hp hb ν ν' hν hlt hν' X Y X' Y' C C' hC hC'
    have hCv : linkVerts C ⊆ (p.part (β ν) (α (ν + 1))).verts := fun x hx => by
      obtain ⟨Q, hQ, hx⟩ := mem_linkVerts.1 hx
      exact IsPath.mem_verts (IsXYLinkage.isPath hC.2.2.2.1 hQ) hx
    have hCv' : linkVerts C' ⊆ (p.part (β ν') (α (ν' + 1))).verts := fun x hx => by
      obtain ⟨Q, hQ, hx⟩ := mem_linkVerts.1 hx
      exact IsPath.mem_verts (IsXYLinkage.isPath hC'.2.2.2.1 hQ) hx
    obtain ⟨hfar, hnext⟩ := hjp V D p w ℓ τ α β hp hb ν hν (by omega)
    rcases Nat.lt_or_ge (ν + 1) ν' with hgt | hle
    · exact Finset.disjoint_of_subset_left hCv
        (Finset.disjoint_of_subset_right hCv' (hfar ν' (by omega) hν'))
    · -- `ν' = ν + 1`: a common vertex lies in `D^{ν+1}`, hence in `Y` and in `X'`
      have hν'eq : ν' = ν + 1 := by omega
      subst hν'eq
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨Q, hQ, hxQ⟩ := mem_linkVerts.1 hx
      obtain ⟨Q', hQ', hxQ'⟩ := mem_linkVerts.1 hx'
      have hxD : x ∈ (p.part (α (ν + 1)) (β (ν + 1))).verts :=
        hnext hν' (Finset.mem_inter.2 ⟨hCv hx, hCv' hx'⟩)
      have hxY : x ∈ Y := (hmb V D p w ℓ τ α β hp hb ν hν (by omega) X Y C hC Q hQ).1 x hxQ hxD
      have hxX' : x ∈ X' :=
        (hmb V D p w ℓ τ α β hp hb (ν + 1) (by omega) hν' X' Y' C' hC' Q' hQ').2 x hxQ' hxD
      have hdisj := (hint V D p w ℓ τ α β hp hb (ν + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        Y X' hC.2.1 hC'.1).1
      exact Finset.disjoint_left.1 hdisj hxY hxX'
  intro V _ D p w ℓ τ α β hp hb ν ν' hν hντ hν' hν'τ hne X Y X' Y' C C' hC hC'
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact key V D p w ℓ τ α β hp hb ν ν' hν hlt hν'τ X Y X' Y' C C' hC hC'
  · exact (key V D p w ℓ τ α β hp hb ν' ν hν' hlt hντ X' Y' X Y C' C hC' hC).symm


/-- Tacit uses: `obs_full_linkage` (`st(𝓟_{β_ν}) = B(S_{β_ν})`, `en(𝓟_{σ_ν}) = A(S_{σ_ν+1})`) and
`sec_prelim_digraphs.linkage_card` (`|en(𝓜_1)| = |𝓜_1| = |X|` and `|st(𝓜_2)| = |Y|`). -/
theorem obs_s3_blocks.step_link (hfull : Paper.Statements.obs_full_linkage)
    (hcard : Paper.Statements.sec_prelim_digraphs.linkage_card) :
    Paper.Statements.obs_s3_blocks.step_link := by
  intro V _ D p w ℓ τ α β hp hb ν hν1 hντ X Y hX hY hXY
  suffices key : ∀ M1 M2 : Finset (List V),
      (∀ Q, Q ∈ M1 ↔ Q ∈ p.P (β ν) ∧ ∃ x ∈ X, StartsAt Q x) →
      (∀ Q, Q ∈ M2 ↔ Q ∈ p.P (β ν + 1) ∧ ∃ y ∈ Y, EndsAt Q y) →
      ∃ Lj, IsXYLinkage (p.S (β ν + 1)) (ends M1) (starts M2) Lj ∧ Lj.card = X.card by
    exact key _ _ (fun Q => by simp only [Finset.mem_filter]) (fun Q => by simp only [Finset.mem_filter])
  intro M1 M2 hM1 hM2
  have hb0 := blocks_le hb ν hν1 (by omega)
  have hb1 := blocks_le hb (ν + 1) (by omega) (by omega)
  have hg := hb.2.2.2.2 ν hν1 hντ
  obtain ⟨hP1, hP1c, -⟩ := hp.2.2.2.2.2.2 (β ν) (Nat.zero_le _) (by omega)
  obtain ⟨hP2, hP2c, -⟩ := hp.2.2.2.2.2.2 (β ν + 1) (Nat.zero_le _) (by omega)
  have hc1 := hp.2.2.2.2.1 (β ν) (Nat.zero_le _) (by omega)
  have hcσ := hp.2.2.2.2.1 (β ν + 1) (Nat.zero_le _) (by omega)
  have hc2 := hp.2.2.2.2.1 (β ν + 1 + 1) (Nat.zero_le _) (by omega)
  have hs1 := (hfull V D _ _ w _ hc1.2.2.2.2.1 hcσ.2.2.2.1 hP1 hP1c).1
  have he2 := (hfull V D _ _ w _ hcσ.2.2.2.2.1 hc2.2.2.2.1 hP2 hP2c).2
  rw [hg] at hY
  obtain ⟨-, -, -, hM1e, hM1A⟩ := filter_starts_spec hcard hP1 hs1 hX hM1
  obtain ⟨-, -, -, hM2s, hM2B⟩ := filter_ends_spec hcard hP2 he2 hY hM2
  obtain ⟨Lj, hLj, hLjc⟩ := hcσ.2.2.2.2.2 (ends M1) hM1A (starts M2) hM2B
    (by rw [hM1e, hM2s, hXY])
  exact ⟨Lj, hLj, by rw [hLjc, hM1e]⟩

/-- Tacit uses: `obs_full_linkage` (ends of the linkages), `sec_prelim_digraphs.linkage_card` (orders of
`𝓜_1`, `𝓜_2`), `sec_prelim_digraphs.trivial_path` ("the trivial paths on `X`" and on `Y` form linkages),
`sec_prelim_digraphs.path_subgraph` (the paths of `𝓛` lie in `S_{σ_ν}`) and `sec_prelim_digraphs.concat_wd`
(the concatenation of the five pieces starts at its trivial first piece `x ∈ X` and ends at its trivial
last piece `y ∈ Y`, and its digraph is the union of those of the pieces; Lib `concatFrom_spec`). -/
theorem obs_s3_blocks.step_concat (hiii : Paper.Statements.lem_s3_parts.iii_concat)
    (hinter : Paper.Statements.lem_s3_parts.iii_inter) (hfull : Paper.Statements.obs_full_linkage)
    (hcard : Paper.Statements.sec_prelim_digraphs.linkage_card)
    (htriv : Paper.Statements.sec_prelim_digraphs.trivial_path)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (hcat : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.obs_s3_blocks.step_concat := by
  intro V _ D p w ℓ τ α β hp hb ν hν1 hντ X Y Lj hX hY hXY
  suffices key : ∀ M1 M2 : Finset (List V),
      (∀ Q, Q ∈ M1 ↔ Q ∈ p.P (β ν) ∧ ∃ x ∈ X, StartsAt Q x) →
      (∀ Q, Q ∈ M2 ↔ Q ∈ p.P (β ν + 1) ∧ ∃ y ∈ Y, EndsAt Q y) →
      IsXYLinkage (p.S (β ν + 1)) (ends M1) (starts M2) Lj → Lj.card = X.card →
      ∃ C, IsJointLinkage p α β ν X Y C by
    exact key _ _ (fun Q => by simp only [Finset.mem_filter]) (fun Q => by simp only [Finset.mem_filter])
  intro M1 M2 hM1 hM2 hLj hLjc
  have hb0 := blocks_le hb ν hν1 (by omega)
  have hb1 := blocks_le hb (ν + 1) (by omega) (by omega)
  have hg := hb.2.2.2.2 ν hν1 hντ
  obtain ⟨hP1, hP1c, -⟩ := hp.2.2.2.2.2.2 (β ν) (Nat.zero_le _) (by omega)
  obtain ⟨hP2, hP2c, -⟩ := hp.2.2.2.2.2.2 (β ν + 1) (Nat.zero_le _) (by omega)
  have hc1 := hp.2.2.2.2.1 (β ν) (Nat.zero_le _) (by omega)
  have hcσ := hp.2.2.2.2.1 (β ν + 1) (Nat.zero_le _) (by omega)
  have hc2 := hp.2.2.2.2.1 (β ν + 1 + 1) (Nat.zero_le _) (by omega)
  have hs1 := (hfull V D _ _ w _ hc1.2.2.2.2.1 hcσ.2.2.2.1 hP1 hP1c).1
  have he2 := (hfull V D _ _ w _ hcσ.2.2.2.2.1 hc2.2.2.2.1 hP2 hP2c).2
  have hY' : Y ⊆ p.A (β ν + 1 + 1) := by rw [← hg]; exact hY
  obtain ⟨hM1P, hM1s, -, hM1e, -⟩ := filter_starts_spec hcard hP1 hs1 hX hM1
  obtain ⟨hM2P, hM2e, -, hM2s, -⟩ := filter_ends_spec hcard hP2 he2 hY' hM2
  obtain ⟨hLjs, hLje⟩ := hfull V _ _ _ X.card Lj hM1e (by rw [hM2s, hXY]) hLj hLjc
  -- the data of `lem:s3-parts`(iii)
  let α' : ℕ → ℕ := fun μ => if μ = 1 then α ν else if μ = 2 then β ν + 1 else α (ν + 1)
  let β' : ℕ → ℕ := fun μ => if μ = 1 then β ν else if μ = 2 then β ν + 1 else β (ν + 1)
  let L' : ℕ → Finset (List V) := fun μ =>
    if μ = 1 then X.image (fun x => [x]) else if μ = 2 then Lj else Y.image (fun y => [y])
  let M' : ℕ → Finset (List V) := fun μ => if μ = 1 then M1 else M2
  have hXv : X ⊆ (p.part (α ν) (β ν)).verts :=
    hX.trans (hc1.2.1.trans (S_isSubgraph_part p hb0.1 le_rfl).1)
  have hYv : Y ⊆ (p.part (α (ν + 1)) (β (ν + 1))).verts :=
    hY.trans (((hp.2.2.2.2.1 (α (ν + 1)) (Nat.zero_le _) (le_trans hb1.1 hb1.2)).1).trans
      (S_isSubgraph_part p le_rfl hb1.1).1)
  have hsetup : IsPartsConcatSetup p 0 ℓ 3 X.card α' β' L' M' := by
    refine ⟨by norm_num, Nat.zero_le _, hb1.2, fun μ h1 h2 => ?_, fun μ h1 h2 => ?_,
      fun μ h1 h2 => ?_, fun μ h1 h2 => ?_⟩
    · rcases (show μ = 1 ∨ μ = 2 ∨ μ = 3 by omega) with rfl | rfl | rfl
      · exact hb0.1
      · exact le_rfl
      · exact hb1.1
    · rcases (show μ = 1 ∨ μ = 2 by omega) with rfl | rfl
      · rfl
      · show α (ν + 1) = β ν + 1 + 1; omega
    · rcases (show μ = 1 ∨ μ = 2 ∨ μ = 3 by omega) with rfl | rfl | rfl
      · exact ⟨(isXYLinkage_trivial htriv hXv).1, card_trivial_linkage X⟩
      · exact ⟨IsLinkage.mono (S_isSubgraph_part p le_rfl le_rfl) hLj.1, hLjc⟩
      · show IsLinkage (p.part (α (ν + 1)) (β (ν + 1))) (Y.image (fun y => [y])) ∧
          (Y.image (fun y => [y])).card = X.card
        exact ⟨(isXYLinkage_trivial htriv hYv).1, by rw [card_trivial_linkage, hXY]⟩
    · rcases (show μ = 1 ∨ μ = 2 by omega) with rfl | rfl
      · show M1 ⊆ p.P (β ν) ∧ starts M1 = ends (X.image (fun x => [x])) ∧ ends M1 = starts Lj
        exact ⟨hM1P, by rw [hM1s]; exact (ends_trivial X).symm, hLjs.symm⟩
      · show M2 ⊆ p.P (β ν + 1) ∧ starts M2 = ends Lj ∧ ends M2 = starts (Y.image (fun y => [y]))
        exact ⟨hM2P, hLje.symm, by rw [hM2e]; exact (starts_trivial Y).symm⟩
  obtain ⟨R, hRmem, hRl, hRc, -, -⟩ := hiii V D p w 0 ℓ 3 X.card α' β' L' M' hp hsetup
  have hRl' : IsXYLinkage (p.part (α ν) (β (ν + 1))) X Y R := by
    have h1 : starts (L' 1) = X := starts_trivial X
    have h3 : ends (L' 3) = Y := ends_trivial Y
    rw [← h1, ← h3]; exact hRl
  have hG : ∀ Q ∈ R, ∃ piece, IsAltPieces L' M' 3 piece ∧ Q = concatFrom piece 1 4 :=
    fun Q hQ => (hRmem Q).1 hQ
  set G := p.part (β ν) (α (ν + 1)) with hGdef
  -- the pieces of a path of `R`
  have hpieces : ∀ piece, IsAltPieces L' M' 3 piece →
      (∃ x ∈ X, piece 1 = [x]) ∧ (∃ y ∈ Y, piece 5 = [y]) ∧
      (listGraph (concatFrom piece 1 4)).IsSubgraph G ∧
      (∀ x, piece 1 = [x] → StartsAt (concatFrom piece 1 4) x) ∧
      (∀ y, piece 5 = [y] → EndsAt (concatFrom piece 1 4) y) := by
    intro piece ⟨hL, hM, hmatch⟩
    have h1 : piece 1 ∈ X.image (fun x => [x]) := hL 1 le_rfl (by norm_num)
    have h2 : piece 2 ∈ M1 := hM 1 le_rfl (by norm_num)
    have h3 : piece 3 ∈ Lj := hL 2 (by norm_num) (by norm_num)
    have h4 : piece 4 ∈ M2 := hM 2 (by norm_num) (by norm_num)
    have h5 : piece 5 ∈ Y.image (fun y => [y]) := hL 3 (by norm_num) le_rfl
    obtain ⟨x, hx, hx1⟩ := Finset.mem_image.1 h1
    obtain ⟨y, hy, hy5⟩ := Finset.mem_image.1 h5
    have hm : ∀ k < 4, ∃ z, EndsAt (piece (1 + k)) z ∧ StartsAt (piece (1 + k + 1)) z :=
      fun k hk => hmatch (1 + k) (by omega) (by omega)
    obtain ⟨hcs, hce, hcg⟩ := concatFrom_spec hcat piece 1 4 hm
    refine ⟨⟨x, hx, hx1.symm⟩, ⟨y, hy, hy5.symm⟩, hcg G (fun k hk => ?_),
      fun x' hx' => hcs x' (by rw [hx']; rfl), fun y' hy' => hce y' (by rw [hy']; rfl)⟩
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · rw [← hx1]
      exact listGraph_singleton_isSubgraph
        ((S_isSubgraph_part p le_rfl (by omega)).1 (hc1.2.1 (hX hx)))
    · exact P_isSubgraph_part p le_rfl (by omega) (hM1P h2)
    · exact IsSubgraph.trans (IsPath.listGraph_isSubgraph hps (IsXYLinkage.isPath hLj h3))
        (S_isSubgraph_part p (by omega) (by omega))
    · exact P_isSubgraph_part p (by omega) (by omega) (hM2P h4)
    · rw [← hy5]
      exact listGraph_singleton_isSubgraph ((S_isSubgraph_part p (by omega) le_rfl).1
        ((hp.2.2.2.2.1 (α (ν + 1)) (Nat.zero_le _) (le_trans hb1.1 hb1.2)).1 (hY hy)))
  refine ⟨R, hX, hY, hXY, ⟨⟨fun Q hQ => ?_, hRl.1.2⟩, hRl'.2⟩, hRc, fun Q hQ => ⟨?_, ?_⟩⟩
  · obtain ⟨piece, hpc, rfl⟩ := hG Q hQ
    exact IsPath.of_listGraph_isSubgraph (IsXYLinkage.isPath hRl' hQ) (hpieces piece hpc).2.2.1
  · intro v hv hvD
    obtain ⟨piece, hpc, rfl⟩ := hG Q hQ
    obtain ⟨⟨x, -, hx1⟩, -, -, hst, -⟩ := hpieces piece hpc
    have hi := (hinter V D p w 0 ℓ 3 X.card α' β' L' M' hp hsetup piece hpc).2 1 le_rfl (by norm_num)
    have : v ∈ ((listGraph (concatRange piece 1 (2 * 3 - 1))).inter (p.part (α' 1) (β' 1))).verts :=
      Finset.mem_inter.2 ⟨List.mem_toFinset.2 hv, hvD⟩
    rw [hi, hx1] at this
    simp only [listGraph, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_singleton] at this
    rw [this]; exact hst x hx1
  · intro v hv hvD
    obtain ⟨piece, hpc, rfl⟩ := hG Q hQ
    obtain ⟨-, ⟨y, -, hy5⟩, -, -, hen⟩ := hpieces piece hpc
    have hi := (hinter V D p w 0 ℓ 3 X.card α' β' L' M' hp hsetup piece hpc).2 3 (by norm_num) le_rfl
    have : v ∈ ((listGraph (concatRange piece 1 (2 * 3 - 1))).inter (p.part (α' 3) (β' 3))).verts :=
      Finset.mem_inter.2 ⟨List.mem_toFinset.2 hv, hvD⟩
    rw [hi] at this
    change v ∈ (listGraph (piece 5)).verts at this
    rw [hy5] at this
    simp only [listGraph, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_singleton] at this
    rw [this]; exact hen y hy5

theorem obs_s3_blocks.joint_linkage (hlink : Paper.Statements.obs_s3_blocks.step_link)
    (hconcat : Paper.Statements.obs_s3_blocks.step_concat) :
    Paper.Statements.obs_s3_blocks.joint_linkage := by
  intro V _ D p w ℓ τ α β hp hb ν hν1 hντ X Y hX hY hXY
  obtain ⟨Lj, hLj, hLjc⟩ := hlink V D p w ℓ τ α β hp hb ν hν1 hντ X Y hX hY hXY
  exact hconcat V D p w ℓ τ α β hp hb ν hν1 hντ X Y Lj hX hY hXY hLj hLjc

/-- Tacit use of `sec_prelim_digraphs.path_subgraph`: the paths of the joint linkages, and hence the
blocks and the joint linkages, lie in `D(𝓢,𝓟)` and in `D`. -/
theorem obs_s3_blocks (hdb : Paper.Statements.obs_s3_blocks.step_disjoint_blocks)
    (hint : Paper.Statements.obs_s3_blocks.step_interfaces)
    (havoid : Paper.Statements.obs_s3_blocks.step_avoid_other_blocks)
    (hld : Paper.Statements.obs_s3_blocks.step_linkages_disjoint)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.obs_s3_blocks := by
  intro V _ D p w ℓ τ s α β A' B' C hp hb hs hAB hC
  have hJsub : ∀ ν, 1 ≤ ν → ν < τ → ∀ Q ∈ C ν,
      (listGraph Q).IsSubgraph (p.part (β ν) (α (ν + 1))) := fun ν h1 h2 Q hQ =>
    IsPath.listGraph_isSubgraph hps (IsXYLinkage.isPath (hC ν h1 h2).2.2.2.1 hQ)
  refine ⟨⟨hs, hb.1, fun ν h1 h2 => ?_, fun ν ν' h1 h2 h3 h4 hne => ?_, fun ν h1 h2 => ?_,
    fun ν ν' h1 h2 h3 h4 hne => ?_, fun ν h1 h2 => ?_⟩, ?_⟩
  · have := blocks_le hb ν h1 h2
    exact part_isSubgraph_of_isWLPath hps hp (Nat.zero_le _) this.2
  · exact hdb V D p w ℓ τ α β hp hb ν (Finset.mem_Icc.2 ⟨h1, h2⟩) ν' (Finset.mem_Icc.2 ⟨h3, h4⟩) hne
  · have hbl := blocks_le hb ν h1 h2
    obtain ⟨hA, hAc, hB, hBc⟩ := hAB ν (Finset.mem_Icc.2 ⟨h1, h2⟩)
    obtain ⟨hdj, hwl⟩ := hint V D p w ℓ τ α β hp hb ν (Finset.mem_Icc.2 ⟨h1, h2⟩) (A' ν) (B' ν) hA hB
    have hcα := hp.2.2.2.2.1 (α ν) (Nat.zero_le _) (le_trans hbl.1 hbl.2)
    have hcβ := hp.2.2.2.2.1 (β ν) (Nat.zero_le _) hbl.2
    exact ⟨hA.trans (hcα.1.trans (S_isSubgraph_part p le_rfl hbl.1).1),
      hB.trans (hcβ.2.1.trans (S_isSubgraph_part p hbl.1 le_rfl).1), hdj, hAc, hBc, hwl⟩
  · exact hld V D p w ℓ τ α β hp hb ν ν' h1 h2 h3 h4 hne _ _ _ _ _ _ (hC ν h1 h2) (hC ν' h3 h4)
  · have hJ := hC ν h1 h2
    have hbl := blocks_le hb (ν + 1) (by omega) (by omega)
    refine ⟨IsXYLinkage.mono (part_isSubgraph_of_isWLPath hps hp (Nat.zero_le _)
      (le_trans hbl.1 hbl.2)) hJ.2.2.2.1, ?_, fun Q hQ => ?_⟩
    · show (C ν).card = s
      rw [hJ.2.2.2.2.1]; exact (hAB ν (Finset.mem_Icc.2 ⟨h1, by omega⟩)).2.2.2
    · obtain ⟨h1', h2', h3'⟩ := havoid V D p w ℓ τ α β hp hb ν h1 h2 _ _ _ hJ Q hQ
      exact ⟨h1', h2', fun μ hμ1 hμ2 hμ3 hμ4 => h3' μ (Finset.mem_Icc.2 ⟨hμ1, hμ2⟩) hμ3 hμ4⟩
  · show ((Digraph.biUnion (Finset.Icc 1 τ) (fun ν => p.part (α ν) (β ν))).union
      (linkGraph ((Finset.Ico 1 τ).biUnion C))).IsSubgraph (p.part 0 ℓ)
    refine union_isSubgraph (biUnion_isSubgraph (fun ν hν => ?_)) (biUnion_isSubgraph (fun Q hQ => ?_))
    · rw [Finset.mem_Icc] at hν
      exact part_mono p (Nat.zero_le _) (blocks_le hb ν hν.1 hν.2).2
    · obtain ⟨ν, hν, hQ⟩ := Finset.mem_biUnion.1 hQ
      rw [Finset.mem_Ico] at hν
      have hbl := blocks_le hb (ν + 1) (by omega) (by omega)
      exact IsSubgraph.trans (hJsub ν hν.1 hν.2 Q hQ) (part_mono p (Nat.zero_le _)
        (le_trans hbl.1 hbl.2))

/-- The caption's "`𝓒^1` meets `S_3` only in `A'_2`, and `𝓒^2` meets it only in `B'_2`" is
`obs_s3_blocks.step_meet_blocks` for the figure's data (`S_3` is the block `D^2`). -/
theorem fig_s3_blocks (hparts : Paper.Statements.lem_s3_parts.i)
    (hld : Paper.Statements.obs_s3_blocks.step_linkages_disjoint)
    (hmb : Paper.Statements.obs_s3_blocks.step_meet_blocks) :
    Paper.Statements.fig_s3_blocks := by
  unfold Paper.Statements.fig_s3_blocks
  intro α β
  have hblk : IsBlockIntervals 6 3 α β := by
    refine ⟨by norm_num, fun ν hν => ?_, rfl, rfl, fun ν h1 h2 => ?_⟩
    · rw [Finset.mem_Icc] at hν
      rcases (show ν = 1 ∨ ν = 2 ∨ ν = 3 by omega) with rfl | rfl | rfl <;> decide
    · rcases (show ν = 1 ∨ ν = 2 by omega) with rfl | rfl <;> rfl
  refine ⟨hblk, rfl, rfl, fun ν hν => ?_, fun V _ D p hp => ⟨?_, ?_⟩⟩
  · rw [Finset.mem_Icc] at hν
    rcases (show ν = 1 ∨ ν = 2 ∨ ν = 3 by omega) with rfl | rfl | rfl <;> decide
  · exact (hparts V D p 3 0 6 hp).2 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro A' B' C hAB hJ1 hJ2
    have hS3 : (p.S 3).verts ⊆ (p.part (α 2) (β 2)).verts :=
      (S_isSubgraph_part p (le_refl 3) (le_refl 3)).1
    refine ⟨fun Q hQ v hv hvS => ?_, fun Q hQ v hv hvS => ?_, ?_⟩
    · exact (hmb V D p 3 6 3 α β hp hblk 1 (le_refl 1) (by norm_num) _ _ _ hJ1 Q hQ).1 v hv (hS3 hvS)
    · exact (hmb V D p 3 6 3 α β hp hblk 2 (by norm_num) (by norm_num) _ _ _ hJ2 Q hQ).2 v hv (hS3 hvS)
    · exact hld V D p 3 6 3 α β hp hblk 1 2 (le_refl 1) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) _ _ _ _ _ _ hJ1 hJ2


theorem lem_s3_clean_columns.step_columns (hcol : Paper.Statements.lem_s3_column)
    (hblocks : Paper.Statements.obs_s3_blocks)
    (hjoint : Paper.Statements.obs_s3_blocks.joint_linkage)
    (hint : Paper.Statements.lem_s3_clean_columns.step_intervals)
    (hsize : Paper.Statements.lem_s3_clean_columns.param_block_size)
    (hrexist : Paper.Statements.def_s3_temporal.refs_exist)
    (hrefs : Paper.Statements.def_s3_temporal.refs_linkage)
    (hsub : Paper.Statements.obs_wl_basic.ii)
    (hshift : Paper.Statements.sec_prelim_wl.index_shift) :
    Paper.Statements.lem_s3_clean_columns.step_columns := by
  intro V _ D p h m ℓ hh hm hp hℓ
  classical
  have hblk := hint h m ℓ hh hm hℓ
  set α := cleanAlpha ((h - 1) ^ 4) with hα
  set β := cleanBeta ((h - 1) ^ 4) m ℓ with hβ
  -- in each block, the column lemma (after renumbering the block from `1`)
  have hcolumn : ∀ ν, ∃ (Y : ℕ → List V) (Z : List V), ν ∈ Finset.Icc 1 m →
      (∀ x ∈ Finset.Icc 1 h, IsPath (p.part (α ν) (β ν)) (Y x)) ∧
      (∀ x ∈ Finset.Icc 1 h, ∀ x' ∈ Finset.Icc 1 h, x ≠ x' →
        Disjoint (Y x).toFinset (Y x').toFinset) ∧
      (∀ x ∈ Finset.Icc 1 h, ∃ s ∈ p.A (α ν), StartsAt (Y x) s) ∧
      (∀ x ∈ Finset.Icc 1 h, ∃ t ∈ p.B (β ν), EndsAt (Y x) t) ∧
      IsPath (p.part (α ν) (β ν)) Z ∧
      (∀ x ∈ Finset.Icc 1 h, IsPathDigraph ((listGraph (Y x)).inter (listGraph Z))) ∧
      MeetsInOrder Z (fun x => listGraph (Y x)) h := by
    intro ν
    by_cases hν : ν ∈ Finset.Icc 1 m
    swap
    · exact ⟨fun _ => [], [], fun h' => absurd h' hν⟩
    rw [Finset.mem_Icc] at hν
    have hbl := blocks_le hblk ν hν.1 hν.2
    have hbs := hsize h m ℓ hh hm hℓ ν (Finset.mem_Icc.2 hν)
    set a := α ν
    set b := β ν
    set m' := b + 1 - a with hm'
    have hpab : IsWLPath D p ((h - 1) ^ 2 + 1) a b := hsub V D p _ 0 ℓ hp a b (Nat.zero_le _) hbl.1 hbl.2
    set q := reindex p a with hq
    have hshp := (hshift V D p ((h - 1) ^ 2 + 1) a b).1.1 hpab
    have hqsh := hshift V D q ((h - 1) ^ 2 + 1) 1 m'
    have hqq : IsWLPath D q ((h - 1) ^ 2 + 1) 1 m' := by
      refine hqsh.1.2 ⟨by omega, ?_⟩
      rw [hq, reindex_shift]
      have : m' - 1 = b - a := by omega
      rw [this]; exact hshp.2
    have hpart : q.part 1 m' = p.part a b := by
      have h1 := hqsh.2.2 0 (m' - 1)
      rw [hq, reindex_shift] at h1
      have h2 := (hshift V D p ((h - 1) ^ 2 + 1) a b).2.2 0 (m' - 1)
      rw [h2] at h1
      have e1 : 0 + 1 = 1 := rfl
      have e2 : m' - 1 + 1 = m' := by omega
      have e3 : 0 + a = a := by omega
      have e4 : m' - 1 + a = b := by omega
      rw [e1, e2, e3, e4] at h1
      exact h1.symm
    have hqA : q.A 1 = p.A a := by simp [hq, reindex]
    have hqB : q.B m' = p.B b := by
      simp only [hq, reindex]
      congr 1; omega
    have hm1 : 1 ≤ m' := by omega
    obtain ⟨L, hL⟩ := hrexist V D q _ m' hm1 hqq
    obtain ⟨hRs, -⟩ := hrefs V D q _ m' L ⟨hm1, hqq, hL⟩
    obtain ⟨Y, hYm, hYi, Z, hZ, hYZ, hYo⟩ := hcol V D q h m' L hh hbs hqq hL
    rw [hpart] at hZ
    rw [hpart, hqA, hqB] at hRs
    refine ⟨Y, Z, fun _ => ⟨fun x hx => IsXYLinkage.isPath hRs (hYm x hx), fun x hx x' hx' hne =>
      IsLinkage.disjoint hRs.1 (hYm x hx) (hYm x' hx') (fun he => hne (hYi hx hx' he)),
      fun x hx => (IsXYLinkage.isXYPath hRs (hYm x hx)).1,
      fun x hx => (IsXYLinkage.isXYPath hRs (hYm x hx)).2, hZ, hYZ, hYo⟩⟩
  choose Y Z hYZ using hcolumn
  -- the interfaces of the blocks
  let A' : ℕ → Finset V := fun ν => (pathStartsList (Y ν) h).toFinset
  let B' : ℕ → Finset V := fun ν => (pathEndsList (Y ν) h).toFinset
  have hAB : ∀ ν ∈ Finset.Icc 1 m, IsOrderOf (pathStartsList (Y ν) h) (A' ν) ∧
      IsOrderOf (pathEndsList (Y ν) h) (B' ν) ∧
      A' ν ⊆ p.A (α ν) ∧ (A' ν).card = h ∧ B' ν ⊆ p.B (β ν) ∧ (B' ν).card = h := by
    intro ν hν
    obtain ⟨hYp, hYd, hYs, hYe, -⟩ := hYZ ν hν
    have hne : ∀ x ∈ Finset.Icc 1 h, Y ν x ≠ [] := fun x hx => IsPath.ne_nil (hYp x hx)
    obtain ⟨hn1, hl1, hm1⟩ := pathStartsList_spec hne hYd
    obtain ⟨hn2, hl2, hm2⟩ := pathEndsList_spec hne hYd
    refine ⟨⟨hn1, rfl⟩, ⟨hn2, rfl⟩, fun v hv => ?_, by rw [List.toFinset_card_of_nodup hn1, hl1],
      fun v hv => ?_, by rw [List.toFinset_card_of_nodup hn2, hl2]⟩
    · obtain ⟨x, hx, hvx⟩ := (hm1 v).1 (List.mem_toFinset.1 hv)
      obtain ⟨s, hs, hsx⟩ := hYs x hx
      rw [StartsAt.unique hvx hsx]; exact hs
    · obtain ⟨x, hx, hvx⟩ := (hm2 v).1 (List.mem_toFinset.1 hv)
      obtain ⟨t, ht, htx⟩ := hYe x hx
      rw [EndsAt.unique hvx htx]; exact ht
  -- the joint linkages
  have hC : ∀ ν, ∃ C : Finset (List V), 1 ≤ ν → ν < m → IsJointLinkage p α β ν (B' ν) (A' (ν + 1)) C := by
    intro ν
    by_cases hν : 1 ≤ ν ∧ ν < m
    · obtain ⟨-, -, -, -, hB, hBc⟩ := hAB ν (Finset.mem_Icc.2 ⟨hν.1, hν.2.le⟩)
      obtain ⟨-, -, hA, hAc, -, -⟩ := hAB (ν + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      obtain ⟨C, hC⟩ := hjoint V D p _ ℓ m α β hp hblk ν hν.1 hν.2 (B' ν) (A' (ν + 1)) hB hA
        (by rw [hBc, hAc])
      exact ⟨C, fun _ _ => hC⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ hν⟩
  choose C hC using hC
  obtain ⟨hq, hqsub⟩ := hblocks V D p _ ℓ m h α β A' B' C hp hblk (by omega)
    (fun ν hν => by obtain ⟨-, -, h1, h2, h3, h4⟩ := hAB ν hν; exact ⟨h1, h2, h3, h4⟩) hC
  have hα1 : α 1 = 0 := hblk.2.2.1
  have hβm : β m = ℓ := hblk.2.2.2.1
  refine ⟨blockData p α β A' B' C, Y, Z, hq, hqsub, ?_, ?_, fun ν hν => ?_⟩
  · show A' 1 ⊆ p.A 0
    rw [← hα1]; exact (hAB 1 (Finset.mem_Icc.2 ⟨le_rfl, hm⟩)).2.2.1
  · show B' m ⊆ p.B ℓ
    rw [← hβm]; exact (hAB m (Finset.mem_Icc.2 ⟨hm, le_rfl⟩)).2.2.2.2.1
  · obtain ⟨hYp, hYd, -, -, hZ, hYZ', hord⟩ := hYZ ν hν
    obtain ⟨hAo, hBo, -⟩ := hAB ν hν
    exact ⟨rfl, hYp, hYd, hAo, hBo, hZ, hYZ', hord⟩

end Paper.Proofs
