import Paper.Statements.Stage3b
import Paper.Statements.Stage3a
import Paper.Statements.PrelimWL
import Paper.Statements.PrelimDigraphs
import Paper.Lib.Stage3b2

/-!
# Proofs of Section 13, second part (3): `lem:anchored-grid` (the grid) and the proof of `thm:stage3`

One theorem `Paper.Proofs.X` for each claim `Paper.Statements.X`, whose hypotheses are the claims that
the paper's proof of `X` uses.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib.Stage3b2


theorem lem_anchored_grid (hd : Paper.Statements.lem_anchored_grid.degrees)
    (hp : Paper.Statements.lem_anchored_grid.positive) (hc : Paper.Statements.lem_anchored_grid.C_ge_K)
    (hg : Paper.Statements.lem_anchored_grid.grid) : Paper.Statements.lem_anchored_grid :=
  ⟨hd, hp, hc, hg⟩

theorem lem_anchored_grid.step_restrict (hex : Paper.Statements.rem_restrict.exists)
    (hres : Paper.Statements.rem_restrict) : Paper.Statements.lem_anchored_grid.step_restrict := by
  intro K hK H V _ D P w ℓ hP hW hC
  have hW1 : 1 ≤ anchorW K := by unfold anchorW; omega
  obtain ⟨-, ⟨q, hq⟩, -⟩ := hex V D P w (anchorW K) 0 ℓ hP hW1 hW
  obtain ⟨hqP, hsub, -⟩ := hres V D P q w (anchorW K) 0 ℓ hP hq
  obtain ⟨U, Z, hgrid, hroot1, hroot2⟩ := H V D q ℓ hqP hC
  refine ⟨U, Z, isAcyclicGrid_mono hsub hgrid, Paper.Lib.IsSubgraph.trans hroot1 hsub, ?_⟩
  intro x hx
  exact Paper.Lib.IsXYPath.mono hq.2.2.2.1 hq.2.2.2.2.2.1 (hroot2 x hx)

theorem lem_anchored_grid.step_buffers (hcc : Paper.Statements.lem_s3_clean_columns)
    (hext : Paper.Statements.thm_s3_extraction)
    (hbp : Paper.Statements.lem_anchored_grid.step_buffer_params)
    (hlink : Paper.Statements.obs_linked.ii) (hshift : Paper.Statements.sec_prelim_wl.index_shift) :
    Paper.Statements.lem_anchored_grid.step_buffers := by
  intro K hK V _ D P α β hP hB
  obtain ⟨hwN, hKw, h4, hW, hLB, hKK⟩ := hbp K hK
  obtain ⟨hab, hP'⟩ := (hshift V D P (anchorW K) α β).1.1 hP
  have hpart := (hshift V D P (anchorW K) α β).2.2
  rw [hW] at hP'
  have hQ1 : 1 ≤ 2 * anchorQ K := by unfold anchorQ bufferQ; omega
  obtain ⟨q, hq, hqos, hqsub, hqA, hqB⟩ :=
    hcc V D (P.shift α) (anchorN K) (2 * anchorQ K) (β - α) (by omega) hQ1 hP' (by rw [← hLB]; omega)
  obtain ⟨As, Bs, hAs, hBs, hAc, hBc, ⟨oa, ob, hoa, hob, hinc⟩, hwl⟩ :=
    hext (assemblyW K) K hK (le_trans hKK hKw) V D q hq hqos
  have hpart' : (P.shift α).part 0 (β - α) = P.part α β := by
    rw [hpart 0 (β - α)]; congr 1 <;> omega
  rw [hpart'] at hqsub
  have hA0 : (P.shift α).A 0 = P.A α := by simp [WLData.shift]
  have hBl : (P.shift α).B (β - α) = P.B β := by simp only [WLData.shift]; congr 1; omega
  have hq1 := hq.2.2.2.2.1 1 le_rfl hQ1
  have hqm := hq.2.2.2.2.1 (2 * anchorQ K) hQ1 le_rfl
  refine ⟨As, Bs, hAs.trans (hA0 ▸ hqA), hBs.trans (hBl ▸ hqB), hAc, hBc,
    ⟨oa, ob, hoa, hob, hasIncrLinkageThrough_mono hqsub hinc⟩, ?_⟩
  exact (hlink V (q.part 1 (2 * bufferQ K)) (P.part α β) As Bs hqsub
    (hAs.trans (hq1.1.trans (S_verts_subset_part q le_rfl hQ1)))
    (hBs.trans (hqm.2.1.trans (S_verts_subset_part q hQ1 le_rfl)))).1 hwl

theorem lem_anchored_grid.grid (hrestr : Paper.Statements.lem_anchored_grid.step_restrict)
    (hpart : Paper.Statements.lem_anchored_grid.step_partition)
    (hbuf : Paper.Statements.lem_anchored_grid.step_buffers)
    (hact : Paper.Statements.lem_anchored_grid.step_actives)
    (hja : Paper.Statements.lem_anchored_grid.step_join_and_assemble)
    (hshift : Paper.Statements.sec_prelim_wl.index_shift)
    (hsub : Paper.Statements.obs_wl_basic.ii) : Paper.Statements.lem_anchored_grid.grid := by
  intro K hK V _ D P w a b hP hW hC
  -- the case of width exactly `W(K)` and clusters `S_0, …, S_ℓ`
  have H : ∀ (V : Type) [DecidableEq V] (D : Digraph V) (P : WLData V) (ℓ : ℕ),
      IsWLPath D P (anchorW K) 0 ℓ → anchorC K ≤ ℓ + 1 → HasRootedGrid P 0 ℓ K := by
    intro V _ D P ℓ hP hC
    obtain ⟨hbi, hA, hB, hBq⟩ := hpart K hK ℓ hC
    have hend := block_end_le hbi
    refine hja K hK V D P ℓ hP hC ?_ ?_
    · intro ν hν hodd
      have hν' := Finset.mem_Icc.1 hν
      have hle := hbi.2.1 ν hν
      have hbe := hend ν hν'.1 hν'.2
      refine hbuf K hK V D P _ _ (hsub V D P _ 0 ℓ hP _ _ (Nat.zero_le _) hle hbe) ?_
      by_cases hlast : ν = 2 * assemblyQ K + 1
      · subst hlast; exact hBq
      · exact (hB ν (Finset.mem_Icc.2 ⟨hν'.1, by omega⟩) hodd).ge
    · intro ν hν hev
      have hν' := Finset.mem_Icc.1 hν
      have hle := hbi.2.1 ν hν
      have hbe := hend ν hν'.1 hν'.2
      exact hact K hK V D P _ _ (hsub V D P _ 0 ℓ hP _ _ (Nat.zero_le _) hle hbe)
        (hA ν hν hev).ge
  obtain ⟨hab, hP'⟩ := (hshift V D P w a b).1.1 hP
  have hpt := (hshift V D P w a b).2.2
  obtain ⟨U, Z, hgrid, hroot1, hroot2⟩ := hrestr K hK H V D (P.shift a) w (b - a) hP' hW (by omega)
  have hpart' : (P.shift a).part 0 (b - a) = P.part a b := by
    rw [hpt 0 (b - a)]; congr 1 <;> omega
  have hA0 : (P.shift a).A 0 = P.A a := by simp [WLData.shift]
  have hBl : (P.shift a).B (b - a) = P.B b := by simp only [WLData.shift]; congr 1; omega
  rw [hpart'] at hgrid hroot1
  rw [hA0, hBl] at hroot2
  exact ⟨U, Z, hgrid, hroot1, hroot2⟩

theorem thm_stage3.step_path_and_grid (hgrid : Paper.Statements.lem_anchored_grid.grid)
    (hsub : Paper.Statements.obs_wl_basic.ii) (hpar : Paper.Statements.thm_stage3.step_params) :
    Paper.Statements.thm_stage3.step_path_and_grid := by
  intro k hk V _ D P w ℓ hcyc hw hℓ
  obtain ⟨h2, h3, h4, -⟩ := hpar k hk
  have hℓ' : anchorC (11 * k ^ 2) + 1 ≤ ℓ := by rw [← h3]; exact hℓ
  have hpath : IsWLPath D P w 1 (ℓ - 1) :=
    hsub V D P w 0 (ℓ - 1) hcyc.2.1 1 (ℓ - 1) (by omega) (by omega) le_rfl
  refine ⟨hpath, by omega, hgrid (11 * k ^ 2) h2 V D P w 1 (ℓ - 1) hpath hw (by omega)⟩

/-- Proof of `thm:stage3` (lines 9887-9888). Hypotheses: `lem_close_grid`, `thm_stage3.step_K_bound`;
tacit use: `sec_prelim_digraphs.path_subgraph` ("the paths of `𝓡` lie in the union of the cycle": the
paths, as subgraphs, are subgraphs of the digraph of which they are paths). -/
theorem thm_stage3.step_close (hcg : Paper.Statements.lem_close_grid)
    (hKb : Paper.Statements.thm_stage3.step_K_bound)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.thm_stage3.step_close := by
  intro k hk V _ D P w ℓ U Z R hcyc hw hℓ hgrid hroot hR hRc hRd
  have hℓ1 : 1 ≤ ℓ := hcyc.1
  have hpartU : (P.part 1 (ℓ - 1)).IsSubgraph (stage3CycleUnion P ℓ) := by
    refine union_isSubgraph_union (biUnion_isSubgraph_biUnion ?_ _) ?_
    · intro i hi; simp at hi ⊢; omega
    · exact Paper.Lib.linkGraph_mono (Finset.biUnion_subset_biUnion_of_subset_left _
        (by intro i hi; simp at hi ⊢; omega))
  have hin : IsCloseGridInput (stage3CycleUnion P ℓ) (11 * k ^ 2) (4 * k ^ 2) U Z R := by
    refine ⟨isAcyclicGrid_mono hpartU hgrid, hR, hRc, fun Q hQ => ?_⟩
    exact Finset.disjoint_of_subset_right hroot.1.1 (hRd Q hQ)
  have hminor := hcg k hk (11 * k ^ 2) (hKb k) V (stage3CycleUnion P ℓ) U Z R hin
  have hret : (retUnion (11 * k ^ 2) U Z R).IsSubgraph (stage3CycleUnion P ℓ) :=
    union_isSubgraph (Paper.Lib.IsSubgraph.trans hroot.1 hpartU) (Paper.Lib.IsLinkage.linkGraph_isSubgraph hps hR.1)
  have h1 := isButterflyMinor_mono hret hminor
  refine ⟨h1, isButterflyMinor_mono ?_ h1⟩
  -- the union of the cycle lies in `D`
  have hP := hcyc.2.1
  refine union_isSubgraph (biUnion_isSubgraph fun i hi => hP.2.2.1 i (Nat.zero_le _)
    (by simp at hi; omega)) (Paper.Lib.linkGraph_isSubgraph hps fun Q hQ => ?_)
  obtain ⟨i, hi, hQ⟩ := Finset.mem_biUnion.1 hQ
  simp at hi
  by_cases hlast : i = ℓ - 1
  · subst hlast; exact hcyc.2.2.1.1.1 Q hQ
  · exact (hP.2.2.2.2.2.2 i (Nat.zero_le _) (by omega)).1.1.1 Q hQ


/-- Lines 9616-9620 and 9624: "To prepare the active blocks, we first restrict each `A_i` to width
`(w-1)²+1`, which we can do since `N ≥ w`. We then apply `lem:s3-column` with `h = w ≥ 4` to the restricted
block, which has `ℓ_A = (w-1)⁴` clusters, and to a set of reference paths of this block chosen as in
`def:s3-temporal`. This lemma selects `w` of these references and provides a path `Z` that is a clean column
for the selected references. Let `C_i` be the union of the whole block `A_i` before this restriction, with
the starts and the ends of the selected references as its interfaces. By `lem:consecutive,obs:linked`, the
set of these starts is well-linked to the set of these ends in `C_i`." Hypotheses cited by the paper:
`lem_s3_column`, `def_s3_temporal.refs_exist` and `def_s3_temporal.refs_linkage` ("chosen as in
`def:s3-temporal`": the references exist and form a linkage of order `h'`), `lem_consecutive`,
`obs_linked.i`, `obs_linked.ii`. The restriction ("we first restrict each `A_i`") is `rem:restrict`:
`rem_restrict.exists` (a consistent restriction exists) and `rem_restrict` (it is a path of well-linked sets
whose union lies in the original one). The numbers of the sentence ("width `(w-1)²+1` ... since `N ≥ w`",
"`h = w ≥ 4`", "`ℓ_A = (w-1)⁴` clusters") are the claim `lem_anchored_grid.step_active_params`. Tacit uses:
`sec_prelim_wl.index_shift` (the block has clusters `S_α, …, S_β`, while `lem:s3-column` and
`def:s3-temporal` are stated for clusters `S_1, …, S_m`; they apply after shifting the indices, lines
3510-3512) and `sec_prelim_digraphs.linkage_card` (the selected references, `w` disjoint paths, have `w`
distinct starts and `w` distinct ends, so the interfaces of `C_i` have size `w`). -/
theorem lem_anchored_grid.step_actives (hex : Paper.Statements.rem_restrict.exists)
    (hres : Paper.Statements.rem_restrict) (hcol : Paper.Statements.lem_s3_column)
    (hrex : Paper.Statements.def_s3_temporal.refs_exist)
    (hrl : Paper.Statements.def_s3_temporal.refs_linkage)
    (hcons : Paper.Statements.lem_consecutive) (hl1 : Paper.Statements.obs_linked.i)
    (hl2 : Paper.Statements.obs_linked.ii)
    (hap : Paper.Statements.lem_anchored_grid.step_active_params)
    (hshift : Paper.Statements.sec_prelim_wl.index_shift)
    (hlc : Paper.Statements.sec_prelim_digraphs.linkage_card) :
    Paper.Statements.lem_anchored_grid.step_actives := by
  intro K hK V _ D P α β hP hA
  obtain ⟨hh', hw4, hLA⟩ := hap K hK
  set w := assemblyW K
  set h' := (w - 1) ^ 2 + 1
  have hαβ : α ≤ β := hP.2.1
  -- restriction to width `(w-1)^2+1`
  obtain ⟨-, ⟨q, hq⟩, -⟩ := hex V D P (anchorW K) h' α β hP (by omega) hh'
  obtain ⟨hqP, hqsub, -⟩ := hres V D P q (anchorW K) h' α β hP hq
  -- renumbering the clusters `1, …, m`
  set m := β + 1 - α with hm
  set r := renum q α
  have hm1 : 1 ≤ m := by omega
  have hr : IsWLPath D r h' 1 m := by
    rw [(hshift V D r h' 1 m).1, renum_shift]
    have := ((hshift V D q h' α β).1.1 hqP).2
    exact ⟨hm1, by rw [show m - 1 = β - α by omega]; exact this⟩
  have hrpart : r.part 1 m = q.part α β := by
    have h1 := (hshift V D r h' 1 m).2.2 0 (m - 1)
    have h2 := (hshift V D q h' α β).2.2 0 (β - α)
    rw [renum_shift, show m - 1 = β - α by omega, h2] at h1
    rw [show 0 + 1 = 1 by rfl, show β - α + 1 = m by omega, show 0 + α = α by omega,
      show β - α + α = β by omega] at h1
    exact h1.symm
  have hrA : r.A 1 = q.A α := by simp [r, renum]
  have hrB : r.B m = q.B β := by simp only [r, renum]; congr 1; omega
  have hsub : (r.part 1 m).IsSubgraph (P.part α β) := hrpart ▸ hqsub
  -- references and a clean column
  obtain ⟨L, hL⟩ := hrex V D r h' m hm1 hr
  obtain ⟨Y, hYr, hYinj, Z, hZ, hYZ, -⟩ := hcol V D r w m L hw4 (by rw [← hLA]; omega) hr hL
  obtain ⟨hRl, -⟩ := hrl V D r h' m L ⟨hm1, hr, hL⟩
  set Lk := (Finset.Icc 1 w).image Y
  have hLkc : Lk.card = w := by rw [Finset.card_image_of_injOn hYinj]; simp
  have hLkR : Lk ⊆ references r L 1 m := by
    intro Q hQ; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ; exact hYr x hx
  have hLkl : IsXYLinkage (r.part 1 m) (r.A 1) (r.B m) Lk := Paper.Lib.IsXYLinkage.subset hRl hLkR
  have hLkl' := Paper.Lib.IsLinkage.isXYLinkage_starts_ends hLkl.1
  have hAs : starts Lk ⊆ P.A α := (Paper.Lib.IsXYLinkage.starts_subset hLkl).trans (hrA ▸ hq.2.2.2.1)
  have hBs : ends Lk ⊆ P.B β := (Paper.Lib.IsXYLinkage.ends_subset hLkl).trans (hrB ▸ hq.2.2.2.2.2.1)
  refine ⟨starts Lk, ends Lk, Lk, Z, hAs, hBs, by rw [Paper.Lib.IsLinkage.card_starts hlc hLkl.1, hLkc],
    by rw [Paper.Lib.IsLinkage.card_ends hlc hLkl.1, hLkc], Paper.Lib.IsXYLinkage.mono hsub hLkl', hLkc,
    ⟨Paper.Lib.IsLinkage.mono hsub hLkl.1, ?_, Paper.Lib.IsPath.mono hsub hZ, ?_⟩, ?_⟩
  · rw [← Finset.card_pos, hLkc]; omega
  · intro U hU; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hU; exact hYZ x hx
  · -- well-linkedness
    have hr1 := hr.2.2.2.2.1 1 le_rfl hm1
    have hrm := hr.2.2.2.2.1 m hm1 le_rfl
    have hwl := hcons V D r h' 1 m hr 1 m le_rfl hm1 le_rfl
    have hAv : r.A 1 ⊆ (r.part 1 m).verts := hr1.1.trans (S_verts_subset_part r le_rfl hm1)
    have hBv : r.B m ⊆ (r.part 1 m).verts := hrm.2.1.trans (S_verts_subset_part r hm1 le_rfl)
    have hwl' := (hl1 V (r.part 1 m) (r.A 1) (r.B m) hAv hBv).1 hwl (starts Lk)
      (Paper.Lib.IsXYLinkage.starts_subset hLkl) (ends Lk) (Paper.Lib.IsXYLinkage.ends_subset hLkl)
    exact (hl2 V (r.part 1 m) (P.part α β) (starts Lk) (ends Lk) hsub
      ((Paper.Lib.IsXYLinkage.starts_subset hLkl).trans hAv)
      ((Paper.Lib.IsXYLinkage.ends_subset hLkl).trans hBv)).1 hwl'



theorem lem_anchored_grid.step_join_and_assemble
    (hjl : Paper.Statements.obs_s3_blocks.joint_linkage) (hblk : Paper.Statements.obs_s3_blocks)
    (hasm : Paper.Statements.lem_s3_assembly) (hpart : Paper.Statements.lem_anchored_grid.step_partition)
    (hshift : Paper.Statements.sec_prelim_wl.index_shift) :
    Paper.Statements.lem_anchored_grid.step_join_and_assemble := by
  intro K hK V _ D P ℓ hP hC hbuf hact
  classical
  set q := assemblyQ K
  set w := assemblyW K
  set α := agStart (anchorLA K) (anchorLB K)
  set β := agEnd (anchorLA K) (anchorLB K) q ℓ
  set τ := 2 * q + 1
  obtain ⟨hbi, -, -, -⟩ := hpart K hK ℓ hC
  -- the selected interfaces of every block
  have hsel : ∀ ν, ∃ As Bs : Finset V, ν ∈ Finset.Icc 1 τ →
      As ⊆ P.A (α ν) ∧ Bs ⊆ P.B (β ν) ∧ As.card = w ∧ Bs.card = w ∧
      (ν % 2 = 1 → ∃ oa ob, IsOrderOf oa As ∧ IsOrderOf ob Bs ∧
        HasIncrLinkageThrough (P.part (α ν) (β ν)) oa ob K) ∧
      (ν % 2 = 0 → ∃ (Lk : Finset (List V)) (T : List V), IsXYLinkage (P.part (α ν) (β ν)) As Bs Lk ∧
        Lk.card = w ∧ IsCleanColumn (P.part (α ν) (β ν)) Lk T) := by
    intro ν
    by_cases hν : ν ∈ Finset.Icc 1 τ
    · rcases Nat.mod_two_eq_zero_or_one ν with hev | hodd
      · obtain ⟨As, Bs, Lk, T, h1, h2, h3, h4, h5, h6, h7, -⟩ := hact ν hν hev
        exact ⟨As, Bs, fun _ => ⟨h1, h2, h3, h4, fun h => by omega, fun _ => ⟨Lk, T, h5, h6, h7⟩⟩⟩
      · obtain ⟨As, Bs, h1, h2, h3, h4, ⟨oa, ob, h5, h6, h7⟩, -⟩ := hbuf ν hν hodd
        exact ⟨As, Bs, fun _ => ⟨h1, h2, h3, h4, fun _ => ⟨oa, ob, h5, h6, h7⟩, fun h => by omega⟩⟩
    · exact ⟨∅, ∅, fun h => absurd h hν⟩
  choose A' B' hAB using hsel
  -- joint linkages
  have hjoint : ∀ ν, ∃ C : Finset (List V), 1 ≤ ν → ν < τ → IsJointLinkage P α β ν (B' ν) (A' (ν + 1)) C := by
    intro ν
    by_cases hν : 1 ≤ ν ∧ ν < τ
    · obtain ⟨-, hB, -, hBc, -⟩ := hAB ν (Finset.mem_Icc.2 ⟨hν.1, by omega⟩)
      obtain ⟨hA', -, hAc', -⟩ := hAB (ν + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      obtain ⟨C, hC⟩ := hjl V D P (anchorW K) ℓ τ α β hP hbi ν hν.1 hν.2 (B' ν) (A' (ν + 1)) hB hA'
        (by rw [hBc, hAc'])
      exact ⟨C, fun _ _ => hC⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ hν⟩
  choose C hCj using hjoint
  have hw1 : 1 ≤ w := by unfold w assemblyW; omega
  obtain ⟨hr, hrsub⟩ := hblk V D P (anchorW K) ℓ τ w α β A' B' C hP hbi hw1
    (fun ν hν => by obtain ⟨h1, h2, h3, h4, -⟩ := hAB ν hν; exact ⟨h1, h3, h2, h4⟩)
    (fun ν h1 h2 => hCj ν h1 h2)
  set r := blockData P α β A' B' C
  obtain ⟨-, hr'⟩ := (hshift V D r w 1 τ).1.1 hr
  have hτ : τ - 1 = 2 * q := by omega
  rw [hτ] at hr'
  have hasm' := hasm V D (r.shift 1) K hK hr' ?_ ?_
  · obtain ⟨U, Z, hgrid, hroot1, hroot2⟩ := hasm'
    have hpt : (r.shift 1).part 0 (2 * q) = r.part 1 τ := by
      rw [(hshift V D r w 1 τ).2.2 0 (2 * q)]
    rw [hpt] at hgrid hroot1
    refine ⟨U, Z, isAcyclicGrid_mono hrsub hgrid, Paper.Lib.IsSubgraph.trans hroot1 hrsub, ?_⟩
    intro x hx
    obtain ⟨h1, -⟩ := hAB 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
    obtain ⟨-, h2, -⟩ := hAB τ (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    have hα1 : α 1 = 0 := hbi.2.2.1
    have hβτ : β τ = ℓ := hbi.2.2.2.1
    rw [hα1] at h1; rw [hβτ] at h2
    exact Paper.Lib.IsXYPath.mono h1 h2 (hroot2 x hx)
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    have h2i : 2 * i - 1 + 1 = 2 * i := by omega
    obtain ⟨-, -, -, -, -, hlk⟩ := hAB (2 * i) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    obtain ⟨Lk, T, hLk, hLkc, hT⟩ := hlk (by omega)
    refine ⟨Lk, ?_, hLkc, T, ?_⟩
    · simp only [WLData.shift, r, blockData, h2i]; exact hLk
    · simp only [WLData.shift, r, blockData, h2i]; exact hT
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    obtain ⟨-, -, -, -, hinc, -⟩ := hAB (2 * i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    obtain ⟨oa, ob, h1, h2, h3⟩ := hinc (by omega)
    exact ⟨oa, ob, h1, h2, h3⟩



/-- Proof of `thm:stage3` (lines 9883-9886): the return linkage `𝓡`. Hypotheses: `rem_cycle` (cited at
line 9886), `obs_concat` (the concatenation of linkages), `thm_stage3.step_params`; tacit uses:
`obs_full_linkage` (the linkages `𝓟_{ℓ-1}`, `𝓟_0` and the linkage in `S_0` are full, so their starts and
ends are the whole interfaces: line 9883 follows the paths of `𝓟_{ℓ-1}` from the row ends and selects the
paths of `𝓟_0` ending at the row starts), `sec_prelim_digraphs.linkage_card` (the selected sublinkages
have order `q`) and `sec_prelim_digraphs.concat_wd` (the concatenated paths go from a row end to a row
start). -/
theorem thm_stage3.step_return_linkage (hrc : Paper.Statements.rem_cycle)
    (hcat : Paper.Statements.obs_concat) (hpar : Paper.Statements.thm_stage3.step_params)
    (hfull : Paper.Statements.obs_full_linkage)
    (hlc : Paper.Statements.sec_prelim_digraphs.linkage_card)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.thm_stage3.step_return_linkage := by
  intro k hk V _ D P w ℓ U Z hcyc hw hℓ hgrid hroot
  classical
  obtain ⟨h2K, hℓ3, hKℓ, -⟩ := hpar k hk
  set K := 11 * k ^ 2
  set q := 4 * k ^ 2
  have hqK : q ≤ K := by omega
  have hℓ2 : 3 ≤ ℓ := by have : 11 * k ^ 2 ≥ 44 := by nlinarith
                         omega
  obtain ⟨hdisjL, hint⟩ := hrc V D P w ℓ hcyc
  obtain ⟨-, hP, hPl, hPlc, -⟩ := hcyc
  set D' := stage3CycleUnion P ℓ
  set E := lastRowEnds K q U
  set S := firstRowStarts q U
  have hUd := hgrid.2.1.2.1
  have hxK : ∀ x' ∈ retRows K q, x' ∈ Finset.Icc 1 K := fun x' hx' => (Finset.mem_filter.1 hx').1
  have hqK' : ∀ x ∈ Finset.Icc 1 q, x ∈ Finset.Icc 1 K := fun x hx => by
    simp only [Finset.mem_Icc] at hx ⊢; omega
  have hrow_eq : ∀ x ∈ Finset.Icc 1 K, ∀ x' ∈ Finset.Icc 1 K, ∀ v, v ∈ U x → v ∈ U x' → x = x' := by
    intro x hx x' hx' v h1 h2
    by_contra hne
    exact Finset.disjoint_left.1 (hUd x hx x' hx' hne) (List.mem_toFinset.2 h1) (List.mem_toFinset.2 h2)
  -- the ends of the last rows and the starts of the first rows
  have hE : E ⊆ P.B (ℓ - 1) := by
    intro v hv
    obtain ⟨x', hx', hl⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨-, ⟨b, hb, hbe⟩⟩ := hroot.2 x' (hxK x' hx')
    rw [show v = b from Option.some_injective _ ((Option.mem_toFinset.1 hl).symm.trans hbe)]; exact hb
  have hS : S ⊆ P.A 1 := by
    intro v hv
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨⟨a, ha, hae⟩, -⟩ := hroot.2 x (hqK' x hx)
    rw [show v = a from Option.some_injective _ ((Option.mem_toFinset.1 hl).symm.trans hae)]; exact ha
  have hEc : E.card = q := by
    unfold E lastRowEnds
    rw [Finset.card_biUnion]
    · have hsum : ∀ x ∈ retRows K q, ((U x).getLast?.toFinset).card = 1 := by
        intro x hx
        obtain ⟨-, ⟨b, -, hbe⟩⟩ := hroot.2 x (hxK x hx)
        unfold EndsAt at hbe; rw [hbe]; rfl
      rw [Finset.sum_congr rfl hsum]; simp [card_retRows hqK]
    · intro x hx x' hx' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha ha'
      exact hne (hrow_eq x (hxK x hx) x' (hxK x' hx') a
        (List.mem_of_getLast? (Option.mem_toFinset.1 ha)) (List.mem_of_getLast? (Option.mem_toFinset.1 ha')))
  have hSc : S.card = q := by
    unfold S firstRowStarts
    rw [Finset.card_biUnion]
    · have hsum : ∀ x ∈ Finset.Icc 1 q, ((U x).head?.toFinset).card = 1 := by
        intro x hx
        obtain ⟨⟨a, -, hae⟩, -⟩ := hroot.2 x (hqK' x hx)
        unfold StartsAt at hae; rw [hae]; rfl
      rw [Finset.sum_congr rfl hsum]; simp
    · intro x hx x' hx' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha ha'
      exact hne (hrow_eq x (hqK' x hx) x' (hqK' x' hx') a
        (List.mem_of_mem_head? (Option.mem_toFinset.1 ha)) (List.mem_of_mem_head? (Option.mem_toFinset.1 ha')))
  -- the linkages `𝓟_{ℓ-1}` and `𝓟_0`
  have hP0 := hP.2.2.2.2.2.2 0 le_rfl (by omega)
  have hBl : (P.B (ℓ - 1)).card = w := (hP.2.2.2.2.1 (ℓ - 1) (by omega) le_rfl).2.2.2.2.1
  have hA1 : (P.A 1).card = w := (hP.2.2.2.2.1 1 (by omega) (by omega)).2.2.2.1
  have hA0 : (P.A 0).card = w := (hP.2.2.2.2.1 0 le_rfl (by omega)).2.2.2.1
  have hB0 : (P.B 0).card = w := (hP.2.2.2.2.1 0 le_rfl (by omega)).2.2.2.2.1
  have hstl : starts (P.P (ℓ - 1)) = P.B (ℓ - 1) :=
    Paper.Lib.IsXYLinkage.starts_eq hfull hPl (by rw [hPlc, hBl]) (by rw [hPlc, hA0])
  have hen0 : ends (P.P 0) = P.A (0 + 1) :=
    Paper.Lib.IsXYLinkage.ends_eq hfull hP0.1 (by rw [hP0.2.1, hB0]) (by rw [hP0.2.1, hA1])
  set M1 := (P.P (ℓ - 1)).filter (fun Q => ∃ e ∈ E, StartsAt Q e)
  set M2 := (P.P 0).filter (fun Q => ∃ e ∈ S, EndsAt Q e)
  have hM1l : IsLinkage D M1 := Paper.Lib.IsLinkage.subset hPl.1 (Finset.filter_subset _ _)
  have hM2l : IsLinkage D M2 := Paper.Lib.IsLinkage.subset hP0.1.1 (Finset.filter_subset _ _)
  have hM1s : starts M1 = E := by
    ext v; rw [Paper.Lib.mem_starts]
    constructor
    · rintro ⟨Q, hQ, hQv⟩
      obtain ⟨e, he, hQe⟩ := (Finset.mem_filter.1 hQ).2
      rw [show v = e from Option.some_injective _ (hQv.symm.trans hQe)]; exact he
    · intro hv
      have : v ∈ starts (P.P (ℓ - 1)) := by rw [hstl]; exact hE hv
      obtain ⟨Q, hQ, hQv⟩ := Paper.Lib.mem_starts.1 this
      exact ⟨Q, Finset.mem_filter.2 ⟨hQ, v, hv, hQv⟩, hQv⟩
  have hM2e : ends M2 = S := by
    ext v; rw [Paper.Lib.mem_ends]
    constructor
    · rintro ⟨Q, hQ, hQv⟩
      obtain ⟨e, he, hQe⟩ := (Finset.mem_filter.1 hQ).2
      rw [show v = e from Option.some_injective _ (hQv.symm.trans hQe)]; exact he
    · intro hv
      have : v ∈ ends (P.P 0) := by rw [hen0]; exact hS hv
      obtain ⟨Q, hQ, hQv⟩ := Paper.Lib.mem_ends.1 this
      exact ⟨Q, Finset.mem_filter.2 ⟨hQ, v, hv, hQv⟩, hQv⟩
  have hM1c : M1.card = q := by rw [← Paper.Lib.IsLinkage.card_starts hlc hM1l, hM1s, hEc]
  have hM2c : M2.card = q := by rw [← Paper.Lib.IsLinkage.card_ends hlc hM2l, hM2e, hSc]
  -- the linkage in `S_0`
  have hS0 := hP.2.2.2.2.1 0 le_rfl (by omega)
  have hX1 : ends M1 ⊆ P.A 0 := (Paper.Lib.IsXYLinkage.ends_subset
    (Paper.Lib.IsXYLinkage.subset hPl (Finset.filter_subset _ _)))
  have hY2 : starts M2 ⊆ P.B 0 := (Paper.Lib.IsXYLinkage.starts_subset
    (Paper.Lib.IsXYLinkage.subset hP0.1 (Finset.filter_subset _ _)))
  obtain ⟨Lin, hLin, hLinc⟩ := hS0.2.2.2.2.2 (ends M1) hX1 (starts M2) hY2
    (by rw [Paper.Lib.IsLinkage.card_ends hlc hM1l, Paper.Lib.IsLinkage.card_starts hlc hM2l, hM1c, hM2c])
  rw [Paper.Lib.IsLinkage.card_ends hlc hM1l, hM1c] at hLinc
  have hLs : starts Lin = ends M1 := Paper.Lib.IsXYLinkage.starts_eq hfull hLin
    (by rw [hLinc, Paper.Lib.IsLinkage.card_ends hlc hM1l, hM1c])
    (by rw [hLinc, Paper.Lib.IsLinkage.card_starts hlc hM2l, hM2c])
  have hLe : ends Lin = starts M2 := Paper.Lib.IsXYLinkage.ends_eq hfull hLin
    (by rw [hLinc, Paper.Lib.IsLinkage.card_ends hlc hM1l, hM1c])
    (by rw [hLinc, Paper.Lib.IsLinkage.card_starts hlc hM2l, hM2c])
  -- everything lies in the union of the cycle
  have hSsub : ∀ h, h < ℓ → (P.S h).IsSubgraph D' := fun h hh =>
    ⟨fun v hv => Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨h, Finset.mem_range.2 hh, hv⟩),
     fun e he => Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨h, Finset.mem_range.2 hh, he⟩)⟩
  have hPsub : ∀ i, i < ℓ → ∀ Q ∈ P.P i, (listGraph Q).IsSubgraph D' := fun i hi Q hQ =>
    Paper.Lib.IsSubgraph.trans (Paper.Lib.listGraph_isSubgraph_linkGraph
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, hQ⟩))
      ⟨Finset.subset_union_right, Finset.subset_union_right⟩
  have hpathD' : ∀ i, i < ℓ → ∀ Q ∈ P.P i, IsPath D Q → IsPath D' Q := fun i hi Q hQ hQp =>
    Paper.Lib.IsPath.mono (hPsub i hi Q hQ) ⟨Paper.Lib.IsWalk.isWalk_listGraph hQp.1, hQp.2⟩
  have hM1' : IsLinkage D' M1 := ⟨fun Q hQ => hpathD' (ℓ - 1) (by omega) Q (Finset.filter_subset _ _ hQ)
    (hM1l.1 Q hQ), hM1l.2⟩
  have hM2' : IsLinkage D' M2 := ⟨fun Q hQ => hpathD' 0 (by omega) Q (Finset.filter_subset _ _ hQ)
    (hM2l.1 Q hQ), hM2l.2⟩
  have hLin' : IsLinkage D' Lin := Paper.Lib.IsLinkage.mono (hSsub 0 (by omega)) hLin.1
  -- vertices of `S_0` and inner vertices of `𝓟_{ℓ-1}`, `𝓟_0` avoid `D_{1,ℓ-1}`
  have hl1 : (ℓ - 1 + 1) % ℓ = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hl0 : (0 + 1) % ℓ = 1 := Nat.mod_eq_of_lt (by omega)
  have hpartv : ∀ v, v ∈ (P.part 1 (ℓ - 1)).verts →
      (∃ h, 1 ≤ h ∧ h ≤ ℓ - 1 ∧ v ∈ (P.S h).verts) ∨
        ∃ i, 1 ≤ i ∧ i < ℓ - 1 ∧ ∃ Q ∈ P.P i, v ∈ Q := by
    intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨h, hh, hv⟩ := Finset.mem_biUnion.1 hv
      exact Or.inl ⟨h, (Finset.mem_Icc.1 hh).1, (Finset.mem_Icc.1 hh).2, hv⟩
    · obtain ⟨Q, hQ, hv⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨i, hi, hQ⟩ := Finset.mem_biUnion.1 hQ
      exact Or.inr ⟨i, (Finset.mem_Ico.1 hi).1, (Finset.mem_Ico.1 hi).2, Q, hQ, List.mem_toFinset.1 hv⟩
  have hS0avoid : ∀ v, v ∈ (P.S 0).verts → v ∉ (P.part 1 (ℓ - 1)).verts := by
    intro v hv hv'
    rcases hpartv v hv' with ⟨h, h1, h2, hvh⟩ | ⟨i, h1, h2, Q, hQ, hvQ⟩
    · exact Finset.disjoint_left.1 (hP.2.2.2.1 0 h le_rfl (by omega) (by omega) h2 (by omega)) hv hvh
    · have := (hint i (by omega) Q hQ).2.2 0 (by omega) (by omega)
        (by rw [Nat.mod_eq_of_lt (by omega : i + 1 < ℓ)]; omega)
      exact Finset.disjoint_left.1 this (List.mem_toFinset.2 hvQ) hv
  have hinner : ∀ j, (j = 0 ∨ j = ℓ - 1) → ∀ Q ∈ P.P j, ∀ v, v ∈ innerVerts Q →
      v ∉ (P.part 1 (ℓ - 1)).verts := by
    intro j hj Q hQ v hv hv'
    obtain ⟨hi1, hi2, hi3⟩ := hint j (by omega) Q hQ
    rcases hpartv v hv' with ⟨h, h1, h2, hvh⟩ | ⟨i, h1, h2, Q', hQ', hvQ'⟩
    · by_cases hhj : h = j
      · subst hhj; exact Finset.disjoint_left.1 hi1 hv hvh
      by_cases hhj' : h = (j + 1) % ℓ
      · subst hhj'; exact Finset.disjoint_left.1 hi2 hv hvh
      · exact Finset.disjoint_left.1 (hi3 h (by omega) hhj hhj')
          (Paper.Lib.innerVerts_subset Q hv) hvh
    · have hd := hdisjL j i (by omega) (by omega) (by omega)
      exact Finset.disjoint_left.1 hd (Paper.Lib.mem_linkVerts_of_mem hQ
        (List.mem_toFinset.1 (Paper.Lib.innerVerts_subset Q hv))) (Paper.Lib.mem_linkVerts_of_mem hQ' hvQ')
  -- the concatenation
  let Lf : ℕ → Finset (List V) := fun c => if c = 1 then M1 else if c = 2 then Lin else M2
  have hconc : IsConcatenable D' Lf 3 := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro c h1 h2
      rcases (show c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl
      · exact ⟨hM1', rfl⟩
      · exact ⟨hLin', by simp [Lf, hLinc, hM1c]⟩
      · exact ⟨hM2', by simp [Lf, hM2c, hM1c]⟩
    · intro c h1 h2
      rcases (show c = 1 ∨ c = 2 by omega) with rfl | rfl
      · refine ⟨by simp [Lf, hLs], ?_⟩
        simp only [Lf, show (1 + 1 = 1) = False by simp, show 1 + 1 = 2 from rfl,
          ite_true, ite_false]
        ext v
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hv1, hv2⟩
          obtain ⟨Q, hQ, hvQ⟩ := Paper.Lib.mem_linkVerts.1 hv1
          obtain ⟨L, hL, hvL⟩ := Paper.Lib.mem_linkVerts.1 hv2
          have hvS0 : v ∈ (P.S 0).verts := Paper.Lib.IsPath.mem_verts (hLin.1.1 L hL) hvL
          have hQP := Finset.filter_subset _ _ hQ
          obtain ⟨-, hid, -⟩ := hint (ℓ - 1) (by omega) Q hQP
          rw [hl1] at hid
          rcases (Paper.Lib.internallyDisjoint_iff (hM1l.1 Q hQ).2).1 hid v hvQ hvS0 with hst | hen
          · exfalso
            have hvB : v ∈ P.B (ℓ - 1) := by
              rw [← hstl]; exact Paper.Lib.mem_starts_of_startsAt hQP hst
            have hvSl := (hP.2.2.2.2.1 (ℓ - 1) (by omega) le_rfl).2.1 hvB
            exact Finset.disjoint_left.1 (hP.2.2.2.1 0 (ℓ - 1) le_rfl (by omega) (by omega) le_rfl
              (by omega)) hvS0 hvSl
          · exact Paper.Lib.mem_ends_of_endsAt hQ hen
        · intro hv
          exact ⟨Paper.Lib.ends_subset_linkVerts hv,
            Paper.Lib.starts_subset_linkVerts (by rw [hLs]; exact hv)⟩
      · refine ⟨by simp [Lf, hLe], ?_⟩
        simp only [Lf, show (2 = 1) = False by simp, show (2 + 1 = 1) = False by simp,
          show (2 + 1 = 2) = False by simp, ite_true, ite_false]
        ext v
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hv1, hv2⟩
          obtain ⟨L, hL, hvL⟩ := Paper.Lib.mem_linkVerts.1 hv1
          obtain ⟨Q, hQ, hvQ⟩ := Paper.Lib.mem_linkVerts.1 hv2
          have hvS0 : v ∈ (P.S 0).verts := Paper.Lib.IsPath.mem_verts (hLin.1.1 L hL) hvL
          have hQP := Finset.filter_subset _ _ hQ
          obtain ⟨hid, -, -⟩ := hint 0 (by omega) Q hQP
          rcases (Paper.Lib.internallyDisjoint_iff (hM2l.1 Q hQ).2).1 hid v hvQ hvS0 with hst | hen
          · rw [hLe]; exact Paper.Lib.mem_starts_of_startsAt hQ hst
          · exfalso
            have hvA : v ∈ P.A (0 + 1) := by
              rw [← hen0]; exact Paper.Lib.mem_ends_of_endsAt hQP hen
            have hvS1 := (hP.2.2.2.2.1 1 (by omega) (by omega)).1 hvA
            exact Finset.disjoint_left.1 (hP.2.2.2.1 0 1 le_rfl (by omega) (by omega) (by omega)
              (by omega)) hvS0 hvS1
        · intro hv
          exact ⟨Paper.Lib.ends_subset_linkVerts hv,
            Paper.Lib.starts_subset_linkVerts (by rw [← hLe]; exact hv)⟩
    · intro c c' h1 h2 h3 h4 h5
      have hd : Disjoint (linkVerts M1) (linkVerts M2) :=
        Finset.disjoint_of_subset_left (Paper.Lib.linkVerts_mono (Finset.filter_subset _ _))
          (Finset.disjoint_of_subset_right (Paper.Lib.linkVerts_mono (Finset.filter_subset _ _))
            (hdisjL (ℓ - 1) 0 (by omega) (by omega) (by omega)))
      rcases (show (c = 1 ∧ c' = 3) ∨ (c = 3 ∧ c' = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [Lf] using hd
      · simpa [Lf] using hd.symm
  set Kc := (((M1 ×ˢ Lin) ×ˢ M2).filter (fun t => (∃ v, EndsAt t.1.1 v ∧ StartsAt t.1.2 v) ∧
      ∃ v, EndsAt t.1.2 v ∧ StartsAt t.2 v)).image (fun t => concat (concat t.1.1 t.1.2) t.2)
  have hKmem : ∀ R, R ∈ Kc ↔ ∃ qq, IsPieceSeq Lf 3 qq ∧ R = concatPieces qq 3 := by
    intro R
    constructor
    · intro hR
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hR
      obtain ⟨hmem, hc1, hc2⟩ := Finset.mem_filter.1 ht
      simp only [Finset.mem_product] at hmem
      refine ⟨fun c => if c = 1 then t.1.1 else if c = 2 then t.1.2 else t.2, ⟨by simp [Lf, hmem], ?_⟩,
        by simp [concatPieces]⟩
      intro c h1 h2
      rcases (show c = 1 ∨ c = 2 by omega) with rfl | rfl
      · simpa [Lf, hmem] using hc1
      · simpa [Lf, hmem] using hc2
    · rintro ⟨qq, ⟨hq1, hqs⟩, rfl⟩
      obtain ⟨hq2, hc1⟩ := hqs 1 le_rfl (by omega)
      obtain ⟨hq3, hc2⟩ := hqs 2 (by omega) (by omega)
      simp only [Lf] at hq1 hq2 hq3
      simp at hq1 hq2 hq3
      refine Finset.mem_image.2 ⟨((qq 1, qq 2), qq 3), Finset.mem_filter.2 ⟨by simp [hq1, hq2, hq3],
        hc1, hc2⟩, by simp [concatPieces]⟩
  obtain ⟨hKl, hKc, hKs, hKe, -⟩ := hcat V D' Lf 3 Kc hconc hKmem
  have hKs' : starts Kc = E := by rw [hKs]; simpa [Lf] using hM1s
  have hKe' : ends Kc = S := by rw [hKe]; simpa [Lf] using hM2e
  refine ⟨Kc, ⟨hKl, fun R hR => ?_⟩, by rw [hKc]; simpa [Lf] using hM1c, ?_⟩
  · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1
      (List.head?_eq_none_iff.not.2 (Paper.Lib.IsLinkage.ne_nil hKl hR))
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1
      (List.getLast?_eq_none_iff.not.2 (Paper.Lib.IsLinkage.ne_nil hKl hR))
    exact ⟨⟨a, by rw [← hKs']; exact Paper.Lib.mem_starts_of_startsAt hR ha, ha⟩,
      ⟨b, by rw [← hKe']; exact Paper.Lib.mem_ends_of_endsAt hR hb, hb⟩⟩
  · -- the inner vertices avoid `D_{1,ℓ-1}`
    intro R hR
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hR
    obtain ⟨hmem, ⟨x, hx1, hx2⟩, ⟨y, hy1, hy2⟩⟩ := Finset.mem_filter.1 ht
    simp only [Finset.mem_product] at hmem
    obtain ⟨⟨hQ1, hL⟩, hQ2⟩ := hmem
    have hRn : (concat (concat t.1.1 t.1.2) t.2).Nodup := (hKl.1 _ hR).2
    obtain ⟨hvR, hvst, hven⟩ := (Paper.Lib.mem_innerVerts_iff hRn).1 hv
    have hQ1P := Finset.filter_subset _ _ hQ1
    have hQ2P := Finset.filter_subset _ _ hQ2
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1
      (List.head?_eq_none_iff.not.2 (Paper.Lib.IsLinkage.ne_nil hM1l hQ1))
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1
      (List.getLast?_eq_none_iff.not.2 (Paper.Lib.IsLinkage.ne_nil hM2l hQ2))
    have hLy : EndsAt t.1.2 y := hy1
    have hW1 : IsWalk D' t.1.1 := (hpathD' (ℓ - 1) (by omega) _ hQ1P (hPl.1.1 _ hQ1P)).1
    have hW2 : IsWalk D' t.1.2 := (Paper.Lib.IsPath.mono (hSsub 0 (by omega)) (hLin.1.1 _ hL)).1
    have hW3 : IsWalk D' t.2 := (hpathD' 0 (by omega) _ hQ2P (hP0.1.1.1 _ hQ2P)).1
    have hW12 : IsWalk D' (concat t.1.1 t.1.2) := Paper.Lib.IsWalk.concat hcw hW1 hW2 hx1 hx2
    have hy' : EndsAt (concat t.1.1 t.1.2) y := Paper.Lib.EndsAt.concat hcw hW1 hW2 hx1 hx2 hLy
    have hstR : StartsAt (concat (concat t.1.1 t.1.2) t.2) a :=
      Paper.Lib.StartsAt.concat hcw hW12 hW3 hy' hy2 (Paper.Lib.StartsAt.concat hcw hW1 hW2 hx1 hx2 ha)
    have henR : EndsAt (concat (concat t.1.1 t.1.2) t.2) b :=
      Paper.Lib.EndsAt.concat hcw hW12 hW3 hy' hy2 hb
    have hvne_a : v ≠ a := fun h => hvst (h ▸ hstR)
    have hvne_b : v ≠ b := fun h => hven (h ▸ henR)
    rcases (Paper.Lib.mem_concat hy' hy2).1 hvR with hv1 | hv3
    · rcases (Paper.Lib.mem_concat hx1 hx2).1 hv1 with hv1 | hv2
      · -- `v` on the path of `𝓟_{ℓ-1}`
        by_cases hvx : v = x
        · subst hvx
          have : v ∈ P.A 0 := hX1 (Paper.Lib.mem_ends_of_endsAt hQ1 hx1)
          exact hS0avoid v (hS0.1 this) hv'
        · have hin : v ∈ innerVerts t.1.1 :=
            (Paper.Lib.mem_innerVerts_iff (hM1l.1 _ hQ1).2).2 ⟨hv1, fun h => hvne_a
              (Option.some_injective _ (h.symm.trans ha)), fun h => hvx
              (Option.some_injective _ (h.symm.trans hx1))⟩
          exact hinner (ℓ - 1) (Or.inr rfl) _ hQ1P v hin hv'
      · exact hS0avoid v (Paper.Lib.IsPath.mem_verts (hLin.1.1 _ hL) hv2) hv'
    · -- `v` on the path of `𝓟_0`
      by_cases hvy : v = y
      · subst hvy
        have : v ∈ P.B 0 := hY2 (Paper.Lib.mem_starts_of_startsAt hQ2 hy2)
        exact hS0avoid v (hS0.2.1 this) hv'
      · have hin : v ∈ innerVerts t.2 :=
          (Paper.Lib.mem_innerVerts_iff (hM2l.1 _ hQ2).2).2 ⟨hv3, fun h => hvy
            (Option.some_injective _ (h.symm.trans hy2)), fun h => hvne_b
            (Option.some_injective _ (h.symm.trans hb))⟩
        exact hinner 0 (Or.inl rfl) _ hQ2P v hin hv'

end Paper.Proofs
