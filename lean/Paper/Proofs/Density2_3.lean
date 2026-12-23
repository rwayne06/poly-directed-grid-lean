import Paper.Statements.Density
import Paper.Statements.Chains
import Paper.Lib.Density2
import Mathlib.Tactic.FieldSimp

/-!
# Proofs of Section 6 (`sec:density`): second half of the density theorem and corollaries, part 3

Proofs, by the proof rule, of the steps of the proof of `thm:density` that build the path of
well-linked sets and verify (D1)-(D3) (`path`, `windows_span`, `D1`, `D2`, `D3`), of the step
`slot_alpha_bound` of the second covering, and of the replacement of the lines by their pieces
(`replace`).
-/

open Paper.Defs Paper.Statements

namespace Paper.Proofs

open Paper.Lib.Density2


theorem thm_density.path (hlev : Paper.Statements.lem_levels)
    (hU : Paper.Statements.sec_chains_clusters.choose_U) (hsq : Paper.Statements.lem_seqpath)
    (hrep : Paper.Statements.thm_density.replace) (hlh : Paper.Statements.thm_density.levels_hyp)
    (hpw : Paper.Statements.thm_density.pieces_web) : Paper.Statements.thm_density.path := by
  intro V _ S hS fwd Ycal y ord hcov hSig
  have hW := (hpw V S hS fwd).1
  obtain ⟨-, hlin, -, hok, -, -⟩ := hrep V S hS fwd Ycal y ord hcov
  obtain ⟨h1, h2, h3, h4, h5⟩ := hlh V S hS fwd Ycal y ord hcov hSig
  obtain ⟨l, hlen, hseq, hmem⟩ := hlev V S.D (S.pieceWeb fwd) S.w0 S.L hW hS.hyp.hw0 hS.hyp.hL
    (S.covChains fwd Ycal y ord) _ (2 * y) _ _ hlin rfl rfl h1
    (lt_of_le_of_lt h2 (h3 ▸ lt_of_le_of_lt h4 h5))
  have hl0 : l ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen
  set s : ℕ → WebState V := fun i => l.getD i (l.head hl0) with hs
  have hls : (List.range (S.L + 1)).map s = l := by
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, hs]
    exact List.getD_eq_getElem _ _ h2
  rw [← hls] at hseq
  obtain ⟨U, hUc⟩ := hU V S.D (S.pieceWeb fwd) S.w0 S.L hW hS.hyp.hw0 hS.hyp.hL s hseq
  refine ⟨s, U, ⟨hlin.1, hok, hUc, fun i hi => hmem _ ?_⟩, ?_⟩
  · rw [← hls]
    exact List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩
  · exact (hsq V S.D (S.pieceWeb fwd) S.w0 S.L hW hS.hyp.hw0 hS.hyp.hL s U hUc).1

/-- Proof of `thm:density`, line 5134: each `U_i`, `1 ≤ i ≤ L`, has `w₀` elements (construction before
`lem:seqpath`, `IsSeqConstruction`). -/
theorem thm_density.D3_pieces : Paper.Statements.thm_density.D3_pieces := by
  intro V _ S hS fwd Ch s U hSS
  obtain ⟨-, -, hseq, -⟩ := hSS
  have : ((Finset.Icc 1 S.L).biUnion U).card ≤ ∑ i ∈ Finset.Icc 1 S.L, (U i).card :=
    Finset.card_biUnion_le
  rw [Finset.sum_congr rfl fun i hi => (hseq.2 i hi).2, Finset.sum_const, Nat.card_Icc,
    smul_eq_mul, Nat.add_sub_cancel] at this
  rw [Nat.mul_comm]
  exact this

/-- Proof of `thm:density`, line 5135: by `eq:dens-piece`, each of the at most `w₀L` pieces of
`U₁ ∪ ⋯ ∪ U_L` (`thm_density.D3_pieces`) is met by at most `ρ r_B` crossers; `w₀Lρ = 1/8` by the
definition `ρ = 1/(8w₀L)` (`eq:dense-params`). -/
theorem thm_density.D3_meet (hdp : Paper.Statements.eq_dens_piece)
    (hpc : Paper.Statements.thm_density.D3_pieces) : Paper.Statements.thm_density.D3_meet := by
  intro V _ S hS fwd Ch s U hSS
  have hcount := hpc V S hS fwd Ch s U hSS
  obtain ⟨hchains, -, hseq, hsCh⟩ := hSS
  set Ucal := (Finset.Icc 1 S.L).biUnion U with hUcal
  have hUpieces : ∀ z ∈ Ucal, z ∈ S.pieces fwd := by
    intro z hz
    obtain ⟨i, hi, hz⟩ := Finset.mem_biUnion.1 hz
    have hiL : i ≤ S.L := (Finset.mem_Icc.1 hi).2
    exact (hchains _ (hsCh i hiL)).2.2.1 ((U_subset_Y hseq hi).1 hz)
  have hUcard : (Ucal.card : ℝ) ≤ S.w0 * S.L := by exact_mod_cast hcount
  -- the crossers that meet one of these pieces
  set Bad := Ucal.biUnion (fun z => (S.cross fwd).filter (fun b => ∃ v ∈ z, v ∈ b)) with hBad
  have hsub : (S.cross fwd).filter (fun b => ¬ Disjoint b.toFinset (linkVerts Ucal)) ⊆ Bad := by
    intro b hb
    obtain ⟨hbc, hbd⟩ := Finset.mem_filter.1 hb
    obtain ⟨v, hvb, hvU⟩ := Finset.not_disjoint_iff.1 hbd
    obtain ⟨z, hz, hvz⟩ := Paper.Lib.mem_linkVerts.1 hvU
    exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨hbc, v, hvz, List.mem_toFinset.1 hvb⟩⟩
  have hBadcard : (Bad.card : ℝ) ≤ Ucal.card * (S.ρ * S.rB fwd) := by
    have h1 : (Bad.card : ℝ) ≤ ∑ z ∈ Ucal,
        (((S.cross fwd).filter (fun b => ∃ v ∈ z, v ∈ b)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h1.trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun z hz => ?_
    obtain ⟨⟨xΛ, hxΛ, rfl⟩, -⟩ := mem_pieces.1 (hUpieces z hz)
    exact hdp V S hS fwd xΛ hxΛ
  have hw : (1 : ℝ) ≤ S.w0 := by exact_mod_cast hS.hyp.hw0
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast hS.hyp.hL
  have hρ : (S.w0 : ℝ) * S.L * S.ρ = 1 / 8 := by
    show (S.w0 : ℝ) * S.L * densRho S.w0 S.L = 1 / 8
    unfold densRho; field_simp
  have hrB0 : 0 ≤ S.rB fwd := by
    unfold thm_density.Setup.rB thm_density.Setup.r thm_density.Setup.h
    split_ifs <;> exact Nat.cast_nonneg _
  have hρ0 : 0 ≤ S.ρ * S.rB fwd := by
    have : 0 ≤ S.ρ := by
      show 0 ≤ densRho S.w0 S.L
      unfold densRho; positivity
    positivity
  refine ⟨?_, by rw [hρ]; ring⟩
  calc (((S.cross fwd).filter (fun b => ¬ Disjoint b.toFinset (linkVerts Ucal))).card : ℝ)
      ≤ Bad.card := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ Ucal.card * (S.ρ * S.rB fwd) := hBadcard
    _ ≤ (S.w0 * S.L) * (S.ρ * S.rB fwd) := by gcongr
    _ = S.w0 * S.L * S.ρ * S.rB fwd := by ring

/-- Proof of `thm:density`, lines 5136-5137: a crosser that meets no piece of `U₁ ∪ ⋯ ∪ U_L` misses the
parts of these pieces in the clusters and the joining paths (subpaths of these pieces), and it misses
the crossers in the clusters, since each of them is part of a crosser that meets one of these pieces
and the crossers are pairwise disjoint. Tacit use of `thm_density.retained` (`𝓥' ⊆ 𝓥`: the crossers
form a linkage). -/
theorem thm_density.D3_others_miss (hret : Paper.Statements.thm_density.retained) :
    Paper.Statements.thm_density.D3_others_miss := by
  intro V _ S hS fwd Ch s U hSS b hb
  obtain ⟨hbc, hbd⟩ := Finset.mem_filter.1 hb
  set W := S.pieceWeb fwd
  set p := S.seqPath fwd s U
  set Ucal := (Finset.Icc 1 S.L).biUnion U with hUcal
  have hcl := cross_linkage hret hS fwd
  have hmiss : ∀ z ∈ Ucal, ∀ v ∈ z, v ∉ b := by
    intro z hz v hvz hvb
    exact Finset.disjoint_left.1 hbd (List.mem_toFinset.2 hvb) (Paper.Lib.mem_linkVerts_of_mem hz hvz)
  refine Finset.mem_filter.2 ⟨hbc, Finset.disjoint_left.2 fun v hvb hvp => ?_⟩
  rw [List.mem_toFinset] at hvb
  rcases mem_part_verts.1 hvp with ⟨i, hi, hv⟩ | ⟨i, hi, Q, hQ, hvQ⟩
  · -- a vertex of a cluster
    rw [Finset.mem_Icc] at hi
    have hU : ∀ a ∈ U i ∪ U (i + 1), a ∈ Ucal := by
      intro a ha
      rcases Finset.mem_union.1 ha with ha | ha
      · exact Finset.mem_biUnion.2 ⟨i, Finset.mem_Icc.2 ⟨hi.1, by omega⟩, ha⟩
      · exact Finset.mem_biUnion.2 ⟨i + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ha⟩
    change v ∈ (W.cluster s U i).verts at hv
    unfold WindowedWeb.cluster at hv
    obtain ⟨Q, hQ, hvQ⟩ := mem_linkGraph_verts_iff.1 hv
    rcases Finset.mem_union.1 hQ with hQ | hQ
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hQ
      exact hmiss a (hU a ha) v (List.mem_filter.1 hvQ).1 hvb
    · obtain ⟨hQk, z, hz, w, hwQ, hwz⟩ := Finset.mem_filter.1 hQ
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
      -- the crosser `Q` is a part of a crosser `b''` that meets the piece `a`
      change Q ∈ S.Q fwd (S.order fwd (s i).c.k) at hQk
      unfold thm_density.Setup.Q at hQk
      obtain ⟨hQim, -⟩ := Finset.mem_filter.1 hQk
      obtain ⟨b'', hb'', rfl⟩ := Finset.mem_image.1 hQim
      have hwb'' : w ∈ b'' := (List.mem_filter.1 hwQ).1
      have hvb'' : v ∈ b'' := (List.mem_filter.1 hvQ).1
      have hbb : b = b'' := Paper.Lib.IsLinkage.eq_of_mem hcl hbc hb'' hvb hvb''
      subst hbb
      exact hmiss a (hU a ha) w (List.mem_filter.1 hwz).1 hwb''
  · -- a vertex of a linkage `𝓟_i`
    rw [Finset.mem_Ico] at hi
    change Q ∈ W.gapLinkage s U i at hQ
    unfold WindowedWeb.gapLinkage at hQ
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hQ
    have hb'U : b' ∈ Ucal := Finset.mem_biUnion.2 ⟨i + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hb'⟩
    unfold WindowedWeb.gap at hvQ
    split at hvQ
    · exact hmiss b' hb'U v (Paper.Lib.mem_of_mem_subpath hvQ) hvb
    · simp at hvQ

/-- Proof of `thm:density`, line 5138: `r_B ≥ n_*` (`thm_density.orientation_bounds`) and
`n_* ≥ 4w₀` (`eq:nstar`). -/
theorem thm_density.D3_count (hob : Paper.Statements.thm_density.orientation_bounds)
    (hn : Paper.Statements.eq_nstar) : Paper.Statements.thm_density.D3_count := by
  intro V _ S hS fwd
  obtain ⟨-, -, -, -, hnB, -⟩ := hob V S hS fwd
  obtain ⟨-, -, h4w⟩ := hn S.w0 S.L S.δ hS.hyp.hw0 hS.hyp.hL hS.hyp.hδ
  have hnS : S.nStar = densNStar S.w0 S.L S.δ := rfl
  have : 4 * (S.w0 : ℝ) ≤ S.rB fwd := le_trans h4w (hnS ▸ hnB)
  exact ⟨by ring, by linarith⟩

/-- Proof of `thm:density`, (D3), lines 5134-5138: at most `r_B/8` crossers meet the pieces of
`U₁ ∪ ⋯ ∪ U_L` (`thm_density.D3_meet`), every other crosser misses the constructed path
(`thm_density.D3_others_miss`), and `|𝓑| ≥ 7r_B/8` (`thm_density.orientation_bounds`), so at least
`7r_B/8 − r_B/8 = 3r_B/4 ≥ w₀` crossers miss it (`thm_density.D3_count`). -/
theorem thm_density.D3 (hob : Paper.Statements.thm_density.orientation_bounds)
    (hmeet : Paper.Statements.thm_density.D3_meet)
    (hmiss : Paper.Statements.thm_density.D3_others_miss)
    (hcnt : Paper.Statements.thm_density.D3_count) : Paper.Statements.thm_density.D3 := by
  intro V _ S hS fwd Ch s U hSS
  obtain ⟨-, hcr1, -, -, -, -⟩ := hob V S hS fwd
  obtain ⟨hm1, hm2⟩ := hmeet V S hS fwd Ch s U hSS
  have hsub := hmiss V S hS fwd Ch s U hSS
  obtain ⟨-, hc2⟩ := hcnt V S hS fwd
  set Ucal := (Finset.Icc 1 S.L).biUnion U
  set p := S.seqPath fwd s U
  have hsplit : (((S.cross fwd).filter (fun b => Disjoint b.toFinset (linkVerts Ucal))).card : ℝ) +
      ((S.cross fwd).filter (fun b => ¬ Disjoint b.toFinset (linkVerts Ucal))).card =
      (S.cross fwd).card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not _
  have hgood : (((S.cross fwd).filter (fun b => Disjoint b.toFinset (linkVerts Ucal))).card : ℝ) ≤
      ((S.cross fwd).filter (fun P => Disjoint P.toFinset (p.part 1 (S.L - 1)).verts)).card := by
    exact_mod_cast Finset.card_le_card hsub
  unfold MissedD3
  have : (S.w0 : ℝ) ≤
      ((S.cross fwd).filter (fun P => Disjoint P.toFinset (p.part 1 (S.L - 1)).verts)).card := by
    linarith
  exact_mod_cast this

/-- Proof of `thm:density`, lines 5125-5126: a path of `𝓟_i` is the subpath of a piece `b ∈ U_{i+1}`
from the last vertex of `b[k_i]` to the first vertex of `b[k_{i+1}]` (construction before
`lem:seqpath`); every vertex of a piece lies in a window of its range (definitions of the pieces and
of the windows), and the parts of a piece occur along it in the order of the windows
(`thm_density.pieces_web`, (1): the web of pieces is a windowed web). Tacit use of
`thm_density.retained` (`𝓥' ⊆ 𝓥`: a vertex of a line is a vertex of `𝓣 ∪ 𝓥`, the domain of the
windows). -/
theorem thm_density.gap_windows (hpw : Paper.Statements.thm_density.pieces_web)
    (hret : Paper.Statements.thm_density.retained) : Paper.Statements.thm_density.gap_windows := by
  intro V _ S hS fwd Ch s U hSS i hi Q hQ v hvQ
  obtain ⟨hchains, -, hseq, hsCh⟩ := hSS
  set W := S.pieceWeb fwd with hWdef
  have hW : IsWindowedWeb S.D W := (hpw V S hS fwd).1
  have hwin : ∀ i ≤ S.L, (s i).c.k ∈ Finset.Icc 1 S.Kn := fun i hi => (hchains _ (hsCh i hi)).1
  -- every vertex of a piece lies in a window of its range
  have hpiece : ∀ xΛ ∈ S.allRanges fwd, ∀ v ∈ S.piece xΛ.1 xΛ.2,
      ∃ k ∈ Finset.Icc 1 S.Kn, v ∈ (S.web fwd).I k := by
    intro xΛ hxΛ v hv
    obtain ⟨hx, -, h1, -, h2⟩ := mem_allRanges hxΛ
    unfold thm_density.Setup.piece at hv
    rw [List.mem_filter] at hv
    obtain ⟨hvx, hvt⟩ := hv
    simp only [decide_eq_true_eq] at hvt
    obtain ⟨j, hj, htj⟩ := hvt
    rw [Finset.mem_Icc] at hj
    have hjK : j ∈ Finset.Icc 1 S.Kn := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    refine ⟨S.order fwd j, order_mem S fwd hjK, ?_⟩
    show v ∈ S.window (S.order fwd (S.order fwd j))
    rw [order_order S fwd hjK]
    unfold thm_density.Setup.window
    exact Finset.mem_filter.2 ⟨Paper.Lib.mem_linkVerts_of_mem (lines_subset hret hS fwd hx) hvx, htj⟩
  rw [Finset.mem_Ico] at hi
  change Q ∈ W.gapLinkage s U i at hQ
  unfold WindowedWeb.gapLinkage at hQ
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hQ
  have hbA : b ∈ W.A :=
    (hchains _ (hsCh (i + 1) (by omega))).2.2.1
      ((U_subset_Y hseq (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).1 hb)
  have hbnd : b.Nodup := (hW.1.1 b hbA).2
  unfold WindowedWeb.gap at hvQ
  split at hvQ
  · rename_i u w hu hw
    obtain ⟨hvb, hiu, hiw⟩ := (Paper.Lib.mem_subpath_iff hbnd).1 hvQ
    obtain ⟨⟨xΛ, hxΛ, hbe⟩, -⟩ := mem_pieces.1 hbA
    obtain ⟨k, hk, hvk⟩ := hpiece xΛ hxΛ v (hbe ▸ hvb)
    have hvpk : v ∈ W.piece b k := List.mem_filter.2 ⟨hvb, decide_eq_true hvk⟩
    have hord := hW.2.2.2.2.2 b hbA
    have hu' : u ∈ W.piece b (s i).c.k := List.mem_of_getLast? hu
    have hw' : w ∈ W.piece b (s (i + 1)).c.k := List.mem_of_mem_head? hw
    have h1 : (s i).c.k ≤ k := by
      by_contra hlt
      have := hord k hk _ (hwin i (by omega)) (by omega) v hvpk u hu'
      have := Paper.Lib.Precedes.idxOf_lt hbnd this
      omega
    have h2 : k ≤ (s (i + 1)).c.k := by
      by_contra hlt
      have := hord _ (hwin (i + 1) (by omega)) k hk (by omega) w hw' v hvpk
      have := Paper.Lib.Precedes.idxOf_lt hbnd this
      omega
    exact ⟨k, Finset.mem_Icc.2 ⟨h1, h2⟩, hvk⟩
  · simp at hvQ

/-- Proof of `thm:density`, lines 5124-5127: every cluster lies in its window (`lem:seqpath`(i), the
third conjunct of the Lean statement, applied in the web of pieces, a windowed web by
`thm_density.pieces_web`), the paths of the linkages
`𝓟_i` lie in the windows from `k_i` to `k_{i+1}` (`thm_density.gap_windows`), and
`k₁ < ⋯ < k_{L-1}` (`sec_chains_clusters.windows_increase`, tacit, line 4758). The paper's phrase "in
the order of (O2)" refers to the numbering of the windows, which in the Lean webs is already the order
of (O2); `thm_density.O2` is kept as a hypothesis since the paper invokes it here, but the Lean proof
does not use it. -/
theorem thm_density.windows_span (hsq : Paper.Statements.lem_seqpath)
    (hpw : Paper.Statements.thm_density.pieces_web)
    (hwi : Paper.Statements.sec_chains_clusters.windows_increase)
    (hgw : Paper.Statements.thm_density.gap_windows)
    (_hO2 : Paper.Statements.thm_density.O2) :
    Paper.Statements.thm_density.windows_span := by
  intro V _ S hS fwd Ch s U hSS v hv
  have hgap := hgw V S hS fwd Ch s U hSS
  obtain ⟨-, -, hseq, -⟩ := hSS
  set W := S.pieceWeb fwd with hWdef
  have hW : IsWindowedWeb S.D W := (hpw V S hS fwd).1
  have hL := hS.hyp.hL
  have hinc := hwi V S.D W S.w0 S.L hW hS.hyp.hw0 hL s hseq.1
  have hk_le : ∀ i, 1 ≤ i → i ≤ S.L - 1 → (s 1).c.k ≤ (s i).c.k ∧ (s i).c.k ≤ (s (S.L - 1)).c.k := by
    intro i h1 h2
    constructor
    · rcases Nat.eq_or_lt_of_le h1 with h | h
      · rw [h]
      · exact (hinc 1 i h (by omega)).le
    · rcases Nat.eq_or_lt_of_le h2 with h | h
      · rw [h]
      · exact (hinc i (S.L - 1) h (by omega)).le
  rcases mem_part_verts.1 hv with ⟨i, hi, hvS⟩ | ⟨i, hi, Q, hQ, hvQ⟩
  · have hvI := (hsq V S.D W S.w0 S.L hW hS.hyp.hw0 hL s U hseq).2.2.1 i hi hvS
    rw [Finset.mem_Icc] at hi
    exact ⟨(s i).c.k, Finset.mem_Icc.2 (hk_le i hi.1 hi.2), hvI⟩
  · obtain ⟨k, hk, hvk⟩ := hgap i hi Q hQ v hvQ
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_Icc] at hk
    exact ⟨k, Finset.mem_Icc.2 ⟨(hk_le i hi.1 (by omega)).1.trans hk.1,
      hk.2.trans (hk_le (i + 1) (by omega) (by omega)).2⟩, hvk⟩

/-- Proof of `thm:density`, lines 5128 and 5130: a piece `z ∈ U₁` is the piece of a range that contains
the slot of the window `k₁` (`PiecesOK`, from the construction), so its part in this window is the part
of its line there (`thm_density.pieces_web`, (2)); its line is the line that shares a vertex with `z`
(the lines are disjoint; tacit use of `thm_density.retained`, `𝓥' ⊆ 𝓥`); and the first vertex of
`z[k₁]` is an input of `S₁` by the construction before `lem:seqpath` (`clusterA`). Symmetrically for
`U_L` and `B(S_{L-1})`. Tacit use of `sec_chains_clusters.pieces_nonempty` (line 4762, a statement of the
construction whose notation the proof uses, line 5121): every piece `a ∈ U₁` (`i = 1`) lies in `Y_1` and
`a[k₁]` is non-empty, so `z[k₁]` has the first vertex of the statement; symmetrically, every piece of
`U_L` (`i = L-1`) lies in `Y_{L-1}` and `a[k_{L-1}]` is non-empty. -/
theorem thm_density.D1_inputs (hpw : Paper.Statements.thm_density.pieces_web)
    (hret : Paper.Statements.thm_density.retained)
    (hpne : Paper.Statements.sec_chains_clusters.pieces_nonempty) :
    Paper.Statements.thm_density.D1_inputs := by
  intro V _ S hS fwd Ch s U hSS
  obtain ⟨hchains, hok, hseq, hsCh⟩ := hSS
  set W := S.pieceWeb fwd with hWdef
  have hpw2 := (hpw V S hS fwd).2.1
  have hL := hS.hyp.hL
  have hlin := lines_linkage hret hS fwd
  have hwin : ∀ i ≤ S.L, (s i).c.k ∈ Finset.Icc 1 S.Kn := fun i hi => (hchains _ (hsCh i hi)).1
  -- a piece of the set of a chain of the sequence is the piece of a range containing its window,
  -- and its part in that window is the part of its line
  have key : ∀ i ≤ S.L, ∀ z ∈ (s i).c.Y, ∃ xΛ ∈ S.allRanges fwd, z = S.piece xΛ.1 xΛ.2 ∧
      W.piece z (s i).c.k = (S.web fwd).piece xΛ.1 (s i).c.k := by
    intro i hi z hz
    obtain ⟨xΛ, hxΛ, rfl, hord⟩ := hok.1 (s i).c (hsCh i hi) z hz
    refine ⟨xΛ, hxΛ, rfl, ?_⟩
    rw [hpw2 xΛ hxΛ _ (hwin i hi)]
    simp only [hord, ↓reduceIte]
  -- the line of a piece
  have hline : ∀ i ≤ S.L, ∀ z ∈ (s i).c.Y, ∀ x ∈ S.lines fwd, ∀ v ∈ z, v ∈ x →
      W.piece z (s i).c.k = (S.web fwd).piece x (s i).c.k := by
    intro i hi z hz x hx v hvz hvx
    obtain ⟨xΛ, hxΛ, hze, hpz⟩ := key i hi z hz
    have hvx' : v ∈ xΛ.1 := (piece_sublist S xΛ.1 xΛ.2).subset (hze ▸ hvz)
    have hxx : xΛ.1 = x :=
      Paper.Lib.IsLinkage.eq_of_mem hlin (mem_allRanges hxΛ).1 hx hvx' hvx
    exact hxx ▸ hpz
  -- the pieces of `U₁` and of `U_L` lie in `Y_1` and `Y_{L-1}`, and their parts in the windows
  -- `k₁` and `k_{L-1}` are non-empty (line 4762)
  have hW : IsWindowedWeb S.D W := (hpw V S hS fwd).1
  have hpne' := hpne V S.D W S.w0 S.L hW hS.hyp.hw0 hL s U hseq
  have h1 : ∀ z ∈ U 1, z ∈ (s 1).c.Y ∧ W.piece z (s 1).c.k ≠ [] := fun z hz => by
    obtain ⟨hY, -, hne⟩ := hpne' 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩) z (Finset.mem_union_left _ hz)
    exact ⟨hY, hne⟩
  have hL1 : ∀ z ∈ U S.L, z ∈ (s (S.L - 1)).c.Y ∧ W.piece z (s (S.L - 1)).c.k ≠ [] := fun z hz => by
    obtain ⟨hY, -, hne⟩ := hpne' (S.L - 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩) z
      (Finset.mem_union_right _ (by rw [show S.L - 1 + 1 = S.L by omega]; exact hz))
    exact ⟨hY, hne⟩
  refine ⟨fun z hz x hx ⟨v, hvz, hvx⟩ => ?_, fun z hz x hx ⟨v, hvz, hvx⟩ => ?_⟩
  · have hpz := hline 1 (by omega) z (h1 z hz).1 x hx v hvz hvx
    obtain ⟨c, hc⟩ := Paper.Lib.exists_startsAt (h1 z hz).2
    refine ⟨hpz, c, hpz ▸ hc, ?_⟩
    change c ∈ W.clusterA s U 1
    unfold WindowedWeb.clusterA
    exact Finset.mem_biUnion.2 ⟨z, hz, Option.mem_toFinset.2 hc⟩
  · have hpz := hline (S.L - 1) (by omega) z (hL1 z hz).1 x hx v hvz hvx
    obtain ⟨c, hc⟩ := Paper.Lib.exists_endsAt (hL1 z hz).2
    refine ⟨hpz, c, hpz ▸ hc, ?_⟩
    change c ∈ W.clusterB s U (S.L - 1)
    unfold WindowedWeb.clusterB
    rw [show S.L - 1 + 1 = S.L by omega]
    exact Finset.mem_biUnion.2 ⟨z, hz, Option.mem_toFinset.2 hc⟩

/-- Proof of `thm:density`, (D1), lines 5128-5131: for a piece `z ∈ U₁` on a line `x`, `z[k₁] = x[k₁]`
(`thm_density.D1_inputs`), so the corresponding input is the first vertex of `x[k₁]`, and by (O2) every
earlier vertex of `x` lies in a window before `k₁` or in no window; symmetrically for `U_L`. The pieces
of `U₁` (and of `U_L`) lie on distinct lines (`PiecesOK`), which gives (D1) from `lem:seqpath`(ii).
Tacit use of `thm_density.retained` (`𝓥' ⊆ 𝓥`: the lines are pairwise disjoint). -/
theorem thm_density.D1 (hsq : Paper.Statements.lem_seqpath)
    (hpw : Paper.Statements.thm_density.pieces_web) (hO2 : Paper.Statements.thm_density.O2)
    (hin : Paper.Statements.thm_density.D1_inputs) (hret : Paper.Statements.thm_density.retained) :
    Paper.Statements.thm_density.D1 := by
  intro V _ S hS fwd Ch s U hSS
  have hin' := hin V S hS fwd Ch s U hSS
  obtain ⟨hchains, hok, hseq, hsCh⟩ := hSS
  set W := S.pieceWeb fwd with hWdef
  have hW : IsWindowedWeb S.D W := (hpw V S hS fwd).1
  have hWeb := hO2 V S hS fwd
  have hL := hS.hyp.hL
  obtain ⟨-, -, -, hA1, hBL, -, -⟩ := hsq V S.D W S.w0 S.L hW hS.hyp.hw0 hL s U hseq
  have hlin := lines_linkage hret hS fwd
  have hwin : ∀ i ≤ S.L, (s i).c.k ∈ Finset.Icc 1 S.Kn := fun i hi => (hchains _ (hsCh i hi)).1
  -- a piece of the set of a chain of the sequence is the piece of a range
  have key : ∀ i ≤ S.L, ∀ z ∈ (s i).c.Y, ∃ xΛ ∈ S.allRanges fwd, z = S.piece xΛ.1 xΛ.2 := by
    intro i hi z hz
    obtain ⟨xΛ, hxΛ, rfl, -⟩ := hok.1 (s i).c (hsCh i hi) z hz
    exact ⟨xΛ, hxΛ, rfl⟩
  -- the line of a piece
  have hline : ∀ i ≤ S.L, ∀ z ∈ (s i).c.Y, ∀ x ∈ S.lines fwd, ∀ v ∈ z, v ∈ x →
      ∃ xΛ ∈ S.allRanges fwd, xΛ.1 = x ∧ z = S.piece xΛ.1 xΛ.2 := by
    intro i hi z hz x hx v hvz hvx
    obtain ⟨xΛ, hxΛ, hze⟩ := key i hi z hz
    have hvx' : v ∈ xΛ.1 := (piece_sublist S xΛ.1 xΛ.2).subset (hze ▸ hvz)
    have hxx : xΛ.1 = x :=
      Paper.Lib.IsLinkage.eq_of_mem hlin (mem_allRanges hxΛ).1 hx hvx' hvx
    exact ⟨xΛ, hxΛ, hxx, hze⟩
  -- (D1): the paths named for an interface, from the pieces of `U₁` (resp. `U_L`)
  have hD1gen : ∀ (j : ℕ) (Ucap : Finset (List V)) (Aset : Finset V), j ≤ S.L →
      Ucap ⊆ (s j).c.Y → Ucap.card = S.w0 → (∀ z ∈ Ucap, ∃ v, Aset.filter (fun x => x ∈ z) = {v}) →
      (∀ c ∈ Aset, ∃ z ∈ Ucap, c ∈ z) →
      ∃ X₁ ⊆ S.lines fwd, X₁.card = S.w0 ∧ ∀ P ∈ X₁, (P.toFinset ∩ Aset).card = 1 := by
    intro j Ucap Aset hj hUY hUc hfil hcov
    -- every piece of `Ucap` lies on a line
    have hon : ∀ z ∈ Ucap, ∃ x ∈ S.lines fwd, z.Sublist x ∧ z ≠ [] := by
      intro z hz
      obtain ⟨xΛ, hxΛ, hze⟩ := key j hj z (hUY hz)
      have hzA : z ∈ S.pieces fwd := (hchains _ (hsCh j hj)).2.2.1 (hUY hz)
      exact ⟨xΛ.1, (mem_allRanges hxΛ).1, hze ▸ piece_sublist S xΛ.1 xΛ.2, (mem_pieces.1 hzA).2⟩
    classical
    let g : List V → List V := fun z =>
      if h : ∃ x ∈ S.lines fwd, z.Sublist x ∧ z ≠ [] then h.choose else []
    have hg : ∀ z ∈ Ucap, g z ∈ S.lines fwd ∧ z.Sublist (g z) ∧ z ≠ [] := by
      intro z hz
      have h := hon z hz
      simp only [g, h, ↓reduceDIte]
      exact h.choose_spec
    -- distinct pieces of `Ucap` lie on distinct lines
    have hinj : Set.InjOn g Ucap := by
      intro z hz z' hz' hgz
      obtain ⟨hgl, hzs, hzne⟩ := hg z hz
      obtain ⟨hgl', hzs', hzne'⟩ := hg z' hz'
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil z hzne
      obtain ⟨v', hv'⟩ := List.exists_mem_of_ne_nil z' hzne'
      obtain ⟨xΛ, hxΛ, hx1, hze⟩ := hline j hj z (hUY hz) (g z) hgl v hv (hzs.subset hv)
      obtain ⟨xΛ', hxΛ', hx1', hze'⟩ :=
        hline j hj z' (hUY hz') (g z) hgl v' hv' (hgz ▸ hzs'.subset hv')
      rw [hze, hze']
      exact hok.2 _ (hsCh j hj) _ (hsCh j hj) rfl xΛ hxΛ xΛ' hxΛ' (hx1.trans hx1'.symm)
        (hze ▸ hUY hz) (hze' ▸ hUY hz')
    refine ⟨Ucap.image g, fun x hx => ?_, ?_, fun P hP => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      exact (hg z hz).1
    · rw [Finset.card_image_of_injOn hinj, hUc]
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨v, hv⟩ := hfil z hz
      have hvA : v ∈ Aset := (Finset.mem_filter.1 (hv ▸ Finset.mem_singleton_self v)).1
      have hvz : v ∈ z := (Finset.mem_filter.1 (hv ▸ Finset.mem_singleton_self v)).2
      rw [Finset.card_eq_one]
      refine ⟨v, Finset.ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
      · obtain ⟨hcg, hcA⟩ := Finset.mem_inter.1 hc
        obtain ⟨z', hz', hcz'⟩ := hcov c hcA
        have : g z' = g z := Paper.Lib.IsLinkage.eq_of_mem hlin (hg z' hz').1 (hg z hz).1
          ((hg z' hz').2.1.subset hcz') (List.mem_toFinset.1 hcg)
        have hzz : z' = z := hinj hz' hz this
        rw [hzz] at hcz'
        have : c ∈ Aset.filter (fun x => x ∈ z) := Finset.mem_filter.2 ⟨hcA, hcz'⟩
        rw [hv] at this
        exact this
      · rw [Finset.mem_singleton] at hc
        subst hc
        exact Finset.mem_inter.2 ⟨List.mem_toFinset.2 ((hg z hz).2.1.subset hvz), hvA⟩
  have hU1 : U 1 ⊆ (s 1).c.Y := (U_subset_Y hseq (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)).1
  have hUL : U S.L ⊆ (s (S.L - 1)).c.Y :=
    (U_subset_Y hseq (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)).2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine hD1gen 1 (U 1) _ (by omega) hU1 (hseq.2 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)).2
      (fun z hz => ?_) (fun c hc => ?_)
    · obtain ⟨v, -, hv⟩ := hA1 z hz; exact ⟨v, hv⟩
    · change c ∈ W.clusterA s U 1 at hc
      unfold WindowedWeb.clusterA at hc
      obtain ⟨z, hz, hcz⟩ := Finset.mem_biUnion.1 hc
      rw [Option.mem_toFinset] at hcz
      exact ⟨z, hz, (List.mem_filter.1 (List.mem_of_mem_head? hcz)).1⟩
  · refine hD1gen (S.L - 1) (U S.L) _ (by omega) hUL
      (hseq.2 S.L (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)).2 (fun z hz => ?_) (fun c hc => ?_)
    · obtain ⟨v, -, hv⟩ := hBL z hz; exact ⟨v, hv⟩
    · change c ∈ W.clusterB s U (S.L - 1) at hc
      unfold WindowedWeb.clusterB at hc
      rw [show S.L - 1 + 1 = S.L by omega] at hc
      obtain ⟨z, hz, hcz⟩ := Finset.mem_biUnion.1 hc
      rw [Option.mem_toFinset] at hcz
      exact ⟨z, hz, (List.mem_filter.1 (List.mem_of_getLast? hcz)).1⟩
  · -- earlier vertices
    intro x hx c hc hcx u hu
    change c ∈ W.clusterA s U 1 at hc
    unfold WindowedWeb.clusterA at hc
    obtain ⟨z, hz, hcz⟩ := Finset.mem_biUnion.1 hc
    rw [Option.mem_toFinset] at hcz
    have hcz' : c ∈ z := (List.mem_filter.1 (List.mem_of_mem_head? hcz)).1
    have hpz := (hin'.1 z hz x hx ⟨c, hcz', hcx⟩).1
    rw [hpz] at hcz
    have hxnd : x.Nodup := (hlin.1 x hx).2
    by_cases hw : ∃ k ∈ Finset.Icc 1 S.Kn, u ∈ (S.web fwd).I k
    · obtain ⟨k, hk, huk⟩ := hw
      refine Or.inl ⟨k, hk, ?_, huk⟩
      rcases lt_trichotomy k (s 1).c.k with h | h | h
      · exact h
      · subst h
        exact absurd hu (not_precedes_head_filter hxnd hcz (Paper.Lib.Precedes.mem_left hu)
          (decide_eq_true huk))
      · have hcp : c ∈ (S.web fwd).piece x (s 1).c.k := List.mem_of_mem_head? hcz
        have hup : u ∈ (S.web fwd).piece x k :=
          List.mem_filter.2 ⟨Paper.Lib.Precedes.mem_left hu, decide_eq_true huk⟩
        exact absurd hu (Paper.Lib.Precedes.asymm hxnd
          (hWeb.2.2.2.2.2 x hx _ (hwin 1 (by omega)) k hk h c hcp u hup))
    · refine Or.inr fun k hk huk => hw ⟨k, hk, huk⟩
  · -- later vertices
    intro x hx c hc hcx u hu
    change c ∈ W.clusterB s U (S.L - 1) at hc
    unfold WindowedWeb.clusterB at hc
    rw [show S.L - 1 + 1 = S.L by omega] at hc
    obtain ⟨z, hz, hcz⟩ := Finset.mem_biUnion.1 hc
    rw [Option.mem_toFinset] at hcz
    have hcz' : c ∈ z := (List.mem_filter.1 (List.mem_of_getLast? hcz)).1
    have hpz := (hin'.2 z hz x hx ⟨c, hcz', hcx⟩).1
    rw [hpz] at hcz
    have hxnd : x.Nodup := (hlin.1 x hx).2
    by_cases hw : ∃ k ∈ Finset.Icc 1 S.Kn, u ∈ (S.web fwd).I k
    · obtain ⟨k, hk, huk⟩ := hw
      refine Or.inl ⟨k, hk, ?_, huk⟩
      rcases lt_trichotomy k (s (S.L - 1)).c.k with h | h | h
      · have hcp : c ∈ (S.web fwd).piece x (s (S.L - 1)).c.k := List.mem_of_getLast? hcz
        have hup : u ∈ (S.web fwd).piece x k :=
          List.mem_filter.2 ⟨Paper.Lib.Precedes.mem_right hu, decide_eq_true huk⟩
        exact absurd hu (Paper.Lib.Precedes.asymm hxnd
          (hWeb.2.2.2.2.2 x hx k hk _ (hwin (S.L - 1) (by omega)) h u hup c hcp))
      · subst h
        exact absurd hu (not_precedes_getLast_filter hxnd hcz (Paper.Lib.Precedes.mem_right hu)
          (decide_eq_true huk))
      · exact h
    · refine Or.inr fun k hk huk => hw ⟨k, hk, huk⟩

theorem thm_density.D2 (hD1 : Paper.Statements.thm_density.D1)
    (hws : Paper.Statements.thm_density.windows_span) (hO2 : Paper.Statements.thm_density.O2) :
    Paper.Statements.thm_density.D2 := by
  intro V _ S hS fwd Ch s U hSS
  obtain ⟨-, h2, h3⟩ := hD1 V S hS fwd Ch s U hSS
  have hspan := hws V S hS fwd Ch s U hSS
  have hWeb := hO2 V S hS fwd
  have hL := hS.hyp.hL
  have hwin : ∀ i ≤ S.L, (s i).c.k ∈ Finset.Icc 1 S.Kn := fun i hi =>
    (hSS.1 _ (hSS.2.2.2 i hi)).1
  have hk1 := Finset.mem_Icc.1 (hwin 1 (by omega))
  have hkL := Finset.mem_Icc.1 (hwin (S.L - 1) (by omega))
  refine ⟨fun P hP c hc u hu hpart => ?_, fun P hP c hc u hu hpart => ?_⟩
  · obtain ⟨k', hk', hvk'⟩ := hspan u hpart
    rw [Finset.mem_Icc] at hk'
    have hk'w : k' ∈ Finset.Icc 1 S.Kn := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rcases h2 P hP c hc (Paper.Lib.Precedes.mem_right hu) u hu with ⟨k, hk, hlt, huk⟩ | hno
    · exact Finset.disjoint_left.1 (hWeb.2.2.1 k hk k' hk'w (by omega)) huk hvk'
    · exact hno k' hk'w hvk'
  · obtain ⟨k', hk', hvk'⟩ := hspan u hpart
    rw [Finset.mem_Icc] at hk'
    have hk'w : k' ∈ Finset.Icc 1 S.Kn := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rcases h3 P hP c hc (Paper.Lib.Precedes.mem_left hu) u hu with ⟨k, hk, hlt, huk⟩ | hno
    · exact Finset.disjoint_left.1 (hWeb.2.2.1 k hk k' hk'w (by omega)) huk hvk'
    · exact hno k' hk'w hvk'



/-- Proof of `thm:density`, lines 5080-5081: for `i ∈ Λ`, a hit of `p_Λ` of time in `J_i` lies on the
piece of `Λ` (definition of the pieces), and conversely a hit with the piece is a hit with `p_Λ`; the
piece is then non-empty, hence one of the chosen pieces. Tacit use of `thm_density.retained`
(`p_Λ ∈ 𝓥' ⊆ 𝓥`, needed for the pairs of `Π(J_i) ⊆ 𝓣 × 𝓥`). -/
theorem thm_density.slot_alpha_contrib (hret : Paper.Statements.thm_density.retained) :
    Paper.Statements.thm_density.slot_alpha_contrib := by
  intro V _ S hS ord hord chosen hch i hi xΛ hxΛ hiΛ
  have hxV : xΛ.1 ∈ S.C := Vr_subset hret hS (mem_allRanges (hch.1 hxΛ)).1
  have hfil : (S.Rfwd ord i).filter (fun R' => (R', xΛ.1) ∈ hitPairs S.T S.C S.t (S.J i)) =
      (S.Rfwd ord i).filter (fun R' => (S.piece xΛ.1 xΛ.2, R') ∈
        hitPairs (S.chosenPieces chosen) (S.cross false) S.t (S.J i)) := by
    refine Finset.filter_congr fun R' _ => ?_
    rw [mem_hitPairs, mem_hitPairs]
    constructor
    · rintro ⟨hR'T, -, v, hvR, hvp, hvt⟩
      have hvz : v ∈ S.piece xΛ.1 xΛ.2 := mem_piece_of_slot S hiΛ hvp hvt
      refine ⟨?_, hR'T, v, hvz, hvR, hvt⟩
      unfold thm_density.Setup.chosenPieces
      exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨xΛ, hxΛ, rfl⟩, List.ne_nil_of_mem hvz⟩
    · rintro ⟨-, hR'T, v, hvz, hvR, hvt⟩
      exact ⟨hR'T, hxV, v, hvR, (piece_sublist S xΛ.1 xΛ.2).subset hvz, hvt⟩
  unfold thm_density.Setup.alpha
  rw [hfil]

/-- Proof of `thm:density`, line 5082: each term is at most `1` (`thm_density.alpha`), a range with an
empty piece contributes `0` (`thm_density.slot_alpha_contrib`: an empty piece has no incidence), and
distinct chosen ranges containing `i` have distinct non-empty pieces (`chosen_piece_inj`, with a tacit
use of `thm_density.retained`), so at most `|C_i|` ranges contribute. -/
theorem thm_density.slot_alpha_covered (hal : Paper.Statements.thm_density.alpha)
    (hco : Paper.Statements.thm_density.slot_alpha_contrib)
    (hret : Paper.Statements.thm_density.retained) :
    Paper.Statements.thm_density.slot_alpha_covered := by
  intro V _ S hS ord hord chosen hch ord2 hord2 i hi
  obtain ⟨hal1, -⟩ := hal V S hS ord hord
  set R := S.Rfwd ord with hR
  set Ci := S.C2 chosen ord2 i with hCi
  set z : List V × (ℕ × ℕ) → List V := fun xΛ => S.piece xΛ.1 xΛ.2 with hz
  set G := chosen.filter (fun xΛ => i ∈ Finset.Icc xΛ.2.1 xΛ.2.2 ∧ S.piece xΛ.1 xΛ.2 ∈ Ci) with hG
  calc ∑ xΛ ∈ G, S.alpha R i xΛ.1
      ≤ ∑ xΛ ∈ G, (if z xΛ ≠ [] then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun xΛ hxΛ => ?_
        obtain ⟨hxc, hiΛ, -⟩ := Finset.mem_filter.1 hxΛ
        split_ifs with hne
        · exact (hal1 i hi xΛ.1).2
        · rw [hco V S hS ord hord chosen hch i hi xΛ hxc hiΛ]
          have h0 : (R i).filter (fun R' => (S.piece xΛ.1 xΛ.2, R') ∈
              hitPairs (S.chosenPieces chosen) (S.cross false) S.t (S.J i)) = ∅ := by
            refine Finset.filter_false_of_mem fun R' _ h => ?_
            obtain ⟨-, -, v, hv, -⟩ := mem_hitPairs.1 h
            have hz0 : S.piece xΛ.1 xΛ.2 = [] := not_not.1 hne
            rw [hz0] at hv
            simp at hv
          rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]
    _ = ((G.filter (fun xΛ => z xΛ ≠ [])).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (Ci.card : ℝ) := by
        refine Nat.cast_le.2 (Finset.card_le_card_of_injOn z ?_ ?_)
        · intro xΛ hxΛ
          exact ((Finset.mem_filter.1 (Finset.mem_filter.1 hxΛ).1).2).2
        · intro xΛ hxΛ xΛ' hxΛ' heq
          have h1 := Finset.mem_filter.1 hxΛ
          have h1' := Finset.mem_filter.1 hxΛ'
          have h2 := Finset.mem_filter.1 h1.1
          have h2' := Finset.mem_filter.1 h1'.1
          exact chosen_piece_inj hret hS hch h2.1 h2'.1 h2.2.1 h2'.2.1 h1.2 heq

/-- Proof of `thm:density`, line 5082: by `thm_density.slot_alpha_contrib`, the terms count the
incidences of the uncovered pieces with the rows of `R_i`, weighted by `1/|R_i|`; distinct chosen ranges
containing `i` have distinct pieces (`chosen_piece_inj`, tacit use of `thm_density.retained`), so these
are distinct uncovered incidences, of which there are at most `νrh₁/8`
(`thm_density.second_uncovered`); and `|R_i| = f_i r` with `f_i > 0` (`thm_density.forward_count`). -/
theorem thm_density.slot_alpha_uncovered (hco : Paper.Statements.thm_density.slot_alpha_contrib)
    (hsu : Paper.Statements.thm_density.second_uncovered)
    (hfc : Paper.Statements.thm_density.forward_count)
    (hret : Paper.Statements.thm_density.retained) :
    Paper.Statements.thm_density.slot_alpha_uncovered := by
  intro V _ S hS ord hord chosen hch ord2 hord2 i hi
  have hsu1 := (hsu V S hS chosen hch.1 hch.2.1 ord2 hord2 i hi).1
  have hf := (hfc V S hS ord hord i hi).2.2
  set R := S.Rfwd ord with hR
  set Ci := S.C2 chosen ord2 i with hCi
  set z : List V × (ℕ × ℕ) → List V := fun xΛ => S.piece xΛ.1 xΛ.2 with hz
  set G := chosen.filter (fun xΛ => i ∈ Finset.Icc xΛ.2.1 xΛ.2.2 ∧ S.piece xΛ.1 xΛ.2 ∉ Ci) with hG
  set A : List V × (ℕ × ℕ) → Finset (List V) := fun xΛ => (R i).filter (fun R' =>
    (z xΛ, R') ∈ hitPairs (S.chosenPieces chosen) (S.cross false) S.t (S.J i)) with hA
  have hn : (0 : ℝ) < (R i).card := by
    unfold thm_density.Setup.f at hf
    rcases (Nat.cast_nonneg (R i).card : (0 : ℝ) ≤ _).eq_or_lt with h | h
    · rw [← h, zero_div] at hf; exact absurd hf (lt_irrefl _)
    · exact h
  have hα : ∀ xΛ ∈ G, S.alpha R i xΛ.1 = ((A xΛ).card : ℝ) / (R i).card := by
    intro xΛ hxΛ
    obtain ⟨hxc, hiΛ, -⟩ := Finset.mem_filter.1 hxΛ
    exact hco V S hS ord hord chosen hch i hi xΛ hxc hiΛ
  have hsum : ∑ xΛ ∈ G, S.alpha R i xΛ.1 = ((G.sigma A).card : ℝ) / (R i).card := by
    rw [Finset.card_sigma, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun xΛ hxΛ => hα xΛ hxΛ
  have hcard : (G.sigma A).card ≤
      (hitPairs (S.chosenPieces chosen \ Ci) (S.cross false) S.t (S.J i)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (z p.1, p.2)) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_sigma] at hp
      obtain ⟨hp1, hp2⟩ := hp
      obtain ⟨-, -, hpC⟩ := Finset.mem_filter.1 hp1
      obtain ⟨-, hR'h⟩ := Finset.mem_filter.1 hp2
      obtain ⟨hzY, hRT, rest⟩ := mem_hitPairs.1 hR'h
      exact Finset.mem_coe.2 (mem_hitPairs.2 ⟨Finset.mem_sdiff.2 ⟨hzY, hpC⟩, hRT, rest⟩)
    · intro p hp p' hp' heq
      rw [Finset.mem_coe, Finset.mem_sigma] at hp hp'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hpc, hiΛ, -⟩ := Finset.mem_filter.1 hp.1
      obtain ⟨hpc', hiΛ', -⟩ := Finset.mem_filter.1 hp'.1
      obtain ⟨-, hR'h⟩ := Finset.mem_filter.1 hp.2
      obtain ⟨-, -, v, hvz, -⟩ := mem_hitPairs.1 hR'h
      have h1 := chosen_piece_inj hret hS hch hpc hpc' hiΛ hiΛ' (List.ne_nil_of_mem hvz) heq.1
      exact Sigma.ext h1 (heq_of_eq heq.2)
  rw [hsum]
  have hc' : ((G.sigma A).card : ℝ) ≤ S.ν * S.r * S.h1 / 8 :=
    le_trans (by exact_mod_cast hcard) hsu1
  have e : S.ν * S.h1 / (8 * S.f R i) = (S.ν * S.r * S.h1 / 8) / (R i).card := by
    unfold thm_density.Setup.f
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right hc' hn.le

/-- Proof of `thm:density`, lines 5080-5087: the sum splits into the chosen ranges whose piece is covered
(`thm_density.slot_alpha_covered`) and the others (`thm_density.slot_alpha_uncovered`). -/
theorem thm_density.slot_alpha_bound (hcov : Paper.Statements.thm_density.slot_alpha_covered)
    (hunc : Paper.Statements.thm_density.slot_alpha_uncovered) :
    Paper.Statements.thm_density.slot_alpha_bound := by
  intro V _ S hS ord hord chosen hch ord2 hord2 i hi
  have h1 := hcov V S hS ord hord chosen hch ord2 hord2 i hi
  have h2 := hunc V S hS ord hord chosen hch ord2 hord2 i hi
  rw [← Finset.sum_filter_add_sum_filter_not (chosen.filter (fun xΛ => i ∈ Finset.Icc xΛ.2.1 xΛ.2.2))
    (fun xΛ => S.piece xΛ.1 xΛ.2 ∈ S.C2 chosen ord2 i), Finset.filter_filter, Finset.filter_filter]
  exact add_le_add h1 h2

/-- Proof of `thm:density`, lines 5100-5105: the replacement of the lines of the recorded sets by their
pieces. "A line belongs to at most one recorded set per window" is the disjointness of the recorded sets
(`thm_density.cover_chains`); "deleting elements preserves the chain condition" is
`sec_chains_def.chain_subset`. Tacit uses: `thm_density.y_ge_h1` and `sec_density.params_pos_int`
(`y > 0`, `ν > 0`, hypotheses of `cover_chains`), and `thm_density.retained` (`𝓥' ⊆ 𝓥`: the lines form a
linkage and lie in `𝓣 ∪ 𝓥`). -/
theorem thm_density.replace (hcc : Paper.Statements.thm_density.cover_chains)
    (hpw : Paper.Statements.thm_density.pieces_web) (hbr : Paper.Statements.thm_density.breaks)
    (hra : Paper.Statements.thm_density.ranges) (hcs : Paper.Statements.sec_chains_def.chain_subset)
    (hO2 : Paper.Statements.thm_density.O2) (hy : Paper.Statements.thm_density.y_ge_h1)
    (hp : Paper.Statements.sec_density.params_pos_int)
    (hret : Paper.Statements.thm_density.retained) :
    Paper.Statements.thm_density.replace := by
  intro V _ S hS fwd Ycal y ord hcov
  obtain ⟨-, -, ⟨n1, hn10, hn1⟩, -, -, -, hν0, -⟩ := hp S.w0 S.L S.δ hS.hyp.hw0 hS.hyp.hL hS.hyp.hδ
  have hh1 : 0 < S.h1 := by
    show 0 < densH1 S.w0 S.L S.δ
    rw [hn1]; exact_mod_cast hn10
  have hν : 0 < S.ν := hν0
  have hyh : S.h1 ≤ y := by
    rcases hcov with ⟨-, -, rfl, -⟩ | ⟨-, rfl, -, -⟩
    · exact hy V S hS
    · exact le_rfl
  have hy0 : 0 < y := lt_of_lt_of_le hh1 hyh
  have hw1 : (1 : ℝ) ≤ S.w0 := by exact_mod_cast hS.hyp.hw0
  have hL1 : (1 : ℝ) ≤ S.L := by
    have := hS.hyp.hL
    exact_mod_cast (show 1 ≤ S.L by omega)
  have hρ : 0 < S.ρ := by
    show 0 < densRho S.w0 S.L
    unfold densRho; positivity
  have hpw1 := fun fwd => (hpw V S hS fwd).1
  have hpw3 := fun fwd => (hpw V S hS fwd).2.2.1
  have hpw4 := fun fwd => (hpw V S hS fwd).2.2.2.1
  have hlin := lines_linkage hret hS
  -- the vertices of a crosser of the window `k` have their time in the slot `order k`
  have hcrossJ : ∀ fwd, ∀ k ∈ Finset.Icc 1 S.Kn, ∀ q ∈ (S.web fwd).Q k, ∀ v ∈ q,
      v ∈ S.window (S.order fwd k) := fun fwd k hk q hq v hv =>
    ((hO2 V S hS fwd).2.2.2.1 k hk).2 q hq v hv
  have hwinJ : ∀ (j : ℕ) (v : V), v ∈ S.window j → S.t v ∈ S.J j := fun j v hv =>
    (Finset.mem_filter.1 hv).2
  -- within a window, the pieces of one line in chains of the piece web are equal
  have hok2 : ∀ (fwd : Bool) (Ch : Finset (WebChain V)), (∀ c ∈ Ch, (S.pieceWeb fwd).IsChain S.w0 c) →
      ∀ c ∈ Ch, ∀ c' ∈ Ch, c.k = c'.k → ∀ xΛ ∈ S.allRanges fwd, ∀ xΛ' ∈ S.allRanges fwd,
        xΛ.1 = xΛ'.1 → S.piece xΛ.1 xΛ.2 ∈ c.Y → S.piece xΛ'.1 xΛ'.2 ∈ c'.Y →
        S.piece xΛ.1 xΛ.2 = S.piece xΛ'.1 xΛ'.2 := by
    intro fwd Ch hchains c hc c' hc' hk xΛ hxΛ xΛ' hxΛ' hx hz hz'
    obtain ⟨hkw, hq, -, hmeets, -⟩ := hchains c hc
    obtain ⟨hkw', hq', -, hmeets', -⟩ := hchains c' hc'
    obtain ⟨v, hvq, hvz⟩ := hmeets _ hz
    obtain ⟨v', hvq', hvz'⟩ := hmeets' _ hz'
    have hvI : v ∈ (S.web fwd).I c.k := hcrossJ fwd c.k hkw c.q hq v hvq
    have hvI' : v' ∈ (S.web fwd).I c.k := hk ▸ hcrossJ fwd c'.k hkw' c'.q hq' v' hvq'
    obtain ⟨hx1, hΛ1, -⟩ := mem_allRanges hxΛ
    obtain ⟨-, hΛ2, -⟩ := mem_allRanges hxΛ'
    rw [← hx] at hΛ2 hvz'
    have := hpw4 fwd xΛ.1 hx1 c.k hkw xΛ.2 hΛ1 xΛ'.2 hΛ2 ⟨v, hvz, hvI⟩ ⟨v', hvz', hvI'⟩
    rw [← hx, this]
  rcases hcov with ⟨rfl, rfl, rfl, he⟩ | ⟨rfl, rfl, ⟨chosen, hch, hcard, rfl⟩, he⟩
  · ---------------------------------------------------------------- forward covering
    have hW0 : IsWindowedWeb S.D (S.web true) := hO2 V S hS true
    set res : ℕ → Finset (List V) × List (List V × Finset (List V)) :=
      fun i => S.cover true false S.T S.r i (ord i) with hres
    have hslot : ∀ i ∈ Finset.Icc 1 S.Kn,
        (∀ a, a ∈ (res i).1 ↔ ∃ qZ ∈ (res i).2, a ∈ qZ.2) ∧
        (res i).2.Pairwise (fun r r' => Disjoint r.2 r'.2) ∧ ((res i).2.map Prod.fst).Nodup ∧
        (∀ qZ ∈ (res i).2, qZ.2.Nonempty ∧ (S.web true).IsChain S.w0 ⟨i, qZ.1, qZ.2⟩) := by
      intro i hi
      have hk : S.order true i ∈ (S.webOf true false).windows := by
        rw [webOf_windows]; exact order_mem S true hi
      have h := hcc V S.D (S.webOf true false) S.w0 (S.order true i) S.T S.r S.ν (ord i)
        hS.hyp.hw0 hW0 hk (fun x hx => hx) le_rfl hy0 hν (he i hi).1 (he i hi).2
      obtain ⟨h1, h2, h3, h4, -, -⟩ := h
      refine ⟨h1, h2, h3, fun qZ hqZ => ⟨(h4 qZ hqZ).1, ?_⟩⟩
      have := (h4 qZ hqZ).2.2
      rw [order_true] at this
      exact this
    -- every line of a recorded set is met by the crosser at a vertex of time in `J_i`
    have hmeet : ∀ i ∈ Finset.Icc 1 S.Kn, ∀ qZ ∈ (res i).2, ∀ x ∈ qZ.2,
        x ∈ S.T ∧ ∃ v ∈ qZ.1, v ∈ x ∧ S.t v ∈ S.J i := by
      intro i hi qZ hqZ x hx
      obtain ⟨-, hq, hZA, hmeets, -⟩ := ((hslot i hi).2.2.2 qZ hqZ).2
      obtain ⟨v, hvq, hvx⟩ := hmeets x hx
      refine ⟨hZA hx, v, hvq, hvx, ?_⟩
      have := hcrossJ true i hi qZ.1 hq v hvq
      rw [order_true] at this
      exact hwinJ i v this
    -- the pieces of the ranges containing `i` of recorded lines are non-empty
    have hpne : ∀ i ∈ Finset.Icc 1 S.Kn, ∀ qZ ∈ (res i).2, ∀ xΛ ∈ S.allRanges true, xΛ.1 ∈ qZ.2 →
        i ∈ Finset.Icc xΛ.2.1 xΛ.2.2 → ∃ v ∈ qZ.1, v ∈ S.piece xΛ.1 xΛ.2 := by
      intro i hi qZ hqZ xΛ hxΛ hx hiΛ
      obtain ⟨-, v, hvq, hvx, hvt⟩ := hmeet i hi qZ hqZ xΛ.1 hx
      exact ⟨v, hvq, mem_piece_of_slot S hiΛ hvx hvt⟩
    -- equal non-empty pieces lie on the same line
    have hsame : ∀ xΛ ∈ S.allRanges true, ∀ xΛ' ∈ S.allRanges true, S.piece xΛ.1 xΛ.2 ≠ [] →
        S.piece xΛ.1 xΛ.2 = S.piece xΛ'.1 xΛ'.2 → xΛ.1 = xΛ'.1 := by
      intro xΛ hxΛ xΛ' hxΛ' hne heq
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
      exact Paper.Lib.IsLinkage.eq_of_mem (hlin true) (mem_allRanges hxΛ).1 (mem_allRanges hxΛ').1
        ((piece_sublist S _ _).subset hv) ((piece_sublist S _ _).subset (heq ▸ hv))
    -- the chains after the replacement
    have hchainP : ∀ i ∈ Finset.Icc 1 S.Kn, ∀ qZ ∈ (res i).2,
        (S.pieceWeb true).IsChain S.w0 ⟨i, qZ.1, S.replaceSet true i qZ.2⟩ := by
      intro i hi qZ hqZ
      have hc0 := ((hslot i hi).2.2.2 qZ hqZ).2
      have hc1 := hcs V S.D (S.web true) S.w0 hW0 hS.hyp.hw0 i qZ.1 qZ.2
        (qZ.2.filter (fun x => i ∉ S.brk true x)) hc0 (Finset.filter_subset _ _)
      obtain ⟨hk, hq, -, -, hsee⟩ := hc1
      refine ⟨hk, hq, fun z hz => ?_, fun z hz => ?_, fun a ha b hb hab => ?_⟩
      · obtain ⟨xΛ, hxΛ, hx, hiΛ, rfl⟩ := mem_replaceSet.1 hz
        obtain ⟨v, -, hv⟩ := hpne i hi qZ hqZ xΛ hxΛ hx hiΛ
        exact mem_pieces.2 ⟨⟨xΛ, hxΛ, rfl⟩, List.ne_nil_of_mem hv⟩
      · obtain ⟨xΛ, hxΛ, hx, hiΛ, rfl⟩ := mem_replaceSet.1 hz
        obtain ⟨v, hvq, hv⟩ := hpne i hi qZ hqZ xΛ hxΛ hx hiΛ
        exact ⟨v, hvq, hv⟩
      · obtain ⟨xΛ, hxΛ, hx, hiΛ, rfl⟩ := mem_replaceSet.1 ha
        obtain ⟨xΛ', hxΛ', hx', hiΛ', rfl⟩ := mem_replaceSet.1 hb
        have ho : S.order true i ∈ Finset.Icc xΛ.2.1 xΛ.2.2 := by rw [order_true]; exact hiΛ
        have ho' : S.order true i ∈ Finset.Icc xΛ'.2.1 xΛ'.2.2 := by rw [order_true]; exact hiΛ'
        have hequiv := fun q' (hq' : q' ∈ (S.web true).Q i) =>
          hpw3 true i hi q' hq' xΛ hxΛ xΛ' hxΛ' ho ho'
        have hx0 : xΛ.1 ∈ qZ.2.filter (fun x => i ∉ S.brk true x) :=
          Finset.mem_filter.2 ⟨hx, nobreak_of_mem_allRanges hxΛ hiΛ⟩
        have hx0' : xΛ'.1 ∈ qZ.2.filter (fun x => i ∉ S.brk true x) :=
          Finset.mem_filter.2 ⟨hx', nobreak_of_mem_allRanges hxΛ' hiΛ'⟩
        have h1 := hsee xΛ.1 hx0 xΛ'.1 hx0' ((hequiv qZ.1 hq).1 hab)
        unfold WindowedWeb.seenBy at h1 ⊢
        have heq : ((S.pieceWeb true).Q i).filter
              (fun q' => WindowedWeb.Sees q' (S.piece xΛ.1 xΛ.2) (S.piece xΛ'.1 xΛ'.2)) =
            ((S.web true).Q i).filter (fun q' => WindowedWeb.Sees q' xΛ.1 xΛ'.1) :=
          Finset.filter_congr fun q' hq' => hequiv q' hq'
        rw [heq]; exact h1
    have hmemCh : ∀ c, c ∈ S.covChains true S.T S.r ord ↔ ∃ i ∈ Finset.Icc 1 S.Kn,
        ∃ qZ ∈ (res i).2, c = ⟨i, qZ.1, S.replaceSet true i qZ.2⟩ := by
      intro c
      unfold thm_density.Setup.covChains
      rw [mem_replacedChains]
      simp only [order_true, ↓reduceIte]
      rfl
    have hchains : ∀ c ∈ S.covChains true S.T S.r ord, (S.pieceWeb true).IsChain S.w0 c := by
      intro c hc
      obtain ⟨i, hi, qZ, hqZ, rfl⟩ := (hmemCh c).1 hc
      exact hchainP i hi qZ hqZ
    -- breaks of the forward orientation: at most `r/80` line-break pairs
    obtain ⟨hb1, hb2, hb3⟩ := hbr V S hS true
    have hbrk : ((∑ x ∈ S.T, (S.brk true x).card : ℕ) : ℝ) ≤ S.r / 80 := by
      have h := lt_of_le_of_lt hb1 hb2
      simp only [lines_true, rA_true] at h hb3
      linarith
    -- deletions
    have hCvT : ∀ i ∈ Finset.Icc 1 S.Kn, (res i).1 ⊆ S.T := fun i hi a ha => by
      obtain ⟨qZ, hqZ, haZ⟩ := ((hslot i hi).1 a).1 ha
      exact (hmeet i hi qZ hqZ a haZ).1
    have hdel : (S.deletions true (fun i => (res i).1) : ℝ) ≤ S.r / 80 := by
      have h1 : S.deletions true (fun i => (res i).1) ≤
          ∑ i ∈ Finset.Icc 1 S.Kn, (S.T.filter (fun x => i ∈ S.brk true x)).card :=
        Finset.sum_le_sum fun i hi => Finset.card_le_card (Finset.filter_subset_filter _ (hCvT i hi))
      rw [sum_card_filter_comm] at h1
      have h3 : ∑ x ∈ S.T, ((Finset.Icc 1 S.Kn).filter (fun i => i ∈ S.brk true x)).card ≤
          ∑ x ∈ S.T, (S.brk true x).card :=
        Finset.sum_le_sum fun x _ => Finset.card_le_card fun i hi => (Finset.mem_filter.1 hi).2
      have : (S.deletions true (fun i => (res i).1) : ℝ) ≤ ((∑ x ∈ S.T, (S.brk true x).card : ℕ) : ℝ) := by
        exact_mod_cast h1.trans h3
      linarith
    -- the pieces used
    have hcardY : (((S.covChains true S.T S.r ord).biUnion WebChain.Y).card : ℝ) ≤ S.r + S.r / 80 := by
      have hsub : (S.covChains true S.T S.r ord).biUnion WebChain.Y ⊆
          (S.allRanges true).image (fun xΛ => S.piece xΛ.1 xΛ.2) := by
        intro z hz
        obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.1 hz
        obtain ⟨i, hi, qZ, hqZ, rfl⟩ := (hmemCh c).1 hc
        obtain ⟨xΛ, hxΛ, -, -, rfl⟩ := mem_replaceSet.1 hzc
        exact Finset.mem_image.2 ⟨xΛ, hxΛ, rfl⟩
      have hm : ∀ x, ∀ i ∈ Finset.Icc 1 S.Kn, 0 ≤ S.weight true x i := fun x i _ =>
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hN : (S.allRanges true).card ≤ ∑ x ∈ S.T, (S.brk true x).card + S.T.card := by
        unfold thm_density.Setup.allRanges
        rw [lines_true]
        refine Finset.card_biUnion_le.trans ?_
        calc ∑ x ∈ S.T, ((S.rangesOf true x).image (fun Λ => (x, Λ))).card
            ≤ ∑ x ∈ S.T, ((S.brk true x).card + 1) :=
              Finset.sum_le_sum fun x _ =>
                Finset.card_image_le.trans (hra S.ρ (S.weight true x) S.Kn hρ (hm x)).1
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hN)
      have h2 : (((S.covChains true S.T S.r ord).biUnion WebChain.Y).card : ℝ) ≤
          ((∑ x ∈ S.T, (S.brk true x).card : ℕ) : ℝ) + S.T.card := by exact_mod_cast h1
      have : (S.T.card : ℝ) = S.r := rfl
      linarith
    -- distinct recorded pairs of a slot have disjoint sets
    have : Std.Symm (fun r r' : List V × Finset (List V) => Disjoint r.2 r'.2) :=
      ⟨fun _ _ h => h.symm⟩
    have hsum_size : ∑ i ∈ Finset.Icc 1 S.Kn, ((res i).1.card : ℝ) ≤
        (S.deletions true (fun i => (res i).1) : ℝ) +
          (WindowedWeb.chainSizeSum (S.covChains true S.T S.r ord) : ℝ) := by
      -- the chains, slot by slot
      set f : ℕ → List V × Finset (List V) → WebChain V :=
        fun i qZ => ⟨i, qZ.1, S.replaceSet true i qZ.2⟩ with hf
      have hCh : S.covChains true S.T S.r ord =
          (Finset.Icc 1 S.Kn).biUnion (fun i => (res i).2.toFinset.image (f i)) := by
        ext c
        rw [hmemCh, Finset.mem_biUnion]
        simp only [Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨i, hi, qZ, hqZ, rfl⟩; exact ⟨i, hi, qZ, hqZ, rfl⟩
        · rintro ⟨i, hi, qZ, hqZ, rfl⟩; exact ⟨i, hi, qZ, hqZ, rfl⟩
      have hdisj : ((Finset.Icc 1 S.Kn : Finset ℕ) : Set ℕ).PairwiseDisjoint
          (fun i => (res i).2.toFinset.image (f i)) := by
        intro i _ j _ hij
        refine Finset.disjoint_left.2 fun c hc hc' => hij ?_
        obtain ⟨qZ, -, rfl⟩ := Finset.mem_image.1 hc
        obtain ⟨qZ', -, h⟩ := Finset.mem_image.1 hc'
        exact (congrArg WebChain.k h).symm
      have hsz : (WindowedWeb.chainSizeSum (S.covChains true S.T S.r ord) : ℝ) =
          ∑ i ∈ Finset.Icc 1 S.Kn, ∑ qZ ∈ (res i).2.toFinset, ((S.replaceSet true i qZ.2).card : ℝ) := by
        unfold WindowedWeb.chainSizeSum
        rw [hCh, Nat.cast_sum, Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hinj : Set.InjOn (f i) ((res i).2.toFinset : Set (List V × Finset (List V))) := by
          intro qZ hqZ qZ' hqZ' heq
          have h1 : qZ.1 = qZ'.1 := congrArg WebChain.q heq
          exact List.inj_on_of_nodup_map (hslot i hi).2.2.1 (List.mem_toFinset.1 hqZ)
            (List.mem_toFinset.1 hqZ') h1
        rw [Finset.sum_image hinj]
      rw [hsz]
      unfold thm_density.Setup.deletions
      rw [Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      -- per slot: `|C_i| ≤ #(deleted lines) + ∑ |replaced sets|`
      have hsplit := Finset.card_filter_add_card_filter_not (s := (res i).1)
        (fun x => i ∈ S.brk true x)
      have hcov1 : ((res i).1.filter (fun x => ¬ i ∈ S.brk true x)) ⊆
          (res i).2.toFinset.biUnion (fun qZ => qZ.2.filter (fun x => ¬ i ∈ S.brk true x)) := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
        obtain ⟨qZ, hqZ, hxZ⟩ := ((hslot i hi).1 x).1 hx1
        exact Finset.mem_biUnion.2 ⟨qZ, List.mem_toFinset.2 hqZ, Finset.mem_filter.2 ⟨hxZ, hx2⟩⟩
      have hper : ∀ qZ ∈ (res i).2, (qZ.2.filter (fun x => ¬ i ∈ S.brk true x)).card ≤
          (S.replaceSet true i qZ.2).card := by
        intro qZ hqZ
        classical
        let g : List V → List V := fun x =>
          if h : ∃ Λ ∈ S.rangesOf true x, i ∈ Finset.Icc Λ.1 Λ.2 then S.piece x h.choose else []
        have hg : ∀ x ∈ qZ.2.filter (fun x => ¬ i ∈ S.brk true x),
            ∃ Λ ∈ S.rangesOf true x, i ∈ Finset.Icc Λ.1 Λ.2 ∧ g x = S.piece x Λ := by
          intro x hx
          obtain ⟨hxZ, hxb⟩ := Finset.mem_filter.1 hx
          have h : ∃ Λ ∈ S.rangesOf true x, i ∈ Finset.Icc Λ.1 Λ.2 := exists_run hi hxb
          refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
          simp only [g, h, ↓reduceDIte]
        refine Finset.card_le_card_of_injOn g (fun x hx => ?_) (fun x hx x' hx' heq => ?_)
        · obtain ⟨Λ, hΛ, hiΛ, hgx⟩ := hg x hx
          rw [Finset.mem_coe, hgx]
          have hxT : x ∈ S.lines true := (hmeet i hi qZ hqZ x (Finset.mem_filter.1 hx).1).1
          exact mem_replaceSet.2 ⟨(x, Λ), Finset.mem_biUnion.2 ⟨x, hxT, Finset.mem_image.2 ⟨Λ, hΛ, rfl⟩⟩,
            (Finset.mem_filter.1 hx).1, hiΛ, rfl⟩
        · obtain ⟨Λ, hΛ, hiΛ, hgx⟩ := hg x hx
          obtain ⟨Λ', hΛ', hiΛ', hgx'⟩ := hg x' hx'
          have hxT : x ∈ S.lines true := (hmeet i hi qZ hqZ x (Finset.mem_filter.1 hx).1).1
          have hxT' : x' ∈ S.lines true := (hmeet i hi qZ hqZ x' (Finset.mem_filter.1 hx').1).1
          have hxΛ : (x, Λ) ∈ S.allRanges true :=
            Finset.mem_biUnion.2 ⟨x, hxT, Finset.mem_image.2 ⟨Λ, hΛ, rfl⟩⟩
          have hxΛ' : (x', Λ') ∈ S.allRanges true :=
            Finset.mem_biUnion.2 ⟨x', hxT', Finset.mem_image.2 ⟨Λ', hΛ', rfl⟩⟩
          obtain ⟨v, -, hv⟩ := hpne i hi qZ hqZ (x, Λ) hxΛ (Finset.mem_filter.1 hx).1 hiΛ
          rw [Finset.mem_coe] at hx hx'
          have heq' : S.piece x Λ = S.piece x' Λ' := by rw [← hgx, ← hgx']; exact heq
          exact hsame (x, Λ) hxΛ (x', Λ') hxΛ' (List.ne_nil_of_mem hv) heq'
      have h2 : (((res i).1.filter (fun x => ¬ i ∈ S.brk true x)).card : ℝ) ≤
          ∑ qZ ∈ (res i).2.toFinset, ((S.replaceSet true i qZ.2).card : ℝ) := by
        have := (Finset.card_le_card hcov1).trans Finset.card_biUnion_le
        have h3 : ∑ qZ ∈ (res i).2.toFinset, (qZ.2.filter (fun x => ¬ i ∈ S.brk true x)).card ≤
            ∑ qZ ∈ (res i).2.toFinset, (S.replaceSet true i qZ.2).card :=
          Finset.sum_le_sum fun qZ hqZ => hper qZ (List.mem_toFinset.1 hqZ)
        exact_mod_cast this.trans h3
      have h4 : ((res i).1.card : ℝ) = ((res i).1.filter (fun x => i ∈ S.brk true x)).card +
          ((res i).1.filter (fun x => ¬ i ∈ S.brk true x)).card := by exact_mod_cast hsplit.symm
      rw [h4]
      linarith
    have hr0 : 0 ≤ S.r := Nat.cast_nonneg _
    refine ⟨fun _ => hdel, ⟨hchains, fun z hz => ?_, le_trans hcardY (by linarith),
      fun c hc => Finset.subset_biUnion_of_mem _ hc, ?_⟩, by simpa using hcardY,
      ⟨fun c hc z hz => ?_, hok2 true _ hchains⟩, ?_, ?_⟩
    · obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.1 hz
      exact (hchains c hc).2.2.1 hzc
    · intro c hc c' hc' hk a ha ha'
      obtain ⟨i, hi, qZ, hqZ, rfl⟩ := (hmemCh c).1 hc
      obtain ⟨i', hi', qZ', hqZ', rfl⟩ := (hmemCh c').1 hc'
      simp only at hk
      subst hk
      obtain ⟨xΛ, hxΛ, hx, hiΛ, rfl⟩ := mem_replaceSet.1 ha
      obtain ⟨xΛ', hxΛ', hx', hiΛ', heq⟩ := mem_replaceSet.1 ha'
      obtain ⟨v, -, hv⟩ := hpne i hi qZ hqZ xΛ hxΛ hx hiΛ
      have hxx := hsame xΛ hxΛ xΛ' hxΛ' (List.ne_nil_of_mem hv) heq.symm
      rw [← hxx] at hx'
      by_contra hne
      have hqq : qZ ≠ qZ' := fun h => hne (by rw [h])
      exact Finset.disjoint_left.1 ((hslot i hi).2.1.forall hqZ hqZ' hqq) hx hx'
    · obtain ⟨i, hi, qZ, hqZ, rfl⟩ := (hmemCh c).1 hc
      obtain ⟨xΛ, hxΛ, -, hiΛ, rfl⟩ := mem_replaceSet.1 hz
      exact ⟨xΛ, hxΛ, rfl, by rw [order_true]; exact hiΛ⟩
    · have := card_replacedChains_le S true (fun i => (S.cover true (!true) S.T S.r i (ord i)).2)
      exact_mod_cast this
    · show ∑ i ∈ Finset.Icc 1 S.Kn, ((res i).1.card : ℝ) - S.r / 80 ≤ _
      linarith
  · ---------------------------------------------------------------- second covering
    have hW0 : IsWindowedWeb S.D (S.pieceWeb false) := hpw1 false
    have hWeb := hO2 V S hS false
    set Ycal := S.chosenPieces chosen with hYcal
    set res : ℕ → Finset (List V) × List (List V × Finset (List V)) :=
      fun i => S.cover false true Ycal S.h1 i (ord i) with hres
    have hcd : (Ycal.card : ℝ) ≤ S.h1 := by
      rw [← hcard]; exact_mod_cast card_chosenPieces_le S chosen
    have hslot : ∀ i ∈ Finset.Icc 1 S.Kn,
        (∀ a, a ∈ (res i).1 ↔ ∃ qZ ∈ (res i).2, a ∈ qZ.2) ∧
        (res i).2.Pairwise (fun r r' => Disjoint r.2 r'.2) ∧ ((res i).2.map Prod.fst).Nodup ∧
        (∀ qZ ∈ (res i).2, qZ.2 ⊆ Ycal ∧
          (S.pieceWeb false).IsChain S.w0 ⟨S.order false i, qZ.1, qZ.2⟩) := by
      intro i hi
      have hk : S.order false i ∈ (S.webOf false true).windows := by
        rw [webOf_windows]; exact order_mem S false hi
      have h := hcc V S.D (S.webOf false true) S.w0 (S.order false i) Ycal S.h1 S.ν (ord i)
        hS.hyp.hw0 hW0 hk (chosenPieces_subset S hch) hcd hy0 hν (he i hi).1 (he i hi).2
      obtain ⟨h1, h2, h3, h4, -, -⟩ := h
      refine ⟨h1, h2, h3, fun qZ hqZ => ⟨fun z hz => ?_, (h4 qZ hqZ).2.2⟩⟩
      have := (h4 qZ hqZ).2.1 hz
      unfold WindowedWeb.pruned WindowedWeb.metLines at this
      exact (Finset.mem_filter.1 (Finset.mem_filter.1 this).1).1
    have hmemCh : ∀ c, c ∈ S.covChains false Ycal S.h1 ord ↔ ∃ i ∈ Finset.Icc 1 S.Kn,
        ∃ qZ ∈ (res i).2, c = ⟨S.order false i, qZ.1, qZ.2⟩ := by
      intro c
      unfold thm_density.Setup.covChains
      rw [mem_replacedChains]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rfl
    have hchains : ∀ c ∈ S.covChains false Ycal S.h1 ord, (S.pieceWeb false).IsChain S.w0 c := by
      intro c hc
      obtain ⟨i, hi, qZ, hqZ, rfl⟩ := (hmemCh c).1 hc
      exact ((hslot i hi).2.2.2 qZ hqZ).2
    have : Std.Symm (fun r r' : List V × Finset (List V) => Disjoint r.2 r'.2) :=
      ⟨fun _ _ h => h.symm⟩
    have hcardY : (((S.covChains false Ycal S.h1 ord).biUnion WebChain.Y).card : ℝ) ≤ S.h1 := by
      have hsub : (S.covChains false Ycal S.h1 ord).biUnion WebChain.Y ⊆ Ycal := by
        intro z hz
        obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.1 hz
        obtain ⟨i, hi, qZ, hqZ, rfl⟩ := (hmemCh c).1 hc
        exact ((hslot i hi).2.2.2 qZ hqZ).1 hzc
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hcd
    have hsum_size : ∑ i ∈ Finset.Icc 1 S.Kn, ((res i).1.card : ℝ) ≤
        (WindowedWeb.chainSizeSum (S.covChains false Ycal S.h1 ord) : ℝ) := by
      set f : ℕ → List V × Finset (List V) → WebChain V :=
        fun i qZ => ⟨S.order false i, qZ.1, qZ.2⟩ with hf
      have hCh : S.covChains false Ycal S.h1 ord =
          (Finset.Icc 1 S.Kn).biUnion (fun i => (res i).2.toFinset.image (f i)) := by
        ext c
        rw [hmemCh, Finset.mem_biUnion]
        simp only [Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨i, hi, qZ, hqZ, rfl⟩; exact ⟨i, hi, qZ, hqZ, rfl⟩
        · rintro ⟨i, hi, qZ, hqZ, rfl⟩; exact ⟨i, hi, qZ, hqZ, rfl⟩
      have hdisj : ((Finset.Icc 1 S.Kn : Finset ℕ) : Set ℕ).PairwiseDisjoint
          (fun i => (res i).2.toFinset.image (f i)) := by
        intro i hi j hj hij
        refine Finset.disjoint_left.2 fun c hc hc' => hij ?_
        obtain ⟨qZ, -, rfl⟩ := Finset.mem_image.1 hc
        obtain ⟨qZ', -, h⟩ := Finset.mem_image.1 hc'
        exact order_inj S false (Finset.mem_coe.1 hi) (Finset.mem_coe.1 hj)
          (congrArg WebChain.k h).symm
      unfold WindowedWeb.chainSizeSum
      rw [hCh, Nat.cast_sum, Finset.sum_biUnion hdisj]
      refine Finset.sum_le_sum fun i hi => ?_
      have hinj : Set.InjOn (f i) ((res i).2.toFinset : Set (List V × Finset (List V))) := by
        intro qZ hqZ qZ' hqZ' heq
        have h1 : qZ.1 = qZ'.1 := congrArg WebChain.q heq
        exact List.inj_on_of_nodup_map (hslot i hi).2.2.1 (List.mem_toFinset.1 hqZ)
          (List.mem_toFinset.1 hqZ') h1
      rw [Finset.sum_image hinj]
      have hsub : (res i).1 ⊆ (res i).2.toFinset.biUnion (fun qZ => qZ.2) := by
        intro x hx
        obtain ⟨qZ, hqZ, hxZ⟩ := ((hslot i hi).1 x).1 hx
        exact Finset.mem_biUnion.2 ⟨qZ, List.mem_toFinset.2 hqZ, hxZ⟩
      have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast this
    refine ⟨fun h => absurd h Bool.false_ne_true, ⟨hchains, fun z hz => ?_,
      le_trans hcardY (by linarith), fun c hc => Finset.subset_biUnion_of_mem _ hc, ?_⟩,
      by simpa using hcardY, ⟨fun c hc z hz => ?_, hok2 false _ hchains⟩, ?_, ?_⟩
    · obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.1 hz
      exact (hchains c hc).2.2.1 hzc
    · intro c hc c' hc' hk a ha ha'
      obtain ⟨i, hi, qZ, hqZ, rfl⟩ := (hmemCh c).1 hc
      obtain ⟨i', hi', qZ', hqZ', rfl⟩ := (hmemCh c').1 hc'
      simp only at hk
      have hii := order_inj S false hi hi' hk
      subst hii
      by_contra hne
      have hqq : qZ ≠ qZ' := fun h => hne (by rw [h])
      exact Finset.disjoint_left.1 ((hslot i hi).2.1.forall hqZ hqZ' hqq) ha ha'
    · -- the pieces are pieces of chosen ranges containing their windows
      obtain ⟨i, hi, qZ, hqZ, rfl⟩ := (hmemCh c).1 hc
      have hzY := ((hslot i hi).2.2.2 qZ hqZ).1 hz
      obtain ⟨hzim, -⟩ := Finset.mem_filter.1 hzY
      obtain ⟨xΛ, hxΛc, rfl⟩ := Finset.mem_image.1 hzim
      have hxΛ := hch hxΛc
      refine ⟨xΛ, hxΛ, rfl, ?_⟩
      simp only
      rw [order_order S false hi]
      obtain ⟨hk, hq, -, hmeets, -⟩ := ((hslot i hi).2.2.2 qZ hqZ).2
      obtain ⟨v, hvq, hvz⟩ := hmeets _ hz
      have hvw : v ∈ S.window i := by
        have := hcrossJ false (S.order false i) hk qZ.1 hq v hvq
        rwa [order_order S false hi] at this
      obtain ⟨hvx, hvt⟩ := List.mem_filter.1 hvz
      simp only [decide_eq_true_eq] at hvt
      obtain ⟨j, hj, hjt⟩ := hvt
      obtain ⟨hx, -, h1, -, h2⟩ := mem_allRanges hxΛ
      have hjK : j ∈ Finset.Icc 1 S.Kn := by
        rw [Finset.mem_Icc] at hj ⊢; omega
      have hvw' : v ∈ S.window j := by
        unfold thm_density.Setup.window
        exact Finset.mem_filter.2 ⟨Paper.Lib.mem_linkVerts_of_mem (lines_subset hret hS false hx) hvx, hjt⟩
      by_contra hni
      have hij : i ≠ j := fun h => hni (h ▸ hj)
      have hd := hWeb.2.2.1 (S.order false i) (order_mem S false hi) (S.order false j)
        (order_mem S false hjK) (fun h => hij (order_inj S false hi hjK h))
      change Disjoint (S.window (S.order false (S.order false i)))
        (S.window (S.order false (S.order false j))) at hd
      rw [order_order S false hi, order_order S false hjK] at hd
      exact Finset.disjoint_left.1 hd hvw hvw'
    · have := card_replacedChains_le S false (fun i => (S.cover false (!false) Ycal S.h1 i (ord i)).2)
      exact_mod_cast this
    · show ∑ i ∈ Finset.Icc 1 S.Kn, ((res i).1.card : ℝ) - S.h1 / 80 ≤ _
      linarith

end Paper.Proofs
