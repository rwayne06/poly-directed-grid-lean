import Paper.Statements.Prep
import Paper.Statements.PrelimDigraphs
import Paper.Lib.AnchorPrep1

/-!
# Proofs of Section 8 (`sec:prep`): segments, blocks, `W^±`, node systems
-/

namespace Paper.Proofs

open Paper.Defs Paper.Statements

/-- Lines 5554-5556: the first `n_gΣ` vertices of `A` along `P` exist (`|A| ≥ N_p = n_gΣ`); the segment
`W_i` is the subpath of `P` between the first and last vertices of group `i`, so it is a path
(`sec_prelim_digraphs.subpath_wd`) and an infix of `P`; the groups are consecutive along `P`, so the segments
are in order; the subgroups of group `i` lie inside the group, so the blocks are paths and infixes of `W_i`,
in order. (`F > 0`, from `lem:prep-size`, makes the index ranges non-degenerate.) -/
theorem sec_prep_ears.segments_blocks (h_sub : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hPS : Paper.Statements.lem_prep_size) : Paper.Statements.sec_prep_ears.segments_blocks := by
  have h1 : Paper.Statements.lem_prep_size.step_1 := (by intro n g w ℓ hn hg hw hℓ; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -⟩ := hPS.1 n g w ℓ hn hg hw hℓ; exact ⟨a1, a2, a5, a7, a8, a9, a10, a11, a3, a4, a6, a12, a13, a14, a15, a16, a17⟩)
  intro V _ D I J hS
  have hP : IsPath D I.P := hS.2.2.2.2.2.1
  have hPn : I.P.Nodup := hP.2
  have hAP : I.A ⊆ I.P.toFinset := hS.2.2.2.2.2.2.1
  have hNp : I.Np ≤ I.A.card := hS.2.2.2.2.2.2.2.2.1
  have hF : 0 < I.F := (h1 I.n I.g I.w I.ℓ hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsub := Paper.Lib.AnchorPrep1.aAlong_sublist I.P I.A
  have hlen : I.ng * I.Sigma ≤ (aAlong I.P I.A).length := by
    rw [Paper.Lib.AnchorPrep1.length_aAlong hPn hAP]; exact hNp
  have hSg : I.Sigma = 2 * I.F * (I.K1 + 2) := rfl
  -- arithmetic of the indices
  have hSgpos : 0 < I.Sigma := by rw [hSg]; positivity
  have hgrp : ∀ i < I.ng, i * I.Sigma ≤ (i + 1) * I.Sigma - 1 ∧
      (i + 1) * I.Sigma - 1 < (aAlong I.P I.A).length := by
    intro i hi
    have h1' : (i + 1) * I.Sigma ≤ I.ng * I.Sigma := Nat.mul_le_mul_right _ hi
    rw [add_mul, one_mul] at h1' ⊢
    omega
  have hblkidx : ∀ i < I.ng, ∀ j ≤ I.K1 + 1, i * I.Sigma ≤ i * I.Sigma + j * (2 * I.F) ∧
      i * I.Sigma + j * (2 * I.F) ≤ i * I.Sigma + (j + 1) * (2 * I.F) - 1 ∧
      i * I.Sigma + (j + 1) * (2 * I.F) - 1 ≤ (i + 1) * I.Sigma - 1 := by
    intro i hi j hj
    have h2 : (j + 1) * (2 * I.F) ≤ I.Sigma := by
      rw [hSg, mul_comm (2 * I.F)]; exact Nat.mul_le_mul_right _ (by omega)
    rw [add_mul, one_mul] at h2 ⊢
    rw [add_mul, one_mul]
    omega
  -- paths and infixes
  have hpath : ∀ k k', k ≤ k' → k' < (aAlong I.P I.A).length → IsPath D (spanA I.P I.A k k') := by
    intro k k' hk hk'
    rw [Paper.Lib.AnchorPrep1.spanA_eq hk hk']
    exact (h_sub V D I.P _ _ hP (hsub.subset (List.getElem_mem _))
      (Paper.Lib.AnchorPrep1.eq_or_precedes_of_sublist hsub hPn hk hk')).1
  have hmem : ∀ k k' (hk : k ≤ k') (hk' : k' < (aAlong I.P I.A).length), ∀ x ∈ spanA I.P I.A k k',
      x ∈ I.P ∧ I.P.idxOf ((aAlong I.P I.A)[k]'(by omega)) ≤ I.P.idxOf x ∧
        I.P.idxOf x ≤ I.P.idxOf (aAlong I.P I.A)[k'] := by
    intro k k' hk hk' x hx
    rw [Paper.Lib.AnchorPrep1.spanA_eq hk hk', Paper.Lib.mem_subpath_iff hPn] at hx
    exact hx
  have hseginf : ∀ i < I.ng, I.seg i <:+: I.P := fun i _ => by
    unfold PrepInput.seg spanA
    split
    · exact Paper.Lib.subpath_infix _ _ _
    · exact List.nil_infix
  have hblkinf : ∀ i < I.ng, ∀ j ≤ I.K1 + 1, I.block i j <:+: I.seg i := by
    intro i hi j hj
    obtain ⟨g1, g2⟩ := hgrp i hi
    obtain ⟨b1, b2, b3⟩ := hblkidx i hi j hj
    unfold PrepInput.block PrepInput.seg
    rw [Paper.Lib.AnchorPrep1.spanA_eq b2 (by omega), Paper.Lib.AnchorPrep1.spanA_eq g1 g2]
    apply Paper.Lib.AnchorPrep1.subpath_infix_subpath
    · exact Paper.Lib.AnchorPrep1.idxOf_le_of_sublist hsub hPn b1 (by omega)
    · have := Paper.Lib.AnchorPrep1.idxOf_le_of_sublist hsub hPn b2 (by omega); omega
    · exact Paper.Lib.AnchorPrep1.idxOf_le_of_sublist hsub hPn b3 g2
  refine ⟨hlen, fun i hi => ⟨hpath _ _ (hgrp i hi).1 (hgrp i hi).2, hseginf i hi⟩, ?_, fun i hi j hj =>
    ⟨hpath _ _ (hblkidx i hi j hj).2.1 (by have := (hblkidx i hi j hj).2.2; have := (hgrp i hi).2; omega),
      hblkinf i hi j hj⟩, ?_⟩
  · intro i i' hii' hi' x hx y hy
    have hi : i < I.ng := by omega
    obtain ⟨g1, g2⟩ := hgrp i hi
    obtain ⟨g1', g2'⟩ := hgrp i' hi'
    obtain ⟨hxP, -, hx2⟩ := hmem _ _ g1 g2 x hx
    obtain ⟨hyP, hy1, -⟩ := hmem _ _ g1' g2' y hy
    have hlt : (i + 1) * I.Sigma - 1 < i' * I.Sigma := by
      have h1 : (i + 1) * I.Sigma ≤ i' * I.Sigma := Nat.mul_le_mul_right _ hii'
      have h2 : 1 ≤ (i + 1) * I.Sigma := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    have := Paper.Lib.AnchorPrep1.idxOf_lt_of_sublist hsub hPn hlt (by omega)
    rw [Paper.Lib.precedes_iff_idxOf hPn]
    exact ⟨hxP, hyP, by omega⟩
  · intro i hi j hj x hx y hy
    obtain ⟨g1, g2⟩ := hgrp i hi
    obtain ⟨b1, b2, b3⟩ := hblkidx i hi j (by omega)
    obtain ⟨c1, c2, c3⟩ := hblkidx i hi (j + 1) (by omega)
    have hxb : x ∈ I.seg i := (hblkinf i hi j (by omega)).subset hx
    have hyb : y ∈ I.seg i := (hblkinf i hi (j + 1) (by omega)).subset hy
    rw [Paper.Lib.precedes_iff_of_infix hPn (hseginf i hi) hxb hyb]
    obtain ⟨hxP, -, hx2⟩ := hmem _ _ b2 (by omega) x hx
    obtain ⟨hyP, hy1, -⟩ := hmem _ _ c2 (by omega) y hy
    have hlt : i * I.Sigma + (j + 1) * (2 * I.F) - 1 < i * I.Sigma + (j + 1) * (2 * I.F) := by
      have : 0 < (j + 1) * (2 * I.F) := by positivity
      omega
    have := Paper.Lib.AnchorPrep1.idxOf_lt_of_sublist hsub hPn hlt (by omega)
    rw [Paper.Lib.precedes_iff_idxOf hPn]
    exact ⟨hxP, hyP, by omega⟩

/-- Line 5557: the segments are in order along `P`, and the blocks of a segment are in order along it
(`sec_prep_ears.segments_blocks`; the blocks are non-empty paths, so the order of consecutive blocks
propagates), so distinct segments, and distinct blocks of a segment, have no common vertex. -/
theorem sec_prep_ears.segments_disjoint (hsb : Paper.Statements.sec_prep_ears.segments_blocks) :
    Paper.Statements.sec_prep_ears.segments_disjoint := by
  intro V _ D I J hS
  obtain ⟨-, hseg, hord, hblk, hbord⟩ := hsb V D I J hS
  refine ⟨fun i hi i' hi' hne => ?_, fun i hi j hj j' hj' hne => ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rw [List.mem_toFinset] at hx hx'
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Paper.Lib.Precedes.ne (hord i i' h hi' x hx x hx') rfl
    · exact Paper.Lib.Precedes.ne (hord i' i h hi x hx' x hx) rfl
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rw [List.mem_toFinset] at hx hx'
    have hnd : (I.seg i).Nodup := (hseg i hi).1.2
    have hch := Paper.Lib.AnchorPrep1.precedes_chain hnd (I.block i) (I.K1 + 1)
      (fun j hj => Paper.Lib.IsPath.ne_nil (hblk i hi j hj).1) (hbord i hi)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Paper.Lib.Precedes.ne (hch j j' h hj' x hx x hx') rfl
    · exact Paper.Lib.Precedes.ne (hch j' j h hj x hx' x hx) rfl

/-- Line 5558: a segment (block) is the subpath of `P` from the first to the last vertex of its group
(subgroup) of vertices of `A`, so it starts and ends in `A` (`sec_prelim_digraphs.subpath_wd`); the vertices
of `A` on the block `X_{i,j}` are exactly the `2F` vertices of its subgroup. Hypothesis `lem_prep_size`
(the standing assumption of line 5549: "by `lem:prep-size`, all rows of `tab:prep-params` are well
defined"): the proof uses its fact `F > 0` (a subgroup of `2F` vertices is non-empty, so its first and
last vertex exist). -/
theorem sec_prep_ears.segments_ends_in_A (h_sub : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hPS : Paper.Statements.lem_prep_size) : Paper.Statements.sec_prep_ears.segments_ends_in_A := by
  have h1 : Paper.Statements.lem_prep_size.step_1 := (by intro n g w ℓ hn hg hw hℓ; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -⟩ := hPS.1 n g w ℓ hn hg hw hℓ; exact ⟨a1, a2, a5, a7, a8, a9, a10, a11, a3, a4, a6, a12, a13, a14, a15, a16, a17⟩)
  intro V _ D I J hS i hi
  have hP : IsPath D I.P := hS.2.2.2.2.2.1
  have hPn : I.P.Nodup := hP.2
  have hAP : I.A ⊆ I.P.toFinset := hS.2.2.2.2.2.2.1
  have hNp : I.Np ≤ I.A.card := hS.2.2.2.2.2.2.2.2.1
  have hF : 0 < I.F := (h1 I.n I.g I.w I.ℓ hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsub := Paper.Lib.AnchorPrep1.aAlong_sublist I.P I.A
  have hlen : I.ng * I.Sigma ≤ (aAlong I.P I.A).length := by
    rw [Paper.Lib.AnchorPrep1.length_aAlong hPn hAP]; exact hNp
  have hSg : I.Sigma = 2 * I.F * (I.K1 + 2) := rfl
  have hSgpos : 0 < I.Sigma := by rw [hSg]; positivity
  have g : i * I.Sigma ≤ (i + 1) * I.Sigma - 1 ∧ (i + 1) * I.Sigma - 1 < (aAlong I.P I.A).length := by
    have h1' : (i + 1) * I.Sigma ≤ I.ng * I.Sigma := Nat.mul_le_mul_right _ hi
    rw [add_mul, one_mul] at h1' ⊢
    omega
  -- start and end of `spanA` in `A`
  have hends : ∀ k k', k ≤ k' → k' < (aAlong I.P I.A).length →
      (∃ a ∈ I.A, StartsAt (spanA I.P I.A k k') a) ∧ ∃ a ∈ I.A, EndsAt (spanA I.P I.A k k') a := by
    intro k k' hk hk'
    rw [Paper.Lib.AnchorPrep1.spanA_eq hk hk']
    obtain ⟨-, h2, h3, -⟩ := h_sub V D I.P _ _ hP (hsub.subset (List.getElem_mem _))
      (Paper.Lib.AnchorPrep1.eq_or_precedes_of_sublist hsub hPn hk hk')
    exact ⟨⟨_, (Paper.Lib.AnchorPrep1.mem_aAlong.1 (List.getElem_mem _)).2, h2⟩,
      ⟨_, (Paper.Lib.AnchorPrep1.mem_aAlong.1 (List.getElem_mem _)).2, h3⟩⟩
  refine ⟨hends _ _ g.1 g.2, fun j hj => ?_⟩
  have h2 : (j + 1) * (2 * I.F) ≤ I.Sigma := by
    rw [hSg, mul_comm (2 * I.F)]; exact Nat.mul_le_mul_right _ (by omega)
  have hb : i * I.Sigma + j * (2 * I.F) ≤ i * I.Sigma + (j + 1) * (2 * I.F) - 1 ∧
      i * I.Sigma + (j + 1) * (2 * I.F) - 1 < (aAlong I.P I.A).length := by
    have := g.2
    rw [add_mul, one_mul] at h2 this ⊢
    omega
  obtain ⟨hs, he⟩ := hends _ _ hb.1 hb.2
  refine ⟨hs, he, ?_⟩
  unfold PrepInput.block
  rw [Paper.Lib.AnchorPrep1.card_inter_spanA hPn hb.1 hb.2, add_mul, one_mul]
  have : 0 < 2 * I.F := by omega
  omega

/-- Lines 5586-5587: `X_i` is a non-empty infix of the path `W_i` (`sec_prep_ears.segments_blocks`), so `W_i`
is the part strictly before `X_i`, then `X_i`, then the part strictly after it. The blocks are in order along
`W_i`, so `X_{i,0}` (before the light block `X_i = X_{i,j}`, `1 ≤ j ≤ K₁`) lies in `W_i^-` and `X_{i,K₁+1}` lies
in `W_i^+`. -/
theorem par_prep_select.W_pm (hsb : Paper.Statements.sec_prep_ears.segments_blocks) :
    Paper.Statements.par_prep_select.W_pm := by
  intro V _ D I J hS L lb σ hBL hLC hσ t ht
  obtain ⟨-, hseg, -, hblk, hbord⟩ := hsb V D I J hS
  set i := σ t
  have hi : i < I.ng := hσ.1 t ht
  obtain ⟨hj1, hj2, -⟩ := hLC i hi
  set j := lb i
  have hnd : (I.seg i).Nodup := (hseg i hi).1.2
  have hX := hblk i hi j (by omega)
  have hXne := Paper.Lib.IsPath.ne_nil hX.1
  obtain ⟨x, hx⟩ := Paper.Lib.exists_startsAt hXne
  obtain ⟨y, hy⟩ := Paper.Lib.exists_endsAt hXne
  have hWm : I.Wminus i j = (I.seg i).take ((I.seg i).idxOf x) := by
    unfold PrepInput.Wminus partBefore; rw [show (I.block i j).head? = some x from hx]
  have hWp : I.Wplus i j = (I.seg i).drop ((I.seg i).idxOf y + 1) := by
    unfold PrepInput.Wplus partAfter; rw [show (I.block i j).getLast? = some y from hy]
  have hch := Paper.Lib.AnchorPrep1.precedes_chain hnd (I.block i) (I.K1 + 1)
    (fun j hj => Paper.Lib.IsPath.ne_nil (hblk i hi j hj).1) (hbord i hi)
  refine ⟨?_, ?_, ?_⟩
  · rw [hWm, hWp]
    exact Paper.Lib.AnchorPrep1.eq_take_append_append_drop hnd hX.2 hx hy
  · rw [hWm]
    refine Paper.Lib.AnchorPrep1.infix_take_of_idxOf_lt hnd (hblk i hi 0 (by omega)).2
      (Paper.Lib.IsPath.ne_nil (hblk i hi 0 (by omega)).1) fun a ha => ?_
    exact Paper.Lib.Precedes.idxOf_lt hnd (hch 0 j (by omega) (by omega) a ha x (Paper.Lib.StartsAt.mem hx))
  · rw [hWp]
    refine Paper.Lib.AnchorPrep1.infix_drop_of_le_idxOf hnd (hblk i hi (I.K1 + 1) le_rfl).2
      (Paper.Lib.IsPath.ne_nil (hblk i hi (I.K1 + 1) le_rfl).1) fun a ha => ?_
    exact Paper.Lib.Precedes.idxOf_lt hnd (hch j (I.K1 + 1) (by omega) le_rfl y (Paper.Lib.EndsAt.mem hy) a ha)

/-- Line 5453: a path carrier `Q` is a subgraph of `D` (`sec_prelim_digraphs.path_subgraph`), and within it
an arrival `v` at or before the root reaches the root along `Q[v, z]` (`sec_prelim_digraphs.subpath_wd`
applied to the path `Q` of the digraph `Q`), and the root reaches a departure at or after it likewise; a
cycle carrier is a subgraph of `D` (`sec_prelim_digraphs.cycle_subgraph`) in which every vertex reaches every
other along the cycle (`sec_prelim_digraphs.cycle_segment`). -/
theorem sec_prep.node_system_examples (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (hcs : Paper.Statements.sec_prelim_digraphs.cycle_subgraph)
    (h_sub : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hseg : Paper.Statements.sec_prelim_digraphs.cycle_segment) :
    Paper.Statements.sec_prep.node_system_examples := by
  intro V _ D n N hn hdis hcar
  have hcyc_verts : ∀ C : List V, ∀ v, v ∈ (cycleGraph C).verts ↔ v ∈ C := by
    intro C v
    unfold cycleGraph
    rw [Paper.Lib.mem_listGraph_verts, List.mem_append]
    exact ⟨fun h => h.elim id (fun h' => List.mem_of_mem_take h'), Or.inl⟩
  refine ⟨hn, fun i => ?_, hdis, fun i => ?_, fun i v hv => ?_, fun i v hv => ?_⟩
  · rcases hcar i with ⟨Q, hQ, hc, -⟩ | ⟨⟨C, hC, hc⟩, -⟩
    · rw [hc]; exact hps V D Q hQ
    · rw [← hc]; exact hcs V D C hC
  · rcases hcar i with ⟨Q, hQ, hc, hr, ha, hd⟩ | ⟨-, hr, ha, hd⟩
    · rw [hc]
      refine ⟨Paper.Lib.mem_listGraph_verts.2 hr, fun v hv => ?_, fun v hv => ?_⟩
      · exact List.mem_toFinset.2 (ha v hv).1
      · exact List.mem_toFinset.2 (hd v hv).1
    · exact ⟨hr, ha.le, hd.le⟩
  · rcases hcar i with ⟨Q, hQ, hc, hr, ha, -⟩ | ⟨⟨C, hC, hc⟩, hr, ha, -⟩
    · rw [hc]
      have hQQ : IsPath (listGraph Q) Q := ⟨Paper.Lib.IsWalk.isWalk_listGraph hQ.1, hQ.2⟩
      obtain ⟨h1, h2, h3, -⟩ := h_sub V (listGraph Q) Q v (N.root i) hQQ (ha v hv).1 (ha v hv).2
      exact ⟨_, h1, h2, h3⟩
    · rw [ha, ← hc, hcyc_verts] at hv
      rw [← hc, hcyc_verts] at hr
      obtain ⟨h1, h2, h3, -⟩ := hseg V D C hC v hv (N.root i) hr
      rw [← hc]
      exact ⟨_, h1, h2, h3⟩
  · rcases hcar i with ⟨Q, hQ, hc, hr, -, hd⟩ | ⟨⟨C, hC, hc⟩, hr, -, hd⟩
    · rw [hc]
      have hQQ : IsPath (listGraph Q) Q := ⟨Paper.Lib.IsWalk.isWalk_listGraph hQ.1, hQ.2⟩
      obtain ⟨h1, h2, h3, -⟩ := h_sub V (listGraph Q) Q (N.root i) v hQQ hr ((hd v hv).2.imp_left Eq.symm)
      exact ⟨_, h1, h2, h3⟩
    · rw [hd, ← hc, hcyc_verts] at hv
      rw [← hc, hcyc_verts] at hr
      obtain ⟨h1, h2, h3, -⟩ := hseg V D C hC (N.root i) hr v hv
      rw [← hc]
      exact ⟨_, h1, h2, h3⟩

end Paper.Proofs
