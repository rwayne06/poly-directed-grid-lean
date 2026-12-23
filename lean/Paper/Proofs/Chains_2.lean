import Paper.Statements.Chains
import Paper.Statements.PrelimDigraphs
import Paper.Statements.PrelimWL
import Paper.Lib.Chains
import Paper.Lib.PrelimDigraphs

/-!
# Proofs of Section 5, second part: the construction before `lem:seqpath`, and `lem:seqpath`

Each theorem `Paper.Proofs.X` proves `Paper.Statements.X` from the claims that the paper's proof of
`X` uses (the proof rule).
-/

namespace Paper.Proofs

open Paper.Defs Paper.Defs.WindowedWeb Paper.Lib Paper.Lib.Chains

theorem sec_chains_clusters.windows_increase
    (h_wi : Paper.Statements.sec_chains_def.windows_increase) :
    Paper.Statements.sec_chains_clusters.windows_increase := by
  intro V _ D W w₀ L hW hw₀ hL s hseq i j hij hj
  have hpw := h_wi V D W w₀ hW hw₀ _ hseq
  rw [List.pairwise_map] at hpw
  have h := List.pairwise_iff_getElem.1 hpw i j (by simp; omega) (by simp; omega) hij
  simpa using h

theorem sec_chains_clusters.choose_U : Paper.Statements.sec_chains_clusters.choose_U := by
  intro V _ D W w₀ L hW hw₀ hL s hseq
  have hleg : ∀ i ∈ Finset.Icc 1 L, w₀ ≤ ((s (i - 1)).up ∩ (s i).low).card := by
    intro i hi
    have hi' := Finset.mem_Icc.1 hi
    have := (seq_legal hseq (i := i - 1) (by omega)).2
    rwa [show i - 1 + 1 = i by omega] at this
  refine ⟨fun i => if hi : i ∈ Finset.Icc 1 L then
    Classical.choose (Finset.exists_subset_card_eq (hleg i hi)) else ∅, hseq, fun i hi => ?_⟩
  simp only [hi, ↓reduceDIte]
  exact Classical.choose_spec (Finset.exists_subset_card_eq (hleg i hi))

theorem sec_chains_clusters.U_disjoint_ordered (h_lw : Paper.Statements.def_chain.low_wd) :
    Paper.Statements.sec_chains_clusters.U_disjoint_ordered := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi
  have hi' := Finset.mem_Icc.1 hi
  have h1 : U i ⊆ (s i).low := U_sub_low hU (Finset.mem_Icc.2 ⟨hi'.1, by omega⟩)
  have h2 : U (i + 1) ⊆ (s i).up := by
    have := U_sub_up hU (i := i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    rwa [Nat.add_sub_cancel] at this
  have hst := seq_state hU.1 (i := i) (by omega)
  have hlw := h_lw V D W w₀ hW hw₀ (s i).c hst.1 (s i).x hst.2
  refine ⟨h1, h2, ?_, fun a ha b hb => hlw.2.2 a (h1 ha) b (h2 hb)⟩
  exact Finset.disjoint_of_subset_left h1 (Finset.disjoint_of_subset_right h2 Finset.disjoint_sdiff)

theorem sec_chains_clusters.pieces_nonempty (h_mw : Paper.Statements.sec_chains.meet_in_window) :
    Paper.Statements.sec_chains_clusters.pieces_nonempty := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi a ha
  have hi' := Finset.mem_Icc.1 hi
  have hst := seq_state hU.1 (i := i) (by omega)
  have haY : a ∈ (s i).c.Y := by
    rcases Finset.mem_union.1 ha with ha | ha
    · exact low_sub_Y _ (U_sub_low hU (Finset.mem_Icc.2 ⟨hi'.1, by omega⟩) ha)
    · have := U_sub_up hU (i := i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) ha
      rw [Nat.add_sub_cancel] at this
      exact up_sub_Y _ this
  have hm := hst.1.2.2.2.1 a haY
  exact ⟨haY, hm, (h_mw V D W hW _ hst.1.1 _ hst.1.2.1 a (hst.1.2.2.1 haY) hm).2⟩

theorem sec_chains_clusters.gap_wd (h_pn : Paper.Statements.sec_chains_clusters.pieces_nonempty)
    (h_wi : Paper.Statements.sec_chains_clusters.windows_increase) :
    Paper.Statements.sec_chains_clusters.gap_wd := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi b hb
  have hi' := Finset.mem_Icc.1 hi
  have h1 := h_pn V D W w₀ L hW hw₀ hL s U hU i (Finset.mem_Icc.2 ⟨hi'.1, by omega⟩) b
    (Finset.mem_union_right _ hb)
  have h2 := h_pn V D W w₀ L hW hw₀ hL s U hU (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) b
    (Finset.mem_union_left _ hb)
  obtain ⟨u, hu⟩ := exists_endsAt h1.2.2
  obtain ⟨v, hv⟩ := exists_startsAt h2.2.2
  refine ⟨u, v, hu, hv, ?_⟩
  have hbA := seq_Y_sub hU.1 (i := i) (by omega) h1.1
  exact piece_order hW hbA (seq_window hU.1 (by omega)) (seq_window hU.1 (by omega))
    (h_wi V D W w₀ L hW hw₀ hL s hU.1 i (i + 1) (by omega) (by omega)) (EndsAt.mem hu) (StartsAt.mem hv)

theorem lem_seqpath.step_window : Paper.Statements.lem_seqpath.step_window := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi v hv
  have hi' := Finset.mem_Icc.1 hi
  rcases mem_cluster_verts.1 hv with ⟨a, -, hva⟩ | ⟨q, hq, -, hvq⟩
  · exact (mem_piece.1 hva).2
  · exact crosser_sub hW (seq_window hU.1 (by omega)) hq hvq

theorem lem_seqpath.step_clusters_disjoint (h_win : Paper.Statements.lem_seqpath.step_window)
    (h_wi : Paper.Statements.sec_chains_clusters.windows_increase) :
    Paper.Statements.lem_seqpath.step_clusters_disjoint := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi j hj hij
  have hi' := Finset.mem_Icc.1 hi
  have hj' := Finset.mem_Icc.1 hj
  have hk : (s i).c.k ≠ (s j).c.k := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ne_of_lt (h_wi V D W w₀ L hW hw₀ hL s hU.1 i j h (by omega))
    · exact ne_of_gt (h_wi V D W w₀ L hW hw₀ hL s hU.1 j i h (by omega))
  have hdisj := hW.2.2.1 _ (seq_window hU.1 (i := i) (by omega)) _
    (seq_window hU.1 (i := j) (by omega)) hk
  exact Finset.disjoint_of_subset_left (h_win V D W w₀ L hW hw₀ hL s U hU i hi)
    (Finset.disjoint_of_subset_right (h_win V D W w₀ L hW hw₀ hL s U hU j hj) hdisj)

theorem lem_seqpath.step_interfaces
    (h_ud : Paper.Statements.sec_chains_clusters.U_disjoint_ordered)
    (h_pn : Paper.Statements.sec_chains_clusters.pieces_nonempty) :
    Paper.Statements.lem_seqpath.step_interfaces := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi
  have hi' := Finset.mem_Icc.1 hi
  have hud := h_ud V D W w₀ L hW hw₀ hL s U hU i hi
  have hpn := h_pn V D W w₀ L hW hw₀ hL s U hU i hi
  have hA : ∀ a ∈ U i ∪ U (i + 1), a ∈ W.A := fun a ha =>
    seq_Y_sub hU.1 (i := i) (by omega) (hpn a ha).1
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, hxa⟩ := mem_clusterA.1 hx
    exact mem_cluster_verts.2 (Or.inl ⟨a, Finset.mem_union_left _ ha, StartsAt.mem hxa⟩)
  · obtain ⟨b, hb, hxb⟩ := mem_clusterB.1 hx
    exact mem_cluster_verts.2 (Or.inl ⟨b, Finset.mem_union_right _ hb, EndsAt.mem hxb⟩)
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨a, ha, hxa⟩ := mem_clusterA.1 hxA
    obtain ⟨b, hb, hxb⟩ := mem_clusterB.1 hxB
    have hab : a = b := line_eq hW (hA a (Finset.mem_union_left _ ha)) (hA b (Finset.mem_union_right _ hb))
      (mem_piece.1 (StartsAt.mem hxa)).1 (mem_piece.1 (EndsAt.mem hxb)).1
    subst hab
    exact Finset.disjoint_left.1 hud.2.2.1 ha hb
  · unfold WindowedWeb.clusterA
    rw [Finset.card_biUnion, ← U_card hU (i := i) (Finset.mem_Icc.2 ⟨hi'.1, by omega⟩),
      Finset.card_eq_sum_ones]
    · refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨v, hv⟩ := exists_startsAt (hpn a (Finset.mem_union_left _ ha)).2.2
      rw [show (W.piece a (s i).c.k).head? = some v from hv]; rfl
    · intro a ha a' ha' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      rw [Option.mem_toFinset] at hx hx'
      exact hne (line_eq hW (hA a (Finset.mem_union_left _ ha)) (hA a' (Finset.mem_union_left _ ha'))
        (mem_piece.1 (StartsAt.mem hx)).1 (mem_piece.1 (StartsAt.mem hx')).1)
  · unfold WindowedWeb.clusterB
    rw [Finset.card_biUnion, ← U_card hU (i := i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩),
      Finset.card_eq_sum_ones]
    · refine Finset.sum_congr rfl fun b hb => ?_
      obtain ⟨v, hv⟩ := exists_endsAt (hpn b (Finset.mem_union_right _ hb)).2.2
      rw [show (W.piece b (s i).c.k).getLast? = some v from hv]; rfl
    · intro b hb b' hb' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      rw [Option.mem_toFinset] at hx hx'
      exact hne (line_eq hW (hA b (Finset.mem_union_right _ hb)) (hA b' (Finset.mem_union_right _ hb'))
        (mem_piece.1 (EndsAt.mem hx)).1 (mem_piece.1 (EndsAt.mem hx')).1)


theorem lem_seqpath.step_wl_avoid_a (h_pn : Paper.Statements.sec_chains_clusters.pieces_nonempty) :
    Paper.Statements.lem_seqpath.step_wl_avoid_a := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi A' hA' X hX
  have hi' := Finset.mem_Icc.1 hi
  by_contra hno
  push Not at hno
  have hex : ∀ v ∈ A', ∃ x ∈ X, ∃ a ∈ U i, StartsAt (W.piece a (s i).c.k) v ∧
      x ∈ W.piece a (s i).c.k := by
    intro v hv
    obtain ⟨a, ha, hva⟩ := mem_clusterA.1 (hA' hv)
    obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.1 (hno a ha ⟨v, hv, hva⟩)
    exact ⟨x, hx2, a, ha, hva, List.mem_toFinset.1 hx1⟩
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hX)
  have : Nonempty V := ⟨v₀⟩
  choose! f hf using hex
  have hA : ∀ a ∈ U i, a ∈ W.A := fun a ha =>
    seq_Y_sub hU.1 (i := i) (by omega)
      (h_pn V D W w₀ L hW hw₀ hL s U hU i hi a (Finset.mem_union_left _ ha)).1
  have : A'.card ≤ X.card := by
    refine Finset.card_le_card_of_injOn f (fun v hv => (hf v hv).1) ?_
    intro v hv v' hv' hff
    obtain ⟨-, a, ha, hva, hxa⟩ := hf v hv
    obtain ⟨-, a', ha', hva', hxa'⟩ := hf v' hv'
    rw [hff] at hxa
    have := line_eq hW (hA a ha) (hA a' ha') (mem_piece.1 hxa).1 (mem_piece.1 hxa').1
    subst this
    exact StartsAt.unique hva hva'
  omega

theorem lem_seqpath.step_wl_avoid_b (h_pn : Paper.Statements.sec_chains_clusters.pieces_nonempty) :
    Paper.Statements.lem_seqpath.step_wl_avoid_b := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi B' hB' X hX
  have hi' := Finset.mem_Icc.1 hi
  by_contra hno
  push Not at hno
  have hex : ∀ v ∈ B', ∃ x ∈ X, ∃ b ∈ U (i + 1), EndsAt (W.piece b (s i).c.k) v ∧
      x ∈ W.piece b (s i).c.k := by
    intro v hv
    obtain ⟨b, hb, hvb⟩ := mem_clusterB.1 (hB' hv)
    obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.1 (hno b hb ⟨v, hv, hvb⟩)
    exact ⟨x, hx2, b, hb, hvb, List.mem_toFinset.1 hx1⟩
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hX)
  have : Nonempty V := ⟨v₀⟩
  choose! f hf using hex
  have hA : ∀ b ∈ U (i + 1), b ∈ W.A := fun b hb =>
    seq_Y_sub hU.1 (i := i) (by omega)
      (h_pn V D W w₀ L hW hw₀ hL s U hU i hi b (Finset.mem_union_right _ hb)).1
  have : B'.card ≤ X.card := by
    refine Finset.card_le_card_of_injOn f (fun v hv => (hf v hv).1) ?_
    intro v hv v' hv' hff
    obtain ⟨-, b, hb, hvb, hxb⟩ := hf v hv
    obtain ⟨-, b', hb', hvb', hxb'⟩ := hf v' hv'
    rw [hff] at hxb
    have := line_eq hW (hA b hb) (hA b' hb') (mem_piece.1 hxb).1 (mem_piece.1 hxb').1
    subst this
    exact EndsAt.unique hvb hvb'
  omega

theorem lem_seqpath.step_wl_crossers
    (h_ud : Paper.Statements.sec_chains_clusters.U_disjoint_ordered) :
    Paper.Statements.lem_seqpath.step_wl_crossers := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi a ha b hb
  have hi' := Finset.mem_Icc.1 hi
  have hud := h_ud V D W w₀ L hW hw₀ hL s U hU i hi
  have hsees := hud.2.2.2 a ha b hb
  have hst := seq_state hU.1 (i := i) (by omega)
  exact ⟨hsees, hst.1.2.2.2.2 a (low_sub_Y _ (hud.1 ha)) b (up_sub_Y _ (hud.2.1 hb)) hsees⟩

theorem lem_seqpath.step_wl_crossers_in_S (h_mw : Paper.Statements.sec_chains.meet_in_window) :
    Paper.Statements.lem_seqpath.step_wl_crossers_in_S := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi a ha q' hq' hm
  have hi' := Finset.mem_Icc.1 hi
  have haA : a ∈ W.A := U_sub_A hU (Finset.mem_Icc.2 ⟨hi'.1, by omega⟩) ha
  have hmw := h_mw V D W hW _ (seq_window hU.1 (i := i) (by omega)) q' hq' a haA hm
  obtain ⟨v, hvq, hva⟩ := hm
  have hm' : Meets q' (W.piece a (s i).c.k) := ⟨v, hvq, hmw.1 v hvq hva⟩
  exact ⟨hm', crosser_mem_cluster hq' (Finset.mem_union_left _ ha) hm'⟩

theorem lem_seqpath.step_wl_crosser_avoids
    (h_cr : Paper.Statements.lem_seqpath.step_wl_crossers)
    (h_if : Paper.Statements.lem_seqpath.step_interfaces) :
    Paper.Statements.lem_seqpath.step_wl_crosser_avoids := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi A' hA' X hX a ha b hb
  have hi' := Finset.mem_Icc.1 hi
  have hcr := h_cr V D W w₀ L hW hw₀ hL s U hU i hi a ha b hb
  have hm : A'.card ≤ w₀ := by
    rw [← (h_if V D W w₀ L hW hw₀ hL s U hU i hi).2.2.2.1]
    exact Finset.card_le_card hA'
  set F := (W.Q (s i).c.k).filter (fun q' => Sees q' a b) with hF
  have hFc : X.card < F.card := lt_of_lt_of_le hX (hm.trans hcr.2)
  by_contra hno
  push Not at hno
  have hex : ∀ q' ∈ F, ∃ x ∈ X, x ∈ q' := by
    intro q' hq'
    obtain ⟨hq'Q, hs⟩ := Finset.mem_filter.1 hq'
    obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.1 (hno q' hq'Q hs)
    exact ⟨x, hx2, List.mem_toFinset.1 hx1⟩
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hFc)
  have : Nonempty V := by
    obtain ⟨x, -, hx⟩ := hex x₀ hx₀
    exact ⟨x⟩
  choose! f hf using hex
  have hlink := (hW.2.2.2.1 _ (seq_window hU.1 (i := i) (by omega))).1
  have : F.card ≤ X.card := by
    refine Finset.card_le_card_of_injOn f (fun q' hq' => (hf q' hq').1) ?_
    intro q₁ hq₁ q₂ hq₂ hff
    have h1 := (hf q₁ hq₁).2
    have h2 := (hf q₂ hq₂).2
    rw [hff] at h1
    exact IsLinkage.eq_of_mem hlink (Finset.mem_filter.1 hq₁).1 (Finset.mem_filter.1 hq₂).1 h1 h2
  omega


/-- Proof of `lem:seqpath`, line 4792. The three parts of the walk are the subpaths `a[k_i][st, u]`,
`q'[u, v]` and `b[k_i][v, en]` (`sec_prelim_digraphs.subpath_wd`, Section 3.1, line 3234), joined by
the concatenation of walks (`sec_prelim_digraphs.concat_wd`, line 3237): tacit uses of the notation.
`subpath_wd` also gives that the pieces `a[k_i]` and `b[k_i]`, contiguous parts of the lines `a` and
`b`, are paths. -/
theorem lem_seqpath.step_wl_walk (h_mw : Paper.Statements.sec_chains.meet_in_window)
    (h_cs : Paper.Statements.lem_seqpath.step_wl_crossers_in_S)
    (h_sw : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (h_cw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_seqpath.step_wl_walk := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi A' hA' B' hB' X a ha ⟨va, hvaA, hva⟩ haX b hb
    ⟨vb, hvbB, hvb⟩ hbX q' hq' hsees hq'X
  have hi' := Finset.mem_Icc.1 hi
  set k := (s i).c.k with hk
  have hkw : k ∈ W.windows := seq_window hU.1 (i := i) (by omega)
  have haA : a ∈ W.A := U_sub_A hU (Finset.mem_Icc.2 ⟨hi'.1, by omega⟩) ha
  have hbA : b ∈ W.A := by
    have := U_sub_up hU (i := i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) hb
    rw [Nat.add_sub_cancel] at this
    exact seq_Y_sub hU.1 (i := i) (by omega) (up_sub_Y _ this)
  obtain ⟨u, v, hu, hv, huv⟩ := sees_iff.1 hsees
  have huq := (firstOn_eq_some hu).1
  have hua := (firstOn_eq_some hu).2
  have hvq := (firstOn_eq_some hv).1
  have hvb' := (firstOn_eq_some hv).2
  have hupa : u ∈ W.piece a k := (h_mw V D W hW k hkw q' hq' a haA ⟨u, huq, hua⟩).1 u huq hua
  have hvpb : v ∈ W.piece b k := (h_mw V D W hW k hkw q' hq' b hbA ⟨v, hvq, hvb'⟩).1 v hvq hvb'
  -- the three pieces of the walk
  set pa := W.piece a k
  set pb := W.piece b k
  have hpa_inf : pa <:+: a := piece_infix hW haA hkw
  have hpb_inf : pb <:+: b := piece_infix hW hbA hkw
  have hpa_path : IsPath (W.cluster s U i) pa := by
    have h := Paper.Lib.PrelimDigraphs.isPath_of_infix h_sw (line_isPath hW haA) hpa_inf
      (List.ne_nil_of_mem hupa)
    exact IsPath.mono (piece_mem_cluster (Finset.mem_union_left _ ha))
      ⟨IsWalk.isWalk_listGraph h.1, h.2⟩
  have hpb_path : IsPath (W.cluster s U i) pb := by
    have h := Paper.Lib.PrelimDigraphs.isPath_of_infix h_sw (line_isPath hW hbA) hpb_inf
      (List.ne_nil_of_mem hvpb)
    exact IsPath.mono (piece_mem_cluster (Finset.mem_union_right _ hb))
      ⟨IsWalk.isWalk_listGraph h.1, h.2⟩
  have hq_path : IsPath (W.cluster s U i) q' := by
    have h := crosser_isPath hW hkw hq'
    exact IsPath.mono (h_cs V D W w₀ L hW hw₀ hL s U hU i hi a ha q' hq' ⟨u, huq, hua⟩).2
      ⟨IsWalk.isWalk_listGraph h.1, h.2⟩
  have hvau : va = u ∨ Precedes pa va u := by
    by_cases h : va = u
    · exact Or.inl h
    · exact Or.inr (StartsAt.precedes hva hupa h)
  have hvvb : v = vb ∨ Precedes pb v vb := by
    by_cases h : v = vb
    · exact Or.inl h
    · exact Or.inr (EndsAt.precedes hvb hvpb h)
  obtain ⟨hW1, s1, e1, -⟩ := h_sw V _ pa va u hpa_path (StartsAt.mem hva) hvau
  obtain ⟨hW2, s2, e2, -⟩ := h_sw V _ q' u v hq_path huq (Or.inr huv)
  obtain ⟨hW3, s3, e3, -⟩ := h_sw V _ pb v vb hpb_path hvpb hvvb
  obtain ⟨hW12, s12, e12⟩ := h_cw V _ _ _ u hW1.1 hW2.1 e1 s2
  obtain ⟨hW123, s123, e123⟩ := h_cw V _ _ _ v hW12 hW3.1 (e12 v e2) s3
  refine ⟨concat (concat (subpath pa va u) (subpath q' u v)) (subpath pb v vb), ?_, ?_⟩
  · rw [isWalk_deleteVerts_iff]
    refine ⟨hW123, fun x hx hxX => ?_⟩
    rcases (mem_concat (e12 v e2) s3).1 hx with hx | hx
    · rcases (mem_concat e1 s2).1 hx with hx | hx
      · exact Finset.disjoint_left.1 haX (List.mem_toFinset.2 (mem_of_mem_subpath hx)) hxX
      · exact Finset.disjoint_left.1 hq'X (List.mem_toFinset.2 (mem_of_mem_subpath hx)) hxX
    · exact Finset.disjoint_left.1 hbX (List.mem_toFinset.2 (mem_of_mem_subpath hx)) hxX
  · exact ⟨⟨va, hvaA, s123 va (s12 va s1)⟩, ⟨vb, hvbB, e123 vb e3⟩⟩

theorem lem_seqpath.step_wl_path (h_aa : Paper.Statements.lem_seqpath.step_wl_avoid_a)
    (h_ab : Paper.Statements.lem_seqpath.step_wl_avoid_b)
    (h_ca : Paper.Statements.lem_seqpath.step_wl_crosser_avoids)
    (h_wk : Paper.Statements.lem_seqpath.step_wl_walk)
    (h_wp : Paper.Statements.obs_walk_path) : Paper.Statements.lem_seqpath.step_wl_path := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi A' hA' B' hB' hAB X hX
  obtain ⟨a, ha, hva, haX⟩ := h_aa V D W w₀ L hW hw₀ hL s U hU i hi A' hA' X hX
  obtain ⟨b, hb, hvb, hbX⟩ := h_ab V D W w₀ L hW hw₀ hL s U hU i hi B' hB' X (hAB ▸ hX)
  obtain ⟨q', hq', hsees, hq'X⟩ := h_ca V D W w₀ L hW hw₀ hL s U hU i hi A' hA' X hX a ha b hb
  obtain ⟨Wk, hWk, ⟨x, hxA, hx⟩, ⟨y, hyB, hy⟩⟩ :=
    h_wk V D W w₀ L hW hw₀ hL s U hU i hi A' hA' B' hB' X a ha hva haX b hb hvb hbX q' hq' hsees hq'X
  obtain ⟨P, hP, hPx, hPy, -, -⟩ := h_wp V _ Wk x y hWk hx hy
  exact ⟨P, hP, ⟨x, hxA, hPx⟩, ⟨y, hyB, hPy⟩⟩

theorem lem_seqpath.step_wl_separator (h_wp : Paper.Statements.lem_seqpath.step_wl_path) :
    Paper.Statements.lem_seqpath.step_wl_separator := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi A' hA' B' hB' hAB X hsep
  by_contra hlt
  obtain ⟨P, hP, hPxy⟩ := h_wp V D W w₀ L hW hw₀ hL s U hU i hi A' hA' B' hB' hAB X (not_le.1 hlt)
  exact hsep P hP hPxy

theorem lem_seqpath.step_wl_menger (h_sep : Paper.Statements.lem_seqpath.step_wl_separator)
    (h_men : Paper.Statements.prop_menger) (h_if : Paper.Statements.lem_seqpath.step_interfaces) :
    Paper.Statements.lem_seqpath.step_wl_menger := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi A' hA' B' hB' hAB
  have hif := h_if V D W w₀ L hW hw₀ hL s U hU i hi
  exact (h_men V _ A' B' A'.card (hA'.trans hif.1) (hB'.trans hif.2.1)).2
    fun Z _ hZ => h_sep V D W w₀ L hW hw₀ hL s U hU i hi A' hA' B' hB' hAB Z hZ

theorem lem_seqpath.step_wl (h_men : Paper.Statements.lem_seqpath.step_wl_menger) :
    Paper.Statements.lem_seqpath.step_wl := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi X' hX' Y' hY' hXY
  exact h_men V D W w₀ L hW hw₀ hL s U hU i hi X' hX' Y' hY' hXY


/-- Proof of `lem:seqpath`, line 4797. The gap `b[en(b[k_i]), st(b[k_{i+1}])]` is a path of the union
of the lines and the crossers from its first to its last vertex (`sec_prelim_digraphs.subpath_wd`,
Section 3.1, line 3234): tacit use of the subpath notation. -/
theorem lem_seqpath.step_gaps_linkage (h_gw : Paper.Statements.sec_chains_clusters.gap_wd)
    (h_pn : Paper.Statements.sec_chains_clusters.pieces_nonempty)
    (h_sw : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_seqpath.step_gaps_linkage := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi
  have hi' := Finset.mem_Icc.1 hi
  have hA : ∀ b ∈ U (i + 1), b ∈ W.A := fun b hb =>
    seq_Y_sub hU.1 (i := i) (by omega) (h_pn V D W w₀ L hW hw₀ hL s U hU i
      (Finset.mem_Icc.2 ⟨hi'.1, by omega⟩) b (Finset.mem_union_right _ hb)).1
  have hgap : ∀ b ∈ U (i + 1), ∃ u v, EndsAt (W.piece b (s i).c.k) u ∧
      StartsAt (W.piece b (s (i + 1)).c.k) v ∧ Precedes b u v ∧
      W.gap b (s i).c.k (s (i + 1)).c.k = subpath b u v := by
    intro b hb
    obtain ⟨u, v, hu, hv, huv⟩ := h_gw V D W w₀ L hW hw₀ hL s U hU i hi b hb
    exact ⟨u, v, hu, hv, huv, gap_eq hu hv⟩
  have hsub : ∀ b ∈ U (i + 1), ∀ x ∈ W.gap b (s i).c.k (s (i + 1)).c.k, x ∈ b := fun b _ x hx =>
    (gap_infix W b _ _).subset hx
  have hne : ∀ b ∈ U (i + 1), W.gap b (s i).c.k (s (i + 1)).c.k ≠ [] := by
    intro b hb
    obtain ⟨u, v, -, -, huv, he⟩ := hgap b hb
    rw [he]
    exact subpath_ne_nil (Precedes.mem_left huv)
      (idxOf_le_of_eq_or_precedes (line_nodup hW (hA b hb)) (Or.inr huv))
  have hinj : Set.InjOn (fun b => W.gap b (s i).c.k (s (i + 1)).c.k) (U (i + 1) : Set (List V)) := by
    intro b hb b' hb' he
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hne b hb)
    have hx' : x ∈ W.gap b' (s i).c.k (s (i + 1)).c.k := by
      have : W.gap b (s i).c.k (s (i + 1)).c.k = W.gap b' (s i).c.k (s (i + 1)).c.k := he
      rw [← this]; exact hx
    exact line_eq hW (hA b hb) (hA b' hb') (hsub b hb x hx) (hsub b' hb' x hx')
  refine ⟨⟨⟨fun Q hQ => ?_, ?_⟩, fun Q hQ => ?_⟩, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := mem_gapLinkage.1 hQ
    obtain ⟨u, v, -, -, huv, he⟩ := hgap b hb
    rw [he]
    have hbp : IsPath W.unionGraph b := isPath_linkGraph (Finset.mem_union_left _ (hA b hb))
      (line_isPath hW (hA b hb))
    exact IsPath.subpath h_sw hbp (Precedes.mem_left huv) (Or.inr huv)
  · intro Q hQ Q' hQ' hQQ'
    obtain ⟨b, hb, rfl⟩ := mem_gapLinkage.1 hQ
    obtain ⟨b', hb', rfl⟩ := mem_gapLinkage.1 hQ'
    have hbb' : b ≠ b' := fun h => hQQ' (by rw [h])
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hbb' (line_eq hW (hA b hb) (hA b' hb') (hsub b hb x (List.mem_toFinset.1 hx))
      (hsub b' hb' x (List.mem_toFinset.1 hx')))
  · obtain ⟨b, hb, rfl⟩ := mem_gapLinkage.1 hQ
    obtain ⟨u, v, hu, hv, huv, he⟩ := hgap b hb
    rw [he]
    have hnd := line_nodup hW (hA b hb)
    exact ⟨⟨u, mem_clusterB.2 ⟨b, hb, hu⟩,
        startsAt_subpath' h_sw hnd (Precedes.mem_left huv) (Or.inr huv)⟩,
      ⟨v, mem_clusterA.2 ⟨b, hb, hv⟩, endsAt_subpath' h_sw hnd (Precedes.mem_left huv) (Or.inr huv)⟩⟩
  · unfold WindowedWeb.gapLinkage
    rw [Finset.card_image_of_injOn hinj, U_card hU (Finset.mem_Icc.2 ⟨by omega, by omega⟩)]

/-- Proof of `lem:seqpath`, line 4799. The first and last vertices of the gap `b[u, v]` are `u` and
`v` (`sec_prelim_digraphs.subpath_wd`, Section 3.1, line 3234): tacit use of the subpath notation. -/
theorem lem_seqpath.step_gaps_meet_ends (h_win : Paper.Statements.lem_seqpath.step_window)
    (h_wi : Paper.Statements.sec_chains_clusters.windows_increase)
    (h_pn : Paper.Statements.sec_chains_clusters.pieces_nonempty)
    (h_gw : Paper.Statements.sec_chains_clusters.gap_wd)
    (h_sw : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_seqpath.step_gaps_meet_ends := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi Q hQ x hxQ ⟨h, hh, hxh⟩
  have hi' := Finset.mem_Icc.1 hi
  have hh' := Finset.mem_Icc.1 hh
  obtain ⟨b, hb, rfl⟩ := mem_gapLinkage.1 hQ
  have hbA : b ∈ W.A := seq_Y_sub hU.1 (i := i) (by omega) (h_pn V D W w₀ L hW hw₀ hL s U hU i
      (Finset.mem_Icc.2 ⟨hi'.1, by omega⟩) b (Finset.mem_union_right _ hb)).1
  have hnd := line_nodup hW hbA
  obtain ⟨u, v, hu, hv, huv⟩ := h_gw V D W w₀ L hW hw₀ hL s U hU i hi b hb
  rw [gap_eq hu hv] at hxQ ⊢
  have hub := Precedes.mem_left huv
  rcases (mem_subpath_iff_precedes hnd hub (Or.inr huv)).1 hxQ with rfl | rfl | ⟨h1, h2⟩
  · exact Or.inl (startsAt_subpath' h_sw hnd hub (Or.inr huv))
  · exact Or.inr (endsAt_subpath' h_sw hnd hub (Or.inr huv))
  exfalso
  have hxI := h_win V D W w₀ L hW hw₀ hL s U hU h hh hxh
  have hxp : x ∈ W.piece b (s h).c.k := mem_piece.2 ⟨Precedes.mem_right h1, hxI⟩
  have hkh := seq_window hU.1 (i := h) (by omega)
  have hki := seq_window hU.1 (i := i) (by omega)
  have hki1 := seq_window hU.1 (i := i + 1) (by omega)
  have hinc := h_wi V D W w₀ L hW hw₀ hL s hU.1
  rcases lt_trichotomy h i with hlt | rfl | hgt
  · exact Precedes.asymm hnd h1
      (piece_order hW hbA hkh hki (hinc h i hlt (by omega)) hxp (EndsAt.mem hu))
  · rcases eq_or_precedes_of_endsAt (piece_infix hW hbA hkh) hxp hu with rfl | h3
    · exact h1.1 rfl
    · exact Precedes.asymm hnd h1 h3
  · rcases Nat.lt_or_ge (i + 1) h with hgt' | hle
    · exact Precedes.asymm hnd h2
        (piece_order hW hbA hki1 hkh (hinc (i + 1) h hgt' (by omega)) (StartsAt.mem hv) hxp)
    · have hh1 : h = i + 1 := by omega
      subst hh1
      rcases eq_or_precedes_of_startsAt (piece_infix hW hbA hkh) hxp hv with rfl | h3
      · exact h2.1 rfl
      · exact Precedes.asymm hnd h2 h3

theorem lem_seqpath.step_gaps_same_line
    (h_pn : Paper.Statements.sec_chains_clusters.pieces_nonempty)
    (h_wi : Paper.Statements.sec_chains_clusters.windows_increase)
    (h_gw : Paper.Statements.sec_chains_clusters.gap_wd) :
    Paper.Statements.lem_seqpath.step_gaps_same_line := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi j hj b hb b' hb'
  have hi' := Finset.mem_Icc.1 hi
  have hj' := Finset.mem_Icc.1 hj
  have hbA : b ∈ W.A := seq_Y_sub hU.1 (i := i) (by omega) (h_pn V D W w₀ L hW hw₀ hL s U hU i
      (Finset.mem_Icc.2 ⟨hi'.1, by omega⟩) b (Finset.mem_union_right _ hb)).1
  have hb'A : b' ∈ W.A := seq_Y_sub hU.1 (i := j) (by omega) (h_pn V D W w₀ L hW hw₀ hL s U hU j
      (Finset.mem_Icc.2 ⟨hj'.1, by omega⟩) b' (Finset.mem_union_right _ hb')).1
  refine ⟨fun hne => ?_, fun heq hij => ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    exact hne (line_eq hW hbA hb'A ((gap_infix W b _ _).subset (List.mem_toFinset.1 hx))
      ((gap_infix W b' _ _).subset (List.mem_toFinset.1 hx')))
  · subst heq
    have hnd := line_nodup hW hbA
    obtain ⟨u, v, hu, hv, huv⟩ := h_gw V D W w₀ L hW hw₀ hL s U hU i hi b hb
    obtain ⟨u', v', hu', hv', huv'⟩ := h_gw V D W w₀ L hW hw₀ hL s U hU j hj b hb'
    have hvu' : Precedes b v u' :=
      piece_order hW hbA (seq_window hU.1 (i := i + 1) (by omega)) (seq_window hU.1 (i := j) (by omega))
        (h_wi V D W w₀ L hW hw₀ hL s hU.1 (i + 1) j (by omega) (by omega)) (StartsAt.mem hv)
        (EndsAt.mem hu')
    rw [gap_eq hu hv, gap_eq hu' hv', Finset.disjoint_left]
    intro x hx hx'
    have hx1 := (mem_subpath_iff_precedes hnd (Precedes.mem_left huv) (Or.inr huv)).1
      (List.mem_toFinset.1 hx)
    have hx2 := (mem_subpath_iff_precedes hnd (Precedes.mem_left huv') (Or.inr huv')).1
      (List.mem_toFinset.1 hx')
    -- x ≤ v on b, and u' ≤ x on b, while v precedes u'
    have hxv : x = v ∨ Precedes b x v := by
      rcases hx1 with rfl | rfl | ⟨-, h⟩
      · exact Or.inr huv
      · exact Or.inl rfl
      · exact Or.inr h
    have hux : u' = x ∨ Precedes b u' x := by
      rcases hx2 with rfl | rfl | ⟨h, -⟩
      · exact Or.inl rfl
      · exact Or.inr huv'
      · exact Or.inr h
    have hxu' : Precedes b x u' := by
      rcases hxv with rfl | h
      · exact hvu'
      · exact Precedes.trans hnd h hvu'
    rcases hux with rfl | h
    · exact hxu'.1 rfl
    · exact Precedes.asymm hnd hxu' h

theorem lem_seqpath.step_gaps_consecutive
    (h_ud : Paper.Statements.sec_chains_clusters.U_disjoint_ordered) :
    Paper.Statements.lem_seqpath.step_gaps_consecutive := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi1 hi2
  exact (h_ud V D W w₀ L hW hw₀ hL s U hU (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).2.2.1


/-- Proof of `lem:seqpath`, line 4803. For the third conjunct ("hence in `D`"): the lines and the
crossers are paths of `D`, and a path regarded as a subgraph is a subgraph of `D`
(`sec_prelim_digraphs.path_subgraph`, Section 3.1, line 3226): tacit use. Tacit use of
`sec_prelim_digraphs.subpath_wd`: the parts `a[k]` of the lines (subpaths, line 4516) and the gaps
(subpaths of the lines, line 4765) are subgraphs of their lines (Lib
`listGraph_isSubgraph_of_infix_path`). -/
theorem lem_seqpath.step_in_union (h_ps : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (h_sw : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_seqpath.step_in_union := by
  intro V _ D W w₀ L hW hw₀ hL s U hU
  have hlineU : ∀ a ∈ W.A, (listGraph a).IsSubgraph W.unionGraph := fun a ha =>
    listGraph_isSubgraph_linkGraph (Finset.mem_union_left _ ha)
  -- a subpath of a line (a contiguous part, possibly empty) is a subgraph of the line
  have hsubl : ∀ a ∈ W.A, ∀ Y, Y <:+: a → (listGraph Y).IsSubgraph (listGraph a) := by
    intro a ha Y hY
    by_cases hY0 : Y = []
    · subst hY0
      refine ⟨fun v hv => ?_, fun e he => ?_⟩
      · simp at hv
      · simp [mem_listGraph_arcs, listArcs] at he
    · exact Paper.Lib.PrelimDigraphs.listGraph_isSubgraph_of_infix_path h_sw (line_isPath hW ha) hY hY0
  have hcl : ∀ i ∈ Finset.Icc 1 (L - 1), (W.cluster s U i).IsSubgraph W.unionGraph := by
    intro i hi
    have hi' := Finset.mem_Icc.1 hi
    have hkw := seq_window hU.1 (i := i) (by omega)
    have hA : ∀ a ∈ U i ∪ U (i + 1), a ∈ W.A := by
      intro a ha
      rcases Finset.mem_union.1 ha with ha | ha
      · exact U_sub_A hU (Finset.mem_Icc.2 ⟨hi'.1, by omega⟩) ha
      · exact U_sub_A hU (Finset.mem_Icc.2 ⟨by omega, by omega⟩) ha
    have hpiece : ∀ a ∈ U i ∪ U (i + 1),
        (listGraph (W.piece a (s i).c.k)).IsSubgraph W.unionGraph := fun a ha =>
      IsSubgraph.trans (hsubl a (hA a ha) _ (piece_infix hW (hA a ha) hkw)) (hlineU a (hA a ha))
    have hcross : ∀ q ∈ W.Q (s i).c.k, (listGraph q).IsSubgraph W.unionGraph := fun q hq =>
      listGraph_isSubgraph_linkGraph (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, hkw, hq⟩))
    refine ⟨fun v hv => ?_, fun e he => ?_⟩
    · rcases mem_cluster_verts.1 hv with ⟨a, ha, hva⟩ | ⟨q, hq, -, hvq⟩
      · exact (hpiece a ha).1 (List.mem_toFinset.2 hva)
      · exact (hcross q hq).1 (List.mem_toFinset.2 hvq)
    · rcases mem_cluster_arcs.1 he with ⟨a, ha, hea⟩ | ⟨q, hq, -, heq⟩
      · exact (hpiece a ha).2 hea
      · exact (hcross q hq).2 heq
  refine ⟨?_, hcl, ?_⟩
  · unfold WLData.part
    refine union_isSubgraph (biUnion_isSubgraph fun i hi => hcl i hi) (biUnion_isSubgraph fun Q hQ => ?_)
    obtain ⟨i, hi, hQ⟩ := Finset.mem_biUnion.1 hQ
    have hi' := Finset.mem_Ico.1 hi
    obtain ⟨b, hb, rfl⟩ := mem_gapLinkage.1 hQ
    have hbA := U_sub_A hU (Finset.mem_Icc.2 ⟨by omega, by omega⟩) hb
    exact IsSubgraph.trans (hsubl b hbA _ (gap_infix W b _ _)) (hlineU b hbA)
  · apply linkGraph_isSubgraph h_ps
    intro Q hQ
    rcases Finset.mem_union.1 hQ with hQ | hQ
    · exact line_isPath hW hQ
    · obtain ⟨k, hk, hQk⟩ := Finset.mem_biUnion.1 hQ
      exact crosser_isPath hW hk hQk

theorem lem_seqpath.step_is_path (h_iu : Paper.Statements.lem_seqpath.step_in_union)
    (h_cd : Paper.Statements.lem_seqpath.step_clusters_disjoint)
    (h_if : Paper.Statements.lem_seqpath.step_interfaces)
    (h_wl : Paper.Statements.lem_seqpath.step_wl)
    (h_gl : Paper.Statements.lem_seqpath.step_gaps_linkage)
    (h_gme : Paper.Statements.lem_seqpath.step_gaps_meet_ends)
    (h_gsl : Paper.Statements.lem_seqpath.step_gaps_same_line)
    (h_gc : Paper.Statements.lem_seqpath.step_gaps_consecutive)
    (h_obs : Paper.Statements.obs_wl_basic.i) : Paper.Statements.lem_seqpath.step_is_path := by
  intro V _ D W w₀ L hW hw₀ hL s U hU
  have hclusters : IsWLClusters W.unionGraph (W.seqPathData s U) w₀ 1 (L - 1) := by
    refine ⟨hw₀, by omega, fun i hi1 hi2 =>
      (h_iu V D W w₀ L hW hw₀ hL s U hU).2.1 i (Finset.mem_Icc.2 ⟨hi1, hi2⟩),
      fun i j hi1 hi2 hj1 hj2 hij => h_cd V D W w₀ L hW hw₀ hL s U hU i
        (Finset.mem_Icc.2 ⟨hi1, hi2⟩) j (Finset.mem_Icc.2 ⟨hj1, hj2⟩) hij, fun i hi1 hi2 => ?_⟩
    have hif := h_if V D W w₀ L hW hw₀ hL s U hU i (Finset.mem_Icc.2 ⟨hi1, hi2⟩)
    exact ⟨hif.1, hif.2.1, hif.2.2.1, hif.2.2.2.1, hif.2.2.2.2,
      h_wl V D W w₀ L hW hw₀ hL s U hU i (Finset.mem_Icc.2 ⟨hi1, hi2⟩)⟩
  have hgapdisj : ∀ i j, 1 ≤ i → i < j → j < L - 1 →
      Disjoint (linkVerts (W.gapLinkage s U i)) (linkVerts (W.gapLinkage s U j)) := by
    intro i j hi hij hj
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨Q, hQ, hxQ⟩ := mem_linkVerts.1 hx
    obtain ⟨Q', hQ', hxQ'⟩ := mem_linkVerts.1 hx'
    obtain ⟨b, hb, rfl⟩ := mem_gapLinkage.1 hQ
    obtain ⟨b', hb', rfl⟩ := mem_gapLinkage.1 hQ'
    have hsl := h_gsl V D W w₀ L hW hw₀ hL s U hU i (Finset.mem_Icc.2 ⟨hi, by omega⟩) j
      (Finset.mem_Icc.2 ⟨by omega, by omega⟩) b hb b' hb'
    by_cases hbb : b = b'
    · rcases Nat.lt_or_ge (i + 1) j with h2 | h2
      · exact Finset.disjoint_left.1 (hsl.2 hbb (by omega)) (List.mem_toFinset.2 hxQ)
          (List.mem_toFinset.2 hxQ')
      · have hj1 : j = i + 1 := by omega
        subst hj1 hbb
        exact Finset.disjoint_left.1 (h_gc V D W w₀ L hW hw₀ hL s U hU i hi (by omega)) hb hb'
    · exact Finset.disjoint_left.1 (hsl.1 hbb) (List.mem_toFinset.2 hxQ) (List.mem_toFinset.2 hxQ')
  refine ⟨hclusters.1, hclusters.2.1, hclusters.2.2.1, hclusters.2.2.2.1, hclusters.2.2.2.2, ?_, ?_⟩
  · intro i j hi1 hi2 hj1 hj2 hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hgapdisj i j hi1 h hj2
    · exact (hgapdisj j i hj1 h hi2).symm
  · intro i hi1 hi2
    have hgl := h_gl V D W w₀ L hW hw₀ hL s U hU i (Finset.mem_Icc.2 ⟨hi1, by omega⟩)
    refine ⟨hgl.1, hgl.2, fun Q hQ => ?_⟩
    have hobs := h_obs V W.unionGraph (W.seqPathData s U) w₀ 1 (L - 1) hclusters i hi1 hi2 Q
      (IsXYLinkage.isPath hgl.1 hQ) (IsXYLinkage.isXYPath hgl.1 hQ)
    apply hobs.1.2
    intro v hvQ hv
    obtain ⟨h, hh, hvh⟩ := Finset.mem_biUnion.1 hv
    exact h_gme V D W w₀ L hW hw₀ hL s U hU i (Finset.mem_Icc.2 ⟨hi1, by omega⟩) Q hQ v hvQ ⟨h, hh, hvh⟩

theorem lem_seqpath.step_outer_interfaces
    (h_pn : Paper.Statements.sec_chains_clusters.pieces_nonempty) :
    Paper.Statements.lem_seqpath.step_outer_interfaces := by
  intro V _ D W w₀ L hW hw₀ hL s U hU
  have h1 : 1 ∈ Finset.Icc 1 (L - 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  have hL1 : L - 1 ∈ Finset.Icc 1 (L - 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  have hLL : L - 1 + 1 = L := by omega
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hpn := h_pn V D W w₀ L hW hw₀ hL s U hU 1 h1
    obtain ⟨v, hv⟩ := exists_startsAt (hpn a (Finset.mem_union_left _ ha)).2.2
    have haA := seq_Y_sub hU.1 (i := 1) (by omega) (hpn a (Finset.mem_union_left _ ha)).1
    refine ⟨v, hv, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hxa⟩
      obtain ⟨a', ha', hxa'⟩ := mem_clusterA.1 hx
      have ha'A := seq_Y_sub hU.1 (i := 1) (by omega) (hpn a' (Finset.mem_union_left _ ha')).1
      have := line_eq hW ha'A haA (mem_piece.1 (StartsAt.mem hxa')).1 hxa
      subst this
      exact StartsAt.unique hxa' hv
    · rintro rfl
      exact ⟨mem_clusterA.2 ⟨a, ha, hv⟩, (mem_piece.1 (StartsAt.mem hv)).1⟩
  · have hpn := h_pn V D W w₀ L hW hw₀ hL s U hU (L - 1) hL1
    have hb' : b ∈ U (L - 1) ∪ U (L - 1 + 1) := Finset.mem_union_right _ (by rw [hLL]; exact hb)
    obtain ⟨v, hv⟩ := exists_endsAt (hpn b hb').2.2
    have hbA := seq_Y_sub hU.1 (i := L - 1) (by omega) (hpn b hb').1
    refine ⟨v, hv, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hxb⟩
      obtain ⟨b', hb'', hxb'⟩ := mem_clusterB.1 hx
      have hb'A := seq_Y_sub hU.1 (i := L - 1) (by omega)
        (hpn b' (Finset.mem_union_right _ hb'')).1
      have := line_eq hW hb'A hbA (mem_piece.1 (EndsAt.mem hxb')).1 hxb
      subst this
      exact EndsAt.unique hxb' hv
    · rintro rfl
      exact ⟨mem_clusterB.2 ⟨b, by rw [hLL]; exact hb, hv⟩, (mem_piece.1 (EndsAt.mem hv)).1⟩

theorem lem_seqpath.step_gap_between (h_gw : Paper.Statements.sec_chains_clusters.gap_wd) :
    Paper.Statements.lem_seqpath.step_gap_between := by
  intro V _ D W w₀ L hW hw₀ hL s U hU i hi b hb u v hu hv x hx
  have hi' := Finset.mem_Icc.1 hi
  obtain ⟨u', v', hu', hv', huv⟩ := h_gw V D W w₀ L hW hw₀ hL s U hU i hi b hb
  obtain rfl := EndsAt.unique hu' hu
  obtain rfl := StartsAt.unique hv' hv
  have hbA := U_sub_A hU (Finset.mem_Icc.2 ⟨by omega, by omega⟩) hb
  have hnd := line_nodup hW hbA
  rw [gap_eq hu hv] at hx
  rcases (mem_subpath_iff_precedes hnd (Precedes.mem_left huv) (Or.inr huv)).1 hx with
    rfl | rfl | ⟨h1, h2⟩
  · exact ⟨Or.inl rfl, Or.inr huv⟩
  · exact ⟨Or.inr huv, Or.inl rfl⟩
  · exact ⟨Or.inr h1, Or.inr h2⟩


theorem lem_seqpath.step_no_before (h_win : Paper.Statements.lem_seqpath.step_window)
    (h_gb : Paper.Statements.lem_seqpath.step_gap_between)
    (h_pn : Paper.Statements.sec_chains_clusters.pieces_nonempty)
    (h_wi : Paper.Statements.sec_chains_clusters.windows_increase) :
    Paper.Statements.lem_seqpath.step_no_before := by
  intro V _ D W w₀ L hW hw₀ hL s U hU a ha u v hu hvu hv
  have h1 : 1 ∈ Finset.Icc 1 (L - 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  have haA : a ∈ W.A := seq_Y_sub hU.1 (i := 1) (by omega)
    (h_pn V D W w₀ L hW hw₀ hL s U hU 1 h1 a (Finset.mem_union_left _ ha)).1
  have hnd := line_nodup hW haA
  have hk1 := seq_window hU.1 (i := 1) (by omega)
  have hinc := h_wi V D W w₀ L hW hw₀ hL s hU.1
  have hva : v ∈ a := Precedes.mem_left hvu
  -- it suffices to show that `u = v` or `u` precedes `v`
  suffices key : u = v ∨ Precedes a u v by
    rcases key with rfl | h
    · exact hvu.1 rfl
    · exact Precedes.asymm hnd hvu h
  rcases mem_part_verts.1 hv with ⟨h, hh, hvh⟩ | ⟨h, hh, Q, hQ, hvQ⟩
  · have hh' := Finset.mem_Icc.1 hh
    have hvp : v ∈ W.piece a (s h).c.k :=
      mem_piece.2 ⟨hva, h_win V D W w₀ L hW hw₀ hL s U hU h hh hvh⟩
    rcases eq_or_lt_of_le hh'.1 with rfl | hlt
    · rcases eq_or_precedes_of_startsAt (piece_infix hW haA hk1) hvp hu with rfl | h3
      · exact Or.inl rfl
      · exact Or.inr h3
    · exact Or.inr (piece_order hW haA hk1 (seq_window hU.1 (i := h) (by omega))
        (hinc 1 h hlt (by omega)) (StartsAt.mem hu) hvp)
  · have hh' := Finset.mem_Ico.1 hh
    obtain ⟨b, hb, rfl⟩ := mem_gapLinkage.1 hQ
    have hbA : b ∈ W.A := U_sub_A hU (Finset.mem_Icc.2 ⟨by omega, by omega⟩) hb
    have hab : b = a := line_eq hW hbA haA ((gap_infix W b _ _).subset hvQ) hva
    subst hab
    have hpi := h_pn V D W w₀ L hW hw₀ hL s U hU h (Finset.mem_Icc.2 ⟨hh'.1, by omega⟩) b
      (Finset.mem_union_right _ hb)
    have hpi1 := h_pn V D W w₀ L hW hw₀ hL s U hU (h + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) b
      (Finset.mem_union_left _ hb)
    obtain ⟨uh, huh⟩ := exists_endsAt hpi.2.2
    obtain ⟨vh, hvh⟩ := exists_startsAt hpi1.2.2
    have hgb := (h_gb V D W w₀ L hW hw₀ hL s U hU h (Finset.mem_Icc.2 ⟨hh'.1, by omega⟩) b hb uh vh
      huh hvh v hvQ).1
    have huuh : u = uh ∨ Precedes b u uh := by
      rcases eq_or_lt_of_le hh'.1 with rfl | hlt
      · rcases eq_or_precedes_of_startsAt (piece_infix hW haA hk1) (EndsAt.mem huh) hu with h3 | h3
        · exact Or.inl h3.symm
        · exact Or.inr h3
      · exact Or.inr (piece_order hW haA hk1 (seq_window hU.1 (i := h) (by omega))
          (hinc 1 h hlt (by omega)) (StartsAt.mem hu) (EndsAt.mem huh))
    rcases huuh with rfl | h3
    · rcases hgb with h4 | h4
      · exact Or.inl h4.symm
      · exact Or.inr h4
    · rcases hgb with rfl | h4
      · exact Or.inr h3
      · exact Or.inr (Precedes.trans hnd h3 h4)

theorem lem_seqpath.step_no_after (h_win : Paper.Statements.lem_seqpath.step_window)
    (h_gb : Paper.Statements.lem_seqpath.step_gap_between)
    (h_pn : Paper.Statements.sec_chains_clusters.pieces_nonempty)
    (h_wi : Paper.Statements.sec_chains_clusters.windows_increase) :
    Paper.Statements.lem_seqpath.step_no_after := by
  intro V _ D W w₀ L hW hw₀ hL s U hU b hb u v hu huv hv
  have hL1 : L - 1 ∈ Finset.Icc 1 (L - 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  have hLL : L - 1 + 1 = L := by omega
  have hb' : b ∈ U (L - 1) ∪ U (L - 1 + 1) := Finset.mem_union_right _ (by rw [hLL]; exact hb)
  have hbA : b ∈ W.A := seq_Y_sub hU.1 (i := L - 1) (by omega)
    (h_pn V D W w₀ L hW hw₀ hL s U hU (L - 1) hL1 b hb').1
  have hnd := line_nodup hW hbA
  have hkL := seq_window hU.1 (i := L - 1) (by omega)
  have hinc := h_wi V D W w₀ L hW hw₀ hL s hU.1
  have hvb : v ∈ b := Precedes.mem_right huv
  -- it suffices to show that `v = u` or `v` precedes `u`
  suffices key : v = u ∨ Precedes b v u by
    rcases key with rfl | h
    · exact huv.1 rfl
    · exact Precedes.asymm hnd huv h
  rcases mem_part_verts.1 hv with ⟨h, hh, hvh⟩ | ⟨h, hh, Q, hQ, hvQ⟩
  · have hh' := Finset.mem_Icc.1 hh
    have hvp : v ∈ W.piece b (s h).c.k :=
      mem_piece.2 ⟨hvb, h_win V D W w₀ L hW hw₀ hL s U hU h hh hvh⟩
    rcases eq_or_lt_of_le hh'.2 with heq | hlt
    · rw [heq] at hvp
      exact eq_or_precedes_of_endsAt (piece_infix hW hbA hkL) hvp hu
    · exact Or.inr (piece_order hW hbA (seq_window hU.1 (i := h) (by omega)) hkL
        (hinc h (L - 1) hlt (by omega)) hvp (EndsAt.mem hu))
  · have hh' := Finset.mem_Ico.1 hh
    obtain ⟨b', hb'', rfl⟩ := mem_gapLinkage.1 hQ
    have hb'A : b' ∈ W.A := U_sub_A hU (Finset.mem_Icc.2 ⟨by omega, by omega⟩) hb''
    have hbb : b' = b := line_eq hW hb'A hbA ((gap_infix W b' _ _).subset hvQ) hvb
    subst hbb
    have hpi := h_pn V D W w₀ L hW hw₀ hL s U hU h (Finset.mem_Icc.2 ⟨hh'.1, by omega⟩) b'
      (Finset.mem_union_right _ hb'')
    have hpi1 := h_pn V D W w₀ L hW hw₀ hL s U hU (h + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) b'
      (Finset.mem_union_left _ hb'')
    obtain ⟨uh, huh⟩ := exists_endsAt hpi.2.2
    obtain ⟨vh, hvh⟩ := exists_startsAt hpi1.2.2
    have hgb := (h_gb V D W w₀ L hW hw₀ hL s U hU h (Finset.mem_Icc.2 ⟨hh'.1, by omega⟩) b' hb'' uh vh
      huh hvh v hvQ).2
    have hvhu : vh = u ∨ Precedes b' vh u := by
      rcases eq_or_lt_of_le (show h + 1 ≤ L - 1 by omega) with heq | hlt
      · rw [heq] at hvh
        exact eq_or_precedes_of_endsAt (piece_infix hW hbA hkL) (StartsAt.mem hvh) hu
      · exact Or.inr (piece_order hW hbA (seq_window hU.1 (i := h + 1) (by omega)) hkL
          (hinc (h + 1) (L - 1) hlt (by omega)) (StartsAt.mem hvh) (EndsAt.mem hu))
    rcases hgb with rfl | h4
    · exact hvhu
    · rcases hvhu with rfl | h3
      · exact Or.inr h4
      · exact Or.inr (Precedes.trans hnd h4 h3)

theorem lem_seqpath (h_ip : Paper.Statements.lem_seqpath.step_is_path)
    (h_iu : Paper.Statements.lem_seqpath.step_in_union)
    (h_win : Paper.Statements.lem_seqpath.step_window)
    (h_oi : Paper.Statements.lem_seqpath.step_outer_interfaces)
    (h_nb : Paper.Statements.lem_seqpath.step_no_before)
    (h_na : Paper.Statements.lem_seqpath.step_no_after)
    (h_iii : Paper.Statements.obs_wl_basic.iii) : Paper.Statements.lem_seqpath := by
  intro V _ D W w₀ L hW hw₀ hL s U hU
  have hp := h_ip V D W w₀ L hW hw₀ hL s U hU
  have hiu := h_iu V D W w₀ L hW hw₀ hL s U hU
  have hoi := h_oi V D W w₀ L hW hw₀ hL s U hU
  exact ⟨hp, (h_iii V D W.unionGraph (W.seqPathData s U) w₀ 1 (L - 1) hiu.2.2).1 hp,
    h_win V D W w₀ L hW hw₀ hL s U hU, hoi.1, hoi.2, h_nb V D W w₀ L hW hw₀ hL s U hU,
    h_na V D W w₀ L hW hw₀ hL s U hU⟩

end Paper.Proofs
