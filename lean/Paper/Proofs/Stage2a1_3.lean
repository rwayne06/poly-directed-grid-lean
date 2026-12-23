import Paper.Statements.Stage2a
import Paper.Statements.PrelimWL
import Paper.Statements.PrelimDigraphs
import Paper.Lib.Stage2a1

/-!
# Proofs of Section 12, first half (part 3)

`lem:normalize` (lines 6681-6712) and the steps of its proof.
-/

open Paper.Defs

/-- `lem:normalize`: the path `(𝓢',𝓟') = normData p` constructed in the proof has the required
properties (`lem_normalize.arcs_ok`). -/
theorem Paper.Proofs.lem_normalize (h : Paper.Statements.lem_normalize.arcs_ok) :
    Paper.Statements.lem_normalize := by
  intro V _ D p ŵ len hp
  exact ⟨normData p, h V D p ŵ len hp⟩

/-- Line 6693: every joining path has a second vertex, since its ends lie in distinct clusters. -/
theorem Paper.Proofs.lem_normalize.alpha_exists : Paper.Statements.lem_normalize.alpha_exists := by
  intro V _ D p ŵ len hp i hi Q hQ
  have hL := (hp.2.2.2.2.2.2 i (Nat.zero_le _) hi).1
  have hQp := hL.1.1 Q hQ
  obtain ⟨⟨x, hx, hsx⟩, ⟨y, hy, hey⟩⟩ := hL.2 Q hQ
  rcases Q with _ | ⟨a, _ | ⟨b, R⟩⟩
  · exact absurd rfl (Paper.Lib.IsPath.ne_nil hQp)
  · simp only [StartsAt, List.head?_cons, Option.some.injEq] at hsx
    simp only [EndsAt, List.getLast?_singleton, Option.some.injEq] at hey
    subst hsx hey
    have := Paper.Lib.Stage2a1.cluster_unique hp (Nat.zero_le _) hi.le (Nat.zero_le _) hi
      ((hp.2.2.2.2.1 i (Nat.zero_le _) hi.le).2.1 hx)
      ((hp.2.2.2.2.1 (i + 1) (Nat.zero_le _) hi).1 hy)
    omega
  · simp

/-- Lines 6698-6700: the digraphs `G_i` are pairwise disjoint (disjoint clusters, disjoint linkages,
and every joining path meets the clusters only in its ends, by `obs:wl-basic`(i)). -/
theorem Paper.Proofs.lem_normalize.G_disjoint (hmeet : Paper.Statements.obs_wl_basic.i_particular) :
    Paper.Statements.lem_normalize.G_disjoint := by
  intro V _ D p ŵ len hp i j hi hj hij
  have hM := hmeet V D p ŵ 0 len hp
  unfold VDisjoint
  rw [Finset.disjoint_left]
  intro v hvi hvj
  rw [Paper.Lib.Stage2a1.mem_normG_verts] at hvi hvj
  rcases hvi with hvi | ⟨hi0, Q, hQ, hvQ⟩ <;> rcases hvj with hvj | ⟨hj0, Q', hQ', hvQ'⟩
  · exact hij (Paper.Lib.Stage2a1.cluster_unique hp (Nat.zero_le _) hi (Nat.zero_le _) hj hvi hvj)
  · have := (Paper.Lib.Stage2a1.tail_meet_cluster hp (k := j - 1) (by omega) hQ'
      (hM (j - 1) (Nat.zero_le _) (by omega) Q' hQ') hvQ' hi hvi).2
    omega
  · have := (Paper.Lib.Stage2a1.tail_meet_cluster hp (k := i - 1) (by omega) hQ
      (hM (i - 1) (Nat.zero_le _) (by omega) Q hQ) hvQ hj hvj).2
    omega
  · have hd := hp.2.2.2.2.2.1 (i - 1) (j - 1) (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)
      (by omega)
    exact Finset.disjoint_left.1 hd (Paper.Lib.mem_linkVerts_of_mem hQ (List.mem_of_mem_tail hvQ))
      (Paper.Lib.mem_linkVerts_of_mem hQ' (List.mem_of_mem_tail hvQ'))

/-- Line 6701: `|A'_i| = ŵ`, since `A'₀ = A(S₀)` and the paths of `𝓟_{i-1}` are disjoint (and have a
second vertex). Tacit uses: the tails `Q[α_Q, en(Q)]` are paths (`sec_prelim_digraphs.subpath_wd`), so
the disjoint tails form a linkage, whose starts are as many as its paths
(`sec_prelim_digraphs.linkage_card`, "the paths of each `𝓟_{i-1}` are disjoint"). -/
theorem Paper.Proofs.lem_normalize.A_card (halpha : Paper.Statements.lem_normalize.alpha_exists)
    (hcard : Paper.Statements.sec_prelim_digraphs.linkage_card)
    (hsub : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_normalize.A_card := by
  intro V _ D p ŵ len hp i hi
  unfold normA
  split_ifs with hi0
  · subst hi0
    exact (hp.2.2.2.2.1 0 le_rfl (Nat.zero_le _)).2.2.2.1
  · have hk : i - 1 < len := by omega
    have hPk := hp.2.2.2.2.2.2 (i - 1) (Nat.zero_le _) hk
    obtain ⟨hTL, hinj⟩ := Paper.Lib.Stage2a1.tails_isLinkage hsub hPk.1.1
      (fun Q hQ => halpha V D p ŵ len hp (i - 1) hk Q hQ)
    rw [Paper.Lib.IsLinkage.card_starts hcard hTL, Finset.card_image_of_injOn hinj, hPk.2.1]

/-- Line 6702: `A'_i` is disjoint from `B(S_i)`, since each vertex of `A'_i` is an inner vertex of a path
of `𝓟_{i-1}` (which avoids the clusters, by `obs:wl-basic`(i)) or a vertex of `A(S_i)`. -/
theorem Paper.Proofs.lem_normalize.A_disj_B (hmeet : Paper.Statements.obs_wl_basic.i_particular) :
    Paper.Statements.lem_normalize.A_disj_B := by
  intro V _ D p ŵ len hp i hi
  unfold normA
  split_ifs with hi0
  · subst hi0
    exact (hp.2.2.2.2.1 0 le_rfl (Nat.zero_le _)).2.2.1
  · rw [Finset.disjoint_left]
    intro a ha haB
    obtain ⟨T, hT, hTa⟩ := Paper.Lib.mem_starts.1 ha
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hT
    have hk : i - 1 < len := by omega
    have hS := hp.2.2.2.2.1 i (Nat.zero_le _) hi
    obtain ⟨hend, -⟩ := Paper.Lib.Stage2a1.tail_meet_cluster hp hk hQ
      (hmeet V D p ŵ 0 len hp (i - 1) (Nat.zero_le _) hk Q hQ) (Paper.Lib.StartsAt.mem hTa) hi
      (hS.2.1 haB)
    have haA : a ∈ p.A (i - 1 + 1) :=
      Paper.Lib.IsXYPath.endsAt_mem ((hp.2.2.2.2.2.2 (i - 1) (Nat.zero_le _) hk).1.2 Q hQ) hend
    rw [Nat.sub_add_cancel (by omega)] at haA
    exact Finset.disjoint_left.1 hS.2.2.1 haA haB

/-- Lines 6703-6704: `A'_i` is well-linked to `B(S_i)` in `G_i`: for `i = 0` by assumption, otherwise by
prepending the tails of the paths of `𝓟_{i-1}` to the linkages in `S_i`. The prepending is the
concatenation of `obs:concat` (tacit); `st` and `en` of the linkage in `S_i` are given by
`obs:full-linkage`; the tails meet `S_i` only in their last vertices by `obs:wl-basic`(i). Tacit uses:
the tails `Q[α_Q, en(Q)]` are paths ending at `en(Q)` (`sec_prelim_digraphs.subpath_wd`), and the
linkage of tails has as many starts and ends as paths (`sec_prelim_digraphs.linkage_card`). -/
theorem Paper.Proofs.lem_normalize.A_wl_G (hmeet : Paper.Statements.obs_wl_basic.i_particular)
    (hfull : Paper.Statements.obs_full_linkage) (hconcat : Paper.Statements.obs_concat)
    (hcard : Paper.Statements.sec_prelim_digraphs.linkage_card)
    (hsub : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_normalize.A_wl_G := by
  classical
  intro V _ D p ŵ len hp i hi
  by_cases hi0 : i = 0
  · subst hi0
    unfold normG normA
    simp only [↓reduceIte]
    exact (hp.2.2.2.2.1 0 le_rfl (Nat.zero_le _)).2.2.2.2.2
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hk : k < len := by omega
  have hA' : normA p (k + 1) = starts ((p.P k).image List.tail) := by
    unfold normA; simp
  rw [hA']
  intro X' hX' Y' hY' hc
  have hPk := hp.2.2.2.2.2.2 k (Nat.zero_le _) hk
  have hMk := hmeet V D p ŵ 0 len hp k (Nat.zero_le _) hk
  have hSk1 := hp.2.2.2.2.1 (k + 1) (Nat.zero_le _) hi
  -- the tails that start in `X'`
  set L1 : Finset (List V) := ((p.P k).image List.tail).filter (fun T => ∃ a ∈ X', StartsAt T a)
    with hL1def
  have hL1mem : ∀ T ∈ L1, ∃ Q ∈ p.P k, T = Q.tail ∧ T ≠ [] := by
    intro T hT
    obtain ⟨hT1, a, -, hTa⟩ := Finset.mem_filter.1 hT
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hT1
    exact ⟨Q, hQ, rfl, Paper.Lib.StartsAt.ne_nil hTa⟩
  have hL1D : IsLinkage D L1 :=
    Paper.Lib.IsLinkage.subset (Paper.Lib.Stage2a1.tails_ne_nil_isLinkage hsub hPk.1.1) (fun T hT => by
      obtain ⟨Q, hQ, rfl, hne⟩ := hL1mem T hT
      exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨Q, hQ, rfl⟩, hne⟩)
  have hL1G : IsLinkage (normG p (k + 1)) L1 := by
    refine Paper.Lib.IsLinkage.mono (Paper.Lib.Stage2a1.tails_isSubgraph_normG p
      (Nat.succ_ne_zero k)) ⟨fun T hT => ?_, hL1D.2⟩
    obtain ⟨Q, hQ, rfl, -⟩ := hL1mem T hT
    exact Paper.Lib.isPath_linkGraph (Finset.mem_image.2 ⟨Q, hQ, rfl⟩) (hL1D.1 _ hT)
  have hL1st : starts L1 = X' := by
    ext x
    rw [Paper.Lib.mem_starts]
    constructor
    · rintro ⟨T, hT, hTx⟩
      obtain ⟨-, a, ha, hTa⟩ := Finset.mem_filter.1 hT
      rwa [Paper.Lib.StartsAt.unique hTx hTa]
    · intro hx
      obtain ⟨T, hT, hTx⟩ := Paper.Lib.mem_starts.1 (hX' hx)
      exact ⟨T, Finset.mem_filter.2 ⟨hT, x, hx, hTx⟩, hTx⟩
  have hlen2 : ∀ Q ∈ p.P k, Q.tail ≠ [] → 2 ≤ Q.length := by
    intro Q _ hne
    rcases Q with _ | ⟨a, _ | ⟨b, R⟩⟩
    · exact absurd rfl hne
    · exact absurd rfl hne
    · simp
  have hL1en : ends L1 ⊆ p.A (k + 1) := by
    intro y hy
    obtain ⟨T, hT, hTy⟩ := Paper.Lib.mem_ends.1 hy
    obtain ⟨Q, hQ, rfl, hne⟩ := hL1mem T hT
    have hQy := ((Paper.Lib.Stage2a1.tail_facts hsub (hlen2 Q hQ hne) (hPk.1.1.1 Q hQ).2).2.2 y).1 hTy
    exact Paper.Lib.IsXYPath.endsAt_mem (hPk.1.2 Q hQ) hQy
  have hL1c : L1.card = X'.card := by rw [← hL1st, Paper.Lib.IsLinkage.card_starts hcard hL1D]
  -- the linkage in `S_{k+1}`
  have hZc : (ends L1).card = Y'.card := by rw [Paper.Lib.IsLinkage.card_ends hcard hL1D, hL1c, hc]
  obtain ⟨L2, hL2, hL2c⟩ := hSk1.2.2.2.2.2 (ends L1) hL1en Y' hY' hZc
  obtain ⟨hL2st, hL2en⟩ := hfull V (p.S (k + 1)) (ends L1) Y' (ends L1).card L2 rfl hZc.symm hL2 hL2c
  have hL2G : IsLinkage (normG p (k + 1)) L2 :=
    Paper.Lib.IsLinkage.mono (Paper.Lib.Stage2a1.cluster_isSubgraph_normG p (k + 1)) hL2.1
  have hmeet12 : linkVerts L1 ∩ linkVerts L2 = ends L1 := by
    ext v
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨hv1, hv2⟩
      obtain ⟨T, hT, hvT⟩ := Paper.Lib.mem_linkVerts.1 hv1
      obtain ⟨R, hR, hvR⟩ := Paper.Lib.mem_linkVerts.1 hv2
      have hvS : v ∈ (p.S (k + 1)).verts := Paper.Lib.IsPath.mem_verts (hL2.1.1 R hR) hvR
      obtain ⟨Q, hQ, rfl, hne⟩ := hL1mem T hT
      obtain ⟨hQv, -⟩ := Paper.Lib.Stage2a1.tail_meet_cluster hp hk hQ (hMk Q hQ) hvT hi hvS
      exact Paper.Lib.mem_ends_of_endsAt hT
        (((Paper.Lib.Stage2a1.tail_facts hsub (hlen2 Q hQ hne) (hPk.1.1.1 Q hQ).2).2.2 v).2 hQv)
    · intro hv
      refine ⟨Paper.Lib.ends_subset_linkVerts hv, ?_⟩
      rw [← hL2st] at hv
      exact Paper.Lib.starts_subset_linkVerts hv
  -- the concatenation (`obs:concat` with `r = 2`)
  let L : ℕ → Finset (List V) := fun c => if c = 1 then L1 else L2
  have hLa : L 1 = L1 := by simp [L]
  have hLb : L 2 = L2 := by simp [L]
  have hcc : IsConcatenable (normG p (k + 1)) L 2 := by
    refine ⟨by norm_num, fun c hc1 hc2 => ?_, fun c hc1 hc2 => ?_, fun c c' hc1 hc2 hc1' hc2' h => ?_⟩
    · obtain rfl | rfl : c = 1 ∨ c = 2 := by omega
      · exact ⟨hLa ▸ hL1G, rfl⟩
      · rw [hLb, hLa]
        exact ⟨hL2G, by rw [hL2c, Paper.Lib.IsLinkage.card_ends hcard hL1D]⟩
    · obtain rfl : c = 1 := by omega
      rw [hLa, show (1 + 1 : ℕ) = 2 from rfl, hLb, hL2st]
      exact ⟨rfl, hmeet12⟩
    · omega
  let K : Finset (List V) :=
    ((L1 ×ˢ L2).filter (fun pr => pr.1.getLast? = pr.2.head? ∧ pr.1 ≠ [])).image
      (fun pr => concat pr.1 pr.2)
  have hK : ∀ P, P ∈ K ↔ ∃ q, IsPieceSeq L 2 q ∧ P = concatPieces q 2 := by
    intro P
    simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨A, B⟩, ⟨⟨hA, hB⟩, hlast, hne⟩, rfl⟩
      obtain ⟨v, hv⟩ := Paper.Lib.exists_endsAt hne
      refine ⟨fun c => if c = 1 then A else B, ⟨by simpa [L] using hA, fun c hc1 hc2 => ?_⟩, ?_⟩
      · obtain rfl : c = 1 := by omega
        refine ⟨by simpa [L] using hB, v, by simpa using hv, ?_⟩
        show B.head? = some v
        rw [← hlast]
        exact hv
      · simp [concatPieces]
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      obtain ⟨hq2', v, hv1, hv2⟩ := hq2 1 le_rfl (by norm_num)
      refine ⟨(q 1, q 2), ⟨⟨by simpa [L] using hq1, by simpa [L] using hq2'⟩, ?_,
        Paper.Lib.EndsAt.ne_nil hv1⟩, ?_⟩
      · show (q 1).getLast? = (q 2).head?
        rw [hv1]
        exact hv2.symm
      · simp [concatPieces]
  obtain ⟨hKlink, hKcard, hKst, hKen, -⟩ := hconcat V (normG p (k + 1)) L 2 K hcc hK
  refine ⟨K, Paper.Lib.isXYLinkage_iff_starts_ends.2 ⟨hKlink, ?_, ?_⟩, ?_⟩
  · rw [hKst, hLa, hL1st]
  · rw [hKen, hLb, hL2en]
  · rw [hKcard, hLa, hL1c]

/-- Lines 6706-6707: `S'_i` contains both interfaces, since the width is positive (`A'_i` and `B(S_i)` are
non-empty, and every vertex of one is joined to a vertex of the other by a path of `G_i`). -/
theorem Paper.Proofs.lem_normalize.S_contains_interfaces
    (hwl : Paper.Statements.lem_normalize.A_wl_G) (hcard : Paper.Statements.lem_normalize.A_card) :
    Paper.Statements.lem_normalize.S_contains_interfaces := by
  intro V _ D p ŵ len hp i hi
  have hw := hp.1
  have hBc : (p.B i).card = ŵ := (hp.2.2.2.2.1 i (Nat.zero_le _) hi).2.2.2.2.1
  have hAc := hcard V D p ŵ len hp i hi
  have key : ∀ a ∈ normA p i, ∀ b ∈ p.B i, a ∈ (normS p i).verts ∧ b ∈ (normS p i).verts := by
    intro a ha b hb
    obtain ⟨R, hR, hRc⟩ := hwl V D p ŵ len hp i hi {a} (by simpa using ha) {b} (by simpa using hb)
      (by simp)
    obtain ⟨Q, hQ⟩ : ∃ Q, R = {Q} := Finset.card_eq_one.1 (by simpa using hRc)
    have hQR : Q ∈ R := by simp [hQ]
    have hQp := hR.1.1 Q hQR
    obtain ⟨⟨a', ha', hsa⟩, ⟨b', hb', heb⟩⟩ := hR.2 Q hQR
    rw [Finset.mem_singleton] at ha' hb'
    subst ha' hb'
    have hXY : IsXYPath (normA p i) (p.B i) Q := ⟨⟨a', ha, hsa⟩, ⟨b', hb, heb⟩⟩
    exact ⟨Paper.Lib.Stage2a1.mem_unionXYPaths_verts.2
        ⟨Paper.Lib.IsPath.mem_verts hQp (Paper.Lib.StartsAt.mem hsa), Q, hQp, hXY,
          Paper.Lib.StartsAt.mem hsa⟩,
      Paper.Lib.Stage2a1.mem_unionXYPaths_verts.2
        ⟨Paper.Lib.IsPath.mem_verts hQp (Paper.Lib.EndsAt.mem heb), Q, hQp, hXY,
          Paper.Lib.EndsAt.mem heb⟩⟩
  obtain ⟨b0, hb0⟩ : (p.B i).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a0, ha0⟩ : (normA p i).Nonempty := Finset.card_pos.1 (by omega)
  exact ⟨fun a ha => (key a ha b0 hb0).1, fun b hb => (key a0 ha0 b hb).2⟩

/-- Line 6708: `S'_i` contains every linkage of `G_i` from a subset of `A'_i` to a subset of `B(S_i)`, so
`A'_i` is still well-linked to `B(S_i)` in `S'_i`. -/
theorem Paper.Proofs.lem_normalize.S_wl (hwl : Paper.Statements.lem_normalize.A_wl_G) :
    Paper.Statements.lem_normalize.S_wl := by
  intro V _ D p ŵ len hp i hi X' hX' Y' hY' hc
  obtain ⟨R, hR, hRc⟩ := hwl V D p ŵ len hp i hi X' hX' Y' hY' hc
  exact ⟨R, ⟨⟨fun Q hQ => Paper.Lib.Stage2a1.isPath_unionXYPaths (hR.1.1 Q hQ)
    (Paper.Lib.IsXYPath.mono hX' hY' (hR.2 Q hQ)), hR.1.2⟩, hR.2⟩, hRc⟩

/-- Line 6709: by construction, every vertex of `S'_i` lies on an `A'_i`-`B(S_i)`-path in `S'_i`, so the
new path is strict. -/
theorem Paper.Proofs.lem_normalize.strict : Paper.Statements.lem_normalize.strict := by
  intro V _ D p ŵ len _ i _ _ v hv
  obtain ⟨-, Q, hQ, hXY, hvQ⟩ := Paper.Lib.Stage2a1.mem_unionXYPaths_verts.1 hv
  exact ⟨Q, Paper.Lib.Stage2a1.isPath_unionXYPaths hQ hXY, hXY, hvQ⟩

/-- Lines 6710-6711: the retained first arcs are pairwise disjoint and meet the new clusters only in their
prescribed ends; hence `(𝓢',𝓟')` is a path of well-linked sets in normal form with the stated
properties. Tacit uses: the tails `Q[α_Q, en(Q)]` and the retained first arcs `Q[st(Q), α_Q]` of the
joining paths are paths, and subgraphs of `Q` (`sec_prelim_digraphs.subpath_wd`); `G_i ⊆ D`, since the
tails of the joining paths are paths, hence subgraphs, of `D` (`sec_prelim_digraphs.path_subgraph`). -/
theorem Paper.Proofs.lem_normalize.arcs_ok
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (hsub : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (halpha : Paper.Statements.lem_normalize.alpha_exists)
    (hGd : Paper.Statements.lem_normalize.G_disjoint)
    (hAc : Paper.Statements.lem_normalize.A_card)
    (hAB : Paper.Statements.lem_normalize.A_disj_B)
    (hSi : Paper.Statements.lem_normalize.S_contains_interfaces)
    (hSwl : Paper.Statements.lem_normalize.S_wl)
    (hstr : Paper.Statements.lem_normalize.strict) :
    Paper.Statements.lem_normalize.arcs_ok := by
  intro V _ D p ŵ len hp
  have hlen : ∀ i, i < len → ∀ Q ∈ p.P i, 2 ≤ Q.length :=
    fun i hi Q hQ => halpha V D p ŵ len hp i hi Q hQ
  have hshape : ∀ i, i < len → ∀ Q ∈ p.P i, ∃ a b R, Q = a :: b :: R := by
    intro i hi Q hQ
    have := hlen i hi Q hQ
    rcases Q with _ | ⟨a, _ | ⟨b, R⟩⟩
    · simp at this
    · simp at this
    · exact ⟨a, b, R, rfl⟩
  have hSG : ∀ i, (normS p i).IsSubgraph (normG p i) :=
    fun i => Paper.Lib.Stage2a1.unionXYPaths_isSubgraph _ _ _
  have hGD : ∀ i, i ≤ len → (normG p i).IsSubgraph D := by
    intro i hi
    unfold normG
    split_ifs with hi0
    · subst hi0
      exact hp.2.2.1 0 le_rfl hi
    · refine Paper.Lib.union_isSubgraph (hp.2.2.1 i (Nat.zero_le _) hi)
        (Paper.Lib.linkGraph_isSubgraph hps fun T hT => ?_)
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hT
      have hk : i - 1 < len := by omega
      have := (Paper.Lib.Stage2a1.isPath_drop_subpath hsub
        ((hp.2.2.2.2.2.2 (i - 1) (Nat.zero_le _) hk).1.1.1 Q hQ) (n := 1)
        (by have := hlen (i - 1) hk Q hQ; omega)).1
      simpa using this
  have hGpart : ∀ i, i ≤ len → (normG p i).IsSubgraph (p.part 0 len) := by
    intro i hi
    unfold normG
    split_ifs with hi0
    · subst hi0
      exact Paper.Lib.Stage2a1.cluster_isSubgraph_part le_rfl hi
    · refine Paper.Lib.union_isSubgraph (Paper.Lib.Stage2a1.cluster_isSubgraph_part (Nat.zero_le _) hi)
        (Paper.Lib.biUnion_isSubgraph fun T hT => ?_)
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hT
      have hk : i - 1 < len := by omega
      have hQp := (hp.2.2.2.2.2.2 (i - 1) (Nat.zero_le _) hk).1.1.1 Q hQ
      have htl := (Paper.Lib.Stage2a1.isPath_drop_subpath hsub hQp (n := 1)
        (by have := hlen (i - 1) hk Q hQ; omega)).2
      rw [List.drop_one] at htl
      exact Paper.Lib.IsSubgraph.trans htl
        (Paper.Lib.Stage2a1.joining_isSubgraph_part (Nat.zero_le _) (by omega) hQ)
  -- the head and the second vertex of a joining path lie in `G_i` and `G_{i+1}`
  have hfirstG : ∀ i, i < len → ∀ Q ∈ p.P i, ∀ x ∈ Q.take 2,
      x ∈ (normG p i).verts ∨ x ∈ (normG p (i + 1)).verts := by
    intro i hi Q hQ x hx
    obtain ⟨a, b, R, rfl⟩ := hshape i hi Q hQ
    simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · left
      obtain ⟨⟨a', ha', hsa⟩, -⟩ := (hp.2.2.2.2.2.2 i (Nat.zero_le _) hi).1.2 _ hQ
      simp only [StartsAt, List.head?_cons, Option.some.injEq] at hsa
      subst hsa
      exact (Paper.Lib.Stage2a1.cluster_isSubgraph_normG p i).1
        ((hp.2.2.2.2.1 i (Nat.zero_le _) hi.le).2.1 ha')
    · right
      rw [Paper.Lib.Stage2a1.mem_normG_verts]
      exact Or.inr ⟨Nat.succ_ne_zero i, _, by simpa using hQ, by simp⟩
  have hnormA : ∀ i, normA p (i + 1) = starts ((p.P i).image List.tail) := by
    intro i; unfold normA; simp
  refine ⟨⟨hp.1, Nat.zero_le _, fun i _ hi => Paper.Lib.IsSubgraph.trans (hSG i) (hGD i hi),
    fun i j _ hi _ hj hij => Paper.Lib.VDisjoint.mono (hGd V D p ŵ len hp i j hi hj hij) (hSG i) (hSG j),
    fun i _ hi => ⟨(hSi V D p ŵ len hp i hi).1, (hSi V D p ŵ len hp i hi).2, hAB V D p ŵ len hp i hi,
      hAc V D p ŵ len hp i hi, (hp.2.2.2.2.1 i (Nat.zero_le _) hi).2.2.2.2.1,
      hSwl V D p ŵ len hp i hi⟩,
    fun i j _ hi _ hj hij => ?_, fun i _ hi => ?_⟩, ⟨hstr V D p ŵ len hp, fun i _ hi Q hQ => ?_⟩,
    by simp [normData, normA], rfl, ?_⟩
  · -- the retained first arcs of distinct linkages are disjoint
    have hd := hp.2.2.2.2.2.1 i j (Nat.zero_le _) hi (Nat.zero_le _) hj hij
    refine Finset.disjoint_of_subset_left (fun x hx => ?_) (Finset.disjoint_of_subset_right
      (fun x hx => ?_) hd)
    · obtain ⟨Q', hQ', hx⟩ := Paper.Lib.mem_linkVerts.1 hx
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
      exact Paper.Lib.mem_linkVerts_of_mem hQ (List.mem_of_mem_take hx)
    · obtain ⟨Q', hQ', hx⟩ := Paper.Lib.mem_linkVerts.1 hx
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
      exact Paper.Lib.mem_linkVerts_of_mem hQ (List.mem_of_mem_take hx)
  · -- the linkages `𝓟'_i`
    have hPi := hp.2.2.2.2.2.2 i (Nat.zero_le _) hi
    have hinj : Set.InjOn (List.take 2) (p.P i : Set (List V)) := by
      intro Q hQ Q' hQ' he
      obtain ⟨a, b, R, rfl⟩ := hshape i hi Q hQ
      obtain ⟨a', b', R', rfl⟩ := hshape i hi Q' hQ'
      simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl⟩ := he
      exact Paper.Lib.IsLinkage.eq_of_mem hPi.1.1 hQ hQ' List.mem_cons_self List.mem_cons_self
    refine ⟨⟨⟨fun Q' hQ' => ?_, fun Q₁ hQ₁ Q₂ hQ₂ hne => ?_⟩, fun Q' hQ' => ?_⟩,
      by show ((p.P i).image (List.take 2)).card = ŵ
         rw [Finset.card_image_of_injOn hinj, hPi.2.1], fun Q' hQ' => ?_⟩
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
      exact (Paper.Lib.Stage2a1.isPath_take_subpath hsub (hPi.1.1.1 Q hQ) (by norm_num)).1
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ₁)
      obtain ⟨Q₀, hQ₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ₂)
      have hQQ : Q ≠ Q₀ := fun h => hne (h ▸ rfl)
      have hd := Paper.Lib.IsLinkage.disjoint hPi.1.1 hQ hQ₀ hQQ
      exact Finset.disjoint_of_subset_left (fun x hx => List.mem_toFinset.2
        (List.mem_of_mem_take (List.mem_toFinset.1 hx)))
        (Finset.disjoint_of_subset_right (fun x hx => List.mem_toFinset.2
          (List.mem_of_mem_take (List.mem_toFinset.1 hx))) hd)
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
      obtain ⟨a, b, R, rfl⟩ := hshape i hi Q hQ
      obtain ⟨⟨a', ha', hsa⟩, -⟩ := hPi.1.2 _ hQ
      simp only [StartsAt, List.head?_cons, Option.some.injEq] at hsa
      refine ⟨⟨a', ha', by simp [StartsAt, hsa]⟩, ⟨b, ?_, by simp [EndsAt]⟩⟩
      show b ∈ normA p (i + 1)
      rw [hnormA]
      exact Paper.Lib.mem_starts_of_startsAt (Finset.mem_image.2 ⟨_, hQ, rfl⟩) (by simp [StartsAt])
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
      have hinner : innerVerts (Q.take 2) = ∅ := by
        obtain ⟨a, b, R, rfl⟩ := hshape i hi Q hQ
        rfl
      refine ⟨by simp [InternallyDisjoint, hinner], by simp [InternallyDisjoint, hinner],
        fun h _ hh hhi hhi1 => ?_⟩
      rw [Finset.disjoint_left]
      intro x hx hxS
      have hxG := (hSG h).1 hxS
      rcases hfirstG i hi Q hQ x (List.mem_toFinset.1 hx) with hxi | hxi
      · exact Finset.disjoint_left.1 (hGd V D p ŵ len hp h i hh hi.le hhi) hxG hxi
      · exact Finset.disjoint_left.1 (hGd V D p ŵ len hp h (i + 1) hh hi hhi1) hxG hxi
  · -- single arcs
    obtain ⟨Q₀, hQ₀, rfl⟩ := Finset.mem_image.1 hQ
    have := hlen i hi Q₀ hQ₀
    simp only [List.length_take]
    omega
  · -- `D(𝓢',𝓟') ⊆ D(𝓢,𝓟)`
    refine Paper.Lib.union_isSubgraph (Paper.Lib.biUnion_isSubgraph fun i hi => ?_)
      (Paper.Lib.biUnion_isSubgraph fun Q' hQ' => ?_)
    · obtain ⟨-, hi2⟩ := Finset.mem_Icc.1 hi
      exact Paper.Lib.IsSubgraph.trans (hSG i) (hGpart i hi2)
    · obtain ⟨k, hk, hQ'⟩ := Finset.mem_biUnion.1 hQ'
      obtain ⟨-, hk2⟩ := Finset.mem_Ico.1 hk
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
      exact Paper.Lib.IsSubgraph.trans
        (Paper.Lib.Stage2a1.isPath_take_subpath hsub
          ((hp.2.2.2.2.2.2 k (Nat.zero_le _) hk2).1.1.1 Q hQ) (by norm_num)).2
        (Paper.Lib.Stage2a1.joining_isSubgraph_part (Nat.zero_le _) hk2 hQ)
