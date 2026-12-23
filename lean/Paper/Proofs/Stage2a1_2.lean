import Paper.Statements.Stage2a
import Paper.Statements.PrelimWL
import Paper.Statements.PrelimDigraphs
import Paper.Lib.Stage2a1

/-!
# Proofs of Section 12, first half (part 2)

The base path in normal form (`sec:stage2-base`, lines 6626-6675): the index `f`, the joining arcs,
the monotonicity of `f`, parts, `fig:stage2-normal`, and the replacement of the base path by the path in
normal form (lines 6714-6719).
-/

open Paper.Defs

/-- Lines 6626-6627: every vertex of `D₀` lies in exactly one cluster (the clusters are disjoint and the
joining paths are single arcs), so `f` is well defined. -/
theorem Paper.Proofs.sec_stage2_base.f_well_defined :
    Paper.Statements.sec_stage2_base.f_well_defined := by
  intro V _ D p ŵ len hp hnf v hv
  -- `v` lies in a cluster: a vertex of a joining path `[x, y]` lies in `S_k` or in `S_{k+1}`
  obtain ⟨k, hk, hvk⟩ : ∃ k, k ≤ len ∧ v ∈ (p.S k).verts := by
    rcases Paper.Lib.Stage2a1.mem_part_verts.1 hv with ⟨k, -, hk, hvk⟩ | ⟨k, -, hk, Q, hQ, hvQ⟩
    · exact ⟨k, hk, hvk⟩
    · obtain ⟨x, y, rfl, hx, hy, -⟩ := Paper.Lib.Stage2a1.joining_pair hp (Nat.zero_le _) hk hQ
        (hnf.2 k (Nat.zero_le _) hk Q hQ)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvQ
      rcases hvQ with rfl | rfl
      · exact ⟨k, hk.le, (hp.2.2.2.2.1 k (Nat.zero_le _) hk.le).2.1 hx⟩
      · exact ⟨k + 1, hk, (hp.2.2.2.2.1 (k + 1) (Nat.zero_le _) hk).1 hy⟩
  have huniq : ∀ j, j ≤ len → v ∈ (p.S j).verts → j = k := fun j hj hvj =>
    Paper.Lib.Stage2a1.cluster_unique hp (Nat.zero_le _) hj (Nat.zero_le _) hk hvj hvk
  refine ⟨⟨k, ⟨hk, hvk⟩, fun j hj => huniq j hj.1 hj.2⟩, fun i hi hvi => ?_⟩
  rw [Paper.Lib.Stage2a1.nfIndex_eq hk hvk huniq]
  exact (huniq i hi hvi).symm

/-- Line 6630: each vertex of `B(S_i)` starts exactly one arc of `𝓟_i`, and each vertex of `A(S_{i+1})`
ends exactly one, by `obs:full-linkage`. -/
theorem Paper.Proofs.sec_stage2_base.joining_arcs (hfull : Paper.Statements.obs_full_linkage) :
    Paper.Statements.sec_stage2_base.joining_arcs := by
  intro V _ D p ŵ len hp hnf i hi
  have hPi := hp.2.2.2.2.2.2 i (Nat.zero_le _) hi
  have hB : (p.B i).card = ŵ := (hp.2.2.2.2.1 i (Nat.zero_le _) hi.le).2.2.2.2.1
  have hA : (p.A (i + 1)).card = ŵ := (hp.2.2.2.2.1 (i + 1) (Nat.zero_le _) hi).2.2.2.1
  obtain ⟨hst, hen⟩ := hfull V D (p.B i) (p.A (i + 1)) ŵ (p.P i) hB hA hPi.1 hPi.2.1
  have hlen : ∀ Q ∈ p.P i, Q.length = 2 := fun Q hQ => hnf.2 i (Nat.zero_le _) hi Q hQ
  refine ⟨by rw [hPi.2.1, hB], by rw [hB, hA], ?_, ?_⟩
  · intro u hu
    rw [← hst] at hu
    obtain ⟨Q, hQ, hQu⟩ := Paper.Lib.mem_starts.1 hu
    obtain ⟨x, y, rfl, -, -, -⟩ := Paper.Lib.Stage2a1.joining_pair hp (Nat.zero_le _) hi hQ (hlen Q hQ)
    simp only [StartsAt, List.head?_cons, Option.some.injEq] at hQu
    subst hQu
    refine ⟨y, hQ, fun y' hy' => ?_⟩
    have := Paper.Lib.IsLinkage.eq_of_mem hPi.1.1 hy' hQ List.mem_cons_self List.mem_cons_self
    simpa using this
  · intro v hv
    rw [← hen] at hv
    obtain ⟨Q, hQ, hQv⟩ := Paper.Lib.mem_ends.1 hv
    obtain ⟨x, y, rfl, -, -, -⟩ := Paper.Lib.Stage2a1.joining_pair hp (Nat.zero_le _) hi hQ (hlen Q hQ)
    simp only [EndsAt, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hQv
    subst hQv
    refine ⟨x, hQ, fun x' hx' => ?_⟩
    have := Paper.Lib.IsLinkage.eq_of_mem (x := y) hPi.1.1 hx' hQ (by simp) (by simp)
    simpa using this

/-- Lines 6631-6638: every arc of `D₀` lies in a cluster (same index) or in a joining linkage (index
increased by one). -/
theorem Paper.Proofs.sec_stage2_base.arc_index (hfwd : Paper.Statements.sec_stage2_base.f_well_defined) :
    Paper.Statements.sec_stage2_base.arc_index := by
  intro V _ D p ŵ len hp hnf u v huv
  have hf := hfwd V D p ŵ len hp hnf
  have huD := ((p.part 0 len).arcs_sub _ huv).1
  have hvD := ((p.part 0 len).arcs_sub _ huv).2
  rcases Paper.Lib.Stage2a1.mem_part_arcs.1 huv with ⟨k, -, hk, he⟩ | ⟨k, -, hk, Q, hQ, he⟩
  · left
    rw [(hf u huD).2 k hk ((p.S k).arcs_sub _ he).1, (hf v hvD).2 k hk ((p.S k).arcs_sub _ he).2]
  · obtain ⟨x, y, rfl, hx, hy, -⟩ := Paper.Lib.Stage2a1.joining_pair hp (Nat.zero_le _) hk hQ
      (hnf.2 k (Nat.zero_le _) hk Q hQ)
    have he' := (Paper.Lib.mem_listGraph_arcs.1 he).1
    simp only [listArcs, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    right
    have hu : nfIndex p len u = k :=
      (hf u huD).2 k hk.le ((hp.2.2.2.2.1 k (Nat.zero_le _) hk.le).2.1 hx)
    have hv : nfIndex p len v = k + 1 :=
      (hf v hvD).2 (k + 1) hk ((hp.2.2.2.2.1 (k + 1) (Nat.zero_le _) hk).1 hy)
    rw [hu, hv]
    exact ⟨rfl, hQ, hx, hy⟩

/-- `eq:stage2-monotone` (lines 6639-6642): along every path of `D₀`, `f` is non-decreasing and increases
by at most one at each arc (by the arc description and `sec_prelim_digraphs.monotone_on_arcs`). -/
theorem Paper.Proofs.eq_stage2_monotone (harc : Paper.Statements.sec_stage2_base.arc_index)
    (hmono : Paper.Statements.sec_prelim_digraphs.monotone_on_arcs) :
    Paper.Statements.eq_stage2_monotone := by
  intro V _ D p ŵ len hp hnf Q hQ
  have hstep : ∀ e ∈ listArcs Q,
      nfIndex p len e.1 ≤ nfIndex p len e.2 ∧ nfIndex p len e.2 ≤ nfIndex p len e.1 + 1 := by
    intro e he
    rcases harc V D p ŵ len hp hnf e.1 e.2 (Paper.Lib.IsPath.mem_arcs hQ he) with h | ⟨h, -⟩ <;>
      omega
  exact ⟨(hmono V (p.part 0 len) Q ℕ (nfIndex p len) hQ).1 (fun e he => (hstep e he).1),
    fun e he => (hstep e he).2⟩

/-- Line 6643: `f(V(Q))` is an interval, by `eq:stage2-monotone`. -/
theorem Paper.Proofs.sec_stage2_base.image_interval (hmon : Paper.Statements.eq_stage2_monotone) :
    Paper.Statements.sec_stage2_base.image_interval := by
  intro V _ D p ŵ len hp hnf Q hQ
  obtain ⟨hnd, hinc⟩ := hmon V D p ŵ len hp hnf Q hQ
  obtain ⟨x, L, rfl⟩ := List.exists_cons_of_ne_nil (Paper.Lib.IsPath.ne_nil hQ)
  have hstep : ∀ e ∈ listArcs (x :: L),
      nfIndex p len e.1 ≤ nfIndex p len e.2 ∧ nfIndex p len e.2 ≤ nfIndex p len e.1 + 1 := by
    intro e he
    refine ⟨hnd e.1 e.2 ?_, hinc e he⟩
    obtain ⟨s, t, hst⟩ := Paper.Lib.mem_listArcs_iff_infix.1 (show (e.1, e.2) ∈ _ from he)
    refine ⟨fun h => ?_, s.length, s.length + 1, Nat.lt_succ_self _, ?_, ?_⟩
    · have hnd' := hQ.2
      rw [← hst] at hnd'
      simp [h, List.nodup_append, List.nodup_cons] at hnd'
    · rw [← hst]; simp
    · rw [← hst]; simp
  -- the image of a list along which the index increases by `0` or `1` at each step is an interval
  have key : ∀ (L : List V) (x : V),
      (∀ e ∈ listArcs (x :: L), nfIndex p len e.1 ≤ nfIndex p len e.2 ∧
        nfIndex p len e.2 ≤ nfIndex p len e.1 + 1) →
      ∃ j, nfIndex p len x ≤ j ∧ (x :: L).toFinset.image (nfIndex p len) =
        Finset.Icc (nfIndex p len x) j := by
    intro L
    induction L with
    | nil => intro x _; exact ⟨nfIndex p len x, le_rfl, by simp⟩
    | cons y L ih =>
      intro x h
      have hl : listArcs (x :: y :: L) = (x, y) :: listArcs (y :: L) := rfl
      rw [hl] at h
      obtain ⟨j, hj, hIm⟩ := ih y (fun e he => h e (List.mem_cons_of_mem _ he))
      have hxy := h (x, y) List.mem_cons_self
      refine ⟨j, by simp only at hxy; omega, ?_⟩
      rw [List.toFinset_cons, Finset.image_insert, hIm]
      ext n
      simp only [Finset.mem_insert, Finset.mem_Icc]
      simp only at hxy
      omega
  obtain ⟨j, hj, h⟩ := key L x hstep
  exact ⟨_, j, hj, h⟩

/-- Line 6644: `V(D₀[I]) = ⋃_{i ∈ I} V(S_i)` (every joining path is a single arc). -/
theorem Paper.Proofs.sec_stage2_base.part_vertices :
    Paper.Statements.sec_stage2_base.part_vertices := by
  intro V _ D p ŵ len hp hnf i j hij hj
  ext v
  rw [Finset.mem_biUnion]
  constructor
  · intro hv
    -- a vertex of a joining path `[x, y]` of `𝓟_k`, `i ≤ k < j`, lies in `S_k` or in `S_{k+1}`
    rcases Paper.Lib.Stage2a1.mem_part_verts.1 hv with ⟨k, h1, h2, hvk⟩ | ⟨k, h1, h2, Q, hQ, hvQ⟩
    · exact ⟨k, Finset.mem_Icc.2 ⟨h1, h2⟩, hvk⟩
    · obtain ⟨x, y, rfl, hx, hy, -⟩ := Paper.Lib.Stage2a1.joining_pair hp (Nat.zero_le _)
        (by omega) hQ (hnf.2 k (Nat.zero_le _) (by omega) Q hQ)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvQ
      rcases hvQ with rfl | rfl
      · exact ⟨k, Finset.mem_Icc.2 ⟨h1, by omega⟩,
          (hp.2.2.2.2.1 k (Nat.zero_le _) (by omega)).2.1 hx⟩
      · exact ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩,
          (hp.2.2.2.2.1 (k + 1) (Nat.zero_le _) (by omega)).1 hy⟩
  · rintro ⟨k, hk, hvk⟩
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
    exact (Paper.Lib.Stage2a1.cluster_isSubgraph_part h1 h2).1 hvk

/-- Line 6644: parts with disjoint index intervals are disjoint (by the vertex description and the
disjointness of the clusters). -/
theorem Paper.Proofs.sec_stage2_base.part_disjoint
    (hpv : Paper.Statements.sec_stage2_base.part_vertices) :
    Paper.Statements.sec_stage2_base.part_disjoint := by
  intro V _ D p ŵ len hp hnf i j i' j' hij hj hij' hj' hdisj
  unfold VDisjoint
  rw [hpv V D p ŵ len hp hnf i j hij hj, hpv V D p ŵ len hp hnf i' j' hij' hj',
    Finset.disjoint_biUnion_left]
  intro k hk
  rw [Finset.disjoint_biUnion_right]
  intro k' hk'
  have hne : k ≠ k' := fun h => Finset.disjoint_left.1 hdisj hk (h ▸ hk')
  exact hp.2.2.2.1 k k' (Nat.zero_le _) ((Finset.mem_Icc.1 hk).2.trans hj) (Nat.zero_le _)
    ((Finset.mem_Icc.1 hk').2.trans hj') hne

/-- Line 6645: every part is again the union of a path of well-linked sets in normal form, by
`obs:wl-basic`(ii). -/
theorem Paper.Proofs.sec_stage2_base.part_normal_form (hii : Paper.Statements.obs_wl_basic.ii) :
    Paper.Statements.sec_stage2_base.part_normal_form := by
  intro V _ D p ŵ len hp hnf i j hij hj
  exact ⟨hii V D p ŵ 0 len hp i j (Nat.zero_le i) hij hj,
    fun k _ hk2 => hnf.1 k (Nat.zero_le _) (hk2.trans hj),
    fun k _ hk2 => hnf.2 k (Nat.zero_le _) (lt_of_lt_of_le hk2 hj)⟩

/-- `fig:stage2-normal`, caption: only the arcs of the linkages increase the index, and vertices of
`S₀`, `S₂`, `S₄` form a spaced set. -/
theorem Paper.Proofs.fig_stage2_normal.caption
    (harc : Paper.Statements.sec_stage2_base.arc_index)
    (hfwd : Paper.Statements.sec_stage2_base.f_well_defined) :
    Paper.Statements.fig_stage2_normal.caption := by
  intro V _ D p ŵ hp hnf
  have hf := hfwd V D p ŵ 4 hp hnf
  refine ⟨fun u v huv hne => ?_, fun x y z hx hy hz => ?_⟩
  · rcases harc V D p ŵ 4 hp hnf u v huv with h | ⟨h1, h2, -, -⟩
    · exact absurd h.symm hne
    · have hvD := ((p.part 0 4).arcs_sub _ huv).2
      obtain ⟨⟨k, ⟨hk, hvk⟩, -⟩, hidx⟩ := hf v hvD
      have := hidx k hk hvk
      exact ⟨nfIndex p 4 u, by omega, h2⟩
  · have hmem : ∀ k, k ≤ 4 → ∀ a ∈ (p.S k).verts, a ∈ (p.part 0 4).verts ∧ nfIndex p 4 a = k :=
      fun k hk a ha => ⟨(Paper.Lib.Stage2a1.cluster_isSubgraph_part (Nat.zero_le _) hk).1 ha,
        (hf a ((Paper.Lib.Stage2a1.cluster_isSubgraph_part (Nat.zero_le _) hk).1 ha)).2 k hk ha⟩
    obtain ⟨hx1, hx2⟩ := hmem 0 (by norm_num) x hx
    obtain ⟨hy1, hy2⟩ := hmem 2 (by norm_num) y hy
    obtain ⟨hz1, hz2⟩ := hmem 4 le_rfl z hz
    refine ⟨?_, ?_⟩
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hab
        | (simp only [hx2, hy2, hz2]; norm_num)

/-- Lines 6714-6716: every setting extends to one with a normalized base path, by `lem:normalize`. -/
theorem Paper.Proofs.sec_stage2_base.normalize_base (hnorm : Paper.Statements.lem_normalize) :
    Paper.Statements.sec_stage2_base.normalize_base := by
  intro V _ σ
  obtain ⟨p', h1, h2, h3, h4, h5⟩ := hnorm V σ.D σ.base σ.w' σ.ℓ' σ.hbase
  exact ⟨⟨σ, p', h1, h2, h3, h4, h5⟩, rfl⟩

/-- Lines 6717-6718: `𝓡₀` is still a `B(S_ℓ')`-`A(S₀)`-linkage of order `r`, and `D(𝓡₀ ∪ D₀) ⊆ D̄`. -/
theorem Paper.Proofs.sec_stage2_base.normalized_base_path :
    Paper.Statements.sec_stage2_base.normalized_base_path := by
  intro V _ τ
  refine ⟨?_, rfl, ?_⟩
  · rw [τ.hnf_A, τ.hnf_B]
    exact Paper.Lib.IsXYLinkage.subset τ.hK τ.hR0
  · exact Paper.Lib.union_isSubgraph (Paper.Lib.isSubgraph_union_left _ _)
      (Paper.Lib.IsSubgraph.trans τ.hnf_sub (Paper.Lib.isSubgraph_union_right _ _))
