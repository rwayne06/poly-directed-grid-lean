import Paper.Statements.PrelimDigraphs
import Paper.Lib.PrelimDigraphs

/-!
# Proofs of the claims of Section 3.1 (`sec:prelim-digraphs`)

One theorem `Paper.Proofs.X` for each claim `Paper.Statements.X` of the subsection, except
`obs_walk_path` and `prop_menger`, which are in `Paper.Proofs.PrelimDigraphs_2`. The hypotheses of each theorem are the claims that the paper's
argument for it uses.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib.PrelimDigraphs

/-! ### Subgraphs, intersections, paths and cycles -/

/-- Line 3217: `F₁ ∩ F₂` is a subgraph, since an arc of both has its ends in both. -/
theorem sec_prelim_digraphs.inter_is_subgraph :
    Paper.Statements.sec_prelim_digraphs.inter_is_subgraph := by
  intro V _ D F₁ F₂ h₁ _
  refine ⟨⟨fun v hv => h₁.1 (Finset.mem_inter.1 hv).1, fun e he => h₁.2 (Finset.mem_inter.1 he).1⟩,
    fun e he => ?_⟩
  obtain ⟨he1, he2⟩ := Finset.mem_inter.1 he
  exact ⟨Finset.mem_inter.2 ⟨(F₁.arcs_sub e he1).1, (F₂.arcs_sub e he2).1⟩,
    Finset.mem_inter.2 ⟨(F₁.arcs_sub e he1).2, (F₂.arcs_sub e he2).2⟩⟩

/-- Line 3218: `F₁` and `F₂` meet if and only if `F₁ ∩ F₂` has a vertex. -/
theorem sec_prelim_digraphs.meet_iff_inter :
    Paper.Statements.sec_prelim_digraphs.meet_iff_inter := by
  intro V _ D F₁ F₂ _ _
  exact ⟨fun ⟨v, h1, h2⟩ => ⟨v, Finset.mem_inter.2 ⟨h1, h2⟩⟩,
    fun ⟨v, hv⟩ => ⟨v, (Finset.mem_inter.1 hv).1, (Finset.mem_inter.1 hv).2⟩⟩

/-- Line 3225: a single vertex is a path. -/
theorem sec_prelim_digraphs.trivial_path : Paper.Statements.sec_prelim_digraphs.trivial_path := by
  intro V _ D v hv
  exact ⟨⟨List.cons_ne_nil v [], fun w hw => (List.mem_singleton.1 hw) ▸ hv,
    List.isChain_singleton _⟩, List.nodup_singleton v⟩

/-- Line 3226: a path, regarded as the subgraph formed by its vertices and arcs, is a subgraph: its
vertices are vertices of `D`, and its arcs `v_{i-1}v_i` are arcs of `D` (definition of a walk). -/
theorem sec_prelim_digraphs.path_subgraph : Paper.Statements.sec_prelim_digraphs.path_subgraph := by
  intro V _ D Q hQ
  exact Paper.Lib.listGraph_isSubgraph_iff.2
    ⟨fun _ hv => Paper.Lib.IsPath.mem_verts hQ hv, fun _ he _ => Paper.Lib.IsPath.mem_arcs hQ he⟩

/-- Line 3227: a cycle is a subgraph: its vertices are vertices of `D`, its arcs `v₁v₂, …, v_{n-1}vₙ`
are arcs of `D` (it is a path), and so is the closing arc `vₙv₁` (definition of a cycle). -/
theorem sec_prelim_digraphs.cycle_subgraph : Paper.Statements.sec_prelim_digraphs.cycle_subgraph := by
  intro V _ D C hC
  refine ⟨by rw [Paper.Lib.cycleGraph_verts]; exact Paper.Lib.IsWalk.toFinset_subset hC.2.1.1,
    fun e he => ?_⟩
  rcases (Paper.Lib.IsCycle.mem_cycleGraph_arcs hC).1 he with he | ⟨h1, h2⟩
  · exact Paper.Lib.IsWalk.mem_arcs hC.2.1.1 he
  · obtain ⟨-, -, a, b, ha, hb, hab⟩ := hC
    rw [ha] at h1; rw [hb] at h2
    cases h1; cases h2; exact hab

/-! ### Reversal -/

/-- Line 3252: `F^rev ⊆ D^rev`: the reversed arcs of `F` are reversed arcs of `D`. -/
theorem sec_prelim_digraphs.rev_subgraph : Paper.Statements.sec_prelim_digraphs.rev_subgraph := by
  intro V _ D F hF
  exact ⟨hF.1, Finset.image_subset_image hF.2⟩

/-- Line 3253: `Q^rev` is a walk of `D^rev`: its vertices are those of `Q`, and its consecutive
pairs are the reversed arcs of `Q`. -/
theorem sec_prelim_digraphs.rev_walk : Paper.Statements.sec_prelim_digraphs.rev_walk := by
  intro V _ D Q hQ
  show IsWalk D.rev Q.reverse
  refine ⟨by simp [Paper.Lib.IsWalk.ne_nil hQ],
    fun v hv => (Paper.Lib.IsWalk.mem_verts hQ (List.mem_reverse.1 hv) : v ∈ D.verts), ?_⟩
  rw [List.isChain_reverse]
  exact (Paper.Lib.IsWalk.isChain hQ).imp fun a b hab => by simpa using hab

/-- Line 3254: `Q^rev` is a path from `en(Q)` to `st(Q)` with the same vertices and the same inner
vertices (a path of `D^rev` by line 3253). -/
theorem sec_prelim_digraphs.rev_path (h_rev_walk : Paper.Statements.sec_prelim_digraphs.rev_walk) :
    Paper.Statements.sec_prelim_digraphs.rev_path := by
  intro V _ D Q hQ
  refine ⟨⟨h_rev_walk V D Q hQ.1, List.nodup_reverse.2 hQ.2⟩, fun x => ?_, fun y => ?_, ?_, ?_⟩
  · exact Paper.Lib.startsAt_reverse
  · exact Paper.Lib.endsAt_reverse
  · exact List.toFinset_reverse
  · unfold innerVerts walkRev
    rw [List.drop_one, List.drop_one, List.tail_reverse, List.dropLast_reverse, List.toFinset_reverse,
      List.tail_dropLast]

/-! ### Cycles -/

/-- Line 3228: a cycle `v₁ ⋯ vₙ` has exactly `n` arcs (the pairs of consecutive entries of the
closed-up list, which are distinct since their tails are). -/
theorem sec_prelim_digraphs.cycle_length : Paper.Statements.sec_prelim_digraphs.cycle_length := by
  intro V _ D C hC
  obtain ⟨b, -, hb⟩ := IsCycle.take_one hC
  rw [IsCycle.cycleGraph_arcs hC, List.toFinset_card_of_nodup (IsCycle.nodup_listArcs hC),
    Paper.Lib.length_listArcs, hb]
  simp

/-- Line 3236: every vertex of a cycle `Z` has out-degree `1` in `Z`. -/
theorem sec_prelim_digraphs.cycle_outdeg : Paper.Statements.sec_prelim_digraphs.cycle_outdeg := by
  intro V _ D Z hZ v hv
  unfold Digraph.outDeg
  rw [IsCycle.cycleGraph_arcs hZ]
  have hfst := IsCycle.map_fst_listArcs hZ
  apply le_antisymm
  · rw [Finset.card_le_one]
    intro e he e' he'
    rw [Finset.mem_filter, List.mem_toFinset] at he he'
    exact List.inj_on_of_nodup_map (by rw [hfst]; exact hZ.2.1.2) he.1 he'.1 (he.2.trans he'.2.symm)
  · rw [Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero, ← ne_eq, ← Finset.nonempty_iff_ne_empty]
    rw [← hfst, List.mem_map] at hv
    obtain ⟨e, he, rfl⟩ := hv
    exact ⟨e, Finset.mem_filter.2 ⟨List.mem_toFinset.2 he, rfl⟩⟩

/-- Lines 3235-3236: `Z[u,v]` is a path of `Z` from `u` to `v`, trivial if `u = v`, and it is the
only path in `Z` from `u` to `v`, "since every vertex of `Z` has out-degree `1` in `Z`": along any
path of `Z` from `u`, each vertex is followed by the unique out-neighbour of the previous one. -/
theorem sec_prelim_digraphs.cycle_segment
    (h_cycle_outdeg : Paper.Statements.sec_prelim_digraphs.cycle_outdeg) :
    Paper.Statements.sec_prelim_digraphs.cycle_segment := by
  intro V _ D Z hZ u hu v hv
  have hn := hZ.1
  have hnd : Z.Nodup := hZ.2.1.2
  -- every vertex of `Z` has out-degree `1` in `Z`, so an arc of `Z` is determined by its tail
  have hsucc : ∀ w a b, (w, a) ∈ (cycleGraph Z).arcs → (w, b) ∈ (cycleGraph Z).arcs → a = b := by
    intro w a b ha hb
    have hw : w ∈ Z := by
      have := ((cycleGraph Z).arcs_sub _ ha).1
      rwa [Paper.Lib.cycleGraph_verts, List.mem_toFinset] at this
    have h1 := h_cycle_outdeg V D Z hZ w hw
    unfold Digraph.outDeg at h1
    have := Finset.card_le_one.1 h1.le (w, a) (Finset.mem_filter.2 ⟨ha, rfl⟩) (w, b)
      (Finset.mem_filter.2 ⟨hb, rfl⟩)
    exact (Prod.mk.inj this).2
  set k := Z.idxOf u with hk_def
  have hk : k < Z.length := List.idxOf_lt_length_of_mem hu
  set Z' := Z.rotate k with hZ'_def
  have hZ'len : Z'.length = Z.length := List.length_rotate _ _
  have hZ'nd : Z'.Nodup := List.nodup_rotate.2 hnd
  -- `Z'` starts at `u` and follows the arcs of `Z`
  have hZ'walk : IsWalk (cycleGraph Z) Z' := by
    refine ⟨?_, fun w hw => ?_, ?_⟩
    · intro h
      have := List.length_rotate Z k
      rw [← hZ'_def, h] at this; simp at this; omega
    · rw [Paper.Lib.cycleGraph_verts, List.mem_toFinset]
      exact List.mem_rotate.1 hw
    · rw [List.isChain_iff_getElem]
      intro j hj
      simp only [hZ'_def, List.length_rotate] at hj
      simp only [hZ'_def]
      rw [List.getElem_rotate, List.getElem_rotate]
      have hmod : (j + 1 + k) % Z.length = ((j + k) % Z.length + 1) % Z.length := by
        rw [show j + 1 + k = (j + k) + 1 by omega, Nat.add_mod (j + k) 1,
          Nat.add_mod ((j + k) % Z.length) 1, Nat.mod_mod]
      simp only [hmod]
      exact IsCycle.getElem_succ_mem_arcs hZ _ (Nat.mod_lt _ (by omega))
  have hZ'0 : Z'[0]'(by omega) = u := by
    have h0 := List.getElem_rotate Z k 0 (by rw [List.length_rotate]; omega)
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hk] at h0
    rw [h0]
    exact List.getElem_idxOf hk
  have hvZ' : v ∈ Z' := List.mem_rotate.2 hv
  set m := Z'.idxOf v with hm_def
  have hm : m < Z'.length := List.idxOf_lt_length_of_mem hvZ'
  have hseg : cycleSeg Z u v = Z'.take (m + 1) := rfl
  have hstart : StartsAt Z' u := by
    rw [Paper.Lib.startsAt_iff_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), hZ'0]
  rw [hseg]
  refine ⟨⟨Paper.Lib.IsWalk.take hZ'walk (by omega), hZ'nd.sublist (List.take_sublist _ _)⟩,
    (Paper.Lib.startsAt_take (by omega)).2 hstart, ?_, ?_, ?_⟩
  · rw [Paper.Lib.endsAt_take (by omega) (by omega), Nat.add_sub_cancel]
    exact List.getElem?_idxOf hvZ'
  · rintro rfl
    have hm0 : m = 0 := by
      rw [hm_def, ← hZ'0]; exact List.Nodup.idxOf_getElem hZ'nd 0 (by omega)
    rw [hm0, Paper.Lib.StartsAt.eq_cons hstart]
    rfl
  · intro P hP hPu hPv
    have hPlen : P.length ≤ Z.length := by
      have := Paper.Lib.IsPath.length_le hP
      rwa [Paper.Lib.cycleGraph_verts, List.toFinset_card_of_nodup hnd] at this
    have hPne := Paper.Lib.IsPath.ne_nil hP
    have hPpos : 0 < P.length := List.length_pos_iff.2 hPne
    -- the vertices of `P` follow those of `Z'`
    have hidx : ∀ j (hj : j < P.length), P[j] = Z'[j]'(by omega) := by
      intro j
      induction j with
      | zero =>
        intro hj
        rw [hZ'0]
        rw [Paper.Lib.startsAt_iff_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hj] at hPu
        exact Option.some_injective _ hPu
      | succ j ih =>
        intro hj
        have h1 := Paper.Lib.IsPath.mem_arcs hP (getElem_pair_mem_listArcs (l := P) j hj)
        have h2 := Paper.Lib.IsWalk.mem_arcs hZ'walk
          (getElem_pair_mem_listArcs (l := Z') j (by omega))
        rw [ih (by omega)] at h1
        exact hsucc _ _ _ h1 h2
    have hPeq : P = Z'.take P.length := by
      apply List.ext_getElem
      · simp only [List.length_take]; omega
      · intro j h1 h2
        rw [List.getElem_take]
        exact hidx j h1
    have hlast : Z'[P.length - 1]'(by omega) = v := by
      rw [← hidx _ (by omega)]
      rw [Paper.Lib.endsAt_iff_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega)] at hPv
      exact Option.some_injective _ hPv
    have hmP : m = P.length - 1 := by
      rw [hm_def, ← hlast]; exact List.Nodup.idxOf_getElem hZ'nd _ _
    rw [hmP, Nat.sub_add_cancel hPpos]
    exact hPeq

/-! ### Subpaths and concatenation of walks -/

/-- Line 3234: `Q[u,v]` is a path from `u` to `v` whose vertices and arcs are vertices and arcs of
`Q`. -/
theorem sec_prelim_digraphs.subpath_wd : Paper.Statements.sec_prelim_digraphs.subpath_wd := by
  intro V _ D Q u v hQ hu h
  have hle := Paper.Lib.idxOf_le_of_eq_or_precedes hQ.2 h
  have hv : v ∈ Q := by rcases h with rfl | h; exacts [hu, Paper.Lib.Precedes.mem_right h]
  refine ⟨⟨Paper.Lib.IsWalk.infix hQ.1 (Paper.Lib.subpath_infix Q u v) (Paper.Lib.subpath_ne_nil hu hle),
    (Paper.Lib.subpath_infix Q u v).nodup hQ.2⟩, ?_, ?_,
    Paper.Lib.listGraph_isSubgraph_of_infix (Paper.Lib.subpath_infix Q u v)⟩
  · rw [Paper.Lib.startsAt_iff_head?, List.head?_eq_getElem?]
    exact Paper.Lib.getElem?_zero_subpath hu hle
  · rw [Paper.Lib.endsAt_iff_getLast?, List.getLast?_eq_getElem?, Paper.Lib.length_subpath hv hle,
      Paper.Lib.getElem?_subpath, ite_eq_left (by omega),
      show Q.idxOf u + (Q.idxOf v + 1 - Q.idxOf u - 1) = Q.idxOf v by omega]
    exact List.getElem?_idxOf hv

/-- Line 3237: `Q₁ · Q₂` is a walk from `st(Q₁)` to `en(Q₂)`. -/
theorem sec_prelim_digraphs.concat_wd : Paper.Statements.sec_prelim_digraphs.concat_wd := by
  intro V _ D Q₁ Q₂ x h₁ h₂ hx₁ hx₂
  refine ⟨?_, fun a ha => Paper.Lib.StartsAt.append ha _, fun b hb => ?_⟩
  · rw [Paper.Lib.isWalk_iff_listArcs]
    refine ⟨by simp [Paper.Lib.IsWalk.ne_nil h₁], fun v hv => ?_, fun e he => ?_⟩
    · rcases (Paper.Lib.mem_concat hx₁ hx₂).1 hv with hv | hv
      · exact Paper.Lib.IsWalk.mem_verts h₁ hv
      · exact Paper.Lib.IsWalk.mem_verts h₂ hv
    · rcases (Paper.Lib.mem_listArcs_concat hx₁ hx₂).1 he with he | he
      · exact Paper.Lib.IsWalk.mem_arcs h₁ he
      · exact Paper.Lib.IsWalk.mem_arcs h₂ he
  · rw [Paper.Lib.StartsAt.eq_cons hx₂] at hb
    rw [Paper.Lib.concat_eq]
    by_cases hT : Q₂.tail = []
    · rw [hT] at hb ⊢; rw [List.append_nil]; rw [Paper.Lib.endsAt_singleton] at hb; exact hb ▸ hx₁
    · exact Paper.Lib.EndsAt.append ((Paper.Lib.endsAt_cons_of_ne_nil hT).1 hb) _

/-- `obs:subpath` (i), first sentence (no proof in the paper): consecutive vertices of `Y` form arcs
of `Q`, hence they are consecutive on `Q`, so `Y` is the contiguous part of `Q` from `st(Y)` to
`en(Y)`. -/
theorem obs_subpath.i : Paper.Statements.obs_subpath.i := by
  intro V _ D Q Y hQ hY hsub a b ha hb
  have hQnd := hQ.2
  have hYne := hY.1.1
  have hmemQ : ∀ y ∈ Y, y ∈ Q := fun y hy =>
    List.mem_toFinset.1 (hsub.1 (List.mem_toFinset.2 hy))
  -- consecutive vertices of `Y` are consecutive on `Q`
  have hstep : ∀ j (hj : j + 1 < Y.length), Q.idxOf Y[j + 1] = Q.idxOf Y[j] + 1 := by
    intro j hj
    have hYarc : (Y[j], Y[j + 1]) ∈ (listGraph Y).arcs :=
      Paper.Lib.mem_listGraph_arcs.2 ⟨getElem_pair_mem_listArcs j hj,
        Paper.Lib.IsWalk.fst_ne_snd hY.1 (getElem_pair_mem_listArcs j hj)⟩
    have hQarc := (Paper.Lib.mem_listGraph_arcs.1 (hsub.2 hYarc)).1
    obtain ⟨i, hi, he⟩ := mem_listArcs_iff_getElem.1 hQarc
    simp only [Prod.mk.injEq] at he
    rw [he.1, he.2, List.Nodup.idxOf_getElem hQnd, List.Nodup.idxOf_getElem hQnd]
  have hYpos : 0 < Y.length := List.length_pos_iff.2 hYne
  have hY0 : Y[0] = a := by
    rw [Paper.Lib.startsAt_iff_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hYpos] at ha
    exact Option.some_injective _ ha
  have hYL : Y[Y.length - 1] = b := by
    rw [Paper.Lib.endsAt_iff_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega)] at hb
    exact Option.some_injective _ hb
  have hidx : ∀ j (hj : j < Y.length), Q.idxOf Y[j] = Q.idxOf a + j := by
    intro j
    induction j with
    | zero => intro hj; rw [hY0]; rfl
    | succ j ih => intro hj; rw [hstep j hj, ih (by omega)]; rfl
  have haQ : a ∈ Q := hmemQ a (Paper.Lib.StartsAt.mem ha)
  have hbQ : b ∈ Q := hmemQ b (Paper.Lib.EndsAt.mem hb)
  have hidxb : Q.idxOf b = Q.idxOf a + (Y.length - 1) := by
    rw [← hYL]; exact hidx _ (by omega)
  have hlenQ := List.idxOf_lt_length_of_mem hbQ
  constructor
  · by_cases hL : Y.length = 1
    · left
      rw [← hY0, ← hYL]
      simp only [hL, Nat.sub_self]
    · right
      exact (Paper.Lib.precedes_iff_idxOf hQnd).2 ⟨haQ, hbQ, by omega⟩
  · apply List.ext_getElem?
    intro j
    rw [Paper.Lib.getElem?_subpath, hidxb]
    by_cases hj : j < Y.length
    · rw [ite_eq_left (by omega), List.getElem?_eq_getElem hj]
      have h1 := hidx j hj
      have h2 : Q.idxOf a + j < Q.length := by omega
      rw [List.getElem?_eq_getElem h2]
      congr 1
      have := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmemQ _ (List.getElem_mem hj)))
      simp only [h1] at this
      exact this.symm
    · rw [ite_eq_right (by omega), List.getElem?_eq_none (by omega)]

/-- `obs:subpath` (i), "In particular": by the first sentence, `Y = Q[st(Y), en(Y)]` is a contiguous
part of `Q`, so the order of its vertices is that of `Q`. -/
theorem obs_subpath.i_order (h_i : Paper.Statements.obs_subpath.i) :
    Paper.Statements.obs_subpath.i_order := by
  intro V _ D Q Y hQ hY hsub x hx y hy
  obtain ⟨a, ha⟩ := Paper.Lib.exists_startsAt hY.1.1
  obtain ⟨b, hb⟩ := Paper.Lib.exists_endsAt hY.1.1
  obtain ⟨-, hYeq⟩ := h_i V D Q Y hQ hY hsub a b ha hb
  have hinf : Y <:+: Q := hYeq ▸ Paper.Lib.subpath_infix Q a b
  exact Paper.Lib.precedes_iff_of_infix hQ.2 hinf hx hy

/-- `obs:subpath` (i), "In particular": by the first sentence, `Y = Q[st(Y), en(Y)]`, which contains
every arc of `Q` between two of its vertices. -/
theorem obs_subpath.i_arcs (h_i : Paper.Statements.obs_subpath.i) :
    Paper.Statements.obs_subpath.i_arcs := by
  intro V _ D Q Y hQ hY hsub e he he1 he2
  obtain ⟨a, ha⟩ := Paper.Lib.exists_startsAt hY.1.1
  obtain ⟨b, hb⟩ := Paper.Lib.exists_endsAt hY.1.1
  obtain ⟨hab, hYeq⟩ := h_i V D Q Y hQ hY hsub a b ha hb
  have hQnd := hQ.2
  have haQ : a ∈ Q := List.mem_toFinset.1 (hsub.1 (List.mem_toFinset.2 (Paper.Lib.StartsAt.mem ha)))
  have hle := Paper.Lib.idxOf_le_of_eq_or_precedes hQnd hab
  rw [Paper.Lib.mem_listGraph_arcs] at he ⊢
  refine ⟨?_, he.2⟩
  obtain ⟨i, hi, rfl⟩ := mem_listArcs_iff_getElem.1 he.1
  rw [hYeq] at he1 he2 ⊢
  rw [Paper.Lib.mem_subpath_iff hQnd, List.Nodup.idxOf_getElem hQnd] at he1 he2
  rw [mem_listArcs_iff_getElem]
  have hbQ : b ∈ Q := by
    rcases hab with rfl | hab
    · exact haQ
    · exact Paper.Lib.Precedes.mem_right hab
  have hlen := Paper.Lib.length_subpath hbQ hle
  refine ⟨i - Q.idxOf a, by omega, ?_⟩
  have g1 := Paper.Lib.getElem?_subpath (Q := Q) (u := a) (v := b) (i - Q.idxOf a)
  have g2 := Paper.Lib.getElem?_subpath (Q := Q) (u := a) (v := b) (i - Q.idxOf a + 1)
  rw [ite_eq_left (by omega), show Q.idxOf a + (i - Q.idxOf a) = i by omega,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at g1
  rw [ite_eq_left (by omega), show Q.idxOf a + (i - Q.idxOf a + 1) = i + 1 by omega,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi] at g2
  rw [Option.some_injective _ g1, Option.some_injective _ g2]

/-- `obs:subpath` (i), "Consequently", with the remark of line 3249 ("the equalities in (i) hold for
arcs as well as for vertices, since a subpath contains every arc of the ambient path between its
vertices"). -/
theorem obs_subpath.i_inter (h_i_arcs : Paper.Statements.obs_subpath.i_arcs) :
    Paper.Statements.obs_subpath.i_inter := by
  intro V _ D Q Y hQ hY hsub F _ hQF
  have heq : (listGraph Q).inter F = (listGraph Y).inter F := by
    apply Paper.Lib.Digraph.ext'
    · show Q.toFinset ∩ F.verts = Y.toFinset ∩ F.verts
      ext z
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨hQF (Finset.mem_inter.2 ⟨h1, h2⟩), h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hsub.1 h1, h2⟩
    · show (listGraph Q).arcs ∩ F.arcs = (listGraph Y).arcs ∩ F.arcs
      ext e
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨h1, h2⟩
        have hQe1 := ((listGraph Q).arcs_sub e h1).1
        have hQe2 := ((listGraph Q).arcs_sub e h1).2
        have hY1 := hQF (Finset.mem_inter.2 ⟨hQe1, (F.arcs_sub e h2).1⟩)
        have hY2 := hQF (Finset.mem_inter.2 ⟨hQe2, (F.arcs_sub e h2).2⟩)
        exact ⟨h_i_arcs V D Q Y hQ hY hsub e h1 (List.mem_toFinset.1 hY1) (List.mem_toFinset.1 hY2),
          h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hsub.2 h1, h2⟩
  refine ⟨heq, fun hYF => ?_⟩
  rw [heq]
  apply Paper.Lib.Digraph.ext'
  · show Y.toFinset ∩ F.verts = Y.toFinset
    exact Finset.inter_eq_left.2 hYF.1
  · show (listGraph Y).arcs ∩ F.arcs = (listGraph Y).arcs
    exact Finset.inter_eq_left.2 hYF.2

/-- `obs:subpath` (ii), "by listing the vertices in path order": the index intervals of two disjoint
subpaths are disjoint, so one lies before the other. -/
theorem obs_subpath.ii : Paper.Statements.obs_subpath.ii := by
  rintro V _ D Q Y₁ Y₂ hQ ⟨u₁, v₁, hu₁, h₁, rfl⟩ ⟨u₂, v₂, hu₂, h₂, rfl⟩ hdisj
  have hQnd := hQ.2
  have hle₁ := Paper.Lib.idxOf_le_of_eq_or_precedes hQnd h₁
  have hle₂ := Paper.Lib.idxOf_le_of_eq_or_precedes hQnd h₂
  have hm₁ : u₁ ∈ subpath Q u₁ v₁ := (Paper.Lib.mem_subpath_iff hQnd).2 ⟨hu₁, le_rfl, hle₁⟩
  have hm₂ : u₂ ∈ subpath Q u₂ v₂ := (Paper.Lib.mem_subpath_iff hQnd).2 ⟨hu₂, le_rfl, hle₂⟩
  have hnot : ∀ z, z ∈ subpath Q u₁ v₁ → z ∈ subpath Q u₂ v₂ → False := fun z h1 h2 =>
    Finset.disjoint_left.1 hdisj (List.mem_toFinset.2 h1) (List.mem_toFinset.2 h2)
  rcases le_total (Q.idxOf u₁) (Q.idxOf u₂) with h | h
  · left
    have hlt : Q.idxOf v₁ < Q.idxOf u₂ := by
      by_contra hc
      exact hnot u₂ ((Paper.Lib.mem_subpath_iff hQnd).2 ⟨hu₂, h, by omega⟩) hm₂
    intro x hx y hy
    rw [Paper.Lib.mem_subpath_iff hQnd] at hx hy
    exact (Paper.Lib.precedes_iff_idxOf hQnd).2 ⟨hx.1, hy.1, by omega⟩
  · right
    have hlt : Q.idxOf v₂ < Q.idxOf u₁ := by
      by_contra hc
      exact hnot u₁ hm₁ ((Paper.Lib.mem_subpath_iff hQnd).2 ⟨hu₁, h, by omega⟩)
    intro x hx y hy
    rw [Paper.Lib.mem_subpath_iff hQnd] at hx hy
    exact (Paper.Lib.precedes_iff_idxOf hQnd).2 ⟨hy.1, hx.1, by omega⟩

/-! ### Prefixes, suffixes and monotone functions -/

/-- Line 3258: the suffixes of `Q` are the prefixes of `Q^rev` (a final segment of `Q` is the
reverse of an initial segment of `Q^rev`). The paper derives this ("Thus") from the preceding
sentence, `sec_prelim_digraphs.rev_path` (line 3254), which is therefore a hypothesis (a claim that
the paper's proof invokes explicitly stays a hypothesis); the Lean proof does not use it, since prefixes and suffixes are defined by initial
and final segments of the list and `Q^rev` is the reversed list, so the claim is a list identity. -/
theorem sec_prelim_digraphs.suffix_eq_prefix_rev
    (_hrev : Paper.Statements.sec_prelim_digraphs.rev_path) :
    Paper.Statements.sec_prelim_digraphs.suffix_eq_prefix_rev := by
  intro V _ D Q _ X
  unfold IsSuffixSet IsPrefixSet walkRev
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨Q.length - i, by simp, ?_⟩
    rw [List.take_reverse, List.toFinset_reverse, show Q.length - (Q.length - i) = i by omega]
  · rintro ⟨j, hj, rfl⟩
    rw [List.length_reverse] at hj
    refine ⟨Q.length - j, by omega, ?_⟩
    rw [List.take_reverse, List.toFinset_reverse]

/-- Line 3261: "By transitivity, it suffices to check these conditions for the two ends of every arc
of `Q`": a chain of a transitive relation is pairwise related. -/
theorem sec_prelim_digraphs.monotone_on_arcs :
    Paper.Statements.sec_prelim_digraphs.monotone_on_arcs := by
  intro V _ D Q α _ t _
  -- by transitivity: a chain of a transitive relation is pairwise related
  have key : ∀ R : V → V → Prop, (∀ a b c, R a b → R b c → R a c) →
      (∀ e ∈ listArcs Q, R e.1 e.2) → ∀ x y, Precedes Q x y → R x y := by
    intro R htr h x y hxy
    obtain ⟨-, i, j, hij, hi, hj⟩ := hxy
    let _ : Trans R R R := ⟨fun h1 h2 => htr _ _ _ h1 h2⟩
    have hc : Q.IsChain R := Paper.Lib.isChain_iff_listArcs.2 h
    have hp := List.pairwise_iff_getElem.1 (List.isChain_iff_pairwise.1 hc)
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
    exact hp i j hi' hj' hij
  exact ⟨key (fun a b => t a ≤ t b) (fun _ _ _ h1 h2 => le_trans h1 h2),
    key (fun a b => t b ≤ t a) (fun _ _ _ h1 h2 => le_trans h2 h1)⟩

/-- Line 3262: `t` is non-increasing along `Q` if and only if it is non-decreasing along `Q^rev`
(the order of `Q^rev` is the reverse of that of `Q`). -/
theorem sec_prelim_digraphs.nonincr_iff_rev :
    Paper.Statements.sec_prelim_digraphs.nonincr_iff_rev := by
  intro V _ D Q α _ t _
  unfold NonincAlong NondecAlong walkRev
  exact ⟨fun h x y hxy => h y x (Paper.Lib.precedes_reverse_iff.1 hxy),
    fun h x y hxy => h y x (Paper.Lib.precedes_reverse_iff.2 hxy)⟩

/-- `obs:prefix` (i) (no proof in the paper): an initial (final) segment is closed under earlier
(later) vertices; conversely a closed set is the initial segment up to its last vertex (the final
segment from its first vertex). -/
theorem obs_prefix.i : Paper.Statements.obs_prefix.i := by
  intro V _ D Q hQ X
  have hnd := hQ.2
  constructor
  · constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨fun z hz => List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 hz)), ?_⟩
      intro x hx y hyx
      rw [List.mem_toFinset, mem_take_iff_idxOf hnd] at hx ⊢
      exact ⟨Paper.Lib.Precedes.mem_left hyx, lt_trans (Paper.Lib.Precedes.idxOf_lt hnd hyx) hx.2⟩
    · rintro ⟨hsub, hcl⟩
      have hXQ : ∀ x ∈ X, x ∈ Q := fun x hx => List.mem_toFinset.1 (hsub hx)
      refine ⟨X.sup (fun x => Q.idxOf x + 1), ?_, ?_⟩
      · apply Finset.sup_le
        intro x hx
        have := List.idxOf_lt_length_of_mem (hXQ x hx)
        omega
      · ext z
        rw [List.mem_toFinset, mem_take_iff_idxOf hnd]
        constructor
        · intro hz
          exact ⟨hXQ z hz, Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
            (Finset.le_sup (f := fun x => Q.idxOf x + 1) hz)⟩
        · rintro ⟨hzQ, hlt⟩
          obtain ⟨x, hx, hzx⟩ := Finset.lt_sup_iff.1 hlt
          rcases Nat.lt_or_ge (Q.idxOf z) (Q.idxOf x) with h | h
          · exact hcl x hx z ((Paper.Lib.precedes_iff_idxOf hnd).2 ⟨hzQ, hXQ x hx, h⟩)
          · rw [eq_of_idxOf_eq hzQ (hXQ x hx) (by omega)]
            exact hx
  · constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨fun z hz => List.mem_toFinset.2 (List.mem_of_mem_drop (List.mem_toFinset.1 hz)), ?_⟩
      intro x hx y hxy
      rw [List.mem_toFinset, mem_drop_iff_idxOf hnd] at hx ⊢
      exact ⟨Paper.Lib.Precedes.mem_right hxy, le_trans hx.2 (Paper.Lib.Precedes.idxOf_lt hnd hxy).le⟩
    · rintro ⟨hsub, hcl⟩
      have hXQ : ∀ x ∈ X, x ∈ Q := fun x hx => List.mem_toFinset.1 (hsub hx)
      by_cases hX : X.Nonempty
      · refine ⟨(X.image Q.idxOf).min' (hX.image _), ?_, ?_⟩
        · obtain ⟨x, hx⟩ := hX
          have := Finset.min'_le (X.image Q.idxOf) _ (Finset.mem_image_of_mem _ hx)
          have := List.idxOf_lt_length_of_mem (hXQ x hx)
          omega
        · ext z
          rw [List.mem_toFinset, mem_drop_iff_idxOf hnd]
          constructor
          · intro hz
            exact ⟨hXQ z hz, Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz)⟩
          · rintro ⟨hzQ, hle⟩
            obtain ⟨x, hx, hxeq⟩ :=
              Finset.mem_image.1 (Finset.min'_mem (X.image Q.idxOf) (hX.image _))
            rw [← hxeq] at hle
            rcases Nat.lt_or_ge (Q.idxOf x) (Q.idxOf z) with h | h
            · exact hcl x hx z ((Paper.Lib.precedes_iff_idxOf hnd).2 ⟨hXQ x hx, hzQ, h⟩)
            · rw [eq_of_idxOf_eq hzQ (hXQ x hx) (by omega)]
              exact hx
      · refine ⟨Q.length, le_rfl, ?_⟩
        rw [List.drop_length, List.toFinset_nil]
        exact Finset.not_nonempty_iff_eq_empty.1 hX

/-- `obs:prefix` (ii) (no proof in the paper): initial segments are nested, as are final segments,
and the difference of two nested ones consists of the vertices between two indices, the vertex set
of a subpath. -/
theorem obs_prefix.ii : Paper.Statements.obs_prefix.ii := by
  intro V _ D Q hQ
  have hnd := hQ.2
  -- the vertex set of the subpath between the entries `i` and `j - 1`
  have hseg : ∀ i j, i < j → j ≤ Q.length → IsEmptyOrSubpath Q
      (Q.toFinset.filter (fun z => i ≤ Q.idxOf z ∧ Q.idxOf z < j)) := by
    intro i j hij hj
    right
    refine ⟨subpath Q (Q[i]'(by omega)) (Q[j - 1]'(by omega)),
      ⟨Q[i]'(by omega), Q[j - 1]'(by omega), List.getElem_mem _, ?_, rfl⟩, ?_⟩
    · by_cases h : i = j - 1
      · left; simp only [h]
      · right
        refine (Paper.Lib.precedes_iff_idxOf hnd).2 ⟨List.getElem_mem _, List.getElem_mem _, ?_⟩
        rw [List.Nodup.idxOf_getElem hnd, List.Nodup.idxOf_getElem hnd]
        omega
    · ext z
      rw [Finset.mem_filter, List.mem_toFinset, List.mem_toFinset, Paper.Lib.mem_subpath_iff hnd,
        List.Nodup.idxOf_getElem hnd, List.Nodup.idxOf_getElem hnd]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro X X' ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
    rcases le_total i j with h | h
    · left; intro z hz
      rw [List.mem_toFinset, mem_take_iff_idxOf hnd] at hz ⊢; exact ⟨hz.1, by omega⟩
    · right; intro z hz
      rw [List.mem_toFinset, mem_take_iff_idxOf hnd] at hz ⊢; exact ⟨hz.1, by omega⟩
  · rintro X X' ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
    rcases le_total i j with h | h
    · right; intro z hz
      rw [List.mem_toFinset, mem_drop_iff_idxOf hnd] at hz ⊢; exact ⟨hz.1, by omega⟩
    · left; intro z hz
      rw [List.mem_toFinset, mem_drop_iff_idxOf hnd] at hz ⊢; exact ⟨hz.1, by omega⟩
  · rintro X X' ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ -
    by_cases hij : i < j
    · have := hseg i j hij hj
      convert this using 2
      ext z
      rw [Finset.mem_sdiff, Finset.mem_filter, List.mem_toFinset, List.mem_toFinset,
        mem_take_iff_idxOf hnd, mem_take_iff_idxOf hnd, List.mem_toFinset]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by by_contra hc; exact h3 ⟨h1, by omega⟩, h2⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, fun h => by omega⟩
    · left
      rw [Finset.sdiff_eq_empty_iff_subset]
      intro z hz
      rw [List.mem_toFinset, mem_take_iff_idxOf hnd] at hz ⊢; exact ⟨hz.1, by omega⟩
  · rintro X X' ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ -
    by_cases hji : j < i
    · have := hseg j i hji hi
      convert this using 2
      ext z
      rw [Finset.mem_sdiff, Finset.mem_filter, List.mem_toFinset, List.mem_toFinset,
        mem_drop_iff_idxOf hnd, mem_drop_iff_idxOf hnd, List.mem_toFinset]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by by_contra hc; exact h3 ⟨h1, by omega⟩⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun h => by omega⟩
    · left
      rw [Finset.sdiff_eq_empty_iff_subset]
      intro z hz
      rw [List.mem_toFinset, mem_drop_iff_idxOf hnd] at hz ⊢; exact ⟨hz.1, by omega⟩

/-- `obs:prefix` (iii), first clause: for `t` non-decreasing (non-increasing), the sets `{t < τ}`
and `{t ≤ τ}` are closed under earlier (later) vertices, hence prefixes (suffixes) by (i). -/
theorem obs_prefix.iii (h_i : Paper.Statements.obs_prefix.i) : Paper.Statements.obs_prefix.iii := by
  intro V _ D Q α _ t τ hQ
  have hi := h_i V D Q hQ
  refine ⟨fun hmono => ⟨?_, ?_⟩, fun hmono => ⟨?_, ?_⟩⟩
  · refine (hi _).1.2 ⟨Finset.filter_subset _ _, fun x hx y hyx => ?_⟩
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨List.mem_toFinset.2 (Paper.Lib.Precedes.mem_left hyx), lt_of_le_of_lt (hmono y x hyx) hx.2⟩
  · refine (hi _).1.2 ⟨Finset.filter_subset _ _, fun x hx y hyx => ?_⟩
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨List.mem_toFinset.2 (Paper.Lib.Precedes.mem_left hyx), le_trans (hmono y x hyx) hx.2⟩
  · refine (hi _).2.2 ⟨Finset.filter_subset _ _, fun x hx y hxy => ?_⟩
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨List.mem_toFinset.2 (Paper.Lib.Precedes.mem_right hxy), lt_of_le_of_lt (hmono x y hxy) hx.2⟩
  · refine (hi _).2.2 ⟨Finset.filter_subset _ _, fun x hx y hxy => ?_⟩
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨List.mem_toFinset.2 (Paper.Lib.Precedes.mem_right hxy), le_trans (hmono x y hxy) hx.2⟩

/-- `obs:prefix` (iii), "so every level ...": `{t = τ} = {t ≤ τ} ∖ {t < τ}` and `{τ < t ≤ τ'} = {t ≤
τ'} ∖ {t ≤ τ}` (empty if `τ' < τ`) are differences of nested prefixes (suffixes), by the first
clause and (ii). -/
theorem obs_prefix.iii_levels (h_iii : Paper.Statements.obs_prefix.iii)
    (h_ii : Paper.Statements.obs_prefix.ii) : Paper.Statements.obs_prefix.iii_levels := by
  intro V _ D Q α _ t τ τ' hQ hmono
  obtain ⟨-, -, hpre, hsuf⟩ := h_ii V D Q hQ
  have hlev : Q.toFinset.filter (fun x => t x = τ) =
      Q.toFinset.filter (fun x => t x ≤ τ) \ Q.toFinset.filter (fun x => t x < τ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, not_and, not_lt]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le⟩, fun _ => h2.ge⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, le_antisymm h2 (h3 h1)⟩
  have hint : τ ≤ τ' → Q.toFinset.filter (fun x => τ < t x ∧ t x ≤ τ') =
      Q.toFinset.filter (fun x => t x ≤ τ') \ Q.toFinset.filter (fun x => t x ≤ τ) := by
    intro h
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, not_and, not_le]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, fun _ => h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3 h1, h2⟩
  have hsub1 : Q.toFinset.filter (fun x => t x < τ) ⊆ Q.toFinset.filter (fun x => t x ≤ τ) :=
    fun x hx => by rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.le⟩
  have hsub2 : τ ≤ τ' →
      Q.toFinset.filter (fun x => t x ≤ τ) ⊆ Q.toFinset.filter (fun x => t x ≤ τ') :=
    fun h x hx => by rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans h⟩
  have hempty : τ' < τ → Q.toFinset.filter (fun x => τ < t x ∧ t x ≤ τ') = ∅ := by
    intro h
    rw [Finset.filter_eq_empty_iff]
    rintro x - ⟨h1, h2⟩
    exact absurd (h1.trans_le h2) (not_lt.2 h.le)
  rcases hmono with hmono | hmono
  · obtain ⟨hA, hB⟩ := (h_iii V D Q α t τ hQ).1 hmono
    have hC := ((h_iii V D Q α t τ' hQ).1 hmono).2
    refine ⟨hlev ▸ hpre _ _ hA hB hsub1, ?_⟩
    rcases le_or_gt τ τ' with h | h
    · rw [hint h]; exact hpre _ _ hB hC (hsub2 h)
    · left; exact hempty h
  · obtain ⟨hA, hB⟩ := (h_iii V D Q α t τ hQ).2 hmono
    have hC := ((h_iii V D Q α t τ' hQ).2 hmono).2
    refine ⟨hlev ▸ hsuf _ _ hA hB hsub1, ?_⟩
    rcases le_or_gt τ τ' with h | h
    · rw [hint h]; exact hsuf _ _ hB hC (hsub2 h)
    · left; exact hempty h

/-! ### Walks, reachability, linkages, the trim and separators -/

/-- Remark after `obs:walk-path` (lines 3282-3283): a path with distinct ends has at least two
vertices, so each of its vertices is an end of one of its arcs, and hence a vertex of `W`. -/
theorem obs_walk_path.step_vertices : Paper.Statements.obs_walk_path.step_vertices := by
  intro V _ F W P u v huv hP hPu hPv harcs x hx
  have hlen : 2 ≤ P.length := by
    by_contra h
    have h1 : P.length = 1 := by
      have := List.length_pos_iff.2 (Paper.Lib.IsPath.ne_nil hP); omega
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.1 h1
    rw [Paper.Lib.startsAt_cons] at hPu
    rw [Paper.Lib.endsAt_singleton] at hPv
    exact huv (hPu.symm.trans hPv)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  by_cases h : i + 1 < P.length
  · exact Paper.Lib.fst_mem_of_mem_listArcs (harcs _ (getElem_pair_mem_listArcs i h))
  · have h' := harcs _ (getElem_pair_mem_listArcs (l := P) (i - 1) (by omega))
    have := Paper.Lib.snd_mem_of_mem_listArcs h'
    simpa only [show i - 1 + 1 = i by omega] using this

/-- Line 3287: every vertex is reachable from itself, by the trivial path. -/
theorem sec_prelim_digraphs.reach_self
    (h_trivial_path : Paper.Statements.sec_prelim_digraphs.trivial_path) :
    Paper.Statements.sec_prelim_digraphs.reach_self := by
  intro V _ D u hu
  exact ⟨[u], h_trivial_path V D u hu, rfl, rfl⟩

/-- Line 3288: by `obs:walk-path`, `v` is reachable from `u` if and only if there is a walk from `u`
to `v`. -/
theorem sec_prelim_digraphs.reach_iff_walk (h_obs_walk_path : Paper.Statements.obs_walk_path) :
    Paper.Statements.sec_prelim_digraphs.reach_iff_walk := by
  intro V _ D u v
  constructor
  · rintro ⟨Q, hQ, hu, hv⟩
    exact ⟨Q, hQ.1, hu, hv⟩
  · rintro ⟨W, hW, hu, hv⟩
    obtain ⟨Q, hQ, hQu, hQv, -, -⟩ := h_obs_walk_path V D W u v hW hu hv
    exact ⟨Q, hQ, hQu, hQv⟩

/-- Line 3296: distinct paths of a linkage are disjoint, so they have distinct starts and distinct
ends. -/
theorem sec_prelim_digraphs.linkage_distinct_ends :
    Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends := by
  intro V _ D R hR Q hQ Q' hQ' hne
  have hdisj : Disjoint Q.toFinset Q'.toFinset := hR.2 hQ hQ' hne
  refine ⟨fun x hx hx' => ?_, fun y hy hy' => ?_⟩
  · exact Finset.disjoint_left.1 hdisj (List.mem_toFinset.2 (Paper.Lib.StartsAt.mem hx))
      (List.mem_toFinset.2 (Paper.Lib.StartsAt.mem hx'))
  · exact Finset.disjoint_left.1 hdisj (List.mem_toFinset.2 (Paper.Lib.EndsAt.mem hy))
      (List.mem_toFinset.2 (Paper.Lib.EndsAt.mem hy'))

/-- Line 3296: since distinct paths have distinct starts and ends, `|st(𝓡)| = |en(𝓡)| = |𝓡|`. -/
theorem sec_prelim_digraphs.linkage_card
    (h_distinct : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends) :
    Paper.Statements.sec_prelim_digraphs.linkage_card := by
  intro V _ D R hR
  have hde := h_distinct V D R hR
  have hne : ∀ Q ∈ R, Q ≠ [] := fun Q hQ => (hR.1 Q hQ).1.1
  constructor
  · unfold starts
    rw [Finset.card_biUnion, Finset.card_eq_sum_ones R]
    · apply Finset.sum_congr rfl
      intro Q hQ
      obtain ⟨a, T, rfl⟩ := List.exists_cons_of_ne_nil (hne Q hQ)
      simp
    · intro Q hQ Q' hQ' hQQ'
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [Option.mem_toFinset, Option.mem_def] at hx hx'
      exact (hde Q hQ Q' hQ' hQQ').1 x hx hx'
  · unfold ends
    rw [Finset.card_biUnion, Finset.card_eq_sum_ones R]
    · apply Finset.sum_congr rfl
      intro Q hQ
      rw [List.getLast?_eq_some_getLast (hne Q hQ)]
      simp
    · intro Q hQ Q' hQ' hQQ'
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [Option.mem_toFinset, Option.mem_def] at hx hx'
      exact (hde Q hQ Q' hQ' hQQ').2 x hx hx'

/-- Line 3298: by line 3254, each `Q^rev` is a path of `D^rev` from `en(Q)` to `st(Q)` with the
vertices of `Q`; so `𝓡^rev` is a `Y`-`X`-linkage of `D^rev` of the same order with `V(𝓡^rev) =
V(𝓡)`. -/
theorem sec_prelim_digraphs.linkage_rev (h_rev_path : Paper.Statements.sec_prelim_digraphs.rev_path) :
    Paper.Statements.sec_prelim_digraphs.linkage_rev := by
  intro V _ D X Y R hR
  have hrp : ∀ Q ∈ R, _ := fun Q hQ => h_rev_path V D Q (hR.1.1 Q hQ)
  have htf : ∀ Q ∈ R, Q.reverse.toFinset = Q.toFinset := fun Q hQ => (hrp Q hQ).2.2.2.1
  refine ⟨⟨⟨fun P hP => ?_, fun P hP P' hP' hne => ?_⟩, fun P hP => ?_⟩, ?_, ?_⟩
  · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
    exact (hrp Q hQ).1
  · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.1 hP'
    have hQQ' : Q ≠ Q' := fun h => hne (h ▸ rfl)
    show Disjoint Q.reverse.toFinset Q'.reverse.toFinset
    rw [htf Q hQ, htf Q' hQ']
    exact hR.1.2 hQ hQ' hQQ'
  · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨⟨x, hx, hxs⟩, ⟨y, hy, hye⟩⟩ := hR.2 Q hQ
    exact ⟨⟨y, hy, ((hrp Q hQ).2.1 y).2 hye⟩, ⟨x, hx, ((hrp Q hQ).2.2.1 x).2 hxs⟩⟩
  · exact Finset.card_image_of_injective _ List.reverse_injective
  · unfold linkVerts linkRev
    rw [Finset.image_biUnion]
    exact Finset.biUnion_congr rfl (fun Q hQ => htf Q hQ)

/-- `obs:full-linkage`, "by counting the starts and the ends": `st(𝓡) ⊆ X` and `|st(𝓡)| = |𝓡| = s =
|X|`, and similarly for the ends. -/
theorem obs_full_linkage (h_card : Paper.Statements.sec_prelim_digraphs.linkage_card) :
    Paper.Statements.obs_full_linkage := by
  intro V _ D X Y s R hX hY hR hRs
  obtain ⟨hcs, hce⟩ := h_card V D R hR.1
  refine ⟨Finset.eq_of_subset_of_card_le (Paper.Lib.IsXYLinkage.starts_subset hR) (by omega),
    Finset.eq_of_subset_of_card_le (Paper.Lib.IsXYLinkage.ends_subset hR) (by omega)⟩

/-- `obs:full-linkage`, "In particular": each vertex of `X = st(𝓡)` is the start of a path of `𝓡`,
of only one since distinct paths have distinct starts; similarly for `Y = en(𝓡)`. -/
theorem obs_full_linkage.unique (h_full : Paper.Statements.obs_full_linkage)
    (h_distinct : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends) :
    Paper.Statements.obs_full_linkage.unique := by
  intro V _ D X Y s R hX hY hR hRs
  obtain ⟨hst, hen⟩ := h_full V D X Y s R hX hY hR hRs
  have hde := h_distinct V D R hR.1
  constructor
  · intro x hx
    rw [← hst] at hx
    obtain ⟨Q, hQ, hQx⟩ := Paper.Lib.mem_starts.1 hx
    refine ⟨Q, ⟨hQ, hQx⟩, fun Q' ⟨hQ', hQ'x⟩ => ?_⟩
    by_contra hne
    exact (hde Q' hQ' Q hQ hne).1 x hQ'x hQx
  · intro y hy
    rw [← hen] at hy
    obtain ⟨Q, hQ, hQy⟩ := Paper.Lib.mem_ends.1 hy
    refine ⟨Q, ⟨hQ, hQy⟩, fun Q' ⟨hQ', hQ'y⟩ => ?_⟩
    by_contra hne
    exact (hde Q' hQ' Q hQ hne).2 y hQ'y hQy

/-- Lines 3307-3308: the union `D(𝓕)` has exactly the arcs and vertices of the members of `𝓕` (by
definition). -/
theorem sec_prelim_digraphs.union_arcs : Paper.Statements.sec_prelim_digraphs.union_arcs := by
  intro V _ ι s f
  exact ⟨rfl, rfl⟩

/-! ### The trim -/

/-- `def:trim`, line 3316: if `Q` starts in `S` and meets `T`, then `Q[st(Q),y]` contains `st(Q) ∈
S`. -/
theorem def_trim.starts_in : Paper.Statements.def_trim.starts_in := by
  intro V _ D Q S T _ hST ⟨s, hs, hQs⟩ hT
  refine ⟨hST, hT, fun a y ha _ => ⟨a, ?_, ?_⟩⟩
  · rw [Paper.Lib.subpath_eq_take ha]
    exact Paper.Lib.StartsAt.mem ((Paper.Lib.startsAt_take (by omega)).2 ha)
  · rw [Paper.Lib.StartsAt.unique ha hQs]; exact hs

/-- `def:trim`, well-definedness: the first vertex `y` of `Q` in `T` and the last vertex `x` of
`Q[st(Q),y]` in `S` exist and are unique, `x` precedes `y` (`x ≠ y` since `S ∩ T = ∅`), and the
computed trim is `Q[x,y]`. -/
theorem def_trim.wd : Paper.Statements.def_trim.wd := by
  intro V _ D Q S T a hQ ⟨hST, ⟨w, hwQ, hwT⟩, hS⟩ ha
  have hnd := hQ.2
  -- the first vertex `y` of `Q` in `T`
  obtain ⟨y, hfy⟩ : ∃ y, firstIn Q T = some y := by
    cases h : firstIn Q T with
    | none => exact absurd (List.find?_eq_none.1 h w hwQ) (by simpa using hwT)
    | some y => exact ⟨y, rfl⟩
  have hyQ : y ∈ Q := List.mem_of_find?_eq_some hfy
  have hyT : y ∈ T := by simpa using List.find?_some hfy
  have hfirst : IsFirstIn Q T y :=
    ⟨hyQ, hyT, fun z hz => by simpa using not_of_precedes_find? hnd hfy hz⟩
  have hfirst_u : ∀ y', IsFirstIn Q T y' → y' = y := by
    intro y' hy'
    by_contra hne
    rcases Paper.Lib.precedes_or_precedes hy'.1 hyQ hne with h | h
    · exact hfirst.2.2 y' h hy'.2.1
    · exact hy'.2.2 y h hyT
  -- the last vertex `x` of `Q[a,y]` in `S`
  have hPeq : subpath Q a y = Q.take (Q.idxOf y + 1) := Paper.Lib.subpath_eq_take ha y
  have hPnd : (subpath Q a y).Nodup := (Paper.Lib.subpath_sublist Q a y).nodup hnd
  obtain ⟨v, hvP, hvS⟩ := hS a y ha hfirst
  obtain ⟨x, hlx⟩ : ∃ x, lastIn (subpath Q a y) S = some x := by
    cases h : lastIn (subpath Q a y) S with
    | none => exact absurd (List.find?_eq_none.1 h v (List.mem_reverse.2 hvP)) (by simpa using hvS)
    | some x => exact ⟨x, rfl⟩
  have hxP : x ∈ subpath Q a y := List.mem_reverse.1 (List.mem_of_find?_eq_some hlx)
  have hxS : x ∈ S := by simpa using List.find?_some hlx
  have hlast : IsLastIn (subpath Q a y) S x := ⟨hxP, hxS, fun z hz => by
    have := not_of_precedes_find? (List.nodup_reverse.2 hPnd) hlx (Paper.Lib.precedes_reverse_iff.2 hz)
    simpa using this⟩
  have hlast_u : ∀ x', IsLastIn (subpath Q a y) S x' → x' = x := by
    intro x' hx'
    by_contra hne
    rcases Paper.Lib.precedes_or_precedes hx'.1 hxP hne with h | h
    · exact hx'.2.2 x h hxS
    · exact hlast.2.2 x' h hx'.2.1
  have hxy : Precedes Q x y := by
    have hxne : x ≠ y := fun h => Finset.disjoint_left.1 hST hxS (h ▸ hyT)
    have hxP' := hxP
    rw [hPeq, mem_take_iff_idxOf hnd] at hxP'
    exact (Paper.Lib.precedes_iff_idxOf hnd).2 ⟨hxP'.1, hyQ, lt_of_le_of_ne (by omega)
      (fun h => hxne (eq_of_idxOf_eq hxP'.1 hyQ h))⟩
  refine ⟨x, y, hfirst, hfirst_u, hlast, hlast_u, hxy, ?_⟩
  unfold trim
  rw [hfy]
  rw [hPeq] at hlx
  simp only [hlx]

/-- Lines 3322-3323: the trim `Q[x,y]` (by `def_trim.wd`) is a path from `x ∈ S` to `y ∈ T`
(`sec_prelim_digraphs.subpath_wd`); "its vertices other than `y` precede `y` on `Q`, so they are not
in `T` by the choice of `y`, and its vertices other than `x` lie after `x` on `Q[st(Q),y]`, so they
are not in `S` by the choice of `x`". -/
theorem sec_prelim_digraphs.trim_meets (h_wd : Paper.Statements.def_trim.wd)
    (h_subpath_wd : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.sec_prelim_digraphs.trim_meets := by
  intro V _ D Q S T hQ hTH
  have hnd := hQ.2
  have hST := hTH.1
  obtain ⟨a, ha⟩ := Paper.Lib.exists_startsAt hQ.1.1
  obtain ⟨x, y, hfirst, -, hlast, -, hxy, htrim⟩ := h_wd V D Q S T a hQ hTH ha
  have hxQ := Paper.Lib.Precedes.mem_left hxy
  have hyQ := hfirst.1
  obtain ⟨-, hsx, hey, -⟩ := h_subpath_wd V D Q x y hQ hxQ (Or.inr hxy)
  rw [htrim]
  have hmem : ∀ v ∈ subpath Q x y, v = x ∨ v = y ∨ (Precedes Q x v ∧ Precedes Q v y) :=
    fun v hv => (Paper.Lib.mem_subpath_iff_precedes hnd hxQ (Or.inr hxy)).1 hv
  have haQ : a ∈ Q := Paper.Lib.StartsAt.mem ha
  have hay : a = y ∨ Precedes Q a y := by
    by_cases h : a = y
    · exact Or.inl h
    · exact Or.inr (Paper.Lib.StartsAt.precedes ha hyQ h)
  refine ⟨⟨x, hlast.2.1, hsx, fun v hv hvS => ?_⟩, ⟨y, hfirst.2.1, hey, fun v hv hvT => ?_⟩⟩
  · rcases hmem v hv with h | h | ⟨h1, h2⟩
    · exact h
    · subst h; exact (Finset.disjoint_left.1 hST hvS hfirst.2.1).elim
    · -- `v` lies after `x` on `Q[st(Q),y]`
      have hvP : v ∈ subpath Q a y := by
        refine (Paper.Lib.mem_subpath_iff_precedes hnd haQ hay).2 ?_
        by_cases hva : v = a
        · exact Or.inl hva
        · exact Or.inr (Or.inr ⟨Paper.Lib.StartsAt.precedes ha (Paper.Lib.Precedes.mem_right h1)
            (Ne.symm hva), h2⟩)
      have hxv : Precedes (subpath Q a y) x v :=
        (Paper.Lib.precedes_iff_of_infix hnd (Paper.Lib.subpath_infix Q a y) hlast.1 hvP).2 h1
      exact absurd hvS (hlast.2.2 v hxv)
  · rcases hmem v hv with h | h | ⟨-, h2⟩
    · subst h; exact (Finset.disjoint_left.1 hST hlast.2.1 hvT).elim
    · exact h
    · exact absurd hvT (hfirst.2.2 v h2)

/-- Line 3325: the trims of two disjoint paths are disjoint, since the trim of `Q` consists of
vertices of `Q`. -/
theorem sec_prelim_digraphs.trim_linkage.step_disjoint :
    Paper.Statements.sec_prelim_digraphs.trim_linkage.step_disjoint := by
  intro V _ Q Q' S T h
  have hsub : ∀ Q : List V, (trim Q S T).toFinset ⊆ Q.toFinset := by
    intro Q z hz
    rw [List.mem_toFinset] at hz ⊢
    unfold trim at hz
    split at hz
    · simp at hz
    · split at hz
      · simp at hz
      · exact Paper.Lib.mem_of_mem_subpath hz
  exact Finset.disjoint_of_subset_left (hsub Q) (Finset.disjoint_of_subset_right (hsub Q') h)

/-- Lines 3324-3325: each path of an `S`-`T`-linkage starts in `S` and meets `T`, so its trim is
defined (`def_trim.starts_in`); it is the path `Q[x,y]` (`def_trim.wd`,
`sec_prelim_digraphs.subpath_wd`) that meets `S` only in `x` and `T` only in `y`
(`sec_prelim_digraphs.trim_meets`), and "these trims are pairwise disjoint, as subpaths of distinct
paths of `𝓡`" (step), so there are `|𝓡|` of them. -/
theorem sec_prelim_digraphs.trim_linkage (h_starts_in : Paper.Statements.def_trim.starts_in)
    (h_wd : Paper.Statements.def_trim.wd)
    (h_subpath_wd : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (h_trim_meets : Paper.Statements.sec_prelim_digraphs.trim_meets)
    (h_step_disjoint : Paper.Statements.sec_prelim_digraphs.trim_linkage.step_disjoint) :
    Paper.Statements.sec_prelim_digraphs.trim_linkage := by
  intro V _ D S T R hST hR
  have hTH : ∀ Q ∈ R, TrimHyp Q S T := by
    intro Q hQ
    obtain ⟨⟨s, hs, hQs⟩, ⟨t, ht, hQt⟩⟩ := hR.2 Q hQ
    exact h_starts_in V D Q S T (hR.1.1 Q hQ) hST ⟨s, hs, hQs⟩ ⟨t, Paper.Lib.EndsAt.mem hQt, ht⟩
  have hpath : ∀ Q ∈ R, IsPath D (trim Q S T) := by
    intro Q hQ
    have hQp := hR.1.1 Q hQ
    obtain ⟨a, ha⟩ := Paper.Lib.exists_startsAt hQp.1.1
    obtain ⟨x, y, -, -, -, -, hxy, htrim⟩ := h_wd V D Q S T a hQp (hTH Q hQ) ha
    rw [htrim]
    exact (h_subpath_wd V D Q x y hQp (Paper.Lib.Precedes.mem_left hxy) (Or.inr hxy)).1
  have hdisj : ∀ Q ∈ R, ∀ Q' ∈ R, Q ≠ Q' →
      Disjoint (trim Q S T).toFinset (trim Q' S T).toFinset :=
    fun Q hQ Q' hQ' hne => h_step_disjoint V Q Q' S T (hR.1.2 hQ hQ' hne)
  have hinj : Set.InjOn (fun Q => trim Q S T) R := by
    intro Q hQ Q' hQ' heq
    by_contra hne
    have := hdisj Q hQ Q' hQ' hne
    simp only at heq
    rw [heq, disjoint_self, Finset.bot_eq_empty, List.toFinset_eq_empty_iff] at this
    exact (hpath Q' hQ').1.1 this
  unfold linkTrim
  refine ⟨⟨⟨fun P hP => ?_, fun P hP P' hP' hne => ?_⟩, fun P hP => ?_⟩,
    Finset.card_image_of_injOn hinj, fun P hP v hv hvST => ?_⟩
  · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
    exact hpath Q hQ
  · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.1 hP'
    exact hdisj Q hQ Q' hQ' (fun h => hne (h ▸ rfl))
  · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨⟨x, hx, hsx, -⟩, ⟨y, hy, hey, -⟩⟩ := h_trim_meets V D Q S T (hR.1.1 Q hQ) (hTH Q hQ)
    exact ⟨⟨x, hx, hsx⟩, ⟨y, hy, hey⟩⟩
  · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨⟨x, -, hsx, hxu⟩, ⟨y, -, hey, hyu⟩⟩ := h_trim_meets V D Q S T (hR.1.1 Q hQ) (hTH Q hQ)
    rcases Finset.mem_union.1 hvST with h | h
    · left; rw [hxu v hv h]; exact hsx
    · right; rw [hyu v hv h]; exact hey

/-- `fig:trim`: the claims of the caption on the drawn sample, checked by evaluation. -/
theorem fig_trim : Paper.Statements.fig_trim := by
  have hnd : [1, 2, 3, 4, 5, 6, 7, 8].Nodup := by decide
  have hP : ([1, 2, 3, 4, 5, 6] : List ℕ).Nodup := by decide
  have htrim : trim [1, 2, 3, 4, 5, 6, 7, 8] ({2, 4, 7} : Finset ℕ) {6, 8} = [4, 5, 6] := by decide
  have hsub : subpath [1, 2, 3, 4, 5, 6, 7, 8] 1 6 = [1, 2, 3, 4, 5, 6] := by decide
  refine ⟨by unfold IsPath IsWalk; decide, by decide, ⟨by decide, by decide, fun z hz => ?_⟩,
    ⟨by rw [hsub]; decide, by decide, fun z hz => ?_⟩, htrim, by rw [htrim]; decide,
    by rw [htrim]; decide, fun h => ?_, fun h => ?_⟩
  · have h1 := Paper.Lib.Precedes.idxOf_lt hnd hz
    have h2 := Paper.Lib.Precedes.mem_left hz
    have h3 : z ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List ℕ).take 5 :=
      (mem_take_iff_idxOf hnd).2 ⟨h2, by simpa using h1⟩
    simp only [List.take, List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [hsub] at hz
    have h1 := Paper.Lib.Precedes.idxOf_lt hP hz
    have h2 := Paper.Lib.Precedes.mem_right hz
    have h3 : z ∈ ([1, 2, 3, 4, 5, 6] : List ℕ).drop 4 :=
      (mem_drop_iff_idxOf hP).2 ⟨h2, by simp at h1 ⊢; omega⟩
    simp only [List.drop, List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with rfl | rfl <;> decide
  · exact h.2.2 2 ⟨by decide, 1, 3, by decide, rfl, rfl⟩ (by decide)
  · exact h.2.2 7 ⟨by decide, 3, 6, by decide, rfl, rfl⟩ (by decide)

/-! ### Separators -/

/-- Line 3360: a separator contains `X ∩ Y`, "since every vertex of `X ∩ Y` is a trivial
`X`-`Y`-path". -/
theorem sec_prelim_digraphs.separator_contains_inter
    (h_trivial_path : Paper.Statements.sec_prelim_digraphs.trivial_path) :
    Paper.Statements.sec_prelim_digraphs.separator_contains_inter := by
  intro V _ D X Y Z hX _ hZ x hx
  rw [Finset.mem_inter] at hx
  by_contra hxZ
  have hxv : x ∈ (D.deleteVerts Z).verts :=
    show x ∈ D.verts ∩ (D.verts \ Z) from
      Finset.mem_inter.2 ⟨hX hx.1, Finset.mem_sdiff.2 ⟨hX hx.1, hxZ⟩⟩
  exact hZ [x] (h_trivial_path V (D.deleteVerts Z) x hxv) ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩

/-! ### Concatenation of linkages (`obs:concat`) -/

/-- Proof of `obs:concat`, line 3378: since `en(𝓠_c) = st(𝓠_{c+1})` and distinct paths of a linkage
have distinct starts and distinct ends, mapping each path of `𝓠_c` to the path of `𝓠_{c+1}` that
starts at its end is a bijection. -/
theorem obs_concat.step_bijection
    (h_distinct : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends) :
    Paper.Statements.obs_concat.step_bijection := by
  intro V _ D A B hA hB hAB
  have hdA := h_distinct V D A hA
  have hdB := h_distinct V D B hB
  constructor
  · intro P hP
    obtain ⟨v, hv⟩ := Paper.Lib.exists_endsAt (hA.1 P hP).1.1
    have hvB : v ∈ starts B := by rw [← hAB]; exact Paper.Lib.mem_ends_of_endsAt hP hv
    obtain ⟨R, hR, hRv⟩ := Paper.Lib.mem_starts.1 hvB
    refine ⟨R, ⟨hR, v, hv, hRv⟩, fun R' ⟨hR', v', hv', hR'v'⟩ => ?_⟩
    obtain rfl := Paper.Lib.EndsAt.unique hv' hv
    by_contra hne
    exact (hdB R' hR' R hR hne).1 v' hR'v' hRv
  · intro R hR
    obtain ⟨v, hv⟩ := Paper.Lib.exists_startsAt (hB.1 R hR).1.1
    have hvA : v ∈ ends A := by rw [hAB]; exact Paper.Lib.mem_starts_of_startsAt hR hv
    obtain ⟨P, hP, hPv⟩ := Paper.Lib.mem_ends.1 hvA
    refine ⟨P, ⟨hP, v, hPv, hv⟩, fun P' ⟨hP', v', hv', hRv'⟩ => ?_⟩
    obtain rfl := Paper.Lib.StartsAt.unique hRv' hv
    by_contra hne
    exact (hdA P' hP' P hP hne).2 v' hv' hPv

/-- Proof of `obs:concat`, line 3379 ("Hence"): by the bijections between consecutive linkages, the
pieces are partitioned into the sequences `Q₁, …, Q_r`, one for each `Q ∈ 𝓠₁`. -/
theorem obs_concat.step_partition (h_bij : Paper.Statements.obs_concat.step_bijection) :
    Paper.Statements.obs_concat.step_partition := by
  intro V _ D L r hC
  obtain ⟨hr, hlink, hends, -⟩ := hC
  -- the bijections between consecutive linkages
  have hb : ∀ c, 1 ≤ c → c < r →
      (∀ P ∈ L c, ∃! R, R ∈ L (c + 1) ∧ ∃ v, EndsAt P v ∧ StartsAt R v) ∧
      (∀ R ∈ L (c + 1), ∃! P, P ∈ L c ∧ ∃ v, EndsAt P v ∧ StartsAt R v) := fun c h1 h2 =>
    h_bij V D (L c) (L (c + 1)) (hlink c h1 h2.le).1 (hlink (c + 1) (by omega) h2).1
      (hends c h1 h2).1
  -- every `Q ∈ L 1` starts a sequence of pieces
  have hseq : ∀ Q ∈ L 1, ∃ q, IsPieceSeq L r q ∧ q 1 = Q := by
    intro Q hQ
    classical
    let next : ℕ → List V → List V := fun c P =>
      if h : ∃ R, R ∈ L (c + 1) ∧ ∃ v, EndsAt P v ∧ StartsAt R v then Classical.choose h else []
    let q : ℕ → List V := fun n =>
      Nat.rec (motive := fun _ => List V) Q (fun m P => next (m + 1) P) (n - 1)
    have hqs : ∀ c, 1 ≤ c → q (c + 1) = next c (q c) := by
      intro c hc
      obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
      rfl
    have hnext : ∀ c, 1 ≤ c → c < r → ∀ P ∈ L c,
        next c P ∈ L (c + 1) ∧ ∃ v, EndsAt P v ∧ StartsAt (next c P) v := by
      intro c h1 h2 P hP
      obtain ⟨R, hR, -⟩ := (hb c h1 h2).1 P hP
      have h : ∃ R, R ∈ L (c + 1) ∧ ∃ v, EndsAt P v ∧ StartsAt R v := ⟨R, hR⟩
      simp only [next, h, ↓reduceDIte]
      exact Classical.choose_spec h
    have hmem : ∀ c, 1 ≤ c → c ≤ r → q c ∈ L c := by
      intro c h1
      induction c, h1 using Nat.le_induction with
      | base => intro _; exact hQ
      | succ c hc ih =>
        intro h2
        rw [hqs c hc]
        exact (hnext c hc (by omega) _ (ih (by omega))).1
    refine ⟨q, ⟨hQ, fun c h1 h2 => ?_⟩, rfl⟩
    rw [hqs c h1]
    exact hnext c h1 h2 _ (hmem c h1 h2.le)
  -- a sequence is determined by its first piece
  have huniq : ∀ q q', IsPieceSeq L r q → IsPieceSeq L r q' → q 1 = q' 1 →
      ∀ c, 1 ≤ c → c ≤ r → q c = q' c := by
    intro q q' hq hq' h1 c hc1
    induction c, hc1 using Nat.le_induction with
    | base => intro _; exact h1
    | succ c hc ih =>
      intro hc2
      have ih := ih (by omega)
      obtain ⟨hqm, hqv⟩ := hq.2 c hc (by omega)
      obtain ⟨hq'm, hq'v⟩ := hq'.2 c hc (by omega)
      obtain ⟨R, -, hRu⟩ := (hb c hc (by omega)).1 (q c) (IsPieceSeq.mem hq hc (by omega))
      exact (hRu _ ⟨hqm, hqv⟩).trans (hRu _ ⟨hq'm, by rw [ih]; exact hq'v⟩).symm
  -- every path of every linkage is a piece of some sequence
  have hall : ∀ c, 1 ≤ c → c ≤ r → ∀ R ∈ L c, ∃ q, IsPieceSeq L r q ∧ q c = R := by
    intro c hc1
    induction c, hc1 using Nat.le_induction with
    | base => intro _ R hR; exact hseq R hR
    | succ c hc ih =>
      intro hc2 R hR
      obtain ⟨P, ⟨hP, hPR⟩, -⟩ := (hb c hc (by omega)).2 R hR
      obtain ⟨q, hq, hqc⟩ := ih (by omega) P hP
      refine ⟨q, hq, ?_⟩
      obtain ⟨hqm, hqv⟩ := hq.2 c hc (by omega)
      obtain ⟨R', -, hR'u⟩ := (hb c hc (by omega)).1 P hP
      rw [hqc] at hqv
      exact (hR'u _ ⟨hqm, hqv⟩).trans (hR'u _ ⟨hR, hPR⟩).symm
  -- two sequences with a common piece have the same first piece
  have hback : ∀ c, 1 ≤ c → ∀ q q', IsPieceSeq L r q → IsPieceSeq L r q' → c ≤ r →
      q c = q' c → q 1 = q' 1 := by
    intro c hc1
    induction c, hc1 using Nat.le_induction with
    | base => intro q q' _ _ _ h; exact h
    | succ c hc ih =>
      intro q q' hq hq' hc2 heq
      apply ih q q' hq hq' (by omega)
      obtain ⟨hqm, hqv⟩ := hq.2 c hc (by omega)
      obtain ⟨-, hq'v⟩ := hq'.2 c hc (by omega)
      obtain ⟨P, -, hPu⟩ := (hb c hc (by omega)).2 (q (c + 1)) hqm
      exact (hPu _ ⟨IsPieceSeq.mem hq hc (by omega), hqv⟩).trans
        (hPu _ ⟨IsPieceSeq.mem hq' hc (by omega), by rw [heq]; exact hq'v⟩).symm
  exact ⟨hseq, huniq, hall, fun q q' c hq hq' h1 h2 h => hback c h1 q q' hq hq' h2 h⟩

/-- Proof of `obs:concat`, lines 3380-3383: two distinct pieces `R ∈ 𝓠_c`, `R' ∈ 𝓠_{c'}`, `c ≤ c'`,
with a common vertex `x` have `c' = c + 1` and `x = en(R) = st(R')`, and `R'` follows `R` in its
sequence (the path of `𝓠_{c+1}` that starts at `en(R)` is unique since distinct paths of a linkage
have distinct starts). -/
theorem obs_concat.step_meet_consecutive
    (h_distinct : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends) :
    Paper.Statements.obs_concat.step_meet_consecutive := by
  intro V _ D L r hC c c' R R' x hc hcc' hc' hR hR' hne hxR hxR'
  obtain ⟨hr, hlink, hends, hdisj⟩ := hC
  -- `c' = c + 1`
  have hc'eq : c' = c + 1 := by
    rcases Nat.lt_or_ge c' (c + 2) with h | h
    · rcases Nat.lt_or_ge c c' with h' | h'
      · omega
      · exfalso
        obtain rfl : c = c' := by omega
        have hRR' : R ≠ R' := by
          rcases hne with h | h
          · exact absurd rfl h
          · exact h
        exact hRR' (Paper.Lib.IsLinkage.eq_of_mem (hlink c hc hc').1 hR hR' hxR hxR')
    · exfalso
      exact Finset.disjoint_left.1 (hdisj c c' hc (by omega) (by omega) hc' (Or.inl h))
        (Paper.Lib.mem_linkVerts_of_mem hR hxR) (Paper.Lib.mem_linkVerts_of_mem hR' hxR')
  subst hc'eq
  have hx : x ∈ ends (L c) := by
    rw [← (hends c hc (by omega)).2]
    exact Finset.mem_inter.2 ⟨Paper.Lib.mem_linkVerts_of_mem hR hxR,
      Paper.Lib.mem_linkVerts_of_mem hR' hxR'⟩
  have hx' : x ∈ starts (L (c + 1)) := by rw [← (hends c hc (by omega)).1]; exact hx
  obtain ⟨P, hP, hPx⟩ := Paper.Lib.mem_ends.1 hx
  obtain ⟨P', hP', hP'x⟩ := Paper.Lib.mem_starts.1 hx'
  have hPR : P = R :=
    Paper.Lib.IsLinkage.eq_of_mem (hlink c hc (by omega)).1 hP hR (Paper.Lib.EndsAt.mem hPx) hxR
  have hP'R' : P' = R' :=
    Paper.Lib.IsLinkage.eq_of_mem (hlink (c + 1) (by omega) hc').1 hP' hR'
      (Paper.Lib.StartsAt.mem hP'x) hxR'
  subst hPR hP'R'
  refine ⟨rfl, hPx, hP'x, fun q hq hqc => ?_⟩
  -- the piece after `R` is the path of `𝓠_{c+1}` that starts at `en(R) = x`
  obtain ⟨hqm, v, hv, hqv⟩ := hq.2 c hc (by omega)
  rw [hqc] at hv
  obtain rfl := Paper.Lib.EndsAt.unique hv hPx
  by_contra hne'
  exact (h_distinct V D (L (c + 1)) (hlink (c + 1) (by omega) hc').1 (q (c + 1)) hqm P' hP'
    hne').1 v hqv hP'x

/-- Proof of `obs:concat`, line 3384: since `x` was an arbitrary common vertex of `R` and `R'`,
consecutive pieces of a sequence have no common vertex other than `en(Q_c)`. -/
theorem obs_concat.step_unique_common
    (h_meet : Paper.Statements.obs_concat.step_meet_consecutive) :
    Paper.Statements.obs_concat.step_unique_common := by
  intro V _ D L r hC q hq c hc1 hc2
  obtain ⟨hqm, v, hv, hqv⟩ := hq.2 c hc1 hc2
  have hqcm : q c ∈ L c := IsPieceSeq.mem hq hc1 hc2.le
  ext x
  rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset, hv, Option.toFinset_some,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨-, hx, -, -⟩ := h_meet V D L r hC c (c + 1) (q c) (q (c + 1)) x hc1 (by omega)
      (by omega) hqcm hqm (Or.inl (by omega)) h1 h2
    exact Paper.Lib.EndsAt.unique hx hv
  · rintro rfl
    exact ⟨Paper.Lib.EndsAt.mem hv, Paper.Lib.StartsAt.mem hqv⟩

/-- Proof of `obs:concat`, lines 3385-3386: each walk `Q₁ ⋯ Q_r` is a path (a vertex of `Q₁ ⋯ Q_c`
on `Q_{c+1}` lies on a piece meeting `Q_{c+1}`, which by the previous steps is `Q_c`, and then it is
`en(Q_c) = st(Q_{c+1})`, traversed once); the paths of distinct sequences are disjoint, since two
pieces with a common vertex are equal or consecutive in one sequence, which is then determined
(`obs_concat.step_partition`). -/
theorem obs_concat.step_paths (h_meet : Paper.Statements.obs_concat.step_meet_consecutive)
    (h_unique : Paper.Statements.obs_concat.step_unique_common)
    (h_partition : Paper.Statements.obs_concat.step_partition)
    (h_concat_wd : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.obs_concat.step_paths := by
  intro V _ D L r hC
  have hr := hC.1
  have hlink := hC.2.1
  have hpath : ∀ q, IsPieceSeq L r q → ∀ n, 1 ≤ n → n ≤ r →
      IsPath D (concatPieces q n) ∧ (∀ a, StartsAt (q 1) a → StartsAt (concatPieces q n) a) ∧
      (∀ b, EndsAt (q n) b → EndsAt (concatPieces q n) b) := by
    intro q hq n hn1
    induction n, hn1 using Nat.le_induction with
    | base => intro _; exact ⟨(hlink 1 le_rfl hr).1.1 _ hq.1, fun a ha => ha, fun b hb => hb⟩
    | succ n hn ih =>
      intro hn2
      obtain ⟨hP, hPs, hPe⟩ := ih (by omega)
      obtain ⟨hqm, v, hv, hqv⟩ := hq.2 n hn (by omega)
      have hPv : EndsAt (concatPieces q n) v := hPe v hv
      have hqp : IsPath D (q (n + 1)) := (hlink (n + 1) (by omega) hn2).1.1 _ hqm
      obtain ⟨hw, hws, hwe⟩ := h_concat_wd V D (concatPieces q n) (q (n + 1)) v hP.1 hqp.1 hPv hqv
      rw [concatPieces_succ q hn]
      refine ⟨⟨hw, ?_⟩, fun a ha => hws a (hPs a ha), hwe⟩
      -- the walk traverses the common vertex once: no vertex repeats
      have hqnd := hqp.2
      rw [Paper.Lib.StartsAt.eq_cons hqv, List.nodup_cons] at hqnd
      rw [Paper.Lib.concat_eq, List.nodup_append]
      refine ⟨hP.2, hqnd.2, fun a ha b hb hab => ?_⟩
      subst hab
      obtain ⟨c, hc1, hc2, hac⟩ := mem_concatPieces ha
      have hatl : a ∈ q (n + 1) := List.mem_of_mem_tail hb
      rcases Nat.lt_or_ge c n with hcn | hcn
      · obtain ⟨h, -⟩ := h_meet V D L r hC c (n + 1) (q c) (q (n + 1)) a hc1 (by omega) hn2
          (IsPieceSeq.mem hq hc1 (by omega)) hqm (Or.inl (by omega)) hac hatl
        omega
      · obtain rfl : c = n := by omega
        have ha' : a ∈ (q c).toFinset ∩ (q (c + 1)).toFinset :=
          Finset.mem_inter.2 ⟨List.mem_toFinset.2 hac, List.mem_toFinset.2 hatl⟩
        rw [h_unique V D L r hC q hq c hc1 (by omega), hv, Option.toFinset_some,
          Finset.mem_singleton] at ha'
        subst ha'
        exact hqnd.1 hb
  refine ⟨fun q hq => hpath q hq r hr le_rfl, fun q q' hq hq' hne => ?_⟩
  obtain ⟨-, -, -, hback⟩ := h_partition V D L r hC
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [List.mem_toFinset] at hx hx'
  obtain ⟨c, hc1, hc2, hxc⟩ := mem_concatPieces hx
  obtain ⟨c', hc1', hc2', hxc'⟩ := mem_concatPieces hx'
  -- two pieces with a common vertex are equal or consecutive in one sequence
  have key : ∀ q q' c c', IsPieceSeq L r q → IsPieceSeq L r q' → 1 ≤ c → c ≤ c' → c' ≤ r →
      x ∈ q c → x ∈ q' c' → q 1 = q' 1 := by
    intro q q' c c' hq hq' h1 h2 h3 hx hx'
    by_cases hsame : c = c' ∧ q c = q' c'
    · obtain ⟨rfl, h⟩ := hsame
      exact hback q q' c hq hq' h1 h3 h
    · have hne' : c ≠ c' ∨ q c ≠ q' c' := by tauto
      obtain ⟨rfl, -, -, hfol⟩ := h_meet V D L r hC c c' (q c) (q' c') x h1 h2 h3
        (IsPieceSeq.mem hq h1 (by omega)) (IsPieceSeq.mem hq' (by omega) h3) hne' hx hx'
      exact hback q q' (c + 1) hq hq' (by omega) h3 (hfol q hq rfl)
  rcases le_total c c' with h | h
  · exact hne (key q q' c c' hq hq' hc1 h hc2' hxc hxc')
  · exact hne (key q' q c' c hq' hq hc1' h hc2 hxc' hxc).symm

/-- `obs:concat`, last sentence of the proof: the walks `Q₁ ⋯ Q_r` are disjoint paths, one for each
`Q ∈ 𝓠₁` (`obs_concat.step_paths`, `obs_concat.step_partition`), with starts `st(𝓠₁)` and ends
`en(𝓠_r)`, and every path of each `𝓠_c` is the piece `Q_c` of exactly one of them. -/
theorem obs_concat (h_partition : Paper.Statements.obs_concat.step_partition)
    (h_paths : Paper.Statements.obs_concat.step_paths) : Paper.Statements.obs_concat := by
  intro V _ D L r K hC hK
  obtain ⟨hstart, huniq, hall, hback⟩ := h_partition V D L r hC
  obtain ⟨hp, hdisj⟩ := h_paths V D L r hC
  have hr := hC.1
  have hlink := hC.2.1
  have heqP : ∀ q q', IsPieceSeq L r q → IsPieceSeq L r q' → q 1 = q' 1 →
      concatPieces q r = concatPieces q' r :=
    fun q q' hq hq' h => concatPieces_congr (huniq q q' hq hq' h)
  -- the map from the first pieces to the concatenations
  classical
  let g : List V → List V := fun Q =>
    if h : ∃ q, IsPieceSeq L r q ∧ q 1 = Q then concatPieces (Classical.choose h) r else []
  have hg : ∀ q, IsPieceSeq L r q → g (q 1) = concatPieces q r := by
    intro q hq
    have h : ∃ q', IsPieceSeq L r q' ∧ q' 1 = q 1 := ⟨q, hq, rfl⟩
    simp only [g, h, ↓reduceDIte]
    exact heqP _ _ (Classical.choose_spec h).1 hq (Classical.choose_spec h).2
  have hKeq : K = (L 1).image g := by
    ext P
    rw [hK P, Finset.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q 1, hq.1, hg q hq⟩
    · rintro ⟨Q, hQ, rfl⟩
      obtain ⟨q, hq, rfl⟩ := hstart Q hQ
      exact ⟨q, hq, hg q hq⟩
  have hinj : Set.InjOn g (L 1) := by
    intro Q hQ Q' hQ' heq
    obtain ⟨q, hq, rfl⟩ := hstart Q hQ
    obtain ⟨q', hq', rfl⟩ := hstart Q' hQ'
    by_contra hne
    have h := hdisj q q' hq hq' hne
    rw [← hg q hq, ← hg q' hq', heq, disjoint_self, Finset.bot_eq_empty,
      List.toFinset_eq_empty_iff, hg q' hq'] at h
    exact (hp q' hq').1.1.1 h
  refine ⟨⟨fun P hP => ?_, fun P hP P' hP' hPP' => ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := (hK P).1 hP
    exact (hp q hq).1
  · obtain ⟨q, hq, rfl⟩ := (hK P).1 hP
    obtain ⟨q', hq', rfl⟩ := (hK P').1 hP'
    exact hdisj q q' hq hq' (fun h => hPP' (heqP q q' hq hq' h))
  · rw [hKeq]
    exact Finset.card_image_of_injOn hinj
  · ext a
    rw [Paper.Lib.mem_starts, Paper.Lib.mem_starts]
    constructor
    · rintro ⟨P, hP, hPa⟩
      obtain ⟨q, hq, rfl⟩ := (hK P).1 hP
      obtain ⟨a', ha'⟩ := Paper.Lib.exists_startsAt ((hlink 1 le_rfl hr).1.1 _ hq.1).1.1
      obtain rfl := Paper.Lib.StartsAt.unique hPa ((hp q hq).2.1 a' ha')
      exact ⟨q 1, hq.1, ha'⟩
    · rintro ⟨Q, hQ, hQa⟩
      obtain ⟨q, hq, rfl⟩ := hstart Q hQ
      exact ⟨concatPieces q r, (hK _).2 ⟨q, hq, rfl⟩, (hp q hq).2.1 a hQa⟩
  · ext b
    rw [Paper.Lib.mem_ends, Paper.Lib.mem_ends]
    constructor
    · rintro ⟨P, hP, hPb⟩
      obtain ⟨q, hq, rfl⟩ := (hK P).1 hP
      have hqr := IsPieceSeq.mem hq hr le_rfl
      obtain ⟨b', hb'⟩ := Paper.Lib.exists_endsAt ((hlink r hr le_rfl).1.1 _ hqr).1.1
      obtain rfl := Paper.Lib.EndsAt.unique hPb ((hp q hq).2.2 b' hb')
      exact ⟨q r, hqr, hb'⟩
    · rintro ⟨R, hR, hRb⟩
      obtain ⟨q, hq, rfl⟩ := hall r hr le_rfl R hR
      exact ⟨concatPieces q r, (hK _).2 ⟨q, hq, rfl⟩, (hp q hq).2.2 b hRb⟩
  · intro c hc1 hc2 R hR
    obtain ⟨q, hq, hqc⟩ := hall c hc1 hc2 R hR
    refine ⟨concatPieces q r, ⟨(hK _).2 ⟨q, hq, rfl⟩, q, hq, rfl, hqc⟩, ?_⟩
    rintro P ⟨-, q', hq', rfl, hq'c⟩
    exact heqP q' q hq' hq (hback q' q c hq' hq hc1 hc2 (hq'c.trans hqc.symm))

end Paper.Proofs
