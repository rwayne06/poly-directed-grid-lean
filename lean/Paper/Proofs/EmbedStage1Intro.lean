import Paper.Statements.Embed
import Paper.Statements.PrelimDigraphs
import Paper.Cited.RW12
import Paper.Lib.EmbedStage1Intro
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proofs of the claims of Section 10 (`sec:embed`, An embedding criterion)

`lem:subcubic` and the steps of its proof, `prop:indep-transversal` (from [RW12, Lemma 4.2]), the
remark after it, and `cor:weight` with the steps of its proof.
-/

namespace Paper.Proofs

open Paper.Defs

theorem lem_subcubic.assignment_exists : Paper.Statements.lem_subcubic.assignment_exists := by
  intro W _ H
  classical
  let E : W → Finset (W × W) := fun v => H.arcs.filter (fun e => e.1 = v ∨ e.2 = v)
  refine ⟨⟨fun e v => if h : e ∈ E v then ((E v).equivFin ⟨e, h⟩ : ℕ) else 0, ?_, ?_⟩⟩
  · intro e he v hv
    have hmem : e ∈ E v := Finset.mem_filter.2 ⟨he, hv⟩
    simp only [hmem, dite_true]
    have h1 := ((E v).equivFin ⟨e, hmem⟩).isLt
    have h2 : (E v).card ≤ subcubicLen H v := le_max_right _ _
    exact lt_of_lt_of_le h1 h2
  · intro e he e' he' v hv hv' heq
    have hmem : e ∈ E v := Finset.mem_filter.2 ⟨he, hv⟩
    have hmem' : e' ∈ E v := Finset.mem_filter.2 ⟨he', hv'⟩
    simp only [hmem, hmem', dite_true] at heq
    have := (E v).equivFin.injective (Fin.ext heq)
    exact congrArg Subtype.val this

theorem lem_subcubic.no_loops_parallel : Paper.Statements.lem_subcubic.no_loops_parallel := by
  intro W _ H α
  refine ⟨fun e he => H.loopless e he, ?_, ?_, ?_, ?_⟩
  · intro e he e' he' hne
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [addedArc, Finset.mem_insert, Finset.mem_singleton] at hp hp'
    apply hne
    rcases hp with rfl | rfl <;> rcases hp' with h | h <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h
    · exact α.idx_inj e he e' he' e.1 (Or.inl rfl) (Or.inl h1.symm) (by rw [h2, h1])
    · exact α.idx_inj e he e' he' e.1 (Or.inl rfl) (Or.inr h1.symm) (by rw [h2, h1])
    · exact α.idx_inj e he e' he' e.2 (Or.inr rfl) (Or.inl h1.symm) (by rw [h2, h1])
    · exact α.idx_inj e he e' he' e.2 (Or.inr rfl) (Or.inr h1.symm) (by rw [h2, h1])
  · intro p _ q _ h
    simp only [subcubicCycleArc, Prod.mk.injEq] at h
    exact Prod.ext h.1.1 h.1.2
  · intro e _ e' _ h
    simp only [addedArc, Prod.mk.injEq] at h
    exact Prod.ext h.1.1 h.2.1
  · rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨e, he, heq⟩ := Finset.mem_image.1 ha'
    simp only [addedArc, subcubicCycleArc, Prod.mk.injEq] at heq
    exact H.loopless e he (heq.1.1.trans heq.2.1.symm)


theorem lem_subcubic.degree (h₁ : Paper.Statements.lem_subcubic.no_loops_parallel) :
    Paper.Statements.lem_subcubic.degree := by
  intro W _ H α p hp
  have hdis := (h₁ W H α).2.1
  unfold totalDeg
  show ((subcubicCycleArcs H ∪ H.arcs.image (addedArc α)).filter _).card ≤ 3
  rw [Finset.filter_union]
  refine le_trans (Finset.card_union_le _ _) ?_
  have hc : ((subcubicCycleArcs H).filter (fun e => e.1 = p ∨ e.2 = p)).card ≤ 2 := by
    rw [Finset.filter_or]
    refine le_trans (Finset.card_union_le _ _) ?_
    have h1 : ((subcubicCycleArcs H).filter (fun e => e.1 = p)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.1 ha.1
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨v', -, hv'⟩ := Finset.mem_biUnion.1 hb.1
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hv'
      have := ha.2.trans hb.2.symm
      simp only [subcubicCycleArc, Prod.mk.injEq] at this ⊢
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    have h2 : ((subcubicCycleArcs H).filter (fun e => e.2 = p)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.1 ha.1
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨v', -, hv'⟩ := Finset.mem_biUnion.1 hb.1
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hv'
      have := ha.2.trans hb.2.symm
      simp only [subcubicCycleArc, Prod.mk.injEq] at this ⊢
      obtain ⟨rfl, h⟩ := this
      have := Paper.Lib.EmbedStage1Intro.succ_mod_inj (Finset.mem_range.1 hi)
        (Finset.mem_range.1 hi') h
      subst this; simp
    omega
  have ha : ((H.arcs.image (addedArc α)).filter (fun e => e.1 = p ∨ e.2 = p)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha.1
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hb.1
    by_contra hne
    have hee : e ≠ e' := fun h => hne (by rw [h])
    have := hdis e he e' he' hee
    rw [Finset.disjoint_left] at this
    apply this (a := p)
    · rcases ha.2 with h | h <;> simp [← h]
    · rcases hb.2 with h | h <;> simp [← h]
  omega

/-- `lem:subcubic`, line 6235: `s_v = max(3, d_v) ≤ 3 + d_v`. -/
theorem lem_subcubic.step_sv : Paper.Statements.lem_subcubic.step_sv := by
  intro W _ H v _
  unfold subcubicLen; exact max_le (by omega) (by omega)

/-- `lem:subcubic`, line 6235: `∑_v d_v = 2|E(H)|`. An arc with end `v` has `v` as its tail or as its
head, not both (no loops), and every arc has its tail and its head in `V(H)`. -/
theorem lem_subcubic.step_handshake : Paper.Statements.lem_subcubic.step_handshake := by
  intro W _ H
  have h1 : ∀ v, totalDeg H v = (H.arcs.filter (fun e => e.1 = v)).card +
      (H.arcs.filter (fun e => e.2 = v)).card := by
    intro v; unfold totalDeg; rw [Finset.filter_or]
    refine Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun e he h1 h2 => ?_)
    exact H.loopless e he (h1.trans h2.symm)
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_add_distrib]
  have e1 : ∑ v ∈ H.verts, (H.arcs.filter (fun e => e.1 = v)).card = H.arcs.card :=
    (Finset.card_eq_sum_card_fiberwise (fun e he => (H.arcs_sub e he).1)).symm
  have e2 : ∑ v ∈ H.verts, (H.arcs.filter (fun e => e.2 = v)).card = H.arcs.card :=
    (Finset.card_eq_sum_card_fiberwise (fun e he => (H.arcs_sub e he).2)).symm
  omega

/-- `lem:subcubic`, lines 6235-6240: the two displayed chains, from `s_v ≤ 3 + d_v`
(`lem_subcubic.step_sv`) and `∑_v d_v = 2|E(H)|` (`lem_subcubic.step_handshake`); the count of the arcs
uses that the constructed arcs are pairwise distinct (`lem_subcubic.no_loops_parallel`). -/
theorem lem_subcubic.counts (h₁ : Paper.Statements.lem_subcubic.no_loops_parallel)
    (hsv : Paper.Statements.lem_subcubic.step_sv)
    (hhs : Paper.Statements.lem_subcubic.step_handshake) :
    Paper.Statements.lem_subcubic.counts := by
  intro W _ H α
  obtain ⟨-, -, hinj1, hinj2, hdisj⟩ := h₁ W H α
  have hV : (H3 H α).verts.card ≤ ∑ v ∈ H.verts, subcubicLen H v := by
    show (subcubicVerts H).card ≤ _
    unfold subcubicVerts
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun v _ => ?_)
    exact le_trans Finset.card_image_le (by simp)
  have hd : ∑ v ∈ H.verts, totalDeg H v = 2 * H.arcs.card := hhs W H
  have hV2 : (H3 H α).verts.card ≤ 3 * H.verts.card + 2 * H.arcs.card := by
    refine le_trans hV (le_trans (Finset.sum_le_sum fun v hv => hsv W H v hv) ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    omega
  have hE : (H3 H α).arcs.card = (H3 H α).verts.card + H.arcs.card := by
    show (subcubicCycleArcs H ∪ H.arcs.image (addedArc α)).card = (subcubicVerts H).card + _
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj2]
    congr 1
    have : subcubicCycleArcs H = (subcubicVerts H).image (fun p => subcubicCycleArc H p.1 p.2) := by
      unfold subcubicCycleArcs subcubicVerts
      rw [Finset.biUnion_image]
      refine Finset.biUnion_congr rfl fun v _ => ?_
      rw [Finset.image_image]; rfl
    rw [this, Finset.card_image_of_injOn hinj1]
  refine ⟨hV2, by unfold kH; omega, hE, by unfold kH; omega⟩

theorem lem_subcubic (h₁ : Paper.Statements.lem_subcubic.no_loops_parallel)
    (h₂ : Paper.Statements.lem_subcubic.degree) (h₃ : Paper.Statements.lem_subcubic.counts) :
    Paper.Statements.lem_subcubic := by
  intro W _ H α
  obtain ⟨-, hdis, hpar⟩ := h₁ W H α
  obtain ⟨c1, c2, c3, c4⟩ := h₃ W H α
  exact ⟨hpar, c1.trans c2, c3 ▸ c4, hdis, h₂ W H α⟩


theorem sec_embed.rw12_conventions : Paper.Statements.sec_embed.rw12_conventions := by
  intro U _ _ Γ _ r c i
  ext e
  simp only [Finset.mem_filter]
  refine and_congr_right fun he => ?_
  induction e using Sym2.ind with
  | h u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have hne : c u ≠ c v := c.valid he
    constructor
    · intro h
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h
      have : x ∈ Finset.univ.filter (fun y => y ∈ s(u, v) ∧ c y = i) := by
        rw [hx]; exact Finset.mem_singleton_self x
      rw [Finset.mem_filter] at this
      exact ⟨x, this.2.1, this.2.2⟩
    · rintro ⟨x, hx, hc⟩
      rw [Finset.card_eq_one]
      refine ⟨x, ?_⟩
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Sym2.mem_iff] at hx ⊢
      constructor
      · rintro ⟨hy, hcy⟩
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rfl
        · exact absurd (hc.trans hcy.symm) hne
        · exact absurd (hcy.trans hc.symm) hne
        · rfl
      · rintro rfl; exact ⟨hx, hc⟩

theorem prop_indep_transversal (h₁ : Paper.Cited.RW12_lem_4_2)
    (h₂ : Paper.Statements.sec_embed.rw12_conventions) :
    Paper.Statements.prop_indep_transversal := by
  intro U _ _ Γ _ r c t ht hV hm
  refine h₁ U Γ r c t ht hV fun i => ?_
  rw [h₂ U Γ r c i]; exact hm i


/-- Proof of `cor:weight`, lines 6262-6264: the root paths of `def:node-system` from `z_i` to a vertex
`s ∈ Dep_i` and from a vertex `t ∈ Arr_j` to `z_j`, together with `R`, concatenate to a walk from `z_i`
to `z_j` in `D_i ∪ R ∪ D_j` ("`R` extends to a walk"; the concatenation is a walk by
`sec_prelim_digraphs.concat_wd`, tacit use), which contains a path from `z_i` to `z_j` by
`obs:walk-path`. -/
theorem cor_weight.hat_path (h₁ : Paper.Statements.obs_walk_path)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.cor_weight.hat_path := by
  intro V _ D n N hN i j R hR hxy
  obtain ⟨⟨s, hs, hRs⟩, ⟨t, ht, hRt⟩⟩ := hxy
  have hiF : (N.carrier i).IsSubgraph (((N.carrier i).union (listGraph R)).union (N.carrier j)) :=
    Paper.Lib.IsSubgraph.trans (Paper.Lib.isSubgraph_union_left _ _)
      (Paper.Lib.isSubgraph_union_left _ _)
  have hRF : (listGraph R).IsSubgraph (((N.carrier i).union (listGraph R)).union (N.carrier j)) :=
    Paper.Lib.IsSubgraph.trans (Paper.Lib.isSubgraph_union_right _ _)
      (Paper.Lib.isSubgraph_union_left _ _)
  have hjF : (N.carrier j).IsSubgraph (((N.carrier i).union (listGraph R)).union (N.carrier j)) :=
    Paper.Lib.isSubgraph_union_right _ _
  obtain ⟨Q1, hQ1, hQ1s, hQ1e⟩ := hN.2.2.2.2.2 i s hs
  obtain ⟨Q2, hQ2, hQ2s, hQ2e⟩ := hN.2.2.2.2.1 j t ht
  have hW1 := Paper.Lib.IsWalk.mono hiF hQ1.1
  have hW2 := Paper.Lib.IsWalk.mono hRF (Paper.Lib.IsWalk.isWalk_listGraph hR.1)
  have hW3 := Paper.Lib.IsWalk.mono hjF hQ2.1
  obtain ⟨hW12, hW12s, hW12e⟩ := hcw V _ Q1 R s hW1 hW2 hQ1e hRs
  obtain ⟨hW, hWs, hWe⟩ := hcw V _ (concat Q1 R) Q2 t hW12 hW3 (hW12e t hRt) hQ2s
  obtain ⟨Q, hQ, hQs, hQe, -, -⟩ := h₁ V _ _ _ _ hW (hWs _ (hW12s _ hQ1s)) (hWe _ hQ2e)
  exact ⟨Q, hQ, hQs, hQe⟩

theorem cor_weight.embed_disjoint : Paper.Statements.cor_weight.embed_disjoint := by
  intro W _ H α n d V _ D N hN x hx R hR Rs Q hRs hind hQ a ha b hb hab
  have hsub : ∀ c ∈ (H3 H α).arcs, ∀ v ∈ Q c, v ∈ (N.carrier (x c.1)).verts ∨ v ∈ Rs c ∨
      v ∈ (N.carrier (x c.2)).verts := by
    intro c hc v hv
    have := Paper.Lib.IsPath.mem_verts (hQ c hc).1 hv
    simp only [Digraph.union, Finset.mem_union, List.mem_toFinset, listGraph] at this
    tauto
  obtain ⟨h11, h12, h21, h22⟩ := (Paper.Lib.EmbedStage1Intro.nonIncident_iff a b).1 hab
  have ha' := (H3 H α).arcs_sub a ha
  have hb' := (H3 H α).arcs_sub b hb
  have cd : ∀ i j : Fin n, i ≠ j → ∀ v, v ∈ (N.carrier i).verts → v ∉ (N.carrier j).verts :=
    fun i j hij v hi hj => Finset.disjoint_left.1 (hN.2.2.1 i j hij) hi hj
  have av : ∀ c ∈ (H3 H α).arcs, ∀ h : Fin n, h ≠ x c.1 → h ≠ x c.2 → ∀ v, v ∈ Rs c →
      v ∉ (N.carrier h).verts := fun c hc h h1 h2 v hv =>
    Finset.disjoint_left.1 (((hR c hc).2 (Rs c) (hRs c hc)).2.2 h h1 h2) (List.mem_toFinset.2 hv)
  have n11 := hx.ne ha'.1 hb'.1 h11
  have n12 := hx.ne ha'.1 hb'.2 h12
  have n21 := hx.ne ha'.2 hb'.1 h21
  have n22 := hx.ne ha'.2 hb'.2 h22
  have key : (Q a).toFinset ∩ (Q b).toFinset ⊆ (Rs a).toFinset ∩ (Rs b).toFinset := by
    intro v hv
    rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hv
    rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset]
    rcases hsub a ha v hv.1 with h1 | h1 | h1 <;> rcases hsub b hb v hv.2 with h2 | h2 | h2
    · exact absurd h2 (cd _ _ n11 v h1)
    · exact absurd h1 (av b hb _ n11 n12 v h2)
    · exact absurd h2 (cd _ _ n12 v h1)
    · exact absurd h2 (av a ha _ (Ne.symm n11) (Ne.symm n21) v h1)
    · exact ⟨h1, h2⟩
    · exact absurd h2 (av a ha _ (Ne.symm n12) (Ne.symm n22) v h1)
    · exact absurd h2 (cd _ _ n21 v h1)
    · exact absurd h1 (av b hb _ n21 n22 v h2)
    · exact absurd h2 (cd _ _ n22 v h1)
  refine ⟨key, ?_⟩
  rw [Finset.disjoint_iff_inter_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have := key hv
  rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at this
  exact hind a ha b hb hab ⟨v, this.1, this.2⟩

theorem cor_weight.trim_expansion (h₁ : Paper.Statements.cor_weight.upsilon)
    (h₂ : Paper.Statements.cor_weight.trim_props) : Paper.Statements.cor_weight.trim_expansion := by
  intro W _ H α n V _ D z x Q hQ hdis
  obtain ⟨hU1, hU2, -⟩ := h₁ W H α n V D z x Q hQ hdis
  obtain ⟨hP, hPdis⟩ := h₂ W H α n V D z x Q hQ hdis
  refine ⟨hU1, hU2, fun e he => (hP e he).1, hPdis, fun e he => ?_⟩
  obtain ⟨-, -, ⟨s, hs, hPs, hsu⟩, ⟨t, ht, hPt, htu⟩, hav⟩ := hP e he
  refine ⟨⟨s, hs, hPs⟩, ⟨t, ht, hPt⟩, fun v hv hvU => ?_⟩
  obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.1 hvU
  by_cases h1 : y = e.1
  · subst h1; left; rw [hsu v hv hvy]; exact hPs
  by_cases h2 : y = e.2
  · subst h2; right; rw [htu v hv hvy]; exact hPt
  · exact absurd hvy (Finset.disjoint_left.1 (hav y hy h1 h2) (List.mem_toFinset.2 hv))


theorem cor_weight.added_arc_paths (h₁ : Paper.Statements.cor_weight.upsilon) :
    Paper.Statements.cor_weight.added_arc_paths := by
  intro W _ H α n V _ D z x Q hQ hdis e he
  have hU := h₁ W H α n V D z x Q hQ hdis
  have hu := (H.arcs_sub e he).1
  have hv := (H.arcs_sub e he).2
  have hne : e.1 ≠ e.2 := H.loopless e he
  have hadd : addedArc α e ∈ (H3 H α).arcs :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
  have hcyc : ∀ y ∈ H.verts, ∀ m < subcubicLen H y, subcubicCycleArc H y m ∈ (H3 H α).arcs ∧
      subcubicCycleArc H y m ∈ subcubicCycleArcsOf H y := fun y hy m hm =>
    ⟨Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨y, hy,
      Finset.mem_image.2 ⟨m, Finset.mem_range.2 hm, rfl⟩⟩),
      Finset.mem_image.2 ⟨m, Finset.mem_range.2 hm, rfl⟩⟩
  have hmemU : ∀ y b w, b ∈ subcubicCycleArcsOf H y → w ∈ Q b → w ∈ (embedUpsilon H Q y).verts :=
    fun y b w hb hw => Finset.mem_biUnion.2 ⟨b, hb, List.mem_toFinset.2 hw⟩
  refine ⟨?_, ?_, ?_, hne, hU.2.1 _ hu _ hv hne⟩
  · intro y hy hy1 hy2
    rw [Finset.disjoint_right]
    intro w hw hwQ
    obtain ⟨b, hb, hwb⟩ := Finset.mem_biUnion.1 hw
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hb
    have hbH3 := (hcyc y hy m (Finset.mem_range.1 hm)).1
    have hni : NonIncident (addedArc α e) (subcubicCycleArc H y m) := by
      rw [Paper.Lib.EmbedStage1Intro.nonIncident_iff]
      simp only [addedArc, subcubicCycleArc, ne_eq, Prod.mk.injEq, not_and]
      exact ⟨fun h => absurd h.symm hy1, fun h => absurd h.symm hy1,
        fun h => absurd h.symm hy2, fun h => absurd h.symm hy2⟩
    exact Finset.disjoint_left.1 (hdis _ hadd _ hbH3 hni) hwQ hwb
  · have hi := α.idx_lt e he e.1 (Or.inl rfl)
    obtain ⟨hb, hb'⟩ := hcyc e.1 hu _ hi
    refine ⟨z (x (e.1, α.idx e e.1)), hmemU _ _ _ hb' (Paper.Lib.StartsAt.mem (hQ _ hb).2.1), (hQ _ hadd).2.1⟩
  · have hi := α.idx_lt e he e.2 (Or.inr rfl)
    have h3 := subcubicLen_ge_three H e.2
    obtain ⟨m, hm, hm'⟩ : ∃ m, m < subcubicLen H e.2 ∧ (m + 1) % subcubicLen H e.2 = α.idx e e.2 := by
      rcases Nat.eq_zero_or_pos (α.idx e e.2) with h0 | h0
      · refine ⟨subcubicLen H e.2 - 1, by omega, ?_⟩
        rw [h0, show subcubicLen H e.2 - 1 + 1 = subcubicLen H e.2 by omega, Nat.mod_self]
      · refine ⟨α.idx e e.2 - 1, by omega, ?_⟩
        rw [show α.idx e e.2 - 1 + 1 = α.idx e e.2 by omega, Nat.mod_eq_of_lt hi]
    obtain ⟨hb, hb'⟩ := hcyc e.2 hv m hm
    have hend : EndsAt (Q (subcubicCycleArc H e.2 m)) (z (x (e.2, α.idx e e.2))) := by
      have := (hQ _ hb).2.2
      rwa [show (subcubicCycleArc H e.2 m).2 = (e.2, α.idx e e.2) by
        simp only [subcubicCycleArc, hm']] at this
    refine ⟨z (x (e.2, α.idx e e.2)), hmemU _ _ _ hb' (Paper.Lib.EndsAt.mem hend), (hQ _ hadd).2.2⟩

theorem cor_weight.trim_props (h₁ : Paper.Statements.cor_weight.upsilon)
    (h₂ : Paper.Statements.cor_weight.added_arc_paths) (h₃ : Paper.Statements.def_trim.starts_in)
    (h₄ : Paper.Statements.def_trim.wd) (h₅ : Paper.Statements.sec_prelim_digraphs.trim_meets)
    (h₆ : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.cor_weight.trim_props := by
  intro W _ H α n V _ D z x Q hQ hdis
  have hU := h₁ W H α n V D z x Q hQ hdis
  have hsub : ∀ e ∈ H.arcs, IsPath D (embedP α Q e) ∧
      (embedP α Q e).toFinset ⊆ (Q (addedArc α e)).toFinset ∧
      TrimHyp (Q (addedArc α e)) (embedUpsilon H Q e.1).verts (embedUpsilon H Q e.2).verts := by
    intro e he
    have hadd : addedArc α e ∈ (H3 H α).arcs :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
    obtain ⟨-, ⟨s, hs, hQs⟩, ⟨t, ht, hQt⟩, -, hUdis⟩ := h₂ W H α n V D z x Q hQ hdis e he
    have hQp := (hQ _ hadd).1
    have hT := h₃ V D _ _ _ hQp hUdis ⟨s, hs, hQs⟩ ⟨t, Paper.Lib.EndsAt.mem hQt, ht⟩
    obtain ⟨x', y', -, -, hlast, -, hprec, heq⟩ := h₄ V D _ _ _ s hQp hT hQs
    have hx' : x' ∈ Q (addedArc α e) := Paper.Lib.mem_of_mem_subpath hlast.1
    obtain ⟨hP, -, -, hPsub⟩ := h₆ V D _ x' y' hQp hx' (Or.inr hprec)
    unfold embedP
    rw [heq]
    exact ⟨hP, hPsub.1, hT⟩
  refine ⟨fun e he => ?_, ?_⟩
  · obtain ⟨hP, hPsub, hT⟩ := hsub e he
    obtain ⟨hav, -, -, -, -⟩ := h₂ W H α n V D z x Q hQ hdis e he
    have hadd : addedArc α e ∈ (H3 H α).arcs :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
    obtain ⟨hS, hT'⟩ := h₅ V D _ _ _ (hQ _ hadd).1 hT
    refine ⟨hP, hPsub, hS, hT', fun y hy hy1 hy2 => ?_⟩
    exact Finset.disjoint_of_subset_left hPsub (hav y hy hy1 hy2)
  · intro e he e' he' hne
    exact Finset.disjoint_of_subset_left (hsub e he).2.1
      (Finset.disjoint_of_subset_right (hsub e' he').2.1 (hU.2.2 e he e' he' hne))


/-- Proof of `cor:weight`, lines 6284-6288. `Υ_v` is a subgraph of `D` as a union of paths of `D`
(`sec_prelim_digraphs.path_subgraph`, tacit use). The paths of the arcs of `Z_v` run from
`z_{x(v,m)}` to `z_{x(v,m+1 mod s)}`; they concatenate in the order of `Z_v` to a closed walk, so every
two vertices of `Υ_v` are joined by a walk of `Υ_v` and hence reachable
(`sec_prelim_digraphs.concat_wd` for the concatenations, `sec_prelim_digraphs.reach_iff_walk` for
"walk implies reachable", `sec_prelim_digraphs.reach_self` for the first root: the paper's "and so
`Υ_v` is ... strongly connected" uses that reachability is given by walks, `obs:walk-path`). The
disjointness assertions come from (`eq:embed-disjoint`) and from `lem:subcubic` ("distinct added arcs
have no common end"). -/
theorem cor_weight.upsilon (h₁ : Paper.Statements.lem_subcubic)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd)
    (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) :
    Paper.Statements.cor_weight.upsilon := by
  intro W _ H α n V _ D z x Q hQ hdis
  have hcyc : ∀ y ∈ H.verts, ∀ m < subcubicLen H y, subcubicCycleArc H y m ∈ (H3 H α).arcs ∧
      subcubicCycleArc H y m ∈ subcubicCycleArcsOf H y := fun y hy m hm =>
    ⟨Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨y, hy,
      Finset.mem_image.2 ⟨m, Finset.mem_range.2 hm, rfl⟩⟩),
      Finset.mem_image.2 ⟨m, Finset.mem_range.2 hm, rfl⟩⟩
  have hofZ : ∀ y ∈ H.verts, ∀ a ∈ subcubicCycleArcsOf H y, a ∈ (H3 H α).arcs := by
    intro y hy a ha
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ha
    exact (hcyc y hy m (Finset.mem_range.1 hm)).1
  refine ⟨fun v hv => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact Paper.Lib.biUnion_isSubgraph fun a ha =>
      Paper.Lib.IsPath.listGraph_isSubgraph hps (hQ a (hofZ v hv a ha)).1
  · -- strong connectivity along the closed walk of the paths of the arcs of `Z_v`
    set s := subcubicLen H v with hs
    have h3 : 3 ≤ s := subcubicLen_ge_three H v
    have hwalk : ∀ m < s, IsWalk (embedUpsilon H Q v) (Q (subcubicCycleArc H v m)) := fun m hm =>
      Paper.Lib.IsWalk.mono (Paper.Lib.isSubgraph_biUnion (hcyc v hv m hm).2)
        (Paper.Lib.IsWalk.isWalk_listGraph (hQ _ (hcyc v hv m hm).1).1.1)
    have hstart : ∀ m < s, StartsAt (Q (subcubicCycleArc H v m)) (z (x (v, m))) :=
      fun m hm => (hQ _ (hcyc v hv m hm).1).2.1
    have hend : ∀ m < s, EndsAt (Q (subcubicCycleArc H v m)) (z (x (v, (m + 1) % s))) :=
      fun m hm => (hQ _ (hcyc v hv m hm).1).2.2
    have hstep : ∀ m < s, Reachable (embedUpsilon H Q v) (z (x (v, m))) (z (x (v, (m + 1) % s))) :=
      fun m hm => Paper.Lib.IsWalk.reachable hrw (hwalk m hm) (hstart m hm) (hend m hm)
    have hr0 : z (x (v, 0)) ∈ (embedUpsilon H Q v).verts :=
      Finset.mem_biUnion.2 ⟨_, (hcyc v hv 0 (by omega)).2,
        List.mem_toFinset.2 (Paper.Lib.StartsAt.mem (hstart 0 (by omega)))⟩
    have hfrom0 : ∀ m < s, Reachable (embedUpsilon H Q v) (z (x (v, 0))) (z (x (v, m))) := by
      intro m hm
      induction m with
      | zero => exact Paper.Lib.Reachable.refl hrs hr0
      | succ m ih =>
        have := hstep m (by omega)
        rw [Nat.mod_eq_of_lt hm] at this
        exact Paper.Lib.Reachable.trans hrw hcw (ih (by omega)) this
    have hto0 : ∀ m < s, Reachable (embedUpsilon H Q v) (z (x (v, m))) (z (x (v, 0))) := by
      have hlast : Reachable (embedUpsilon H Q v) (z (x (v, s - 1))) (z (x (v, 0))) := by
        have := hstep (s - 1) (by omega)
        rwa [show s - 1 + 1 = s by omega, Nat.mod_self] at this
      intro m hm
      obtain ⟨k, rfl⟩ : ∃ k, m = s - 1 - k := ⟨s - 1 - m, by omega⟩
      induction k with
      | zero => simpa using hlast
      | succ k ih =>
        by_cases hk : s - 1 - k = 0
        · have : s - 1 - (k + 1) = 0 := by omega
          rw [this]; exact Paper.Lib.Reachable.refl hrs hr0
        · have := hstep (s - 1 - (k + 1)) (by omega)
          rw [show s - 1 - (k + 1) + 1 = s - 1 - k by omega, Nat.mod_eq_of_lt (by omega)] at this
          exact Paper.Lib.Reachable.trans hrw hcw this (ih (by omega))
    refine ⟨⟨_, hr0⟩, fun u hu u' hu' => ?_⟩
    obtain ⟨a, ha, hua⟩ := Finset.mem_biUnion.1 hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hb, hub⟩ := Finset.mem_biUnion.1 hu'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
    rw [Finset.mem_range] at hi hj
    have r1 := Paper.Lib.IsWalk.reachable_to_of_mem hrw (hwalk i hi) (hend i hi) (List.mem_toFinset.1 hua)
    have r2 := hto0 _ (Nat.mod_lt _ (by omega) : (i + 1) % s < s)
    have r3 := hfrom0 j hj
    have r4 := Paper.Lib.IsWalk.reachable_of_mem hrw (hwalk j hj) (hstart j hj) (List.mem_toFinset.1 hub)
    exact Paper.Lib.Reachable.trans hrw hcw (Paper.Lib.Reachable.trans hrw hcw r1 r2)
      (Paper.Lib.Reachable.trans hrw hcw r3 r4)
  · intro u hu v hv huv
    unfold VDisjoint
    rw [Finset.disjoint_left]
    intro w hwu hwv
    obtain ⟨a, ha, hwa⟩ := Finset.mem_biUnion.1 hwu
    obtain ⟨b, hb, hwb⟩ := Finset.mem_biUnion.1 hwv
    have hni : NonIncident a b := by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
      rw [Paper.Lib.EmbedStage1Intro.nonIncident_iff]
      simp only [subcubicCycleArc, ne_eq, Prod.mk.injEq, not_and]
      exact ⟨fun h => absurd h huv, fun h => absurd h huv, fun h => absurd h huv,
        fun h => absurd h huv⟩
    exact Finset.disjoint_left.1 (hdis a (hofZ u hu a ha) b (hofZ v hv b hb) hni) hwa hwb
  · intro e he e' he' hne
    exact hdis _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)) _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he')) ((h₁ W H α).2.2.2.1 e he e' he' hne)


open scoped Classical in
theorem cor_weight.gamma_coloring : Paper.Statements.cor_weight.gamma_coloring := by
  intro U V _ _ E R d hR
  have hmemE : ∀ x : conflictVerts E R, x.1.1 ∈ E := fun x => by
    obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.1 x.2
    obtain ⟨Q, -, hQ⟩ := Finset.mem_image.1 hx
    rw [← hQ]; exact ha
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy heq
    exact not_nonIncident_self _ (heq ▸ hxy.1)
  · intro a ha
    rw [← hR a ha]
    unfold conflictClass
    refine Finset.card_bij (fun x _ => x.1.2) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.1 x.2
      obtain ⟨Q, hQ, hQx⟩ := Finset.mem_image.1 hxb
      rw [← hQx] at hx ⊢
      simp only at hx ⊢
      rw [← hx.2]; exact hQ
    · intro x hx y hy hxy
      rw [Finset.mem_filter] at hx hy
      exact Subtype.ext (Prod.ext (hx.2.trans hy.2.symm) hxy)
    · intro Q hQ
      have hmem : (a, Q) ∈ conflictVerts E R :=
        Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image.2 ⟨Q, hQ, rfl⟩⟩
      exact ⟨⟨(a, Q), hmem⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · let e := E.equivFin
    let β : Fin E.card → U × U := fun i => (e.symm i).1
    let c : conflictVerts E R → Fin E.card := fun x => e ⟨x.1.1, hmemE x⟩
    have hc : ∀ x i, c x = i ↔ x.1.1 = β i := by
      intro x i
      constructor
      · intro h; simp only [β, ← h, c, Equiv.symm_apply_apply]
      · intro h
        simp only [c]
        rw [show (⟨x.1.1, hmemE x⟩ : E) = e.symm i from Subtype.ext h, Equiv.apply_symm_apply]
    refine ⟨SimpleGraph.Coloring.mk c ?_, β, ?_, fun x i => hc x i⟩
    · intro x y hxy hcxy
      apply not_nonIncident_self y.1.1
      have : x.1.1 = y.1.1 := by
        have h1 := (hc x (c y)).1 hcxy
        have h2 := (hc y (c y)).1 rfl
        rw [h1, h2]
      rw [← this]
      exact this ▸ hxy.1
    · refine ⟨fun i _ => (e.symm i).2, fun i _ j _ hij => e.symm.injective (Subtype.ext hij), ?_⟩
      intro a ha
      exact ⟨e ⟨a, ha⟩, Set.mem_univ _, by simp [β]⟩


open scoped Classical in
theorem cor_weight.edge_count (h₁ : Paper.Statements.lem_subcubic)
    (h₂ : Paper.Statements.cor_weight.gamma_coloring) : Paper.Statements.cor_weight.edge_count := by
  intro W _ H hH α d hd V _ R hR hmeet a ha
  have hk : 1 ≤ kH H := Paper.Lib.EmbedStage1Intro.one_le_kH H hH
  have hkR : (0 : ℝ) < kH H := by exact_mod_cast hk
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hE3 : (H3 H α).arcs.card ≤ 3 * kH H := (h₁ W H α).2.2.1
  set E := (H3 H α).arcs with hEdef
  set F := E.filter (fun b => NonIncident a b) with hFdef
  have hF : F.card < 3 * kH H := by
    refine lt_of_lt_of_le (Finset.card_lt_card ?_) hE3
    refine (Finset.filter_ssubset).2 ⟨a, ha, not_nonIncident_self a⟩
  have hmemE : ∀ x : conflictVerts E R, x.1.1 ∈ E ∧ x.1.2 ∈ R x.1.1 := fun x => by
    obtain ⟨b, hb, hx⟩ := Finset.mem_biUnion.1 x.2
    obtain ⟨Q, hQ, hQx⟩ := Finset.mem_image.1 hx
    rw [← hQx]; exact ⟨hb, hQ⟩
  -- the edges with an end in `V_a` inject into the meeting pairs of `a` and the arcs of `F`
  let T := F.biUnion (fun b => (meetPairs (R a) (R b)).image (fun pq => (b, pq)))
  let f : Sym2 (conflictVerts E R) → ((W × ℕ) × (W × ℕ)) × (List V × List V) := fun e =>
    if h : ∃ y ∈ e, y.1.1 = a then
      ((Sym2.Mem.other h.choose_spec.1).1.1, (h.choose.1.2, (Sym2.Mem.other h.choose_spec.1).1.2))
    else (a, ([], []))
  have hfe : ∀ e (h : ∃ y ∈ e, y.1.1 = a), f e =
      ((Sym2.Mem.other h.choose_spec.1).1.1, (h.choose.1.2, (Sym2.Mem.other h.choose_spec.1).1.2)) :=
    fun e h => by simp only [f]; exact dite_eq_left_of_eq_true (eq_true h)
  have hcard : ((conflictGraph E R).edgeFinset.filter (fun e => ∃ y ∈ e, y.1.1 = a)).card ≤
      T.card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro e he
      rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      obtain ⟨he, h⟩ := he
      rw [hfe e h]
      have hspec := h.choose_spec
      set y := h.choose
      set z := Sym2.Mem.other hspec.1
      have hyz : s(y, z) = e := Sym2.other_spec hspec.1
      rw [← hyz, SimpleGraph.mem_edgeSet] at he
      obtain ⟨hni, hm⟩ := he
      rw [hspec.2] at hni
      simp only [T, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_image]
      refine ⟨z.1.1, Finset.mem_filter.2 ⟨(hmemE z).1, hni⟩, (y.1.2, z.1.2), ?_, rfl⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, (hmemE z).2⟩, hm⟩
      have := (hmemE y).2
      rwa [hspec.2] at this
    · intro e he e' he' hff
      rw [Finset.mem_coe, Finset.mem_filter] at he he'
      rw [hfe e he.2, hfe e' he'.2] at hff
      have hs := he.2.choose_spec
      have hs' := he'.2.choose_spec
      have hyz : s(he.2.choose, Sym2.Mem.other hs.1) = e := Sym2.other_spec hs.1
      have hyz' : s(he'.2.choose, Sym2.Mem.other hs'.1) = e' := Sym2.other_spec hs'.1
      simp only [Prod.mk.injEq] at hff
      obtain ⟨hz1, hy2, hz2⟩ := hff
      have hy : he.2.choose = he'.2.choose :=
        Subtype.ext (Prod.ext (hs.2.trans hs'.2.symm) hy2)
      have hz : Sym2.Mem.other hs.1 = Sym2.Mem.other hs'.1 := Subtype.ext (Prod.ext hz1 hz2)
      exact hyz.symm.trans ((congrArg₂ (fun p q => s(p, q)) hy hz).trans hyz')
  have hT : T.card ≤ ∑ b ∈ F, (meetPairs (R a) (R b)).card :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun b _ => Finset.card_image_le)
  have hsum : (∑ b ∈ F, ((meetPairs (R a) (R b)).card : ℝ)) ≤
      F.card * ((d : ℝ) ^ 2 / (128 * (kH H : ℝ))) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun b hb =>
      hmeet a ha b (Finset.mem_filter.1 hb).1 (Finset.mem_filter.1 hb).2
  have hFR : (F.card : ℝ) ≤ 3 * kH H := by exact_mod_cast hF.le
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨hF, ?_, by positivity, ?_⟩
  · calc (((conflictGraph E R).edgeFinset.filter (fun e => ∃ y ∈ e, y.1.1 = a)).card : ℝ)
        ≤ (T.card : ℝ) := by exact_mod_cast hcard
      _ ≤ ∑ b ∈ F, ((meetPairs (R a) (R b)).card : ℝ) := by exact_mod_cast hT
      _ ≤ F.card * ((d : ℝ) ^ 2 / (128 * (kH H : ℝ))) := hsum
      _ ≤ (3 * kH H) * ((d : ℝ) ^ 2 / (128 * (kH H : ℝ))) :=
          mul_le_mul_of_nonneg_right hFR (by positivity)
      _ = 3 * (d : ℝ) ^ 2 / 128 := by field_simp
  · rw [(h₂ (W × ℕ) V E R d hR).2.1 a ha]
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    have : (3 : ℝ) * d ^ 2 / 128 * (2 * Real.exp 1) = d * d * (6 * Real.exp 1 / 128) := by ring
    rw [this]
    have h6 : 6 * Real.exp 1 / 128 < 1 := by rw [div_lt_one (by norm_num)]; linarith
    have hdd : (0 : ℝ) < d * d := by positivity
    calc d * d * (6 * Real.exp 1 / 128) < d * d * 1 := mul_lt_mul_of_pos_left h6 hdd
      _ = d * d := mul_one _


open scoped Classical in
theorem cor_weight.transversal (h₁ : Paper.Statements.prop_indep_transversal)
    (h₂ : Paper.Statements.cor_weight.gamma_coloring) (h₃ : Paper.Statements.cor_weight.edge_count) :
    Paper.Statements.cor_weight.transversal := by
  intro W _ H hH α d hd V _ R hR hmeet
  set E := (H3 H α).arcs with hEdef
  obtain ⟨-, hcard, c, β, hβ, hc⟩ := h₂ (W × ℕ) V E R d hR
  have hEC := h₃ W H hH α d hd V R hR hmeet
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have he0 := Real.exp_pos 1
  have hclass : ∀ i : Fin E.card,
      Finset.univ.filter (fun x => c x = i) = conflictClass E R (β i) := by
    intro i; unfold conflictClass; exact Finset.filter_congr (fun x _ => hc x i)
  have hβE : ∀ i, β i ∈ E := fun i => hβ.1 (Set.mem_univ i)
  have hmemE : ∀ x : conflictVerts E R, x.1.2 ∈ R x.1.1 := fun x => by
    obtain ⟨b, hb, hx⟩ := Finset.mem_biUnion.1 x.2
    obtain ⟨Q, hQ, hQx⟩ := Finset.mem_image.1 hx
    rw [← hQx]; exact hQ
  obtain ⟨xs, hxs, hind⟩ := h₁ (conflictVerts E R) (conflictGraph E R) E.card c
    ((d : ℝ) / (2 * Real.exp 1)) (by positivity) (fun i => by
      rw [hclass i, hcard (β i) (hβE i)]
      apply le_of_eq; field_simp) (fun i => by
      rw [hclass i]
      have h := hEC (β i) (hβE i)
      have h' := le_of_lt (lt_of_le_of_lt h.2.1 h.2.2.2)
      convert h' using 3
      ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, hc]
      exact Iff.rfl)
  have hsurj : ∀ a ∈ E, ∃ i, β i = a := fun a ha => by
    obtain ⟨i, -, hi⟩ := hβ.2.2 ha; exact ⟨i, hi⟩
  choose ι hι using hsurj
  have h1 : ∀ a (ha : a ∈ E), (xs (ι a ha)).1.1 = a := fun a ha => by
    rw [(hc _ _).1 (hxs (ι a ha)), hι a ha]
  refine ⟨fun a => if ha : a ∈ E then (xs (ι a ha)).1.2 else [], fun a ha => ?_, ?_⟩
  · simp only [ha, dite_true]
    have := hmemE (xs (ι a ha)); rwa [h1 a ha] at this
  · rintro a ha b hb hab ⟨v, hva, hvb⟩
    simp only [ha, hb, dite_true] at hva hvb
    have hne : xs (ι a ha) ≠ xs (ι b hb) := by
      intro h
      have : a = b := by rw [← h1 a ha, ← h1 b hb, h]
      exact not_nonIncident_self a (this ▸ hab)
    exact hind (Set.mem_range_self _) (Set.mem_range_self _) hne
      ⟨by rw [h1 a ha, h1 b hb]; exact hab, v, hva, hvb⟩


/-- `cor:weight`, lines 6260-6298: choose the routes `R_a` (`cor_weight.transversal`), the paths
`Q_a = R̂_a` (`cor_weight.hat_path`), which are paths of `D` because `D_{x_p} ∪ R_a ∪ D_{x_q} ⊆ D` (the
route `R_a`, regarded as a subgraph, is a subgraph of `D`: `sec_prelim_digraphs.path_subgraph`, tacit
use), are pairwise disjoint for non-incident arcs (`cor_weight.embed_disjoint`), and the `Υ_v` and the
trims form an `H`-expansion (`cor_weight.trim_expansion`). -/
theorem cor_weight (h₁ : Paper.Statements.cor_weight.hat_path)
    (h₂ : Paper.Statements.cor_weight.transversal) (h₃ : Paper.Statements.cor_weight.embed_disjoint)
    (h₄ : Paper.Statements.cor_weight.trim_expansion)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) : Paper.Statements.cor_weight := by
  intro W _ H hH α n d hn hd V _ D N hN x hx R hR hmeet
  obtain ⟨Rs, hRs, hind⟩ := h₂ W H hH α d hd V R (fun a ha => (hR a ha).1) hmeet
  have hQex : ∀ a ∈ (H3 H α).arcs, ∃ Q,
      IsPath (((N.carrier (x a.1)).union (listGraph (Rs a))).union (N.carrier (x a.2))) Q ∧
      StartsAt Q (N.root (x a.1)) ∧ EndsAt Q (N.root (x a.2)) := fun a ha =>
    h₁ V D n N hN (x a.1) (x a.2) (Rs a) ((hR a ha).2 _ (hRs a ha)).1
      ((hR a ha).2 _ (hRs a ha)).2.1
  choose! Q hQ using hQex
  have hdisj := h₃ W H α n d V D N hN x hx R hR Rs Q hRs hind hQ
  have hQD : ∀ a ∈ (H3 H α).arcs, IsPath D (Q a) ∧ StartsAt (Q a) (N.root (x a.1)) ∧
      EndsAt (Q a) (N.root (x a.2)) := by
    intro a ha
    refine ⟨Paper.Lib.IsPath.mono ?_ (hQ a ha).1, (hQ a ha).2⟩
    exact Paper.Lib.union_isSubgraph (Paper.Lib.union_isSubgraph (hN.2.1 _)
      (Paper.Lib.IsPath.listGraph_isSubgraph hps ((hR a ha).2 _ (hRs a ha)).1)) (hN.2.1 _)
  exact ⟨embedUpsilon H Q, embedP α Q,
    h₄ W H α n V D N.root x Q hQD (fun a ha b hb hab => (hdisj a ha b hb hab).2)⟩

end Paper.Proofs
