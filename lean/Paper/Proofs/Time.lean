import Paper.Statements.Time
import Paper.Statements.PrelimDigraphs
import Paper.Statements.PrelimTextbook
import Paper.Cited.KawarabayashiK15Lem215
import Paper.Lib.Time
import Paper.Lib.PrelimDigraphs

/-!
# Proofs of the claims of Section 4 (`sec:time`), except the explicit figures

Each theorem `Paper.Proofs.X` proves `Paper.Statements.X` from the claims that the paper's proof of
`X` uses (its hypotheses). The claims about the explicit digraphs of the figures are proved in
`Paper.Proofs.Time_2`.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib Paper.Lib.Time

/-! ### Section introduction -/

/-- Lines 4051-4052, from `lem:order-at-cut` (i)-(iii) and "every cut is closed" (line 4211). -/
theorem sec_time.intro_summary (hi : Paper.Statements.lem_order_at_cut.i)
    (hii : Paper.Statements.lem_order_at_cut.ii) (hiii : Paper.Statements.lem_order_at_cut.iii)
    (hcc : Paper.Statements.sec_time_cuts.cut_closed) : Paper.Statements.sec_time.intro_summary := by
  intro V _ D G R hG hR Ω hΩ
  have h3 := hiii V D G R Ω hG hR hΩ.1 hΩ
  refine ⟨fun Q hQ => (hii V D G R Ω hG hR hΩ.1 Q hQ (h3.1 Q hQ)).1, h3.2.2, fun Q hQ hX => ?_⟩
  exact hi V D G R Ω hG hR hΩ.1 (hcc V D G R Ω hG hR hΩ) Q hQ hX

/-! ### Minimal linkages -/

/-- Line 4069. The direction "not minimal ⇒ such a linkage exists" uses `obs:full-linkage` (the
linkage of `Γ - e` of order `|𝓡|` has exactly the starts `st(𝓡)` and the ends `en(𝓡)`), with
`|st(𝓡)| = |en(𝓡)| = |𝓡|` (Section 3.1, line 3296). -/
theorem sec_time_minimal.in_other_words (hfull : Paper.Statements.obs_full_linkage)
    (hcard : Paper.Statements.sec_prelim_digraphs.linkage_card) :
    Paper.Statements.sec_time_minimal.in_other_words := by
  intro V _ D G R hG hR
  constructor
  · rintro hmin ⟨L, hL, ⟨hc, hs, hen⟩, e, heR, heG, heL⟩
    apply hmin e heR heG
    have hne : e.1 ≠ e.2 := (linkGraph R).loopless e heR
    have hLe : IsLinkage ((linkUnion R G).deleteArc e) L := by
      refine ⟨fun Q hQ => isPath_deleteArc_iff.2 ⟨hL.1 Q hQ, fun he => heL ?_⟩, hL.2⟩
      exact mem_linkGraph_arcs.2 ⟨Q, hQ, mem_listGraph_arcs.2 ⟨he, hne⟩⟩
    refine ⟨L, ⟨hLe, fun Q hQ => ?_⟩, hc⟩
    have hxy := (IsLinkage.isXYLinkage_starts_ends hLe).2 Q hQ
    rw [hs, hen] at hxy
    exact hxy
  · intro hno e heR heG ⟨L, hL, hLc⟩
    apply hno
    have hs := hcard V D R hR
    obtain ⟨hst, hen⟩ := hfull V _ (starts R) (ends R) R.card L hs.1 hs.2 hL hLc
    refine ⟨L, IsLinkage.mono (deleteArc_isSubgraph _ e) hL.1, ⟨hLc, hst, hen⟩, e, heR, heG, ?_⟩
    intro heL
    obtain ⟨Q, hQ, heQ⟩ := mem_linkGraph_arcs.1 heL
    exact (isPath_deleteArc_iff.1 (hL.1.1 Q hQ)).2 (mem_listGraph_arcs.1 heQ).1

/-! ### `lem:reroute-exists` -/

/-- `lem:reroute-exists`, from the three steps of its proof; the first part is the second part with
`G₀ = G`. -/
theorem lem_reroute_exists (hc : Paper.Statements.lem_reroute_exists.step_choice)
    (hG : Paper.Statements.lem_reroute_exists.step_G)
    (hG0 : Paper.Statements.lem_reroute_exists.step_G0) : Paper.Statements.lem_reroute_exists := by
  intro V _ D G R hGD hR
  have key : ∀ G₀ : Digraph V, G₀.IsSubgraph G → ∃ R', IsRerouting R G R' ∧ IsMinimalWrt G₀ R' := by
    intro G₀ hG₀
    obtain ⟨R', hR'L, hR'S, hmin1, hmin2⟩ := hc V D G G₀ R hGD hG₀ hR
    refine ⟨R', ⟨hR'L, hR'S, ?_⟩, ?_⟩
    · by_contra hn
      obtain ⟨L, hL, hLS, hlt⟩ := hG V D G R R' hGD hR hR'L hR'S hn
      exact absurd (hmin1 L hL hLS) (not_le.2 hlt)
    · by_contra hn
      obtain ⟨L, hL, hLS, h1, h2⟩ := hG0 V D G G₀ R R' hGD hG₀ hR hR'L hR'S hn
      exact absurd (hmin2 L hL hLS (le_antisymm h1 (hmin1 L hL hLS))) (not_le.2 h2)
  exact ⟨(key G (isSubgraph_refl G)).imp fun R' h => h.1, key⟩

/-- Proof of `lem:reroute-exists`, the choice of `𝓡'` (lexicographic minimum; `𝓡` is a candidate). -/
theorem lem_reroute_exists.step_choice : Paper.Statements.lem_reroute_exists.step_choice := by
  intro V _ D G G₀ R hGD hG₀ hR
  classical
  let C : Finset (List V) → Prop := fun L => IsLinkage (linkUnion R G) L ∧ SameOrderTerminals R L
  let a : Finset (List V) → ℕ := fun L => ((linkGraph L).arcs \ G.arcs).card
  let b : Finset (List V) → ℕ := fun L => ((linkGraph L).arcs \ G₀.arcs).card
  have hRC : C R := by
    refine ⟨⟨fun Q hQ => IsPath.mono (isSubgraph_union_left _ _) (isPath_linkGraph hQ (hR.1 Q hQ)),
      hR.2⟩, rfl, rfl, rfl⟩
  have hex1 : ∃ n, ∃ L, C L ∧ a L = n := ⟨a R, R, hRC, rfl⟩
  have hex2 : ∃ m, ∃ L, C L ∧ a L = Nat.find hex1 ∧ b L = m := by
    obtain ⟨L, hL, hLa⟩ := Nat.find_spec hex1
    exact ⟨b L, L, hL, hLa, rfl⟩
  obtain ⟨R', hR'C, hR'a, hR'b⟩ := Nat.find_spec hex2
  refine ⟨R', hR'C.1, hR'C.2, fun L hL hLS => ?_, fun L hL hLS hLa => ?_⟩
  · change a R' ≤ a L
    rw [hR'a]
    exact Nat.find_min' hex1 ⟨L, ⟨hL, hLS⟩, rfl⟩
  · change b R' ≤ b L
    rw [hR'b]
    refine Nat.find_min' hex2 ⟨L, ⟨hL, hLS⟩, ?_, rfl⟩
    rw [show a L = a R' from hLa, hR'a]

/-- The digraph `D(𝓡' ∪ G₀)` lies in `D(𝓡 ∪ G)` for a linkage `𝓡'` of `D(𝓡 ∪ G)` and `G₀ ⊆ G` (the
paths of `𝓡'`, regarded as subgraphs, are subgraphs of `D(𝓡 ∪ G)`: Section 3.1, line 3226). -/
private theorem linkUnion_sub (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) {V : Type}
    [DecidableEq V] {R R' : Finset (List V)} {G G₀ : Digraph V}
    (hR' : IsLinkage (linkUnion R G) R') (hG₀ : G₀.IsSubgraph G) :
    (linkUnion R' G₀).IsSubgraph (linkUnion R G) :=
  union_isSubgraph (IsLinkage.linkGraph_isSubgraph hps hR')
    (IsSubgraph.trans hG₀ (isSubgraph_union_right _ _))

private theorem sameOrderTerminals_trans {V : Type} [DecidableEq V] {R R' L : Finset (List V)}
    (h₁ : SameOrderTerminals R R') (h₂ : SameOrderTerminals R' L) : SameOrderTerminals R L :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.trans h₁.2.2⟩

/-- Proof of `lem:reroute-exists`, line 4113, from line 4069 applied to `𝓡'` in `Γ = D(𝓡 ∪ G)`.
Tacit use of `sec_prelim_digraphs.path_subgraph` (Section 3.1, line 3226): the paths of a linkage of
`D(𝓡' ∪ G)`, regarded as subgraphs, lie in it, so the new linkage lives in `D(𝓡 ∪ G)` and its arcs
outside `G` are arcs of `𝓡'`. -/
theorem lem_reroute_exists.step_G (h : Paper.Statements.sec_time_minimal.in_other_words)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.lem_reroute_exists.step_G := by
  intro V _ D G R R' hGD hR hR' hS hn
  have hGΓ : G.IsSubgraph (linkUnion R G) := isSubgraph_union_right _ _
  obtain ⟨L, hL, hLS, e, he, heG, heL⟩ :=
    not_not.1 ((not_congr (h V (linkUnion R G) G R' hGΓ hR')).1 hn)
  have hsub := linkUnion_sub hps hR' (isSubgraph_refl G)
  refine ⟨L, IsLinkage.mono hsub hL, sameOrderTerminals_trans hS hLS, Finset.card_lt_card ?_⟩
  refine Finset.ssubset_iff_of_subset (fun f hf => ?_) |>.2 ⟨e, Finset.mem_sdiff.2 ⟨he, heG⟩,
    fun h' => heL (Finset.mem_sdiff.1 h').1⟩
  obtain ⟨hfL, hfG⟩ := Finset.mem_sdiff.1 hf
  rcases mem_linkUnion_arcs.1 ((IsLinkage.linkGraph_isSubgraph hps hL).2 hfL) with hf' | hf'
  · exact Finset.mem_sdiff.2 ⟨hf', hfG⟩
  · exact absurd hf' hfG

/-- Proof of `lem:reroute-exists`, lines 4114-4115, from line 4069 applied to `𝓡'` and `G₀` in
`Γ = D(𝓡 ∪ G)`. Tacit use of `sec_prelim_digraphs.path_subgraph` (Section 3.1, line 3226), as in
`lem_reroute_exists.step_G`. -/
theorem lem_reroute_exists.step_G0 (h : Paper.Statements.sec_time_minimal.in_other_words)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.lem_reroute_exists.step_G0 := by
  intro V _ D G G₀ R R' hGD hG₀ hR hR' hS hn
  have hG₀Γ : G₀.IsSubgraph (linkUnion R G) := IsSubgraph.trans hG₀ (isSubgraph_union_right _ _)
  obtain ⟨L, hL, hLS, e, he, heG, heL⟩ :=
    not_not.1 ((not_congr (h V (linkUnion R G) G₀ R' hG₀Γ hR')).1 hn)
  have hsub := linkUnion_sub hps hR' hG₀
  have hLarc : ∀ f ∈ (linkGraph L).arcs, f ∈ (linkGraph R').arcs ∨ f ∈ G₀.arcs :=
    fun f hf => mem_linkUnion_arcs.1 ((IsLinkage.linkGraph_isSubgraph hps hL).2 hf)
  refine ⟨L, IsLinkage.mono hsub hL, sameOrderTerminals_trans hS hLS, Finset.card_le_card ?_,
    Finset.card_lt_card ?_⟩
  · intro f hf
    obtain ⟨hfL, hfG⟩ := Finset.mem_sdiff.1 hf
    rcases hLarc f hfL with hf' | hf'
    · exact Finset.mem_sdiff.2 ⟨hf', hfG⟩
    · exact absurd (hG₀.2 hf') hfG
  · refine Finset.ssubset_iff_of_subset (fun f hf => ?_) |>.2 ⟨e, Finset.mem_sdiff.2 ⟨he, heG⟩,
      fun h' => heL (Finset.mem_sdiff.1 h').1⟩
    obtain ⟨hfL, hfG⟩ := Finset.mem_sdiff.1 hf
    rcases hLarc f hfL with hf' | hf'
    · exact Finset.mem_sdiff.2 ⟨hf', hfG⟩
    · exact absurd hf' hfG

/-- Line 4121: rerouting keeps the order and the terminal sets (by definition). -/
theorem sec_time_minimal.rerouting_keeps : Paper.Statements.sec_time_minimal.rerouting_keeps := by
  intro V _ D G R R' _ _ hR'
  exact hR'.2.1

/-! ### The residual digraph -/

/-- Line 4146: every arc of `𝓝` joins a negative and a positive copy. -/
theorem sec_time_cuts.arcs_bipartite : Paper.Statements.sec_time_cuts.arcs_bipartite := by
  intro V _ D G R _ _ a ha
  simp only [Paper.Defs.residual, Finset.mem_union, resN1, resN2, resN3, resN4, Finset.mem_image] at ha
  rcases ha with ((⟨v, _, rfl⟩ | ⟨e, _, rfl⟩) | ⟨v, _, rfl⟩) | ⟨e, _, rfl⟩ <;> simp

/-- Line 4147: "In particular, `𝓝` has no loops." -/
theorem sec_time_cuts.no_loops (hb : Paper.Statements.sec_time_cuts.arcs_bipartite) :
    Paper.Statements.sec_time_cuts.no_loops := by
  intro V _ D G R hG hR a ha h
  exact hb V D G R hG hR a ha (by rw [h])

/-- Line 4148: the entries of `seq(R)` are pairwise distinct, since the vertices of `R` are. -/
theorem sec_time_cuts.seq_distinct : Paper.Statements.sec_time_cuts.seq_distinct := by
  intro V _ D G R _ hR Q hQ
  have h := (hR.1 Q hQ).2
  clear hQ
  induction Q with
  | nil => simp
  | cons v Q ih =>
    rw [List.nodup_cons] at h
    rw [auxSeq_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ih h.2⟩
    · rw [List.mem_cons, not_or]
      exact ⟨by simp [auxNeg, auxPos], fun h' => h.1 (mem_auxSeq.1 h')⟩
    · exact fun h' => h.1 (mem_auxSeq.1 h')

/-! ### The flow interpretation (lines 4152-4156) -/

/-- Lines 4153-4154: the row flow is a feasible flow of `Γ'` with the stated sources and sinks
(in-degree and out-degree of a vertex in `D(𝓡)`). -/
theorem sec_time_cuts.row_flow : Paper.Statements.sec_time_cuts.row_flow := by
  intro V _ D G R hG hR
  set F1 := (linkVerts R).image (fun v => (auxNeg v, auxPos v)) with hF1
  set F2 := (linkGraph R).arcs.image (fun e => (auxPos e.1, auxNeg e.2)) with hF2
  set A := splitArcs (linkUnion R G) with hA
  have hf : ∀ a, rowFlow R a = if a ∈ F1 ∪ F2 then 1 else 0 := fun a => rfl
  have hFA : F1 ∪ F2 ⊆ A :=
    Finset.union_subset_union (Finset.image_subset_image (linkVerts_subset_linkUnion R G))
      (Finset.image_subset_image (fun e he => mem_linkUnion_arcs.2 (Or.inl he)))
  have hsum : ∀ (p : (V × Bool) × (V × Bool) → Prop) [DecidablePred p],
      ∑ a ∈ A.filter p, (rowFlow R a : ℤ) = (((F1 ∪ F2).filter p).card : ℤ) := by
    intro p _
    simp_rw [hf]
    push_cast
    rw [Finset.sum_boole]
    congr 2
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨-, hp⟩, hF⟩; exact ⟨hF, hp⟩
    · rintro ⟨hF, hp⟩; exact ⟨⟨hFA hF, hp⟩, hF⟩
  refine ⟨fun a ha => hFA (by by_contra h; exact ha (by simp [hf, h])), fun a _ => ?_,
    fun w hw => ?_⟩
  · rw [hf]; unfold splitCap; split_ifs <;> omega
  obtain ⟨x, c⟩ := w
  rw [hsum, hsum]
  have hst : starts R ⊆ linkVerts R := starts_subset_linkVerts
  have hen : ends R ⊆ linkVerts R := ends_subset_linkVerts
  have hin := card_filter_snd_linkGraph hR x
  have hout := card_filter_fst_linkGraph hR x
  cases c
  · -- `w = x^-`
    have h1 : (F1 ∪ F2).filter (fun a => a.1 = (x, false)) =
        ((linkVerts R).filter (fun v => v = x)).image (fun v => (auxNeg v, auxPos v)) := by
      rw [Finset.filter_union, hF1, hF2, Finset.filter_image, Finset.filter_image]
      simp [auxNeg, auxPos]
    have h2 : (F1 ∪ F2).filter (fun a => a.2 = (x, false)) =
        ((linkGraph R).arcs.filter (fun e => e.2 = x)).image (fun e => (auxPos e.1, auxNeg e.2)) := by
      rw [Finset.filter_union, hF1, hF2, Finset.filter_image, Finset.filter_image]
      simp [auxNeg, auxPos]
    rw [h1, h2, Finset.card_image_of_injective _ (fun u v h => by simpa using h),
      Finset.card_image_of_injective _ (fun u v h => by
        simp only [auxNeg, auxPos, Prod.mk.injEq] at h; exact Prod.ext h.1.1 h.2.1), hin,
      Finset.filter_eq']
    by_cases hs : x ∈ starts R
    · simp [hst hs, hs, auxNeg, auxPos]
    · by_cases hx : x ∈ linkVerts R <;> simp [hx, hs, auxNeg, auxPos]
  · -- `w = x^+`
    have h1 : (F1 ∪ F2).filter (fun a => a.1 = (x, true)) =
        ((linkGraph R).arcs.filter (fun e => e.1 = x)).image (fun e => (auxPos e.1, auxNeg e.2)) := by
      rw [Finset.filter_union, hF1, hF2, Finset.filter_image, Finset.filter_image]
      simp [auxNeg, auxPos]
    have h2 : (F1 ∪ F2).filter (fun a => a.2 = (x, true)) =
        ((linkVerts R).filter (fun v => v = x)).image (fun v => (auxNeg v, auxPos v)) := by
      rw [Finset.filter_union, hF1, hF2, Finset.filter_image, Finset.filter_image]
      simp [auxNeg, auxPos]
    rw [h1, h2, Finset.card_image_of_injective _ (fun u v h => by
        simp only [auxNeg, auxPos, Prod.mk.injEq] at h; exact Prod.ext h.1.1 h.2.1),
      Finset.card_image_of_injective _ (fun u v h => by simpa using h), hout,
      Finset.filter_eq']
    by_cases he : x ∈ ends R
    · simp [hen he, he, auxNeg, auxPos]
    · by_cases hx : x ∈ linkVerts R <;> simp [hx, he, auxNeg, auxPos]


/-- Lines 4155-4156: `𝓝` is the residual network of the row flow (residual capacities of
[BangJensenG02, (3.7)], case by case on the signs of the two ends). Tacit use of line 4146
(`sec_time_cuts.arcs_bipartite`): no arc of `𝓝` joins two copies of the same sign, and neither does
an arc of the residual network. -/
theorem sec_time_cuts.flow_residual (hab : Paper.Statements.sec_time_cuts.arcs_bipartite) :
    Paper.Statements.sec_time_cuts.flow_residual := by
  intro V _ D G R hG hR
  refine ⟨rfl, ?_⟩
  have hloopΓ : ∀ x, (x, x) ∉ (linkUnion R G).arcs := fun x h => (linkUnion R G).loopless _ h rfl
  have hloopR : ∀ x, (x, x) ∉ (linkGraph R).arcs := fun x h => (linkGraph R).loopless _ h rfl
  have hloopG : ∀ x, (x, x) ∉ G.arcs := fun x h => G.loopless _ h rfl
  have hVR : ∀ x ∈ linkVerts R, x ∈ (linkUnion R G).verts :=
    fun x hx => linkVerts_subset_linkUnion R G hx
  have hER : ∀ x y, (x, y) ∈ (linkGraph R).arcs → (x, y) ∈ (linkUnion R G).arcs :=
    fun x y hf => mem_linkUnion_arcs.2 (Or.inl hf)
  have hEG : ∀ x y, (x, y) ∈ G.arcs → (x, y) ∈ (linkUnion R G).arcs :=
    fun x y hf => mem_linkUnion_arcs.2 (Or.inr hf)
  ext ⟨⟨x, b⟩, ⟨y, c⟩⟩
  rw [mem_residualArcsOf]
  cases b <;> cases c
  · simp only [Prod.swap, not_mem_residual_same hab hG hR, not_mem_splitArcs_same, or_self,
      false_and]
  · rw [mem_residual_neg_pos]
    simp only [Prod.swap, mem_splitArcs_neg_pos, mem_splitArcs_pos_neg, rowFlow_neg_pos,
      rowFlow_pos_neg, splitCap]
    by_cases hxy : x = y
    · subst hxy
      by_cases hx : x ∈ linkVerts R
      · simp [hloopΓ, hloopR, hx, hVR x hx]
      · by_cases hxΓ : x ∈ (linkUnion R G).verts <;> simp [hloopΓ, hloopR, hx, hxΓ]
    · by_cases h : (y, x) ∈ (linkGraph R).arcs
      · simp [hxy, h, hER y x h]
      · simp [hxy, h]
  · rw [mem_residual_pos_neg]
    simp only [Prod.swap, mem_splitArcs_neg_pos, mem_splitArcs_pos_neg, rowFlow_neg_pos,
      rowFlow_pos_neg, splitCap]
    by_cases hxy : x = y
    · subst hxy
      by_cases hx : x ∈ linkVerts R
      · simp [hloopΓ, hloopG, hx, hVR x hx]
      · simp [hloopΓ, hloopG, hx]
    · by_cases hG' : (x, y) ∈ G.arcs
      · by_cases hR' : (x, y) ∈ (linkGraph R).arcs
        · simp [hxy, hG', hR', hEG x y hG', Ne.symm hxy]
        · simp [hxy, hG', hR', hEG x y hG', Ne.symm hxy]
      · by_cases hR' : (x, y) ∈ (linkGraph R).arcs
        · simp [hxy, hG', hR', hER x y hR', Ne.symm hxy]
        · have : (x, y) ∉ (linkUnion R G).arcs := fun h => by
            rcases mem_linkUnion_arcs.1 h with h | h
            · exact hR' h
            · exact hG' h
          simp [hxy, hG', this, Ne.symm hxy]
  · simp only [Prod.swap, not_mem_residual_same hab hG hR, not_mem_splitArcs_same, or_self,
      false_and]


/-! ### Cuts -/

/-- `def:cuts`, line 4201: the two formulations of "closed". -/
theorem def_cuts.closed_iff : Paper.Statements.def_cuts.closed_iff := by
  intro V _ D G R Ω _ _ _
  simp only [Paper.Defs.resN4, Finset.mem_image, Paper.Defs.Leaves]
  constructor
  · intro h e he hu
    by_contra hv
    exact h _ ⟨e, he, rfl⟩ ⟨hu, hv⟩
  · rintro h a ⟨e, he, rfl⟩ ⟨hu, hv⟩
    exact hv (h e he hu)

/-- Line 4211: every cut is closed. -/
theorem sec_time_cuts.cut_closed : Paper.Statements.sec_time_cuts.cut_closed := by
  intro V _ D G R Ω _ _ hΩ
  exact ⟨hΩ.1, fun a ha => hΩ.2 a (resN4_subset R G ha)⟩

/-- Line 4212: what is reachable from a cut lies in the cut. -/
theorem sec_time_cuts.cut_reach_closed : Paper.Statements.sec_time_cuts.cut_reach_closed := by
  intro V _ D G R Ω _ _ hΩ a ha b hab
  obtain ⟨Q, hQ, hQa, hQb⟩ := hab
  exact forall_mem_of_closed (P := fun z => z ∈ Ω) Q a hQa ha
    (fun c hc h1 => by by_contra h2; exact hΩ.2 c (IsPath.mem_arcs hQ hc) ⟨h1, h2⟩) b
    (EndsAt.mem hQb)

/-- `fig:simple-row`, line 4243, from step (ii) of the proof of `lem:order-at-cut` (a vertex of `X(Ω)`
has its negative copy as the last entry of the segment). -/
theorem fig_simple_row.positive_end (h : Paper.Statements.lem_order_at_cut.step_ii_X) :
    Paper.Statements.fig_simple_row.positive_end := by
  intro D G R Ω hG hR hrow hΩ hs ⟨y, hy⟩
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hxQ, hxX⟩ := Finset.mem_inter.1 hx
  have h' := h ℕ D G R Ω hG hR hΩ _ hrow hs x (List.mem_toFinset.1 hxQ) hxX
  rw [hy] at h'
  simp at h'

/-! ### `lem:order-at-cut` -/

/-- `lem:order-at-cut` (i): from step (i) of its proof and `obs:prefix` (i) ("that is"). -/
theorem lem_order_at_cut.i (hs : Paper.Statements.lem_order_at_cut.step_i_suffix)
    (hp : Paper.Statements.obs_prefix.i) : Paper.Statements.lem_order_at_cut.i := by
  intro V _ D G R Ω hG hR hΩ hcl Q hQ hX
  refine ((hp V G Q hQ _).2).2 ⟨Finset.inter_subset_left, fun x hx y hxy => ?_⟩
  have hy := hs V D G R Ω hG hR hcl Q hQ hX x y hxy (Finset.mem_inter.1 hx).2
  exact Finset.mem_inter.2 ⟨List.mem_toFinset.2 (Precedes.mem_right hxy), hy⟩

/-- `lem:order-at-cut` (ii): from the three steps of its proof. -/
theorem lem_order_at_cut.ii (hseg : Paper.Statements.lem_order_at_cut.step_ii_segment)
    (hpre : Paper.Statements.lem_order_at_cut.step_ii_prefix)
    (hX : Paper.Statements.lem_order_at_cut.step_ii_X) : Paper.Statements.lem_order_at_cut.ii := by
  intro V _ D G R Ω hG hR hΩ Q hQ hsimp
  obtain ⟨k, -, b, -, hs⟩ := hseg V D G R Ω hG hR hΩ Q hQ hsimp
  have hpre' := hpre V D G R Ω hG hR hΩ Q hQ hsimp
  have hXl := hX V D G R Ω hG hR hΩ Q hQ hsimp
  refine ⟨hpre'.2, ?_, fun x hxQ hxX => ⟨?_, fun y hyx => ?_⟩⟩
  · rw [Finset.card_le_one]
    intro a ha c hc
    have h1 := hXl a (List.mem_toFinset.1 (Finset.mem_inter.1 ha).1) (Finset.mem_inter.1 ha).2
    have h2 := hXl c (List.mem_toFinset.1 (Finset.mem_inter.1 hc).1) (Finset.mem_inter.1 hc).2
    rw [h1] at h2
    simpa using h2
  · intro hxB
    simp only [xSet, befSet, Finset.mem_filter] at hxX hxB
    exact hxX.2.2 hxB.2
  · obtain ⟨-, i, j, hij, hi, hj⟩ := hyx
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
    simp only [xSet, Finset.mem_filter] at hxX
    have h1 := (hs j hj').1.1 hxX.2.1
    have h2 : ¬ j < k := fun h => hxX.2.2 ((hs j hj').2.2 h)
    have hyP : auxPos Q[i] ∈ Ω := (hs i hi').2.2 (by omega)
    exact Finset.mem_filter.2 ⟨linkVerts_subset_linkUnion R G
      (mem_linkVerts_of_mem hQ (List.getElem_mem hi')), hyP⟩

/-- `lem:order-at-cut` (iii): from the three steps of its proof. -/
theorem lem_order_at_cut.iii (hs : Paper.Statements.lem_order_at_cut.step_iii_simple)
    (hX : Paper.Statements.lem_order_at_cut.step_iii_X_rows)
    (hc : Paper.Statements.lem_order_at_cut.step_iii_card) :
    Paper.Statements.lem_order_at_cut.iii := by
  intro V _ D G R Ω hG hR _ hcut
  exact ⟨fun Q hQ => (hs V D G R Ω hG hR hcut Q hQ).2, hX V D G R Ω hG hR hcut,
    hc V D G R Ω hG hR hcut⟩

/-- Proof of `lem:order-at-cut` (i), lines 4260-4262. -/
theorem lem_order_at_cut.step_i_arc : Paper.Statements.lem_order_at_cut.step_i_arc := by
  intro V _ D G R Ω hG hR hcl Q hQ hX x y hxy hx
  have hxyG : (x, y) ∈ G.arcs := IsPath.mem_arcs hQ hxy
  have hy : auxNeg y ∈ Ω := by
    by_contra hy
    exact hcl.2 (auxPos x, auxNeg y) (Finset.mem_image.2 ⟨(x, y), hxyG, rfl⟩)
      ⟨(Finset.mem_filter.1 hx).2, hy⟩
  have hyΓ : y ∈ (linkUnion R G).verts := verts_subset_linkUnion R G (G.arcs_sub _ hxyG).2
  have hyX : y ∉ xSet R G Ω := fun h => by
    have : y ∈ Q.toFinset ∩ xSet R G Ω :=
      Finset.mem_inter.2 ⟨List.mem_toFinset.2 (snd_mem_of_mem_listArcs hxy), h⟩
    rw [hX] at this
    simp at this
  have hyP : auxPos y ∈ Ω := by
    by_contra h
    exact hyX (Finset.mem_filter.2 ⟨hyΓ, hy, h⟩)
  exact Finset.mem_filter.2 ⟨hyΓ, hyP⟩

/-- Proof of `lem:order-at-cut` (i), line 4263 (first half), from lines 4260-4262 along the path. -/
theorem lem_order_at_cut.step_i_suffix (ha : Paper.Statements.lem_order_at_cut.step_i_arc) :
    Paper.Statements.lem_order_at_cut.step_i_suffix := by
  intro V _ D G R Ω hG hR hcl Q hQ hX x y hxy hx
  exact precedes_closed (P := fun z => z ∈ befSet R G Ω)
    (fun e he h1 => ha V D G R Ω hG hR hcl Q hQ hX e.1 e.2 he h1) hxy hx

/-- Proof of `lem:order-at-cut` (ii), lines 4266-4267: the shape of the initial segment. -/
theorem lem_order_at_cut.step_ii_segment : Paper.Statements.lem_order_at_cut.step_ii_segment := by
  intro V _ D G R Ω hG hR hΩ Q hQ ⟨L, hL, hLs⟩
  rw [length_auxSeq] at hL
  refine ⟨L / 2, by omega, decide (L % 2 = 1), fun hb => by simp at hb; omega,
    fun i hi => ⟨?_, ?_⟩⟩
  · have h := hLs (2 * i) (by rw [length_auxSeq]; omega)
    rw [getElem_auxSeq_even] at h
    rw [h, decide_eq_true_eq]
    omega
  · have h := hLs (2 * i + 1) (by rw [length_auxSeq]; omega)
    rw [getElem_auxSeq_odd] at h
    rw [h]
    omega

/-- Proof of `lem:order-at-cut` (ii), line 4268. -/
theorem lem_order_at_cut.step_ii_prefix (hseg : Paper.Statements.lem_order_at_cut.step_ii_segment) :
    Paper.Statements.lem_order_at_cut.step_ii_prefix := by
  intro V _ D G R Ω hG hR hΩ Q hQ hsimp
  obtain ⟨k, hk, b, -, hs⟩ := hseg V D G R Ω hG hR hΩ Q hQ hsimp
  have hQn := (hR.1 Q hQ).2
  have hmemΓ : ∀ x ∈ Q, x ∈ (linkUnion R G).verts :=
    fun x hx => linkVerts_subset_linkUnion R G (mem_linkVerts_of_mem hQ hx)
  have hpos : ∀ x ∈ Q, (auxPos x ∈ Ω ↔ Q.idxOf x < k) := by
    intro x hx
    have hlt := List.idxOf_lt_length_of_mem hx
    have := (hs _ hlt).2
    rwa [List.getElem_idxOf] at this
  have hneg : ∀ x ∈ Q, auxPos x ∈ Ω → auxNeg x ∈ Ω := by
    intro x hx hp
    have hlt := List.idxOf_lt_length_of_mem hx
    have := (hs _ hlt).1
    rw [List.getElem_idxOf] at this
    exact this.2 (Or.inl ((hpos x hx).1 hp))
  refine ⟨fun x hx => ?_, k, hk, ?_⟩
  · simp only [befSet, Finset.mem_filter]
    exact ⟨fun h => ⟨hneg x hx h.2, h.2⟩, fun h => ⟨hmemΓ x hx, h.2⟩⟩
  · ext x
    simp only [Finset.mem_inter, List.mem_toFinset, befSet, Finset.mem_filter]
    rw [mem_take_iff_idxOf_lt hQn]
    constructor
    · rintro ⟨hx, -, hp⟩
      exact ⟨hx, (hpos x hx).1 hp⟩
    · rintro ⟨hx, hlt⟩
      exact ⟨hx, hmemΓ x hx, (hpos x hx).2 hlt⟩

/-- Proof of `lem:order-at-cut` (ii), line 4269. -/
theorem lem_order_at_cut.step_ii_X (hseg : Paper.Statements.lem_order_at_cut.step_ii_segment) :
    Paper.Statements.lem_order_at_cut.step_ii_X := by
  intro V _ D G R Ω hG hR hΩ Q hQ hsimp x hxQ hxX
  obtain ⟨k, hk, b, hb, hs⟩ := hseg V D G R Ω hG hR hΩ Q hQ hsimp
  simp only [xSet, Finset.mem_filter] at hxX
  have hj : Q.idxOf x < Q.length := List.idxOf_lt_length_of_mem hxQ
  have hQj : Q[Q.idxOf x] = x := List.getElem_idxOf hj
  have h1 := (hs _ hj).1.1 (by rw [hQj]; exact hxX.2.1)
  have h2 : ¬ Q.idxOf x < k := fun h => hxX.2.2 (by rw [← hQj]; exact (hs _ hj).2.2 h)
  have hjk : Q.idxOf x = k ∧ b = true := by
    rcases h1 with h | ⟨hb', hk'⟩
    · exact absurd h h2
    · exact ⟨hk', hb'⟩
  obtain ⟨hjk, rfl⟩ := hjk
  have hfil : (auxSeq Q).filter (fun a => decide (a ∈ Ω)) = (auxSeq Q).take (2 * k + 1) := by
    apply filter_eq_take
    intro i hi
    rw [length_auxSeq] at hi
    simp only [decide_eq_true_eq]
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · rw [getElem_auxSeq_even, (hs m (by omega)).1]
      simp only [true_and]
      omega
    · rw [getElem_auxSeq_odd, (hs m (by omega)).2]
      omega
  subst hjk
  rw [hfil, List.getLast?_take]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [getElem?_auxSeq_even, List.getElem?_eq_getElem hj]
  simp only [Option.map_some, hQj, Option.some_or]

/-- Proof of `lem:order-at-cut` (iii), line 4273: the arcs of types (N1) and (N2) of a row form a path
traversing `seq(R)` backward (its entries are distinct by line 4148). -/
theorem lem_order_at_cut.step_iii_backpath (hsd : Paper.Statements.sec_time_cuts.seq_distinct) :
    Paper.Statements.lem_order_at_cut.step_iii_backpath := by
  intro V _ D G R hG hR Q hQ
  have hQp := hR.1 Q hQ
  have hnd := hsd V D G R hG hR Q hQ
  have harcs : (listArcs (auxSeq Q).reverse).toFinset =
      Q.toFinset.image (fun v => (auxPos v, auxNeg v)) ∪
        (listArcs Q).toFinset.image (fun e => (auxNeg e.2, auxPos e.1)) := by
    ext a
    simp only [List.mem_toFinset, mem_listArcs_reverse, mem_listArcs_auxSeq, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro (⟨v, hv, h⟩ | ⟨e, he, h⟩)
      · exact Or.inl ⟨v, hv, by rw [← Prod.swap_swap a, h]; rfl⟩
      · exact Or.inr ⟨e, he, by rw [← Prod.swap_swap a, h]; rfl⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩)
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨e, he, rfl⟩
  refine ⟨⟨isWalk_iff_listArcs.2 ⟨?_, ?_, fun a ha => ?_⟩, List.nodup_reverse.2 hnd⟩, harcs⟩
  · intro h
    rw [List.reverse_eq_nil_iff] at h
    obtain ⟨v, T, hvT⟩ := List.exists_cons_of_ne_nil (IsPath.ne_nil hQp)
    rw [hvT, auxSeq_cons] at h
    simp at h
  · intro w hw
    rw [List.mem_reverse] at hw
    obtain ⟨x, c⟩ := w
    exact mem_residual_verts.2
      (linkVerts_subset_linkUnion R G (mem_linkVerts_of_mem hQ (mem_auxSeq.1 hw)))
  · have ha' : a ∈ (listArcs (auxSeq Q).reverse).toFinset := List.mem_toFinset.2 ha
    rw [harcs] at ha'
    rcases Finset.mem_union.1 ha' with h | h
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
      exact resN1_subset R G (Finset.mem_image.2
        ⟨v, mem_linkVerts_of_mem hQ (List.mem_toFinset.1 hv), rfl⟩)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h
      have he' := List.mem_toFinset.1 he
      exact resN2_subset R G (Finset.mem_image.2 ⟨e, mem_linkGraph_arcs.2
        ⟨Q, hQ, mem_listGraph_arcs.2 ⟨he', IsWalk.fst_ne_snd hQp.1 he'⟩⟩, rfl⟩)

/-- Proof of `lem:order-at-cut` (iii), line 4274: entries before an entry of the cut lie in the cut
(they are reachable along the backward path of line 4273: the part of this path from `b` to `a` is a
path of `𝓝`), so the row is simple. Tacit use of `sec_prelim_digraphs.subpath_wd`: that part, a
subpath of the backward path, is a path. -/
theorem lem_order_at_cut.step_iii_simple (hbp : Paper.Statements.lem_order_at_cut.step_iii_backpath)
    (hcr : Paper.Statements.sec_time_cuts.cut_reach_closed)
    (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_order_at_cut.step_iii_simple := by
  intro V _ D G R Ω hG hR hΩ Q hQ
  have hbp' := (hbp V D G R hG hR Q hQ).1
  have hcb : ∀ a b, ComesBefore Q a b → b ∈ Ω → a ∈ Ω := by
    rintro a b ⟨i, j, hij, hi, hj⟩ hb
    have hj' : j < (auxSeq Q).length := (List.getElem?_eq_some_iff.1 hj).1
    set T := (auxSeq Q).reverse.drop ((auxSeq Q).length - 1 - j) with hT
    have hTl : T.length = j + 1 := by
      rw [hT, List.length_drop, List.length_reverse]; omega
    have hP : IsPath (residual R G) (T.take (j - i + 1)) :=
      PrelimDigraphs.isPath_take hsw
        (PrelimDigraphs.isPath_drop hsw hbp' (by simp only [List.length_reverse]; omega)) (by omega)
    have hst : StartsAt (T.take (j - i + 1)) b := by
      rw [startsAt_take (by omega), hT, startsAt_drop, List.getElem?_reverse (by omega),
        show (auxSeq Q).length - 1 - ((auxSeq Q).length - 1 - j) = j by omega]
      exact hj
    have hen : EndsAt (T.take (j - i + 1)) a := by
      rw [endsAt_take (by omega) (by omega), Nat.add_sub_cancel, hT, List.getElem?_drop,
        List.getElem?_reverse (by omega),
        show (auxSeq Q).length - 1 - ((auxSeq Q).length - 1 - j + (j - i)) = i by omega]
      exact hi
    exact hcr V D G R Ω hG hR hΩ b hb a (IsPath.reachable hP hst hen)
  refine ⟨hcb, ?_⟩
  obtain ⟨L, hL, hLs⟩ := exists_initial_segment (auxSeq Q).length
    (fun i => ∃ h : i < (auxSeq Q).length, (auxSeq Q)[i] ∈ Ω) (by
      rintro i j hij hj ⟨hj', hjΩ⟩
      exact ⟨by omega, hcb _ _ ⟨i, j, hij, List.getElem?_eq_getElem _,
        List.getElem?_eq_getElem _⟩ hjΩ⟩)
  exact ⟨L, hL, fun i hi => ⟨fun h => (hLs i hi).1 ⟨hi, h⟩, fun h => ((hLs i hi).2 h).2⟩⟩

/-- Proof of `lem:order-at-cut` (iii), lines 4275-4276: `X(Ω) ⊆ V(𝓡)`. -/
theorem lem_order_at_cut.step_iii_X_rows : Paper.Statements.lem_order_at_cut.step_iii_X_rows := by
  intro V _ D G R Ω hG hR hΩ x hx
  simp only [xSet, Finset.mem_filter] at hx
  by_contra hxR
  exact hΩ.2 (auxNeg x, auxPos x)
    (resN3_subset R G (Finset.mem_image.2 ⟨x, Finset.mem_sdiff.2 ⟨hx.1, hxR⟩, rfl⟩))
    ⟨hx.2.1, hx.2.2⟩

/-- Proof of `lem:order-at-cut` (iii), line 4276: `|X(Ω)| ≤ r`, by (ii) for each (simple) row. -/
theorem lem_order_at_cut.step_iii_card (hsimp : Paper.Statements.lem_order_at_cut.step_iii_simple)
    (hii : Paper.Statements.lem_order_at_cut.ii)
    (hXr : Paper.Statements.lem_order_at_cut.step_iii_X_rows) :
    Paper.Statements.lem_order_at_cut.step_iii_card := by
  intro V _ D G R Ω hG hR hΩ
  have hsub : xSet R G Ω ⊆ R.biUnion (fun Q => Q.toFinset ∩ xSet R G Ω) := by
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := mem_linkVerts.1 (hXr V D G R Ω hG hR hΩ hx)
    exact Finset.mem_biUnion.2 ⟨Q, hQ, Finset.mem_inter.2 ⟨List.mem_toFinset.2 hxQ, hx⟩⟩
  calc (xSet R G Ω).card ≤ (R.biUnion (fun Q => Q.toFinset ∩ xSet R G Ω)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ Q ∈ R, (Q.toFinset ∩ xSet R G Ω).card := Finset.card_biUnion_le
    _ ≤ ∑ _Q ∈ R, 1 := Finset.sum_le_sum (fun Q hQ =>
        (hii V D G R Ω hG hR hΩ.1 Q hQ ((hsimp V D G R Ω hG hR hΩ Q hQ).2)).2.1)
    _ = R.card := by simp

/-! ### `lem:chain-of-cuts` -/

/-- `lem:chain-of-cuts`, from steps 1-3 of its proof and the ordering of the strong components
(Section 3.2, line 3444). -/
theorem lem_chain_of_cuts (h1 : Paper.Statements.lem_chain_of_cuts.step_1)
    (h2 : Paper.Statements.lem_chain_of_cuts.step_2_topological_chain)
    (h3 : Paper.Statements.lem_chain_of_cuts.step_3_index)
    (hsco : Paper.Statements.sec_prelim_textbook.strong_component_order) :
    Paper.Statements.lem_chain_of_cuts := by
  intro V _ D G R hG hR hmin
  obtain ⟨Ks, hnd, hmem, hord⟩ := hsco (V × Bool) (residual R G)
  let M := Ks.length
  let K : ℕ → Finset (V × Bool) := fun i => if h : M - i < M then Ks[M - i] else ∅
  have hKi : ∀ i ∈ Finset.Icc 1 M, ∃ h : M - i < M, K i = Ks[M - i] := by
    intro i hi
    have hi' := Finset.mem_Icc.1 hi
    have hlt : M - i < M := by omega
    exact ⟨hlt, by simp only [K, hlt, ↓reduceDIte]⟩
  have hK : lem_chain_of_cuts.IsComponentOrder (residual R G) M K := by
    refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_, fun X hX => ?_, fun i hi j hj hne => ?_⟩
    · obtain ⟨h, hK⟩ := hKi i hi
      rw [hK]
      exact (hmem _).1 (List.getElem_mem h)
    · obtain ⟨h, hKi'⟩ := hKi i hi
      obtain ⟨h', hKj'⟩ := hKi j hj
      rw [hKi', hKj', List.Nodup.getElem_inj_iff hnd] at hij
      have := Finset.mem_Icc.1 hi
      have := Finset.mem_Icc.1 hj
      omega
    · obtain ⟨n, hn, hnX⟩ := List.mem_iff_getElem.1 ((hmem X).2 hX)
      refine ⟨M - n, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      obtain ⟨h, hK⟩ := hKi (M - n) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      rw [hK]
      simp only [show M - (M - n) = n by omega]
      exact hnX
    · intro a ha b hb hab
      obtain ⟨h, hKi'⟩ := hKi i hi
      obtain ⟨h', hKj'⟩ := hKi j hj
      rw [hKi'] at ha
      rw [hKj'] at hb
      have := hord (M - i) (M - j) h h' (by
        have := Finset.mem_Icc.1 hi
        have := Finset.mem_Icc.1 hj
        omega) (a, b) hab ha hb
      have := Finset.mem_Icc.1 hi
      have := Finset.mem_Icc.1 hj
      omega
  exact ⟨M, lem_chain_of_cuts.unionUpTo K, h2 V D G R M K hG hR hK,
    fun e he heG => h3 V D G R M K hG hR hK e he heG (h1 V D G R hG hR hmin e he heG)⟩

/-- Proof of `lem:chain-of-cuts`, step 1 (line 4352), from its sub-steps 1a-1g. -/
theorem lem_chain_of_cuts.step_1 (h1a : Paper.Statements.lem_chain_of_cuts.step_1a_no_linkage)
    (h1b : Paper.Statements.lem_chain_of_cuts.step_1b_separator)
    (h1c : Paper.Statements.lem_chain_of_cuts.step_1c_one_per_row)
    (h1d : Paper.Statements.lem_chain_of_cuts.step_1d_Z_no_end)
    (h1e : Paper.Statements.lem_chain_of_cuts.step_1e_rows_in_Z)
    (h1f : Paper.Statements.lem_chain_of_cuts.step_1f_cut)
    (h1g : Paper.Statements.lem_chain_of_cuts.step_1g_separates) :
    Paper.Statements.lem_chain_of_cuts.step_1 := by
  intro V _ D G R hG hR hmin e he heG
  obtain ⟨Re, hRe, heRe⟩ := mem_linkGraph_arcs.1 he
  have hno := h1a V D G R hG hR hmin e he heG
  obtain ⟨S, hS, hSc⟩ := h1b V D G R e hG hR he heG hno
  obtain ⟨hone, hSsub⟩ := h1c V D G R e Re S hG hR hRe heRe heG hS hSc
  have hZ := h1d V D G R e S hG hR he heG hS
  have hclaim := h1e V D G R e Re S hG hR hRe heRe heG hS hone hSsub hZ
  have hcut := h1f V D G R e Re S hG hR hRe heRe heG hS hone hSsub hclaim
  exact (h1g V D G R e Re S hG hR hRe heRe heG hSsub hclaim hcut).2.2

/-- Proof of `lem:chain-of-cuts`, lines 4353-4354: the definition of `G`-minimal. -/
theorem lem_chain_of_cuts.step_1a_no_linkage :
    Paper.Statements.lem_chain_of_cuts.step_1a_no_linkage := by
  intro V _ D G R hG hR hmin e he heG
  exact hmin e he heG

/-- Proof of `lem:chain-of-cuts`, line 4355: Menger's Theorem. -/
theorem lem_chain_of_cuts.step_1b_separator (hmen : Paper.Statements.prop_menger) :
    Paper.Statements.lem_chain_of_cuts.step_1b_separator := by
  intro V _ D G R e hG hR he heG hno
  have hX : starts R ⊆ ((linkUnion R G).deleteArc e).verts :=
    starts_subset_linkVerts.trans (linkVerts_subset_linkUnion R G)
  have hY : ends R ⊆ ((linkUnion R G).deleteArc e).verts :=
    ends_subset_linkVerts.trans (linkVerts_subset_linkUnion R G)
  have h := (not_congr (hmen V _ (starts R) (ends R) R.card hX hY)).1 hno
  push Not at h
  obtain ⟨Z, -, hZs, hlt⟩ := h
  exact ⟨Z, hZs, by omega⟩

/-- A row other than `R_e` is a path of `Γ - e`. -/
private theorem row_path_deleteArc {V : Type} [DecidableEq V] {D G : Digraph V}
    {R : Finset (List V)} {e : V × V} {Re Q : List V} (hR : IsLinkage D R) (hRe : Re ∈ R)
    (heRe : e ∈ (listGraph Re).arcs) (hQ : Q ∈ R) (hQRe : Q ≠ Re) :
    IsPath ((linkUnion R G).deleteArc e) Q := by
  have hQΓ : IsPath (linkUnion R G) Q :=
    IsPath.mono (isSubgraph_union_left _ _) (isPath_linkGraph hQ (hR.1 Q hQ))
  have he1 : e.1 ∈ Re := fst_mem_of_mem_listArcs (mem_listGraph_arcs.1 heRe).1
  refine isPath_deleteArc_iff.2 ⟨hQΓ, fun h => ?_⟩
  exact Finset.disjoint_left.1 (hR.2 hQ hRe hQRe) (List.mem_toFinset.2 (fst_mem_of_mem_listArcs h))
    (List.mem_toFinset.2 he1)

/-- A row as an `st(𝓡)`-`en(𝓡)`-path. -/
private theorem row_isXYPath {V : Type} [DecidableEq V] {D : Digraph V} {R : Finset (List V)}
    {Q : List V} (hR : IsLinkage D R) (hQ : Q ∈ R) : IsXYPath (starts R) (ends R) Q :=
  (IsLinkage.isXYLinkage_starts_ends hR).2 Q hQ

/-- Proof of `lem:chain-of-cuts`, lines 4356-4358 (pigeonhole). -/
theorem lem_chain_of_cuts.step_1c_one_per_row :
    Paper.Statements.lem_chain_of_cuts.step_1c_one_per_row := by
  intro V _ D G R e Re S hG hR hRe heRe heG hS hSc
  set T := R.erase Re with hT
  let f : List V → ℕ := fun Q => (Q.toFinset ∩ S).card
  have hmeet : ∀ Q ∈ T, ∃ x ∈ Q, x ∈ S := by
    intro Q hQ
    obtain ⟨hQRe, hQR⟩ := Finset.mem_erase.1 hQ
    by_contra hno
    push Not at hno
    have hQS : IsPath (((linkUnion R G).deleteArc e).deleteVerts S) Q :=
      isPath_deleteVerts_iff.2 ⟨row_path_deleteArc hR hRe heRe hQR hQRe, hno⟩
    exact hS Q hQS (row_isXYPath hR hQR)
  have hdisj : ∀ Q ∈ T, ∀ Q' ∈ T, Q ≠ Q' → Disjoint Q.toFinset Q'.toFinset :=
    fun Q hQ Q' hQ' hne => hR.2 (Finset.mem_of_mem_erase hQ) (Finset.mem_of_mem_erase hQ') hne
  have hTc : T.card + 1 = R.card := Finset.card_erase_add_one hRe
  have hU : T.biUnion (fun Q => Q.toFinset ∩ S) ⊆ S :=
    Finset.biUnion_subset.2 (fun Q _ => Finset.inter_subset_right)
  have hcardU : (T.biUnion (fun Q => Q.toFinset ∩ S)).card = ∑ Q ∈ T, f Q := by
    refine Finset.card_biUnion (fun Q hQ Q' hQ' hne => ?_)
    exact Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left (hdisj Q hQ Q' hQ' hne))
  have hpos : ∀ Q ∈ T, 1 ≤ f Q := by
    intro Q hQ
    obtain ⟨x, hxQ, hxS⟩ := hmeet Q hQ
    exact Finset.card_pos.2 ⟨x, Finset.mem_inter.2 ⟨List.mem_toFinset.2 hxQ, hxS⟩⟩
  have hsum_le : ∑ Q ∈ T, f Q ≤ S.card := hcardU ▸ Finset.card_le_card hU
  have hsum_ge : T.card ≤ ∑ Q ∈ T, f Q := by
    calc T.card = ∑ _Q ∈ T, 1 := by simp
      _ ≤ ∑ Q ∈ T, f Q := Finset.sum_le_sum hpos
  have heq1 : ∀ Q ∈ T, f Q = 1 := by
    by_contra h
    push Not at h
    obtain ⟨Q₀, hQ₀, hne⟩ := h
    have h2 : 2 ≤ f Q₀ := by have := hpos Q₀ hQ₀; omega
    have hrest : (T.erase Q₀).card ≤ ∑ Q ∈ T.erase Q₀, f Q := by
      calc (T.erase Q₀).card = ∑ _Q ∈ T.erase Q₀, 1 := by simp
        _ ≤ ∑ Q ∈ T.erase Q₀, f Q :=
          Finset.sum_le_sum (fun Q hQ => hpos Q (Finset.mem_of_mem_erase hQ))
    have hsplit := Finset.add_sum_erase T f hQ₀
    have hc := Finset.card_erase_add_one hQ₀
    omega
  have hUeq : T.biUnion (fun Q => Q.toFinset ∩ S) = S :=
    Finset.eq_of_subset_of_card_le hU (by omega)
  refine ⟨fun Q hQ hQne => heq1 Q (Finset.mem_erase.2 ⟨hQne, hQ⟩), fun x hx => ?_⟩
  rw [← hUeq] at hx
  obtain ⟨Q, hQT, hxQS⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨hQRe, hQR⟩ := Finset.mem_erase.1 hQT
  have hxQ := (Finset.mem_inter.1 hxQS).1
  refine Finset.mem_sdiff.2 ⟨mem_linkVerts_of_mem hQR (List.mem_toFinset.1 hxQ), fun hxRe => ?_⟩
  exact Finset.disjoint_left.1 (hR.2 hQR hRe hQRe) hxQ hxRe

/-- Proof of `lem:chain-of-cuts`, lines 4360-4361: `Z` contains no end of a row. -/
theorem lem_chain_of_cuts.step_1d_Z_no_end : Paper.Statements.lem_chain_of_cuts.step_1d_Z_no_end := by
  intro V _ D G R e S hG hR he heG hS
  rw [Finset.disjoint_left]
  intro p hpZ hpE
  obtain ⟨-, s, hs, Q, hQ, hQs, hQp⟩ := mem_Z_iff.1 hpZ
  exact hS Q hQ ⟨⟨s, (Finset.mem_sdiff.1 hs).1, hQs⟩, p, hpE, hQp⟩

/-- Transitivity of reachability through a path, from "reachable iff there is a walk" (Section 3.1,
line 3288) and the concatenation of walks (line 3237). -/
private theorem reach_path_trans (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {V : Type} [DecidableEq V] {F : Digraph V} {a b c : V} {P : List V} (hab : Reachable F a b)
    (hP : IsPath F P) (hb : StartsAt P b) (hc : EndsAt P c) : Reachable F a c := by
  obtain ⟨P₁, hP₁, ha, hb'⟩ := hab
  exact (hrw V F a c).2 ⟨concat P₁ P, IsWalk.concat hcw hP₁.1 hP.1 hb' hb,
    StartsAt.concat hcw hP₁.1 hP.1 hb' hb ha, EndsAt.concat hcw hP₁.1 hP.1 hb' hb hc⟩

/-- Proof of `lem:chain-of-cuts`, lines 4364-4369 (the claim about the rows and `Z`). The paper's
subpaths `R[st(R), p]` and `R[p, en(R)]` are paths from `st(R)` to `p` and from `p` to `en(R)`
(`sec_prelim_digraphs.subpath_wd`, Section 3.1, line 3234). The second direction extends a path to `p`
by `R[p, en(R)]`, using that reachability is transitive: tacit use of "reachable iff there is a walk"
(`sec_prelim_digraphs.reach_iff_walk`, line 3288) and of the concatenation of walks
(`sec_prelim_digraphs.concat_wd`, line 3237). -/
theorem lem_chain_of_cuts.step_1e_rows_in_Z
    (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd)
    (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_chain_of_cuts.step_1e_rows_in_Z := by
  intro V _ D G R e Re S hG hR hRe heRe heG hS hone hSsub hZ Q hQ x hx p hp
  set F := ((linkUnion R G).deleteArc e).deleteVerts S with hF
  have hQp := hR.1 Q hQ
  have hQn := hQp.2
  have hQΓ : IsPath (linkUnion R G) Q :=
    IsPath.mono (isSubgraph_union_left _ _) (isPath_linkGraph hQ hQp)
  have heRe' := mem_listGraph_arcs.1 heRe
  have he2 : e.2 ∈ Re := snd_mem_of_mem_listArcs heRe'.1
  -- (A) the only vertex of `S` on `Q` is `x`; (B) if `Q` uses `e`, then `e` ends at `x`
  have hxQ : x ∈ Q := by
    rcases hx with ⟨-, -, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact he2
  have hA : ∀ y ∈ Q, y ∈ S → y = x := by
    intro y hy hyS
    rcases hx with ⟨hQRe, hxS, hxQ'⟩ | ⟨rfl, -⟩
    · exact Finset.card_le_one.1 (hone Q hQ hQRe).le y
        (Finset.mem_inter.2 ⟨List.mem_toFinset.2 hy, hyS⟩) x
        (Finset.mem_inter.2 ⟨List.mem_toFinset.2 hxQ', hxS⟩)
    · exact absurd (List.mem_toFinset.2 hy) (Finset.mem_sdiff.1 (hSsub hyS)).2
  have hB : e ∈ listArcs Q → e.2 = x := by
    intro heQ
    rcases hx with ⟨hQRe, -, -⟩ | ⟨-, rfl⟩
    · exact absurd (List.mem_toFinset.2 (fst_mem_of_mem_listArcs heQ))
        (Finset.disjoint_left.1 (hR.2 hRe hQ (Ne.symm hQRe))
          (List.mem_toFinset.2 (fst_mem_of_mem_listArcs heRe'.1)))
    · rfl
  have hpl := List.idxOf_lt_length_of_mem hp
  have hxl := List.idxOf_lt_length_of_mem hxQ
  obtain ⟨s, hs⟩ := exists_startsAt (IsPath.ne_nil hQp)
  obtain ⟨t, ht⟩ := exists_endsAt (IsPath.ne_nil hQp)
  constructor
  · intro hpZ
    by_contra hpx
    -- `p = x` or `x` precedes `p`; so `idxOf x ≤ idxOf p`
    have hxp : Q.idxOf x ≤ Q.idxOf p := by
      rw [precedes_iff_idxOf hQn] at hpx
      push Not at hpx
      exact hpx hp hxQ
    obtain ⟨hpF, -⟩ := mem_Z_iff.1 hpZ
    have hpS : p ∉ S := (Finset.mem_sdiff.1 (by rwa [Digraph.deleteVerts_verts] at hpF)).2
    -- the suffix `Q[p, en(Q)]` is a path from `p` to `en(Q)`, and it avoids `S` and `e`
    have hpt : p = t ∨ Precedes Q p t := by
      by_cases h : p = t
      · exact Or.inl h
      · exact Or.inr (EndsAt.precedes ht hp h)
    obtain ⟨hdropΓ, hst, hen, -⟩ := hsw V (linkUnion R G) Q p t hQΓ hp hpt
    rw [subpath_eq_drop hQn ht hp] at hdropΓ hst hen
    have hsufP : IsPath F (Q.drop (Q.idxOf p)) := by
      refine isPath_deleteVerts_iff.2 ⟨isPath_deleteArc_iff.2 ⟨hdropΓ, fun h => ?_⟩,
        fun y hy hyS => ?_⟩
      · have h1 := (mem_drop_iff_idxOf_ge hQn).1 (fst_mem_of_mem_listArcs h)
        have h2 := idxOf_snd_of_mem_listArcs hQn
          (listArcs_subset_of_infix (List.drop_suffix _ Q).isInfix h)
        rw [hB (listArcs_subset_of_infix (List.drop_suffix _ Q).isInfix h)] at h2
        omega
      · have h1 := (mem_drop_iff_idxOf_ge hQn).1 hy
        have hyx := hA y h1.1 hyS
        subst hyx
        have : Q.idxOf p = Q.idxOf y := le_antisymm h1.2 hxp
        have hpy : p = y := by
          rw [← List.getElem_idxOf hpl, ← List.getElem_idxOf hxl]
          simp only [this]
        exact hpS (hpy ▸ hyS)
    obtain ⟨-, s', hs', hreach⟩ := mem_Z_iff.1 hpZ
    have htZ : t ∈ lem_chain_of_cuts.Z R G e S :=
      mem_Z_iff.2 ⟨IsPath.mem_verts hsufP (EndsAt.mem hen), s', hs',
        reach_path_trans hrw hcw hreach hsufP hst hen⟩
    exact Finset.disjoint_left.1 hZ htZ (mem_ends_of_endsAt hQ ht)
  · intro hpx
    have hpx' := Precedes.idxOf_lt hQn hpx
    -- the prefix `Q[st(Q), p]` is a path from `st(Q)` to `p`, and it avoids `S` and `e`
    have hsp : s = p ∨ Precedes Q s p := by
      by_cases h : s = p
      · exact Or.inl h
      · exact Or.inr (StartsAt.precedes hs hp h)
    obtain ⟨htakeΓ, hst, hen, -⟩ := hsw V (linkUnion R G) Q s p hQΓ (StartsAt.mem hs) hsp
    rw [subpath_eq_take hs p] at htakeΓ hst hen
    have hpre : IsPath F (Q.take (Q.idxOf p + 1)) := by
      refine isPath_deleteVerts_iff.2 ⟨isPath_deleteArc_iff.2 ⟨htakeΓ,
        fun h => ?_⟩, fun y hy hyS => ?_⟩
      · have h1 := (mem_take_iff_idxOf_lt hQn).1 (snd_mem_of_mem_listArcs h)
        rw [hB (listArcs_subset_of_infix (List.take_prefix _ Q).isInfix h)] at h1
        omega
      · have h1 := (mem_take_iff_idxOf_lt hQn).1 hy
        have hyx := hA y h1.1 hyS
        subst hyx
        omega
    have hsS : s ∉ S := (isPath_deleteVerts_iff.1 hpre).2 s (StartsAt.mem hst)
    exact mem_Z_iff.2 ⟨IsPath.mem_verts hpre (EndsAt.mem hen), s,
      Finset.mem_sdiff.2 ⟨mem_starts_of_startsAt hQ hs, hsS⟩, ⟨_, hpre, hst, hen⟩⟩

/-- Proof of `lem:chain-of-cuts`, lines 4371-4381: `Ω` is a cut. The case of an arc of type (N4)
extends a path to `p` by the arc `(p,q)`, a walk turned into reachability: tacit use of
`sec_prelim_digraphs.reach_iff_walk` (Section 3.1, line 3288) and `sec_prelim_digraphs.concat_wd`
(line 3237). -/
theorem lem_chain_of_cuts.step_1f_cut (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_chain_of_cuts.step_1f_cut := by
  intro V _ D G R e Re S hG hR hRe heRe heG hS hone hSsub hclaim
  set Z := lem_chain_of_cuts.Z R G e S with hZdef
  set F := ((linkUnion R G).deleteArc e).deleteVerts S with hF
  have hZF : ∀ p ∈ Z, p ∈ F.verts ∧ ∃ s ∈ starts R \ S, Reachable F s p :=
    fun p hp => mem_Z_iff.1 hp
  have hZΓ : ∀ p ∈ Z, p ∈ (linkUnion R G).verts ∧ p ∉ S := by
    intro p hp
    have h := (hZF p hp).1
    rw [hF, Digraph.deleteVerts_verts] at h
    exact Finset.mem_sdiff.1 h
  have hmemΩ : ∀ (p : V) (c : Bool), (p, c) ∈ lem_chain_of_cuts.Omega Z S ↔
      p ∈ Z ∨ (c = false ∧ p ∈ S) := by
    intro p c
    simp only [lem_chain_of_cuts.Omega, Finset.mem_union, Finset.mem_image, auxNeg, auxPos,
      Prod.mk.injEq]
    cases c <;> simp
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨p, c⟩ := a
    rw [mem_residual_verts]
    rcases (hmemΩ p c).1 ha with h | ⟨-, h⟩
    · exact (hZΓ p h).1
    · exact linkVerts_subset_linkUnion R G (Finset.mem_sdiff.1 (hSsub h)).1
  rintro a ha ⟨h1, h2⟩
  simp only [Paper.Defs.residual, Finset.mem_union, resN1, resN2, resN3, resN4, Finset.mem_image] at ha
  rcases ha with ((⟨p, hp, rfl⟩ | ⟨f, hf, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨f, hf, rfl⟩
  · -- (N1)
    rcases (hmemΩ p true).1 h1 with h | ⟨h, -⟩
    · exact h2 ((hmemΩ p false).2 (Or.inl h))
    · exact absurd h (by simp)
  · -- (N2): `f = (p,q)` is an arc of a row `Q`
    obtain ⟨Q, hQ, hfQ⟩ := mem_linkGraph_arcs.1 hf
    have hfQ' := mem_listGraph_arcs.1 hfQ
    have hQn := (hR.1 Q hQ).2
    have hprec : Precedes Q f.1 f.2 := precedes_of_mem_listArcs hfQ'.1 hfQ'.2
    -- the vertex `x_Q`
    obtain ⟨x, hx, hxS⟩ : ∃ x, lem_chain_of_cuts.IsXR Re e.2 S Q x ∧
        (Q ≠ Re → Q.toFinset ∩ S = {x}) := by
      by_cases hQRe : Q = Re
      · exact ⟨e.2, Or.inr ⟨hQRe, rfl⟩, fun h => absurd hQRe h⟩
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (hone Q hQ hQRe)
        have hxm : x ∈ Q.toFinset ∩ S := by rw [hx]; exact Finset.mem_singleton_self x
        exact ⟨x, Or.inl ⟨hQRe, (Finset.mem_inter.1 hxm).2,
          List.mem_toFinset.1 (Finset.mem_inter.1 hxm).1⟩, fun _ => hx⟩
    have hqx : Precedes Q f.2 x ∨ f.2 = x := by
      rcases (hmemΩ f.2 false).1 h1 with h | ⟨-, h⟩
      · exact Or.inl ((hclaim Q hQ x hx f.2 (Precedes.mem_right hprec)).1 h)
      · by_cases hQRe : Q = Re
        · subst hQRe
          exact absurd (List.mem_toFinset.2 (Precedes.mem_right hprec))
            (Finset.mem_sdiff.1 (hSsub h)).2
        · have hm : f.2 ∈ Q.toFinset ∩ S :=
            Finset.mem_inter.2 ⟨List.mem_toFinset.2 (Precedes.mem_right hprec), h⟩
          rw [hxS hQRe] at hm
          exact Or.inr (Finset.mem_singleton.1 hm)
    have hpx : Precedes Q f.1 x := by
      rcases hqx with h | h
      · exact Precedes.trans hQn hprec h
      · exact h ▸ hprec
    exact h2 ((hmemΩ f.1 true).2
      (Or.inl ((hclaim Q hQ x hx f.1 (Precedes.mem_left hprec)).2 hpx)))
  · -- (N3)
    obtain ⟨hpΓ, hpR⟩ := Finset.mem_sdiff.1 hp
    rcases (hmemΩ p false).1 h1 with h | ⟨-, h⟩
    · exact h2 ((hmemΩ p true).2 (Or.inl h))
    · exact hpR (Finset.mem_sdiff.1 (hSsub h)).1
  · -- (N4): `f = (p,q)` is an arc of `G`
    have hp : f.1 ∈ Z := by
      rcases (hmemΩ f.1 true).1 h1 with h | ⟨h, -⟩
      · exact h
      · exact absurd h (by simp)
    by_cases hqS : f.2 ∈ S
    · exact h2 ((hmemΩ f.2 false).2 (Or.inr ⟨rfl, hqS⟩))
    · have hfe : f ≠ e := fun h => heG (h ▸ hf)
      have hfF : f ∈ F.arcs := Digraph.mem_deleteVerts_arcs.2 ⟨Finset.mem_erase.2 ⟨hfe,
        mem_linkUnion_arcs.2 (Or.inr hf)⟩, (hZΓ f.1 hp).2, hqS⟩
      obtain ⟨-, s, hs, hreach⟩ := hZF f.1 hp
      have hpath : IsPath F [f.1, f.2] := isPath_pair.2 hfF
      have hqZ : f.2 ∈ Z := mem_Z_iff.2 ⟨IsPath.mem_verts hpath (by simp), s, hs,
        reach_path_trans hrw hcw hreach hpath (by simp) (by simp)⟩
      exact h2 ((hmemΩ f.2 false).2 (Or.inl hqZ))

/-- Proof of `lem:chain-of-cuts`, lines 4382-4383. -/
theorem lem_chain_of_cuts.step_1g_separates (hcr : Paper.Statements.sec_time_cuts.cut_reach_closed) :
    Paper.Statements.lem_chain_of_cuts.step_1g_separates := by
  intro V _ D G R e Re S hG hR hRe heRe heG hSsub hclaim hcut
  have he' := mem_listGraph_arcs.1 heRe
  have hxR : lem_chain_of_cuts.IsXR Re e.2 S Re e.2 := Or.inr ⟨rfl, rfl⟩
  have hprec : Precedes Re e.1 e.2 := precedes_of_mem_listArcs he'.1 he'.2
  have hu : e.1 ∈ lem_chain_of_cuts.Z R G e S :=
    (hclaim Re hRe e.2 hxR e.1 (Precedes.mem_left hprec)).2 hprec
  have hv : e.2 ∉ lem_chain_of_cuts.Z R G e S := fun h =>
    not_precedes_self ((hclaim Re hRe e.2 hxR e.2 (Precedes.mem_right hprec)).1 h)
  have hvS : e.2 ∉ S := fun h =>
    (Finset.mem_sdiff.1 (hSsub h)).2 (List.mem_toFinset.2 (Precedes.mem_right hprec))
  have hpos : auxPos e.1 ∈ lem_chain_of_cuts.Omega (lem_chain_of_cuts.Z R G e S) S := by
    simp only [lem_chain_of_cuts.Omega, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inr ⟨e.1, hu, rfl⟩)
  have hneg : auxNeg e.2 ∉ lem_chain_of_cuts.Omega (lem_chain_of_cuts.Z R G e S) S := by
    simp only [lem_chain_of_cuts.Omega, Finset.mem_union, Finset.mem_image, auxNeg, auxPos,
      Prod.mk.injEq]
    rintro ((⟨p, hp, rfl, -⟩ | ⟨p, hp, -, h⟩) | ⟨p, hp, rfl, -⟩)
    · exact hv hp
    · exact absurd h (by simp)
    · exact hvS hp
  exact ⟨hpos, hneg, fun hreach => hneg (hcr V D G R _ hG hR hcut _ hpos _ hreach)⟩

/-- Proof of `lem:chain-of-cuts`, lines 4385-4386. Tacit: every vertex of `𝓝` lies in a strong
component (helper `exists_isStrongComponent_mem`), so that `Ω_M = V(𝓝)`. The component of `v` consists
of the vertices that reach `v` and are reached from it; that it is strongly connected and maximal
uses that `v` reaches itself (`sec_prelim_digraphs.reach_self`, Section 3.1, line 3287) and that
reachability is transitive (`sec_prelim_digraphs.reach_iff_walk` and `concat_wd`, lines 3288 and
3237): tacit uses. -/
theorem lem_chain_of_cuts.step_2_topological_chain
    (hrs : Paper.Statements.sec_prelim_digraphs.reach_self)
    (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_chain_of_cuts.step_2_topological_chain := by
  intro V _ D G R M K hG hR ⟨hK1, hK2, hK3, hK4⟩
  have hcover : ∀ w ∈ (residual R G).verts, ∃ i ∈ Finset.Icc 1 M, w ∈ K i := by
    intro w hw
    obtain ⟨X, hX, hwX⟩ := exists_isStrongComponent_mem hrs hrw hcw hw
    obtain ⟨i, hi, rfl⟩ := hK3 X hX
    exact ⟨i, hi, hwX⟩
  have hIcc : ∀ i ≤ M, ∀ j ∈ Finset.Icc 1 i, j ∈ Finset.Icc 1 M := by
    intro i hi j hj
    have := Finset.mem_Icc.1 hj
    exact Finset.mem_Icc.2 ⟨this.1, this.2.trans hi⟩
  refine ⟨by simp [lem_chain_of_cuts.unionUpTo], ?_, fun i hi => ?_, fun i hi => ⟨?_, ?_⟩⟩
  · ext w
    constructor
    · intro hw
      obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.1 hw
      exact (hK1 j hj).1 hwj
    · intro hw
      obtain ⟨j, hj, hwj⟩ := hcover w hw
      exact Finset.mem_biUnion.2 ⟨j, hj, hwj⟩
  · exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.Icc_subset_Icc le_rfl (by omega))
  · intro w hw
    obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.1 hw
    exact (hK1 j (hIcc i hi j hj)).1 hwj
  · rintro a ha ⟨h1, h2⟩
    obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.1 h1
    obtain ⟨j', hj', hbj'⟩ := hcover a.2 ((residual R G).arcs_sub a ha).2
    by_cases hjj : j = j'
    · subst hjj
      exact h2 (Finset.mem_biUnion.2 ⟨j, hj, hbj'⟩)
    · have hlt := hK4 j (hIcc i hi j hj) j' hj' hjj a.1 haj a.2 hbj' ha
      have := Finset.mem_Icc.1 hj
      have := Finset.mem_Icc.1 hj'
      exact h2 (Finset.mem_biUnion.2 ⟨j', Finset.mem_Icc.2 ⟨by omega, by omega⟩, hbj'⟩)

/-- Proof of `lem:chain-of-cuts`, lines 4387-4390. Tacit: every vertex lies in a strong component
(the indices `a` and `b` exist), two strong components sharing a vertex are equal (they are unique),
and the vertices of one strong component are mutually reachable (helpers). The first two use that
every vertex reaches itself (`sec_prelim_digraphs.reach_self`, Section 3.1, line 3287) and that
reachability is transitive (`sec_prelim_digraphs.reach_iff_walk` and `concat_wd`, lines 3288 and
3237): tacit uses. -/
theorem lem_chain_of_cuts.step_3_index (hrs : Paper.Statements.sec_prelim_digraphs.reach_self)
    (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_chain_of_cuts.step_3_index := by
  intro V _ D G R M K hG hR ⟨hK1, hK2, hK3, hK4⟩ e he heG hnr
  have hcover : ∀ w ∈ (residual R G).verts, ∃ i ∈ Finset.Icc 1 M, w ∈ K i := by
    intro w hw
    obtain ⟨X, hX, hwX⟩ := exists_isStrongComponent_mem hrs hrw hcw hw
    obtain ⟨i, hi, rfl⟩ := hK3 X hX
    exact ⟨i, hi, hwX⟩
  have heR := (linkGraph R).arcs_sub e he
  have hu : auxPos e.1 ∈ (residual R G).verts :=
    mem_residual_verts.2 (Finset.mem_union_left _ heR.1)
  have hv : auxNeg e.2 ∈ (residual R G).verts :=
    mem_residual_verts.2 (Finset.mem_union_left _ heR.2)
  obtain ⟨a, ha, hua⟩ := hcover _ hu
  obtain ⟨b, hb, hvb⟩ := hcover _ hv
  have hab : a ≠ b := by
    rintro rfl
    exact hnr (IsStrongComponent.reachable (hK1 a ha) hua hvb)
  have harc : (auxNeg e.2, auxPos e.1) ∈ (residual R G).arcs :=
    resN2_subset R G (Finset.mem_image.2 ⟨e, he, rfl⟩)
  have hba : a < b := hK4 b hb a ha (Ne.symm hab) _ hvb _ hua harc
  have ha' := Finset.mem_Icc.1 ha
  refine ⟨a, ha, Finset.mem_biUnion.2 ⟨a, Finset.mem_Icc.2 ⟨ha'.1, le_rfl⟩, hua⟩, fun h => ?_⟩
  obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.1 h
  have hj' := Finset.mem_Icc.1 hj
  have hjM : j ∈ Finset.Icc 1 M := Finset.mem_Icc.2 ⟨hj'.1, hj'.2.trans ha'.2⟩
  have hjb := hK2 j hjM b hb (IsStrongComponent.eq_of_mem hrw hcw (hK1 j hjM) (hK1 b hb) hvj hvb)
  omega

/-- Line 4393: from `lem:chain-of-cuts` and line 4212. -/
theorem sec_time_cuts.no_residual_path (hchain : Paper.Statements.lem_chain_of_cuts)
    (hcr : Paper.Statements.sec_time_cuts.cut_reach_closed) :
    Paper.Statements.sec_time_cuts.no_residual_path := by
  intro V _ D G R hG hR hmin e he heG hreach
  obtain ⟨M, Ω, hC, hSep⟩ := hchain V D G R hG hR hmin
  obtain ⟨i, hi, hu, hv⟩ := hSep e he heG
  exact hv (hcr V D G R (Ω i) hG hR (hC.2.2.2 i (Finset.mem_Icc.1 hi).2) _ hu _ hreach)

/-- `fig:residual-cycle`, line 4471 (second half), from line 4393: a `u`-`v`-path of `G`
internally disjoint from the rows gives the path `u^+, m₁^-, m₁^+, …, v^-` of `𝓝` (arcs of types (N4)
and (N3)). Its entries are distinct since the vertices of the path of `G` are distinct: tacit use of
the same fact for the auxiliary sequence, `sec_time_cuts.seq_distinct` (line 4148). -/
theorem fig_residual_cycle.G_paths_excluded
    (hnrp : Paper.Statements.sec_time_cuts.no_residual_path)
    (hsd : Paper.Statements.sec_time_cuts.seq_distinct) :
    Paper.Statements.fig_residual_cycle.G_paths_excluded := by
  intro V _ D G R hG hR hmin e he heG ⟨P, hP, hPu, hPv, hPdisj⟩
  apply hnrp V D G R hG hR hmin e he heG
  have hne : e.1 ≠ e.2 := (linkGraph R).loopless e he
  have hlen : 2 ≤ P.length := by
    rcases P with _ | ⟨a, _ | ⟨b, P⟩⟩
    · exact absurd hPu (by simp)
    · simp only [startsAt_cons, endsAt_singleton] at hPu hPv
      exact absurd (hPu.symm.trans hPv) hne
    · simp
  obtain ⟨a, B, c, rfl⟩ := exists_cons_append_singleton hlen
  simp only [startsAt_cons] at hPu
  rw [endsAt_cons_of_ne_nil (by simp), endsAt_append_of_ne_nil (by simp), endsAt_singleton] at hPv
  subst hPu hPv
  have hPn := hP.2
  rw [List.nodup_cons, List.nodup_append] at hPn
  have hB : ∀ m ∈ B, m ∈ (linkUnion R G).verts ∧ m ∉ linkVerts R := by
    intro m hm
    refine ⟨verts_subset_linkUnion R G (IsPath.mem_verts hP (by simp [hm])), fun hmR => ?_⟩
    have hin : m ∈ innerVerts (e.1 :: (B ++ [e.2])) := by
      rw [innerVerts_cons_append_singleton]; exact List.mem_toFinset.2 hm
    exact Finset.disjoint_left.1 hPdisj hin hmR
  have hchain := isChain_residual_of_chain (R := R) B e.1 e.2 hP.1.2.2 hB
  have he1 := (linkGraph R).arcs_sub e he
  refine ⟨auxPos e.1 :: (auxSeq B ++ [auxNeg e.2]), ⟨⟨by simp, fun w hw => ?_, hchain⟩, ?_⟩,
    by simp [StartsAt], ?_⟩
  · obtain ⟨x, c⟩ := w
    rw [mem_residual_verts]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, -⟩ | hw | ⟨rfl, -⟩
    · exact Finset.mem_union_left _ he1.1
    · exact (hB x (mem_auxSeq.1 hw)).1
    · exact Finset.mem_union_left _ he1.2
  · rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, nodup_auxSeq hsd hPn.2.1, List.nodup_singleton _, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      refine ⟨fun h => hPn.1 (by simp [mem_auxSeq.1 h]), by simp⟩
    · intro a ha b hb hab
      rw [List.mem_singleton] at hb
      subst hb hab
      exact hPn.2.2.2 e.2 (mem_auxSeq.1 ha) e.2 (List.mem_singleton_self _) rfl
  · rw [EndsAt, List.getLast?_cons, List.getLast?_append]
    simp

/-! ### Remark after `lem:chain-of-cuts` -/

/-- Lines 4476-4477: the paper's restatement of [KawarabayashiK15, Lemma 2.15], from the source's
statement (with `A = st(𝓡)`, `B = en(𝓡)`; `|𝓡| ≥ 1` since `R ∈ 𝓡`). -/
theorem sec_time_cuts.kk15_lemma_2_15 (hk : Paper.Cited.KawarabayashiK15_lem_2_15) :
    Paper.Statements.sec_time_cuts.kk15_lemma_2_15 := by
  intro V _ D G R hG hR hmin Q hQ e he heG L hL
  exact hk V D G R (starts R) (ends R) hG (IsLinkage.isXYLinkage_starts_ends hR)
    (Finset.card_pos.2 ⟨Q, hQ⟩) hmin Q hQ e he heG L hL

end Paper.Proofs
