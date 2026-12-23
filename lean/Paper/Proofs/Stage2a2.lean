import Paper.Statements.Stage2a
import Paper.Statements.Time
import Paper.Statements.PrelimDigraphs
import Paper.Statements.PrelimWL
import Paper.Lib.Stage2a2
import Paper.Lib.Stage2a1

/-!
# Proofs of claims of Section 12, first half (`sec:stage2-base` to `sec:stage2-cuts`), part 2

Proofs by the proof rule: each theorem `Paper.Proofs.X` takes as hypotheses exactly the claims that the
paper's proof of `X` uses (earlier results, cited tools stated in `Paper.Statements`, and the steps of the
proof), and its body uses only Mathlib, `Paper.Defs`, `Paper.Lib` and these hypotheses. Where the
hypotheses differ from the list one would read off the paper's proof (a tacit use made explicit, or a
cited fact that the formal step does not need), the docstring of the theorem says so.
-/

namespace Paper.Proofs

open Paper.Defs

theorem lem_slice_or_cycle (h_single : Paper.Statements.lem_slice_or_cycle.step_single)
    (h_nest : Paper.Statements.lem_slice_or_cycle.step_nesting) :
    Paper.Statements.lem_slice_or_cycle := by
  intro V _ τ d q hq hinc
  by_cases hc : τ.HasCycle
  · exact Or.inl hc
  · right
    apply h_nest V τ d q hq hinc
    intro t ht
    rcases h_single V τ (q t) (hq t ht).1 (hq t ht).2 with h | h
    · exact absurd h hc
    · exact h

theorem lem_slice_or_cycle.step_q : Paper.Statements.lem_slice_or_cycle.step_q := by
  intro V _ σ q
  simp only [Stage2Setting.s, stage2SOf]
  push_cast
  ring

theorem lem_locate_cut (h_choose : Paper.Statements.lem_locate_cut.step_choose)
    (h_route : Paper.Statements.lem_locate_cut.step_route)
    (h_contra : Paper.Statements.lem_locate_cut.step_contradiction) :
    Paper.Statements.lem_locate_cut := by
  intro V _ τ m Ω hcut hS1
  by_contra hS2
  obtain ⟨U, U', hU, hUc, hUB, hUf, hU', hU'c, hU'B, hU'f⟩ := h_choose V τ m Ω hcut hS1 hS2
  obtain ⟨L, hL, hLc⟩ := h_route V τ m U U' hU hUc hUf hU' hU'c hU'f
  exact h_contra V τ Ω U U' L hcut hUB hU'B hL hLc

theorem lem_slice_or_cycle.step_splice_def : Paper.Statements.lem_slice_or_cycle.step_splice_def := by
  intro V _ τ Ω Ω' m hsub
  have hH : ∀ (v : V) (b : Bool), (v, b) ∈ τ.highCopies m ↔ v ∈ τ.D0.verts ∧ m < τ.f v := by
    intro v b
    simp [Stage2Rows.highCopies]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v b hv hm
    simp only [Stage2Rows.splice, Finset.mem_union, Finset.mem_inter, hH, hv, hm, and_self, and_true]
    exact ⟨fun h => h.elim (fun h => hsub h) id, fun h => Or.inr h⟩
  · intro v b hv
    simp only [Stage2Rows.splice, Finset.mem_union, Finset.mem_inter, hH]
    exact ⟨fun h => h.elim id (fun h => absurd h.2 hv), fun h => Or.inl h⟩
  · intro x hx
    simp only [Stage2Rows.splice, Finset.mem_union]
    exact Or.inl hx
  · intro x hx
    simp only [Stage2Rows.splice, Finset.mem_union, Finset.mem_inter] at hx
    exact hx.elim (fun h => hsub h) (fun h => h.1)

theorem lem_slice_or_cycle.step_splice_closed.union_inter :
    Paper.Statements.lem_slice_or_cycle.step_splice_closed.union_inter := by
  intro V _ R G Ω Ω' h h'
  refine ⟨⟨Finset.union_subset h.1 h'.1, ?_⟩, ⟨fun x hx => h.1 (Finset.mem_inter.1 hx).1, ?_⟩⟩
  · rintro a ha ⟨h1, h2⟩
    rw [Finset.mem_union] at h1 h2
    rcases h1 with h1 | h1
    · exact h.2 a ha ⟨h1, fun hx => h2 (Or.inl hx)⟩
    · exact h'.2 a ha ⟨h1, fun hx => h2 (Or.inr hx)⟩
  · rintro a ha ⟨h1, h2⟩
    rw [Finset.mem_inter] at h1 h2
    by_cases hx : a.2 ∈ Ω
    · exact h'.2 a ha ⟨h1.2, fun hy => h2 ⟨hx, hy⟩⟩
    · exact h.2 a ha ⟨h1.1, hx⟩

theorem lem_slice_or_cycle.step_splice_closed
    (hH : Paper.Statements.lem_slice_or_cycle.step_splice_closed.H_closed)
    (hUI : Paper.Statements.lem_slice_or_cycle.step_splice_closed.union_inter) :
    Paper.Statements.lem_slice_or_cycle.step_splice_closed := by
  intro V _ τ Ω Ω' m h h'
  have h2 := (hUI V τ.R τ.D0 Ω' (τ.highCopies m) h' (hH V τ m)).2
  exact (hUI V τ.R τ.D0 Ω (Ω' ∩ τ.highCopies m) h h2).1

theorem def_slice.monotone : Paper.Statements.def_slice.monotone := by
  intro V _ τ Ω m m'
  refine ⟨fun hm h => le_trans (Finset.card_le_card ?_) h, fun hm h => le_trans (Finset.card_le_card ?_) h⟩
  · intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, le_trans hi.2.1 hm, hi.2.2⟩
  · intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, le_trans (by linarith) hi.2.1, hi.2.2⟩

theorem def_slice.no_condition : Paper.Statements.def_slice.no_condition := by
  intro V _ τ m Ω Ω' h
  constructor
  · unfold Stage2Rows.S1
    rw [Finset.filter_congr (q := fun i : ℕ => (i : ℤ) ≤ m ∧ ∃ v ∈ (τ.nf.S i).verts, v ∈ τ.Bef Ω')]
    intro i hi
    simp only [Finset.mem_range] at hi
    constructor
    · rintro ⟨h1, v, hv, hvB⟩
      exact ⟨h1, v, hv, (h i (by omega) (by omega) (by omega) v hv).1 hvB⟩
    · rintro ⟨h1, v, hv, hvB⟩
      exact ⟨h1, v, hv, (h i (by omega) (by omega) (by omega) v hv).2 hvB⟩
  · unfold Stage2Rows.S2
    rw [Finset.filter_congr (q := fun i : ℕ => m + 3 ≤ (i : ℤ) ∧ ∃ v ∈ (τ.nf.S i).verts, v ∉ τ.Bef Ω')]
    intro i hi
    simp only [Finset.mem_range] at hi
    constructor
    · rintro ⟨h1, v, hv, hvB⟩
      exact ⟨h1, v, hv, fun hB => hvB ((h i (by omega) (by omega) (by omega) v hv).2 hB)⟩
    · rintro ⟨h1, v, hv, hvB⟩
      exact ⟨h1, v, hv, fun hB => hvB ((h i (by omega) (by omega) (by omega) v hv).1 hB)⟩

theorem sec_stage2_cuts.chain_exists (hC : Paper.Statements.lem_chain_of_cuts) :
    Paper.Statements.sec_stage2_cuts.chain_exists := by
  intro V _ τ
  exact hC V (linkUnion τ.R0 τ.D0) τ.D0 τ.R (Paper.Lib.isSubgraph_union_right _ _) τ.hR.1 τ.hR.2.2

theorem sec_stage2_cuts.gamma_sub (h : Paper.Statements.eq_stage2_rows) :
    Paper.Statements.sec_stage2_cuts.gamma_sub := by
  intro V _ τ
  obtain ⟨-, -, -, -, h1, h2⟩ := h V τ
  exact Paper.Lib.IsSubgraph.trans h1 h2

/-- Proof of `sec_stage2_linkages.rows`: `lem:reroute-exists` applied with `D = D(𝓡₀ ∪ D₀)`, `G = D₀` and
`G₀ = D(𝓕)`. Tacit use: `D(𝓕) ⊆ D₀`, since the forward paths are paths, hence subgraphs, of `D₀`
(`sec_prelim_digraphs.path_subgraph`). -/
theorem sec_stage2_linkages.rows (h : Paper.Statements.lem_reroute_exists)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.sec_stage2_linkages.rows := by
  intro V _ τ
  have hL : IsLinkage τ.D τ.R0 := Paper.Lib.IsLinkage.subset τ.hK.1 τ.hR0
  have hL' : IsLinkage (linkUnion τ.R0 τ.D0) τ.R0 :=
    ⟨fun Q hQ => Paper.Lib.IsPath.mono (Paper.Lib.isSubgraph_union_left _ _)
      (Paper.Lib.isPath_linkGraph hQ (hL.1 Q hQ)), hL.2⟩
  have hsub : (linkGraph τ.F).IsSubgraph τ.D0 := Paper.Lib.IsLinkage.linkGraph_isSubgraph hps τ.hF.1
  exact (h V (linkUnion τ.R0 τ.D0) τ.D0 τ.R0 (Paper.Lib.isSubgraph_union_right _ _) hL').2
    (linkGraph τ.F) hsub

theorem sec_stage2_linkages.forward_index (hf : Paper.Statements.sec_stage2_base.f_well_defined)
    (hI : Paper.Statements.sec_stage2_base.image_interval) :
    Paper.Statements.sec_stage2_linkages.forward_index := by
  intro V _ τ Q hQ
  have hpath : IsPath τ.D0 Q := τ.hF.1.1 Q hQ
  have hmem : ∀ i, i ≤ τ.ℓ' → ∀ v ∈ (τ.nf.S i).verts, v ∈ τ.D0.verts := by
    intro i hi v hv
    simp only [Stage2Normal.D0, WLData.part, Digraph.union, Digraph.biUnion, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_Icc]
    exact Or.inl ⟨i, ⟨Nat.zero_le _, hi⟩, hv⟩
  have hA := (τ.hnf.2.2.2.2.1 0 le_rfl (Nat.zero_le _)).1
  have hB := (τ.hnf.2.2.2.2.1 τ.ℓ' (Nat.zero_le _) le_rfl).2.1
  refine ⟨?_, ?_, hI V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal Q hpath⟩
  · intro x hx
    obtain ⟨x', hx'A, hx'⟩ := (τ.hF.2 Q hQ).1
    have : x = x' := Paper.Lib.StartsAt.unique hx hx'
    subst this
    exact (hf V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal x (hmem 0 (Nat.zero_le _) x (hA hx'A))).2 0
      (Nat.zero_le _) (hA hx'A)
  · intro y hy
    obtain ⟨y', hy'B, hy'⟩ := (τ.hF.2 Q hQ).2
    have : y = y' := Paper.Lib.EndsAt.unique hy hy'
    subst this
    exact (hf V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal y (hmem _ le_rfl y (hB hy'B))).2 τ.ℓ'
      le_rfl (hB hy'B)

theorem eq_stage2_forward (hfi : Paper.Statements.sec_stage2_linkages.forward_index) :
    Paper.Statements.eq_stage2_forward := by
  intro V _ τ Q hQ i hi
  obtain ⟨h0, hl, a, b, hab, himg⟩ := hfi V τ Q hQ
  obtain ⟨x, hxA, hx⟩ := (τ.hF.2 Q hQ).1
  obtain ⟨y, hyB, hy⟩ := (τ.hF.2 Q hQ).2
  have hx0 := h0 x hx
  have hyl := hl y hy
  have hxm : τ.f x ∈ Q.toFinset.image τ.f :=
    Finset.mem_image.2 ⟨x, List.mem_toFinset.2 (Paper.Lib.StartsAt.mem hx), rfl⟩
  have hym : τ.f y ∈ Q.toFinset.image τ.f :=
    Finset.mem_image.2 ⟨y, List.mem_toFinset.2 (Paper.Lib.EndsAt.mem hy), rfl⟩
  rw [himg, Finset.mem_Icc] at hxm hym
  have hiI : i ∈ Q.toFinset.image τ.f := by
    rw [himg, Finset.mem_Icc]; omega
  obtain ⟨v, hvQ, hvi⟩ := Finset.mem_image.1 hiI
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · exact ⟨x, Paper.Lib.StartsAt.mem hx, (τ.hnf.2.2.2.2.1 0 le_rfl (Nat.zero_le _)).1 hxA⟩
  · refine ⟨v, List.mem_toFinset.1 hvQ, ?_⟩
    simp only [Stage2Normal.f, nfIndex] at hvi
    split_ifs at hvi with hex
    · have := Nat.find_spec hex
      rw [hvi] at this
      exact this.2
    · omega

theorem sec_stage2_linkages.forward_wl (hc : Paper.Statements.lem_consecutive) :
    Paper.Statements.sec_stage2_linkages.forward_wl := by
  intro V _ τ
  exact hc V τ.D τ.nf τ.w' 0 τ.ℓ' τ.hnf 0 τ.ℓ' le_rfl (Nat.zero_le _) le_rfl

theorem sec_stage2_linkages.forward_exists (hwl : Paper.Statements.sec_stage2_linkages.forward_wl)
    (hh : Paper.Statements.eq_stage2_reserves.h_le_wp)
    (hint : Paper.Statements.sec_stage2_params.thresholds_pos_int) :
    Paper.Statements.sec_stage2_linkages.forward_exists := by
  intro V _ τ
  obtain ⟨n, -, hn⟩ := (hint τ.w τ.ℓ τ.hw τ.hℓ).2.1
  have hnw : n ≤ τ.w' := by
    have := hh V τ.toStage2Setting
    rw [hn] at this
    exact_mod_cast this
  have hAc := (τ.hnf.2.2.2.2.1 0 le_rfl (Nat.zero_le _)).2.2.2.1
  have hBc := (τ.hnf.2.2.2.2.1 τ.ℓ' (Nat.zero_le _) le_rfl).2.2.2.2.1
  obtain ⟨X, hX, hXc⟩ := Finset.exists_subset_card_eq (s := τ.nf.A 0) (n := n) (by omega)
  obtain ⟨Y, hY, hYc⟩ := Finset.exists_subset_card_eq (s := τ.nf.B τ.ℓ') (n := n) (by omega)
  obtain ⟨F, hF, hFc⟩ := hwl V τ X hX Y hY (by omega)
  exact ⟨F, Paper.Lib.IsXYLinkage.mono_sets hX hY hF, by rw [hFc, hXc, hn]⟩

theorem sec_stage2_linkages.rows_order (hnb : Paper.Statements.sec_stage2_base.normalized_base_path)
    (hlc : Paper.Statements.sec_prelim_digraphs.linkage_card) :
    Paper.Statements.sec_stage2_linkages.rows_order := by
  intro V _ τ
  obtain ⟨hL, hc, hsub⟩ := hnb V τ.toStage2Normal
  obtain ⟨hs, he⟩ := hlc V τ.D τ.R0 hL.1
  refine ⟨?_, by rw [hs]; exact hc, by rw [he]; exact hc, τ.hR.1, hsub⟩
  rw [τ.hR.2.1.1]; exact hc

/-- Proof of `eq_stage2_rows`: rerouting keeps the starts and the ends (`sec_time_minimal.rerouting_keeps`),
and `D(𝓡_0 ∪ D_0) ⊆ D̄` (`sec_stage2_base.normalized_base_path`). Tacit use: `D(𝓡) ∪ D₀ ⊆ D(𝓡₀ ∪ D₀)`,
since the rows are paths, hence subgraphs, of `D(𝓡₀ ∪ D₀)` (`sec_prelim_digraphs.path_subgraph`). -/
theorem eq_stage2_rows (hk : Paper.Statements.sec_time_minimal.rerouting_keeps)
    (hnb : Paper.Statements.sec_stage2_base.normalized_base_path)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.eq_stage2_rows := by
  intro V _ τ
  obtain ⟨hL, -, hsub⟩ := hnb V τ.toStage2Normal
  have hL' : IsLinkage (linkUnion τ.R0 τ.D0) τ.R0 :=
    ⟨fun Q hQ => Paper.Lib.IsPath.mono (Paper.Lib.isSubgraph_union_left _ _)
      (Paper.Lib.isPath_linkGraph hQ (hL.1.1 Q hQ)), hL.1.2⟩
  obtain ⟨-, hs, he⟩ := hk V (linkUnion τ.R0 τ.D0) τ.D0 τ.R0 τ.R
    (Paper.Lib.isSubgraph_union_right _ _) hL' τ.hR
  refine ⟨hs, Paper.Lib.IsXYLinkage.starts_subset hL, he, Paper.Lib.IsXYLinkage.ends_subset hL, ?_, hsub⟩
  exact Paper.Lib.union_isSubgraph (Paper.Lib.IsLinkage.linkGraph_isSubgraph hps τ.hR.1)
    (Paper.Lib.isSubgraph_union_right _ _)

theorem lem_close_rows.step_params (h1 : Paper.Statements.eq_stage2_reserves.r_ge_3w)
    (h2 : Paper.Statements.eq_stage2_reserves.r_lt_h) (h3 : Paper.Statements.eq_stage2_reserves.h_le_wp) :
    Paper.Statements.lem_close_rows.step_params := by
  intro V _ τ y₁ y₂ hy1 hy2 hyl
  have a := h1 τ.w τ.ℓ τ.hw τ.hℓ
  have b := h2 τ.w τ.ℓ τ.hw τ.hℓ
  have c := h3 V τ.toStage2Setting
  have hℓ := τ.hℓ
  refine ⟨?_, hy1, by omega, hy2⟩
  have : ((3 * τ.w : ℕ) : ℝ) ≤ (τ.w' : ℝ) := by push_cast; linarith
  exact_mod_cast this

theorem lem_close_congestion.step_paths (h : Paper.Statements.obs_walk_path) :
    Paper.Statements.lem_close_congestion.step_paths := by
  intro V _ D W hW
  have : ∀ Q : List V, ∃ P : List V, Q ∈ W →
      IsPath (listGraph Q) P ∧ P.head? = Q.head? ∧ P.getLast? = Q.getLast? := by
    intro Q
    by_cases hQ : Q ∈ W
    · have hw := hW Q hQ
      obtain ⟨u, hu⟩ := Paper.Lib.exists_startsAt (Paper.Lib.IsWalk.ne_nil hw)
      obtain ⟨v, hv⟩ := Paper.Lib.exists_endsAt (Paper.Lib.IsWalk.ne_nil hw)
      obtain ⟨P, hP, hPu, hPv, -, -⟩ := h V (listGraph Q) Q u v (Paper.Lib.IsWalk.isWalk_listGraph hw) hu hv
      exact ⟨P, fun _ => ⟨hP, by rw [hPu, hu], by rw [hPv, hv]⟩⟩
    · exact ⟨[], fun h => absurd h hQ⟩
  choose φ hφ using this
  exact ⟨φ, fun Q hQ => hφ Q hQ⟩

theorem lem_close_congestion.step_linkage (h : Paper.Statements.prop_menger) :
    Paper.Statements.lem_close_congestion.step_linkage := by
  intro V _ W w hsep
  have hst : starts W ⊆ (linkGraph W).verts := by
    intro x hx
    obtain ⟨Q, hQ, hx⟩ := Paper.Lib.mem_starts.1 hx
    exact (Paper.Lib.listGraph_isSubgraph_linkGraph hQ).1
      (Paper.Lib.mem_listGraph_verts.2 (Paper.Lib.StartsAt.mem hx))
  have hen : ends W ⊆ (linkGraph W).verts := by
    intro x hx
    obtain ⟨Q, hQ, hx⟩ := Paper.Lib.mem_ends.1 hx
    exact (Paper.Lib.listGraph_isSubgraph_linkGraph hQ).1
      (Paper.Lib.mem_listGraph_verts.2 (Paper.Lib.EndsAt.mem hx))
  exact (h V (linkGraph W) (starts W) (ends W) w hst hen).2 (fun Z _ hZ => hsep Z hZ)

theorem sec_stage2_cuts.bef_ends : Paper.Statements.sec_stage2_cuts.bef_ends := by
  intro V _ τ
  obtain ⟨h0, hM, -, -⟩ := τ.hchain
  constructor
  · simp [Stage2Rows.Bef, befSet, h0]
  · ext v
    simp only [Stage2Rows.Bef, befSet, Finset.mem_filter, Stage2Rows.Gamma, Stage2Normal.D0]
    rw [hM]
    simp only [Paper.Defs.residual, Finset.mem_product, Finset.mem_univ, and_true]
    exact and_self_iff

open Paper.Lib.Stage2a2 in
theorem lem_spaced_routing.step_final (hb : Paper.Statements.lem_spaced_routing.fact_b) :
    Paper.Statements.lem_spaced_routing.step_final := by
  intro V _ τ q X Y hq hqw hX hY hXc hYc hXY Xq Yq hXq hXqc hXqs hXqe hYq hYqc hYqe hYqs
  have hXne : X.Nonempty := Finset.card_pos.1 (by omega)
  have hYne : Y.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x, hx, hxe⟩ := exists_eq_nfMaxIdx (p := τ.nf) (len := τ.ℓ') hXne
  obtain ⟨y, hy, hye⟩ := exists_eq_nfMinIdx (p := τ.nf) (len := τ.ℓ') hYne
  have hgap : τ.maxIdx X + 2 ≤ τ.minIdx Y := by
    have := hXY x hx y hy
    simp only [Stage2Normal.f] at this
    simp only [Stage2Normal.maxIdx, Stage2Normal.minIdx]
    omega
  obtain ⟨L, hL, hLc, -⟩ := hb V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal (τ.minIdx X) (τ.maxIdx X)
    (τ.minIdx Y) (τ.maxIdx Y) q (nfMinIdx_le_nfMaxIdx hXne) hgap
    (nfMinIdx_le_nfMaxIdx hYne) (nfMaxIdx_le Y) hq Xq Yq hXq hXqc hXqe hYq hYqc hYqs
  rw [hXqs, hYqe] at hL
  exact ⟨L, hL, hLc⟩

open Paper.Lib.Stage2a2 in
theorem fig_stage2_spaced.caption_indices : Paper.Statements.fig_stage2_spaced.caption_indices := by
  intro V _ D p ŵ len hp hn X Y hX hY hXc hYc hXY
  have key : ∀ Z : Finset V, IsSpaced p len Z → Z.card = 3 →
      nfMinIdx p len Z + 4 ≤ nfMaxIdx p len Z := by
    intro Z hZ hZc
    have hne : Z.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a, ha, hae⟩ := exists_eq_nfMinIdx (p := p) (len := len) hne
    obtain ⟨b, hb, hbe⟩ := exists_eq_nfMaxIdx (p := p) (len := len) hne
    have h1 := Finset.card_erase_of_mem ha
    have h2 := Finset.pred_card_le_card_erase (s := Z.erase a) (a := b)
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < ((Z.erase a).erase b).card)
    have hcb : c ≠ b := (Finset.mem_erase.1 hc).1
    have hca : c ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
    have hcZ : c ∈ Z := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).2
    have k1 := hZ.2 c hcZ a ha hca
    have k2 := hZ.2 b hb c hcZ (Ne.symm hcb)
    have k3 := nfMinIdx_le (p := p) (len := len) hcZ
    have k4 := le_nfMaxIdx (p := p) (len := len) hcZ
    rw [← hae] at k3 ⊢
    rw [← hbe] at k4 ⊢
    rcases le_abs'.1 k1 with k1 | k1 <;> rcases le_abs'.1 k2 with k2 | k2 <;> omega
  have hXne : X.Nonempty := Finset.card_pos.1 (by omega)
  have hYne : Y.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x, hx, hxe⟩ := exists_eq_nfMaxIdx (p := p) (len := len) hXne
  obtain ⟨y, hy, hye⟩ := exists_eq_nfMinIdx (p := p) (len := len) hYne
  have := hXY x hx y hy
  have := key X hX hXc
  have := key Y hY hYc
  omega

theorem lem_spaced_path.step_Q (hf : Paper.Statements.sec_stage2_base.f_well_defined) :
    Paper.Statements.lem_spaced_path.step_Q := by
  intro V _ τ v hv
  obtain ⟨⟨i, ⟨hi, hvi⟩, -⟩, hidx⟩ := hf V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal v hv
  have hfi : τ.f v = i := hidx i hi hvi
  rw [hfi]
  exact τ.hnf_normal.1 i (Nat.zero_le _) hi v hvi

theorem lem_spaced_path.step_arcs (hj : Paper.Statements.sec_stage2_base.joining_arcs) :
    Paper.Statements.lem_spaced_path.step_arcs := by
  intro V _ τ j hj'
  obtain ⟨-, -, h3, h4⟩ := hj V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal j hj'
  have hP := (τ.hnf.2.2.2.2.2.2 j (Nat.zero_le _) hj').1
  refine ⟨h3, ?_, h4, ?_⟩
  · intro x a hxa
    exact Paper.Lib.IsXYPath.endsAt_mem (hP.2 _ hxa) (by simp [EndsAt])
  · intro b y hby
    exact Paper.Lib.IsXYPath.startsAt_mem (hP.2 _ hby) (by simp [StartsAt])

theorem lem_spaced_path.step_connect (hc : Paper.Statements.lem_consecutive) :
    Paper.Statements.lem_spaced_path.step_connect := by
  intro V _ τ j j' hjj hj' a ha b hb
  have hwl := hc V τ.D τ.nf τ.w' 0 τ.ℓ' τ.hnf (j + 1) (j' - 1) (Nat.zero_le _) (by omega) (by omega)
  obtain ⟨R, hR, hRc⟩ := hwl {a} (Finset.singleton_subset_iff.2 ha) {b}
    (Finset.singleton_subset_iff.2 hb) rfl
  rw [Finset.card_singleton] at hRc
  obtain ⟨Q, rfl⟩ := Finset.card_eq_one.1 hRc
  have hQ := hR.2 Q (Finset.mem_singleton_self Q)
  obtain ⟨x, hx, hxQ⟩ := hQ.1
  obtain ⟨y, hy, hyQ⟩ := hQ.2
  rw [Finset.mem_singleton] at hx hy
  subst hx; subst hy
  exact ⟨Q, hR.1.1 Q (Finset.mem_singleton_self Q), hxQ, hyQ⟩

theorem lem_close_congestion.step_separator : Paper.Statements.lem_close_congestion.step_separator := by
  intro V _ D w ℓ hw hℓ p ŵ hŵ hp W hWc hWw hWs hWsi hWe hWei hcong hvis φ hφ Z hZ
  have hmeet : ∀ Q ∈ W, ∃ z ∈ Z, z ∈ Q := by
    intro Q hQ
    obtain ⟨hP, hh, hl⟩ := hφ Q hQ
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx⟩ := Paper.Lib.exists_startsAt (Paper.Lib.IsWalk.ne_nil (hWw Q hQ))
    obtain ⟨y, hy⟩ := Paper.Lib.exists_endsAt (Paper.Lib.IsWalk.ne_nil (hWw Q hQ))
    apply hZ (φ Q)
    · rw [Paper.Lib.isPath_deleteVerts_iff]
      refine ⟨Paper.Lib.IsPath.mono (Paper.Lib.listGraph_isSubgraph_linkGraph hQ) hP, ?_⟩
      intro v hv hvZ
      exact hcon v hvZ (Paper.Lib.mem_listGraph_verts.1 (Paper.Lib.IsPath.mem_verts hP hv))
    · refine ⟨⟨x, Paper.Lib.mem_starts_of_startsAt hQ hx, ?_⟩, ⟨y, Paper.Lib.mem_ends_of_endsAt hQ hy, ?_⟩⟩
      · rw [StartsAt, hh]; exact hx
      · rw [EndsAt, hl]; exact hy
  have hsub : W ⊆ Z.biUnion (fun z => W.filter (fun Q => z ∈ Q)) := by
    intro Q hQ
    obtain ⟨z, hz, hzQ⟩ := hmeet Q hQ
    exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨hQ, hzQ⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := Z) (t := fun z => W.filter (fun Q => z ∈ Q))
  have h3 : ∑ z ∈ Z, (W.filter (fun Q => z ∈ Q)).card ≤ ∑ _z ∈ Z, 3 :=
    Finset.sum_le_sum (fun z _ => hcong z)
  simp only [Finset.sum_const, smul_eq_mul] at h3
  rw [hWc] at h1
  simp only [closingW0] at h1
  omega

theorem lem_close_congestion.step_meet_ends : Paper.Statements.lem_close_congestion.step_meet_ends := by
  intro V _ W U hdeg Rs hRs Q hQ v hvQ hvU
  have hP := hRs.1.1 Q hQ
  have hvW : v ∈ (linkGraph W).verts := Paper.Lib.IsPath.mem_verts hP hvQ
  rcases hdeg v hvU hvW with ⟨-, hin⟩ | ⟨-, hout⟩
  · left
    by_contra hns
    obtain ⟨u, hu⟩ := Paper.Lib.Stage2a2.exists_pred_of_mem hvQ hns
    have harc : (u, v) ∈ (linkGraph W).arcs := Paper.Lib.IsPath.mem_arcs hP hu
    rw [Digraph.inDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hin
    exact hin _ (Finset.mem_filter.2 ⟨harc, rfl⟩)
  · right
    by_contra hns
    obtain ⟨u, hu⟩ := Paper.Lib.Stage2a2.exists_succ_of_mem hvQ hns
    have harc : (v, u) ∈ (linkGraph W).arcs := Paper.Lib.IsPath.mem_arcs hP hu
    rw [Digraph.outDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hout
    exact hout _ (Finset.mem_filter.2 ⟨harc, rfl⟩)

theorem lem_close_congestion.step_degrees : Paper.Statements.lem_close_congestion.step_degrees := by
  intro V _ D w ℓ hw hℓ p ŵ hŵ hp W hWc hWw hWs hWsi hWe hWei hcong hvis v hvp hvW
  have hdisj : Disjoint (p.B ℓ) (p.A 1) := by
    have hd := hp.2.2.2.1 ℓ 1 (by omega) le_rfl le_rfl (by omega) (by omega)
    have hB := (hp.2.2.2.2.1 ℓ (by omega) le_rfl).2.1
    have hA := (hp.2.2.2.2.1 1 le_rfl (by omega)).1
    exact Finset.disjoint_of_subset_left hB (Finset.disjoint_of_subset_right hA hd)
  have hpos : ∀ Q ∈ W, ∀ k, Q[k]? = some v →
      (k = 0 ∧ v ∈ p.B ℓ) ∨ (k + 1 = Q.length ∧ v ∈ p.A 1) := by
    intro Q hQ k hk
    rcases hvis Q hQ k v hk hvp with h | h
    · left
      refine ⟨h, ?_⟩
      obtain ⟨b, hb, hbQ⟩ := hWs Q hQ
      subst h
      have : b = v := by
        rw [StartsAt, List.head?_eq_getElem?, hk] at hbQ
        exact (Option.some.inj hbQ).symm
      rw [← this]; exact hb
    · right
      refine ⟨h, ?_⟩
      obtain ⟨a, ha, haQ⟩ := hWe Q hQ
      have : a = v := by
        rw [EndsAt, List.getLast?_eq_getElem?, show Q.length - 1 = k by omega, hk] at haQ
        exact (Option.some.inj haQ).symm
      rw [← this]; exact ha
  have hvW' : ∃ Q ∈ W, v ∈ Q := by
    simp only [linkGraph, Digraph.biUnion, Finset.mem_biUnion, Paper.Lib.mem_listGraph_verts] at hvW
    exact hvW
  obtain ⟨Q, hQ, hvQ⟩ := hvW'
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hvQ
  have hin0 : v ∈ p.B ℓ → (linkGraph W).inDeg v = 0 := by
    intro hvB
    rw [Digraph.inDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨e1, e2⟩ he
    rw [Finset.mem_filter] at he
    obtain ⟨Q', hQ', he'⟩ := Paper.Lib.mem_linkGraph_arcs.1 he.1
    rw [Paper.Lib.mem_listGraph_arcs] at he'
    obtain ⟨k', -, hk'⟩ := Paper.Lib.Stage2a2.mem_listArcs_iff_getElem?.1 he'.1
    simp only at he
    rw [he.2] at hk'
    rcases hpos Q' hQ' (k' + 1) hk' with ⟨h, -⟩ | ⟨-, hA⟩
    · omega
    · exact Finset.disjoint_left.1 hdisj hvB hA
  have hout0 : v ∈ p.A 1 → (linkGraph W).outDeg v = 0 := by
    intro hvA
    rw [Digraph.outDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨e1, e2⟩ he
    rw [Finset.mem_filter] at he
    obtain ⟨Q', hQ', he'⟩ := Paper.Lib.mem_linkGraph_arcs.1 he.1
    rw [Paper.Lib.mem_listGraph_arcs] at he'
    obtain ⟨k', hk', hk''⟩ := Paper.Lib.Stage2a2.mem_listArcs_iff_getElem?.1 he'.1
    simp only at he
    rw [he.2] at hk'
    have hlt : k' + 1 < Q'.length := (List.getElem?_eq_some_iff.1 hk'').1
    rcases hpos Q' hQ' k' hk' with ⟨-, hB⟩ | ⟨h, -⟩
    · exact Finset.disjoint_left.1 hdisj hB hvA
    · omega
  rcases hpos Q hQ k hk with ⟨rfl, hB⟩ | ⟨hl, hA⟩
  · left
    exact ⟨Paper.Lib.mem_starts_of_startsAt hQ (by rw [StartsAt, List.head?_eq_getElem?]; exact hk),
      hin0 hB⟩
  · right
    refine ⟨Paper.Lib.mem_ends_of_endsAt hQ ?_, hout0 hA⟩
    rw [EndsAt, List.getLast?_eq_getElem?, show Q.length - 1 = k by omega]
    exact hk

theorem lem_close_congestion (h1 : Paper.Statements.lem_close_congestion.step_paths)
    (h2 : Paper.Statements.lem_close_congestion.step_separator)
    (h3 : Paper.Statements.lem_close_congestion.step_linkage)
    (h4 : Paper.Statements.lem_close_congestion.step_degrees)
    (h5 : Paper.Statements.lem_close_congestion.step_meet_ends)
    (h6 : Paper.Statements.lem_close_congestion.step_cycle) :
    Paper.Statements.lem_close_congestion := by
  intro V _ D w ℓ hw hℓ p ŵ hŵ hp W hWc hWw hWs hWsi hWe hWei hcong hvis
  obtain ⟨φ, hφ⟩ := h1 V D W hWw
  have hsep := h2 V D w ℓ hw hℓ p ŵ hŵ hp W hWc hWw hWs hWsi hWe hWei hcong hvis φ hφ
  obtain ⟨Rs, hRs, hRsc⟩ := h3 V W w hsep
  have hdeg := h4 V D w ℓ hw hℓ p ŵ hŵ hp W hWc hWw hWs hWsi hWe hWei hcong hvis
  have hme := h5 V W (p.part 1 ℓ).verts hdeg Rs hRs
  exact h6 V D w ℓ hw hℓ p ŵ hŵ hp W hWc hWw hWs hWsi hWe hWei Rs hRs hRsc hme

open Paper.Lib.Stage2a2 in
theorem fig_stage2_slice.caption (hj : Paper.Statements.sec_stage2_base.joining_arcs)
    (hh : Paper.Statements.eq_stage2_reserves.h_le_wp) (hsub : Paper.Statements.eq_stage2_more.h_sub)
    (hv : Paper.Statements.sec_stage2_params.setting_values) :
    Paper.Statements.fig_stage2_slice.caption := by
  intro V _ τ Ω j hcl hj' hSj hSj1
  constructor
  · intro a ha
    obtain ⟨-, -, -, h4⟩ := hj V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal j hj'
    obtain ⟨u, hu, -⟩ := h4 a ha
    have hP := (τ.hnf.2.2.2.2.2.2 j (Nat.zero_le _) hj').1
    have huB : u ∈ τ.nf.B j := Paper.Lib.IsXYPath.startsAt_mem (hP.2 _ hu) rfl
    have huS : u ∈ (τ.nf.S j).verts := (τ.hnf.2.2.2.2.1 j (Nat.zero_le _) hj'.le).2.1 huB
    have haS : a ∈ (τ.nf.S (j + 1)).verts := (τ.hnf.2.2.2.2.1 (j + 1) (Nat.zero_le _) hj').1 ha
    have huBef := hSj huS
    have hua : u ≠ a := by
      have := (hP.1.1 _ hu).2
      simpa using this
    have harc : (u, a) ∈ τ.D0.arcs :=
      (P_isSubgraph_part (Nat.zero_le _) hj' hu).2 (Paper.Lib.mem_listGraph_arcs.2 ⟨by simp [listArcs], hua⟩)
    have hres : (auxPos u, auxNeg a) ∈ resN4 τ.D0 := Finset.mem_image.2 ⟨(u, a), harc, rfl⟩
    have hneg : auxNeg a ∈ Ω := by
      by_contra hn
      exact hcl.2 _ hres ⟨(Finset.mem_filter.1 huBef).2, hn⟩
    have haD0 : a ∈ τ.D0.verts := (S_isSubgraph_part (Nat.zero_le _) hj').1 haS
    have haΓ : a ∈ (linkUnion τ.R τ.D0).verts := Finset.mem_union_right _ haD0
    have hpos : auxPos a ∉ Ω := fun h =>
      Finset.disjoint_left.1 hSj1 haS (Finset.mem_filter.2 ⟨haΓ, h⟩)
    exact Finset.mem_filter.2 ⟨haΓ, hneg, hpos⟩
  · have hw0 : (0 : ℝ) < τ.w := by exact_mod_cast τ.hw
    have hA : 0 < densA (closingW0 τ.w) (closingL τ.ℓ) (closingDelta τ.w τ.ℓ) := by
      unfold densA
      apply lt_of_lt_of_le _ (le_max_right _ _)
      simp only [closingW0, closingL]
      push_cast
      apply mul_pos (mul_pos (by norm_num) (by linarith)) (by positivity)
    have hL : (0 : ℝ) < (closingL τ.ℓ : ℝ) := by unfold closingL; positivity
    have hK : 0 < densK (closingW0 τ.w) (closingL τ.ℓ) (closingDelta τ.w τ.ℓ) := by
      unfold densK; exact mul_pos (mul_pos (by norm_num) (pow_pos hL 2)) hA
    have hγ : 0 < closingGamma τ.w τ.ℓ := by
      unfold closingGamma densGamma densNu densEps
      exact div_pos (mul_pos (by norm_num) hK) (div_pos (div_pos one_pos hA) hK)
    have a := hsub τ.w τ.ℓ τ.hw τ.hℓ
    have b := hh V τ.toStage2Setting
    have c := (hv V τ.toStage2Setting).1
    have hr0 : (0 : ℝ) ≤ τ.r := Nat.cast_nonneg _
    rw [← c] at a
    have h4 : ((4 * τ.r : ℕ) : ℝ) ≤ τ.w' := by
      push_cast
      nlinarith [mul_nonneg hγ.le hr0]
    have h4' : 4 * τ.r ≤ τ.w' := by exact_mod_cast h4
    have := τ.hnf.1
    omega

theorem lem_locate_cut.step_route (hsr : Paper.Statements.lem_spaced_routing)
    (h1 : Paper.Statements.eq_stage2_reserves.r_lt_h) (h2 : Paper.Statements.eq_stage2_reserves.h_le_wp)
    (h3 : Paper.Statements.sec_stage2_params.setting_values) :
    Paper.Statements.lem_locate_cut.step_route := by
  intro V _ τ m U U' hU hUc hUf hU' hU'c hU'f
  have hr : τ.r + 1 ≤ τ.w' := by
    have a := h1 τ.w τ.ℓ τ.hw τ.hℓ
    have b := h2 V τ.toStage2Setting
    have c := (h3 V τ.toStage2Setting).1
    have : (τ.r : ℝ) < τ.w' := by linarith
    have := Nat.cast_lt.1 this
    omega
  obtain ⟨L, hL, hLc⟩ := hsr V τ.toStage2Normal (τ.r + 1) U U' (by omega) hr hU hU' hUc hU'c
    (fun x hx y hy => by have := hUf x hx; have := hU'f y hy; omega)
  exact ⟨L, Paper.Lib.IsXYLinkage.mono
    (Paper.Lib.Stage2a2.part_mono (Nat.zero_le _) (Paper.Lib.Stage2a2.nfMaxIdx_le _)) hL, hLc⟩

theorem lem_locate_cut.step_contradiction (hiii : Paper.Statements.lem_order_at_cut.iii)
    (hi : Paper.Statements.lem_order_at_cut.i) (hcc : Paper.Statements.sec_time_cuts.cut_closed)
    (hro : Paper.Statements.sec_stage2_linkages.rows_order) :
    Paper.Statements.lem_locate_cut.step_contradiction := by
  intro V _ τ Ω U U' L hcut hUB hU'B hL hLc
  obtain ⟨hRc, -, -, hRL, -⟩ := hro V τ
  have hG : τ.D0.IsSubgraph (linkUnion τ.R0 τ.D0) := Paper.Lib.isSubgraph_union_right _ _
  obtain ⟨-, -, hXc⟩ := hiii V (linkUnion τ.R0 τ.D0) τ.D0 τ.R Ω hG hRL hcut.1 hcut
  have hcl := hcc V (linkUnion τ.R0 τ.D0) τ.D0 τ.R Ω hG hRL hcut
  obtain ⟨P, hP, hPX⟩ := Paper.Lib.Stage2a2.exists_mem_disjoint_of_card_lt hL.1
    (show (xSet τ.R τ.D0 Ω).card < L.card by omega)
  obtain ⟨i, hi', hsufeq⟩ := hi V (linkUnion τ.R0 τ.D0) τ.D0 τ.R Ω hG hRL hcut.1 hcl P (hL.1.1 P hP) hPX
  obtain ⟨x, hxU, hx⟩ := (hL.2 P hP).1
  obtain ⟨y, hyU', hy⟩ := (hL.2 P hP).2
  have hxB : x ∈ P.toFinset ∩ befSet τ.R τ.D0 Ω :=
    Finset.mem_inter.2 ⟨List.mem_toFinset.2 (Paper.Lib.StartsAt.mem hx), hUB hxU⟩
  rw [hsufeq, List.mem_toFinset] at hxB
  have hi0 : i = 0 := by
    have hnd := (hL.1.1 P hP).2
    rw [Paper.Lib.StartsAt.eq_cons hx] at hxB hnd
    rcases i with _ | i
    · rfl
    · exfalso
      rw [List.drop_succ_cons] at hxB
      exact (List.nodup_cons.1 hnd).1 (List.mem_of_mem_drop hxB)
  have hyB : y ∈ (P.drop i).toFinset := by
    rw [hi0, List.drop_zero, List.mem_toFinset]; exact Paper.Lib.EndsAt.mem hy
  rw [← hsufeq] at hyB
  exact Finset.disjoint_left.1 hU'B hyU' (Finset.mem_inter.1 hyB).2

theorem lem_slice_or_cycle.step_splice_closed.H_closed (hmono : Paper.Statements.eq_stage2_monotone) :
    Paper.Statements.lem_slice_or_cycle.step_splice_closed.H_closed := by
  intro V _ τ m
  refine ⟨?_, ?_⟩
  · rintro ⟨v, b⟩ hx
    simp only [Stage2Rows.highCopies, Finset.mem_product, Finset.mem_filter] at hx
    simp only [Paper.Defs.residual, Finset.mem_product, Finset.mem_univ, and_true]
    exact Finset.mem_union_right _ hx.1.1
  · rintro ⟨a1, a2⟩ ha ⟨h1, h2⟩
    obtain ⟨⟨u, v⟩, hUV, heq⟩ := Finset.mem_image.1 ha
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [Stage2Rows.highCopies, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      and_true] at h1 h2
    apply h2
    refine ⟨(τ.D0.arcs_sub _ hUV).2, ?_⟩
    have hpath : IsPath τ.D0 [u, v] := Paper.Lib.isPath_pair.2 hUV
    have := (hmono V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal [u, v] hpath).1 u v
      ⟨τ.D0.loopless _ hUV, 0, 1, by norm_num, rfl, rfl⟩
    exact lt_of_lt_of_le h1.2 this

theorem lem_slice_or_cycle.step_splice_X (hiii : Paper.Statements.lem_order_at_cut.iii)
    (hro : Paper.Statements.sec_stage2_linkages.rows_order) :
    Paper.Statements.lem_slice_or_cycle.step_splice_X := by
  intro V _ τ Ω Ω' m hc hc' hsub
  obtain ⟨hRc, -, -, hRL, -⟩ := hro V τ
  have hG : τ.D0.IsSubgraph (linkUnion τ.R0 τ.D0) := Paper.Lib.isSubgraph_union_right _ _
  have hX1 := (hiii V _ τ.D0 τ.R Ω hG hRL hc.1 hc).2.2
  have hX2 := (hiii V _ τ.D0 τ.R Ω' hG hRL hc'.1 hc').2.2
  have hincl : τ.Xs (τ.splice Ω Ω' m) ⊆ τ.Xs Ω ∪ τ.Xs Ω' := by
    intro v hv
    simp only [Stage2Rows.Xs, xSet, Finset.mem_filter] at hv
    obtain ⟨hvΓ, hneg, hpos⟩ := hv
    simp only [Stage2Rows.splice, Finset.mem_union, Finset.mem_inter] at hneg hpos
    have hH : ∀ b : Bool, (v, b) ∈ τ.highCopies m ↔ v ∈ τ.D0.verts ∧ m < τ.f v := by
      intro b; simp [Stage2Rows.highCopies]
    rw [Finset.mem_union]
    by_cases hh : v ∈ τ.D0.verts ∧ m < τ.f v
    · right
      simp only [Stage2Rows.Xs, xSet, Finset.mem_filter]
      exact ⟨hvΓ, hneg.elim (fun h => hsub h) (fun h => h.1),
        fun h => hpos (Or.inr ⟨h, (hH true).2 hh⟩)⟩
    · left
      simp only [Stage2Rows.Xs, xSet, Finset.mem_filter]
      exact ⟨hvΓ, hneg.elim id (fun h => absurd ((hH false).1 h.2) hh), fun h => hpos (Or.inl h)⟩
  refine ⟨hincl, ?_⟩
  have := Finset.card_le_card hincl
  have := Finset.card_union_le (τ.Xs Ω) (τ.Xs Ω')
  simp only [Stage2Rows.Xs] at *
  omega

theorem lem_slice_or_cycle.step_splice_slice.agree
    (hsd : Paper.Statements.lem_slice_or_cycle.step_splice_def)
    (hf : Paper.Statements.sec_stage2_base.f_well_defined) :
    Paper.Statements.lem_slice_or_cycle.step_splice_slice.agree := by
  intro V _ τ Ω Ω' m hsub j hj v hv
  have hvD0 : v ∈ τ.D0.verts := (Paper.Lib.Stage2a2.S_isSubgraph_part (Nat.zero_le _) hj).1 hv
  have hfv : τ.f v = j := (hf V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal v hvD0).2 j hj hv
  obtain ⟨hhigh, hlow, -, -⟩ := hsd V τ Ω Ω' m hsub
  have hvΓ : v ∈ (linkUnion τ.R τ.D0).verts := Finset.mem_union_right _ hvD0
  constructor
  · intro hjm
    simp only [Stage2Rows.Bef, befSet, Finset.mem_filter, hvΓ, true_and]
    exact hlow v true (fun h => by have := h.2; omega)
  · intro hmj
    simp only [Stage2Rows.Bef, befSet, Finset.mem_filter, hvΓ, true_and]
    exact hhigh v true hvD0 (by omega)

theorem lem_slice_or_cycle.step_splice_slice
    (hag : Paper.Statements.lem_slice_or_cycle.step_splice_slice.agree)
    (hmono : Paper.Statements.def_slice.monotone) :
    Paper.Statements.lem_slice_or_cycle.step_splice_slice := by
  intro V _ τ Ω Ω' m q q' hsub hcl hX hS1 hmq hS2 hqm
  refine ⟨hcl, hX, ?_, ?_⟩
  · have h1 := (hmono V τ Ω q' m).1 hmq hS1
    unfold Stage2Rows.S1 at h1 ⊢
    rw [Finset.filter_congr (q := fun i : ℕ => (i : ℤ) ≤ (m : ℤ) ∧ ∃ v ∈ (τ.nf.S i).verts, v ∈ τ.Bef Ω)]
    · exact h1
    intro i hi
    simp only [Finset.mem_range] at hi
    constructor
    · rintro ⟨him, v, hv, hvB⟩
      exact ⟨him, v, hv, ((hag V τ Ω Ω' m hsub i (by omega) v hv).1 (by omega)).1 hvB⟩
    · rintro ⟨him, v, hv, hvB⟩
      exact ⟨him, v, hv, ((hag V τ Ω Ω' m hsub i (by omega) v hv).1 (by omega)).2 hvB⟩
  · have h2 := (hmono V τ Ω' (q - 1) m).2 hqm hS2
    unfold Stage2Rows.S2 at h2 ⊢
    rw [Finset.filter_congr (q := fun i : ℕ => (m : ℤ) + 3 ≤ (i : ℤ) ∧ ∃ v ∈ (τ.nf.S i).verts, v ∉ τ.Bef Ω')]
    · exact h2
    intro i hi
    simp only [Finset.mem_range] at hi
    constructor
    · rintro ⟨him, v, hv, hvB⟩
      exact ⟨him, v, hv, fun h => hvB (((hag V τ Ω Ω' m hsub i (by omega) v hv).2 (by omega)).2 h)⟩
    · rintro ⟨him, v, hv, hvB⟩
      exact ⟨him, v, hv, fun h => hvB (((hag V τ Ω Ω' m hsub i (by omega) v hv).2 (by omega)).1 h)⟩

theorem lem_slice_or_cycle.step_segment (hiii : Paper.Statements.lem_order_at_cut.iii) :
    Paper.Statements.lem_slice_or_cycle.step_segment := by
  intro V _ τ Ω Ω' hc hc' hsub Q hQ
  have hG : τ.D0.IsSubgraph (linkUnion τ.R0 τ.D0) := Paper.Lib.isSubgraph_union_right _ _
  obtain ⟨L, hL, hLs⟩ := (hiii V _ τ.D0 τ.R Ω hG τ.hR.1 hc.1 hc).1 Q hQ
  obtain ⟨L', hL', hL's⟩ := (hiii V _ τ.D0 τ.R Ω' hG τ.hR.1 hc'.1 hc').1 Q hQ
  have hLL : L ≤ L' := by
    by_contra hlt
    push Not at hlt
    have hi : L' < (auxSeq Q).length := by omega
    have h1 := (hLs L' hi).2 hlt
    have h2 := (hL's L' hi).1 (hsub h1)
    omega
  refine ⟨L, L', hLL, hL', ?_⟩
  intro k x hk
  have hklt : k < (auxSeq Q).length := (List.getElem?_eq_some_iff.1 hk).1
  have hx : (auxSeq Q)[k] = x := (List.getElem?_eq_some_iff.1 hk).2
  rw [← hx, Finset.mem_sdiff, hLs k hklt, hL's k hklt]
  constructor <;> intro h <;> omega

/-- Proof of `lem_slice_or_cycle.step_ends` (lines 7207-7209). The clusters `S_0, …, S_{2r}` are
non-empty (their interfaces have `w' ≥ 1` vertices) and lie in `V(D_0) ⊆ V(Γ)` by the definition of
the part `D_0`, so no description of the vertex sets of parts is needed. -/
theorem lem_slice_or_cycle.step_ends (hbe : Paper.Statements.sec_stage2_cuts.bef_ends)
    (hl : Paper.Statements.eq_stage2_more.ell_gt_2r)
    (hv : Paper.Statements.sec_stage2_params.setting_values) :
    Paper.Statements.lem_slice_or_cycle.step_ends := by
  classical
  intro V _ τ q' hq'
  obtain ⟨hB0, hBM⟩ := hbe V τ
  have hS10 : τ.S1 (τ.Ω 0) q' := by
    unfold Stage2Rows.S1; rw [hB0]; simp
  have hℓ' : 2 * τ.r < τ.ℓ' := by
    have a := hl V τ.toStage2Setting
    have b := (hv V τ.toStage2Setting).1
    have : ((2 * τ.r : ℕ) : ℝ) < τ.ℓ' := by push_cast; linarith
    exact_mod_cast this
  have hS1M : ¬ τ.S1 (τ.Ω τ.M) q' := by
    unfold Stage2Rows.S1
    rw [hBM, not_le]
    calc 2 * τ.r < (Finset.range (2 * τ.r + 1)).card := by simp
      _ ≤ _ := Finset.card_le_card ?_
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, by omega, ?_⟩
    obtain ⟨hAS, -, -, hAc, -⟩ := τ.hnf.2.2.2.2.1 i (Nat.zero_le _) (by omega)
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [hAc]; exact τ.hnf.1 : 0 < (τ.nf.A i).card)
    refine ⟨a, hAS ha, ?_⟩
    show a ∈ (linkGraph τ.R).verts ∪ τ.D0.verts
    exact Finset.mem_union_right _
      ((Paper.Lib.Stage2a2.S_isSubgraph_part (Nat.zero_le _) (by omega)).1 (hAS ha))
  have hex : ∃ i, i ≤ τ.M ∧ ¬ τ.S1 (τ.Ω i) q' := ⟨τ.M, le_rfl, hS1M⟩
  refine ⟨hS10, hS1M, ?_⟩
  unfold Stage2Cuts.firstFailS1
  rw [dite_eq_left hex]
  have hspec := Nat.find_spec hex
  have hpos : 1 ≤ Nat.find hex := by
    by_contra h0
    have h00 : Nat.find hex = 0 := by omega
    rw [h00] at hspec
    exact hspec.2 hS10
  refine ⟨hpos, hspec.1, hspec.2, ?_⟩
  have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  push Not at hmin
  exact hmin (by omega)

theorem lem_slice_or_cycle.step_nesting (hends : Paper.Statements.lem_slice_or_cycle.step_ends)
    (hmono : Paper.Statements.def_slice.monotone)
    (hsd : Paper.Statements.lem_slice_or_cycle.step_splice_def) :
    Paper.Statements.lem_slice_or_cycle.step_nesting := by
  classical
  intro V _ τ d q hq hinc hsing
  choose! m Ωs hS using hsing
  refine ⟨Ωs, m, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hS t ht
    exact ⟨h3, h1, h2, h4⟩
  · have hs4 : 4 ≤ τ.s := by unfold Stage2Setting.s stage2SOf; omega
    have hE : ∀ t, t ≤ d → 1 ≤ τ.firstFailS1 ((q t : ℤ) + τ.s - 3) ∧
        τ.firstFailS1 ((q t : ℤ) + τ.s - 3) ≤ τ.M ∧
        ¬ τ.S1 (τ.Ω (τ.firstFailS1 ((q t : ℤ) + τ.s - 3))) ((q t : ℤ) + τ.s - 3) := by
      intro t ht
      obtain ⟨-, -, a, b, c, -⟩ := hends V τ ((q t : ℤ) + τ.s - 3)
        (by have := (hq t ht).1; omega)
      exact ⟨a, b, c⟩
    have hchain : ∀ a b, a ≤ b → b ≤ τ.M → τ.Ω a ⊆ τ.Ω b :=
      fun a b hab hb => Paper.Lib.Stage2a2.chain_mono τ.hchain.2.2.1 hab hb
    have hsand : ∀ t, t ≤ d → τ.Ω (τ.firstFailS1 ((q t : ℤ) + τ.s - 3) - 1) ⊆ Ωs t ∧
        Ωs t ⊆ τ.Ω (τ.firstFailS1 ((q t : ℤ) + τ.s - 3)) := by
      intro t ht
      obtain ⟨hi1, hiM, -⟩ := hE t ht
      have hsub := hchain _ _ (Nat.sub_le _ 1) hiM
      obtain ⟨-, -, -, -, hcase⟩ := hS t ht
      rcases hcase with ⟨-, heq⟩ | ⟨-, heq⟩
      · rw [heq]; exact ⟨hsub, subset_rfl⟩
      · rw [heq]
        obtain ⟨-, -, h3, h4⟩ := hsd V τ.toStage2Rows _ _ (m t) hsub
        exact ⟨h3, h4⟩
    have ht1 : t + 1 ≤ d := ht
    obtain ⟨hi1, hiM, hfail⟩ := hE t ht.le
    obtain ⟨hi1', hiM', -⟩ := hE (t + 1) ht1
    have hqq : q t + τ.s ≤ q (t + 1) := hinc t ht
    have hle : τ.firstFailS1 ((q (t + 1) : ℤ) + τ.s - 3) ≤ τ.firstFailS1 ((q t : ℤ) + τ.s - 3) := by
      have hf2 : ¬ τ.S1 (τ.Ω (τ.firstFailS1 ((q t : ℤ) + τ.s - 3))) ((q (t + 1) : ℤ) + τ.s - 3) :=
        fun h => hfail ((hmono V τ.toStage2Rows _ _ _).1 (by omega) h)
      have hex : ∃ i, i ≤ τ.M ∧ ¬ τ.S1 (τ.Ω i) ((q (t + 1) : ℤ) + τ.s - 3) := ⟨_, hiM, hf2⟩
      conv_lhs => unfold Stage2Cuts.firstFailS1
      rw [dite_eq_left hex]
      exact Nat.find_min' hex ⟨hiM, hf2⟩
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · calc Ωs (t + 1) ⊆ τ.Ω (τ.firstFailS1 ((q (t + 1) : ℤ) + τ.s - 3)) := (hsand (t + 1) ht1).2
        _ ⊆ τ.Ω (τ.firstFailS1 ((q t : ℤ) + τ.s - 3) - 1) := hchain _ _ (by omega) (by omega)
        _ ⊆ Ωs t := (hsand t ht.le).1
    · obtain ⟨-, -, -, -, hcase⟩ := hS t ht.le
      rcases hcase with ⟨-, heqt⟩ | ⟨hnS1, heqt⟩
      · rw [heqt]
        have := (hsand (t + 1) ht1).2
        rwa [heq] at this
      · obtain ⟨hm1, -, -, -, hcase'⟩ := hS (t + 1) ht1
        rcases hcase' with ⟨hS1', -⟩ | ⟨-, heqt'⟩
        · exfalso
          apply hnS1
          rw [heq] at hS1'
          exact (hmono V τ.toStage2Rows _ (q (t + 1) : ℤ) (q t : ℤ)).1 (by omega) hS1'
        · rw [heqt, heqt', heq]
          have hmt : m t < m (t + 1) := by
            obtain ⟨-, h2, -⟩ := hS t ht.le
            omega
          intro x hx
          simp only [Stage2Rows.splice, Finset.mem_union, Finset.mem_inter] at hx ⊢
          rcases hx with hx | ⟨hx1, hx2⟩
          · exact Or.inl hx
          · right
            refine ⟨hx1, ?_⟩
            obtain ⟨v, b⟩ := x
            simp only [Stage2Rows.highCopies, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
              and_true] at hx2 ⊢
            exact ⟨hx2.1, by omega⟩

/-- Proof of `lem:close-rows` (lines 7005-7029), assembled from its steps. The remark of line 7011
(`w_0 ≤ w'`, `1 ≤ y_1 < y_2 ≤ ℓ'-1`, the step `lem_close_rows.step_params`) is used inside the steps
`step_X1`, `step_X2` and `step_apply`, which are stated from the hypotheses of the lemma; the assembly
itself does not use it. In case (b) the vertices `z_R` are chosen by a choice function. -/
theorem lem_close_rows (hX1 : Paper.Statements.lem_close_rows.step_X1)
    (hX2 : Paper.Statements.lem_close_rows.step_X2) (hW : Paper.Statements.lem_close_rows.step_walks)
    (hV : Paper.Statements.lem_close_rows.step_visits)
    (hC : Paper.Statements.lem_close_rows.step_congestion)
    (hA : Paper.Statements.lem_close_rows.step_apply) :
    Paper.Statements.lem_close_rows := by
  intro V _ τ y₁ y₂ hy1 hy2 hyl R' hR' hR'c hab
  obtain ⟨X₁, hX₁⟩ := hX1 V τ y₁ y₂ hy1 hy2 hyl R' hR' hR'c
  have key : ∀ W, τ.IsReturnWalkFamily y₁ y₂ R' X₁ W → τ.HasCycle := by
    intro W hWf
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hW V τ y₁ y₂ hy1 hy2 hyl R' hR' hR'c X₁ hX₁ W hWf
    exact hA V τ y₁ y₂ hy1 hy2 hyl W h1 h2 h3 h4 h5 h6
      (hC V τ y₁ y₂ hy1 hy2 hyl R' hR' hR'c X₁ hX₁ W hWf)
      (hV V τ y₁ y₂ hy1 hy2 hyl R' hR' hR'c X₁ hX₁ W hWf)
  rcases hab with ha | hb
  · obtain ⟨X₂, hX₂⟩ := hX2 V τ y₁ y₂ hy1 hy2 hyl R' hR' hR'c ha
    exact key _ (Or.inl ⟨X₂, ha, hX₂, rfl⟩)
  · have hne : R'.Nonempty := by
      apply Finset.card_pos.1
      rw [hR'c]
      unfold Stage2Setting.w0 closingW0
      have := τ.hw
      omega
    obtain ⟨Q0, hQ0⟩ := hne
    obtain ⟨z0, -, -, -⟩ := hb Q0 hQ0
    have : ∀ Q : List V, ∃ z : V, Q ∈ R' → (z ∈ τ.nf.B y₂ ∧ z ∈ Q ∧
        ∀ x ∈ densSuffixFrom Q z, x ∈ (τ.nf.part y₁ y₂).verts → x = z) := by
      intro Q
      by_cases hQ : Q ∈ R'
      · obtain ⟨z, hzB, hzQ, hzs⟩ := hb Q hQ
        exact ⟨z, fun _ => ⟨hzB, hzQ, hzs⟩⟩
      · exact ⟨z0, fun h => absurd h hQ⟩
    choose z hz using this
    exact key _ (Or.inr ⟨z, fun Q hQ => hz Q hQ, rfl⟩)

theorem lem_spaced_routing.step_reverse.reverse_part :
    Paper.Statements.lem_spaced_routing.step_reverse.reverse_part := by
  intro V _ D p ŵ len hp hn
  refine ⟨fun i j hij hjl => ?_, fun i hi => ⟨?_, ?_, ?_⟩⟩
  · have hbi : ∀ F : ℕ → Digraph V, Digraph.biUnion (Finset.Icc (len - j) (len - i))
        (fun k => F (len - k)) = Digraph.biUnion (Finset.Icc i j) F := by
      intro F
      refine Paper.Lib.Digraph.ext' ?_ ?_
      · ext x
        simp only [Digraph.biUnion, Finset.mem_biUnion, Finset.mem_Icc]
        constructor
        · rintro ⟨k, hk, hx⟩; exact ⟨len - k, by omega, hx⟩
        · rintro ⟨k, hk, hx⟩
          exact ⟨len - k, by omega, by rw [show len - (len - k) = k by omega]; exact hx⟩
      · ext x
        simp only [Digraph.biUnion, Finset.mem_biUnion, Finset.mem_Icc]
        constructor
        · rintro ⟨k, hk, hx⟩; exact ⟨len - k, by omega, hx⟩
        · rintro ⟨k, hk, hx⟩
          exact ⟨len - k, by omega, by rw [show len - (len - k) = k by omega]; exact hx⟩
    have h2 : (Finset.Ico (len - j) (len - i)).biUnion (p.revPath len).P =
        linkRev ((Finset.Ico i j).biUnion p.P) := by
      ext Q
      simp only [Finset.mem_biUnion, Finset.mem_Ico, WLData.revPath, Paper.Lib.mem_linkRev]
      constructor
      · rintro ⟨k, hk, hQ⟩; exact ⟨len - 1 - k, by omega, hQ⟩
      · rintro ⟨k, hk, hQ⟩
        exact ⟨len - 1 - k, by omega, by rw [show len - 1 - (len - 1 - k) = k by omega]; exact hQ⟩
    have h1 := hbi (fun k => (p.S k).rev)
    simp only [WLData.part]
    rw [Paper.Lib.Digraph.union_rev, Paper.Lib.Digraph.biUnion_rev, ← Paper.Lib.linkGraph_linkRev, ← h2,
      ← h1]
    rfl
  · simp only [WLData.revPath]; rw [show len - (len - i) = i by omega]
  · simp only [WLData.revPath]; rw [show len - (len - i) = i by omega]
  · simp only [WLData.revPath]; rw [show len - (len - i) = i by omega]

theorem lem_spaced_routing.step_reverse.reverse_index
    (hf : Paper.Statements.sec_stage2_base.f_well_defined) :
    Paper.Statements.lem_spaced_routing.step_reverse.reverse_index := by
  intro V _ D p ŵ len hp hn v hv
  obtain ⟨⟨i, ⟨hi, hvi⟩, huniq⟩, hidx⟩ := hf V D p ŵ len hp hn v hv
  rw [hidx i hi hvi]
  have hex : ∃ k, k ≤ len ∧ v ∈ ((p.revPath len).S k).verts :=
    ⟨len - i, by omega, by simp only [WLData.revPath, show len - (len - i) = i by omega]; exact hvi⟩
  unfold nfIndex
  rw [dite_eq_left hex]
  have hspec := Nat.find_spec hex
  have : len - Nat.find hex = i := huniq _ ⟨by omega, hspec.2⟩
  omega

open Paper.Lib.Stage2a2 in
/-- Proof of `lem_spaced_routing.step_reverse` (lines 6902-6908): the construction of `𝓧_q`
(`step_X_induction`) in the reversed base path, which is in normal form with index `ℓ'-f`
(`step_reverse.reverse_path`, `.reverse_index`) and has the parts `D₀[i,j]^rev`
(`.reverse_part`), then reversal of the paths of the resulting linkage (`sec_prelim_digraphs.linkage_rev`).
The ends of the reversed linkage are the starts `Y` of the original one, since the last vertex of a
reversed list is the first vertex of the list (a fact about lists, `Paper.Lib.ends_linkRev`). -/
theorem lem_spaced_routing.step_reverse (hX : Paper.Statements.lem_spaced_routing.step_X_induction)
    (hrp : Paper.Statements.lem_spaced_routing.step_reverse.reverse_path)
    (hri : Paper.Statements.lem_spaced_routing.step_reverse.reverse_index)
    (hrpart : Paper.Statements.lem_spaced_routing.step_reverse.reverse_part)
    (hlr : Paper.Statements.sec_prelim_digraphs.linkage_rev) :
    Paper.Statements.lem_spaced_routing.step_reverse := by
  intro V _ D p ŵ len hp hn Y hY hY1 hYw
  obtain ⟨hp', hn'⟩ := hrp V D p ŵ len hp hn
  have hidx := hri V D p ŵ len hp hn
  obtain ⟨hpart, hS⟩ := hrpart V D p ŵ len hp hn
  have hD0 : (p.revPath len).part 0 len = (p.part 0 len).rev := by
    have := hpart 0 len (Nat.zero_le _) le_rfl
    simpa using this
  have hYr : IsSpaced (p.revPath len) len Y := by
    refine ⟨?_, ?_⟩
    · rw [hD0]; exact hY.1
    · intro y hy y' hy' hne
      rw [hidx y (hY.1 hy), hidx y' (hY.1 hy')]
      have := hY.2 y hy y' hy' hne
      have h1 := nfIndex_le p len y
      have h2 := nfIndex_le p len y'
      rw [Nat.cast_sub h1, Nat.cast_sub h2,
        show ((len : ℤ) - nfIndex p len y) - ((len : ℤ) - nfIndex p len y') =
          -((nfIndex p len y : ℤ) - nfIndex p len y') by ring, abs_neg]
      exact this
  obtain ⟨L, hL, hLc, hLs, hLe⟩ := hX V D.rev (p.revPath len) ŵ len hp' hn' Y hYr hY1 hYw
  have hne : Y.Nonempty := Finset.card_pos.1 (by omega)
  have hmin : nfMinIdx (p.revPath len) len Y = len - nfMaxIdx p len Y := by
    obtain ⟨y, hy, hye⟩ := exists_eq_nfMaxIdx (p := p) (len := len) hne
    obtain ⟨y', hy', hye'⟩ := exists_eq_nfMinIdx (p := p.revPath len) (len := len) hne
    have a := nfMinIdx_le (p := p.revPath len) (len := len) hy
    have b := le_nfMaxIdx (p := p) (len := len) hy'
    rw [hidx y (hY.1 hy), hye] at a
    rw [← hye', hidx y' (hY.1 hy')]
    rw [← hye', hidx y' (hY.1 hy')] at a
    omega
  have hmax : nfMaxIdx (p.revPath len) len Y = len - nfMinIdx p len Y := by
    obtain ⟨y, hy, hye⟩ := exists_eq_nfMinIdx (p := p) (len := len) hne
    obtain ⟨y', hy', hye'⟩ := exists_eq_nfMaxIdx (p := p.revPath len) (len := len) hne
    have a := le_nfMaxIdx (p := p.revPath len) (len := len) hy
    have b := nfMinIdx_le (p := p) (len := len) hy'
    have c := nfIndex_le p len y'
    rw [hidx y (hY.1 hy), hye] at a
    rw [← hye', hidx y' (hY.1 hy')]
    rw [← hye', hidx y' (hY.1 hy')] at a
    omega
  rw [hmin, hmax] at hL
  rw [hmax] at hLe
  have hle := nfMinIdx_le_nfMaxIdx (p := p) (len := len) hne
  rw [hpart _ _ hle (nfMaxIdx_le Y)] at hL
  rw [(hS _ (le_trans hle (nfMaxIdx_le Y))).2.2] at hLe
  obtain ⟨hL', hL'c, -⟩ := hlr V _ _ _ L (Paper.Lib.IsLinkage.isXYLinkage_starts_ends hL)
  rw [Paper.Lib.Digraph.rev_rev, hLs] at hL'
  refine ⟨linkRev L, hL'.1, by rw [hL'c, hLc], ?_, ?_⟩
  · rw [Paper.Lib.ends_linkRev, hLs]
  · exact (Paper.Lib.IsXYLinkage.starts_subset hL').trans hLe

theorem lem_slice_or_cycle.step_case1 (hlc : Paper.Statements.lem_locate_cut)
    (hends : Paper.Statements.lem_slice_or_cycle.step_ends)
    (hiii : Paper.Statements.lem_order_at_cut.iii) (hcc : Paper.Statements.sec_time_cuts.cut_closed)
    (hro : Paper.Statements.sec_stage2_linkages.rows_order) :
    Paper.Statements.lem_slice_or_cycle.step_case1 := by
  classical
  intro V _ τ q hq hqs hS1
  have hs4 : 4 ≤ τ.s := by unfold Stage2Setting.s stage2SOf; omega
  obtain ⟨-, -, hi1, hiM, hfail, -⟩ := hends V τ ((q : ℤ) + τ.s - 3) (by omega)
  set i := τ.firstFailS1 ((q : ℤ) + τ.s - 3) with hi
  have hcut : τ.Cut (τ.Ω i) := τ.hchain.2.2.2 i hiM
  have hcast : ∀ k : ℕ, (((q + k : ℕ)) : ℤ) = (q : ℤ) + (k : ℤ) := fun k => by push_cast; ring
  have hex : ∃ k : ℕ, ¬ τ.S1 (τ.Ω i) ((q : ℤ) + (k : ℤ)) := by
    refine ⟨τ.s - 3, ?_⟩
    rwa [show (q : ℤ) + ((τ.s - 3 : ℕ) : ℤ) = (q : ℤ) + τ.s - 3 by push_cast [show 3 ≤ τ.s by omega]; ring]
  have hk0 : ¬ τ.S1 (τ.Ω i) ((q : ℤ) + (Nat.find hex : ℤ)) := Nat.find_spec hex
  have hk0pos : 1 ≤ Nat.find hex := by
    by_contra h
    have h0 : Nat.find hex = 0 := by omega
    rw [h0] at hk0
    simp only [Nat.cast_zero, add_zero] at hk0
    exact hk0 hS1
  have hk0le : Nat.find hex ≤ τ.s - 3 := Nat.find_min' hex (by
    rwa [show (q : ℤ) + ((τ.s - 3 : ℕ) : ℤ) = (q : ℤ) + τ.s - 3 by push_cast [show 3 ≤ τ.s by omega]; ring])
  have hS1m : τ.S1 (τ.Ω i) (((q + (Nat.find hex - 1) : ℕ)) : ℤ) := by
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push Not at this
    rwa [hcast]
  have hG : τ.D0.IsSubgraph (linkUnion τ.R0 τ.D0) := Paper.Lib.isSubgraph_union_right _ _
  obtain ⟨hRc, -, -, hRL, -⟩ := hro V τ.toStage2Rows
  obtain ⟨hsimple, -, hXc⟩ := hiii V _ τ.D0 τ.R (τ.Ω i) hG hRL hcut.1 hcut
  refine ⟨q + (Nat.find hex - 1), by omega, by push_cast [hk0pos]; omega, ?_, hsimple⟩
  refine ⟨hcc V _ τ.D0 τ.R (τ.Ω i) hG hRL hcut, by simp only [Stage2Rows.Xs]; omega, hS1m, ?_⟩
  apply hlc V τ.toStage2Rows _ _ hcut
  rwa [show (((q + (Nat.find hex - 1) : ℕ)) : ℤ) + 1 = (q : ℤ) + (Nat.find hex : ℤ) by
    push_cast [hk0pos]; ring]

theorem lem_slice_or_cycle.step_case2_Y (hlc : Paper.Statements.lem_locate_cut)
    (hpv : Paper.Statements.sec_stage2_base.part_vertices)
    (hsq : Paper.Statements.lem_slice_or_cycle.step_q) :
    Paper.Statements.lem_slice_or_cycle.step_case2_Y := by
  classical
  intro V _ τ q hq2 hqs hnS1
  set i := τ.firstFailS1 ((q : ℤ) + τ.s - 3) with hi
  have hiM : i ≤ τ.M := by
    rw [hi]; unfold Stage2Cuts.firstFailS1
    split_ifs with h
    · exact (Nat.find_spec h).1
    · exact Nat.zero_le _
  have hcut : τ.Cut (τ.Ω i) := τ.hchain.2.2.2 i hiM
  have hS2 : τ.S2 (τ.Ω i) ((q : ℤ) - 1) := by
    apply hlc V τ.toStage2Rows _ _ hcut
    rwa [show (q : ℤ) - 1 + 1 = (q : ℤ) by ring]
  refine ⟨hS2, ?_⟩
  have hsq' := hsq V τ.toStage2Setting q
  have hℓ := τ.hℓ
  -- some block of `ℓ` consecutive cluster indices in `[q+2, q']` is contained in `Bef(Ω_i)`
  have hblock : ∃ t, t ≤ 2 * τ.r ∧ ∀ k, q + 2 + t * τ.ℓ ≤ k → k + 1 ≤ q + 2 + t * τ.ℓ + τ.ℓ →
      (τ.nf.S k).verts ⊆ τ.Bef (τ.Ω i) := by
    by_contra hcon
    push Not at hcon
    choose! kk hkk1 hkk2 hkk3 using hcon
    have hkk : ∀ t, t ≤ 2 * τ.r → ∃ v ∈ (τ.nf.S (kk t)).verts, v ∉ τ.Bef (τ.Ω i) := by
      intro t ht
      obtain ⟨v, hv, hvB⟩ := Finset.not_subset.1 (hkk3 t ht)
      exact ⟨v, hv, hvB⟩
    have hbound : ∀ t, t ≤ 2 * τ.r → kk t + 1 ≤ q + 2 + 2 * τ.r * τ.ℓ + τ.ℓ := by
      intro t ht
      have h1 := hkk2 t ht
      have h2 : t * τ.ℓ ≤ 2 * τ.r * τ.ℓ := Nat.mul_le_mul_right _ ht
      omega
    have hinj : Set.InjOn kk (Finset.range (2 * τ.r + 1) : Set ℕ) := by
      intro t ht t' ht' heq
      simp only [Finset.coe_range, Set.mem_Iio] at ht ht'
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have h1 := hkk2 t (by omega)
        have h2 := hkk1 t' (by omega)
        have h3 : (t + 1) * τ.ℓ ≤ t' * τ.ℓ := Nat.mul_le_mul_right _ h
        rw [Nat.succ_mul] at h3
        omega
      · have h1 := hkk2 t' (by omega)
        have h2 := hkk1 t (by omega)
        have h3 : (t' + 1) * τ.ℓ ≤ t * τ.ℓ := Nat.mul_le_mul_right _ h
        rw [Nat.succ_mul] at h3
        omega
    have hsub : (Finset.range (2 * τ.r + 1)).image kk ⊆ (Finset.range (τ.ℓ' + 1)).filter
        (fun k : ℕ => (q : ℤ) - 1 + 3 ≤ (k : ℤ) ∧ ∃ v ∈ (τ.nf.S k).verts, v ∉ τ.Bef (τ.Ω i)) := by
      intro k hk
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hk
      rw [Finset.mem_range] at ht
      have h1 := hkk1 t (by omega)
      have h2 := hbound t (by omega)
      have h3 : 2 * τ.r * τ.ℓ + τ.ℓ = (2 * τ.r + 1) * τ.ℓ := by ring
      have h4 : (q : ℤ) + τ.s - 1 - 2 = q + (2 * τ.r + 1) * τ.ℓ + 1 := hsq'
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, by omega, hkk t (by omega)⟩
      have : ((kk t : ℕ) : ℤ) + 1 ≤ (q : ℤ) + τ.s - 3 + 1 := by
        have : ((kk t + 1 : ℕ) : ℤ) ≤ ((q + 2 + 2 * τ.r * τ.ℓ + τ.ℓ : ℕ) : ℤ) := by exact_mod_cast h2
        push_cast at this
        have h5 : ((2 * τ.r * τ.ℓ + τ.ℓ : ℕ) : ℤ) = (((2 * τ.r + 1) * τ.ℓ : ℕ) : ℤ) := by rw [h3]
        push_cast at h5
        linarith
      omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hc
    unfold Stage2Rows.S2 at hS2
    omega
  obtain ⟨t, ht, hblk⟩ := hblock
  have h2 : t * τ.ℓ ≤ 2 * τ.r * τ.ℓ := Nat.mul_le_mul_right _ ht
  have h3 : 2 * τ.r * τ.ℓ + τ.ℓ = (2 * τ.r + 1) * τ.ℓ := by ring
  have hm : ((q + 2 + t * τ.ℓ + τ.ℓ - 1 : ℕ) : ℤ) ≤ (q : ℤ) + τ.s - 3 := by
    have h4 : (q : ℤ) + τ.s - 1 - 2 = q + (2 * τ.r + 1) * τ.ℓ + 1 := hsq'
    have h5 : ((q + 2 + t * τ.ℓ + τ.ℓ - 1 : ℕ) : ℤ) ≤ ((q + 2 * τ.r * τ.ℓ + τ.ℓ + 1 : ℕ) : ℤ) := by
      exact_mod_cast (by omega : q + 2 + t * τ.ℓ + τ.ℓ - 1 ≤ q + 2 * τ.r * τ.ℓ + τ.ℓ + 1)
    have h6 : ((2 * τ.r * τ.ℓ + τ.ℓ : ℕ) : ℤ) = (((2 * τ.r + 1) * τ.ℓ : ℕ) : ℤ) := by rw [h3]
    push_cast at h5 h6
    linarith
  have hmℓ' : q + 2 + t * τ.ℓ + τ.ℓ - 1 + 1 ≤ τ.ℓ' := by
    have : ((q + 2 + t * τ.ℓ + τ.ℓ - 1 : ℕ) : ℤ) + 1 ≤ (τ.ℓ' : ℤ) := by
      have : ((q + τ.s : ℕ) : ℤ) ≤ τ.ℓ' := by exact_mod_cast hqs
      push_cast at this
      linarith
    omega
  refine ⟨q + 2 + t * τ.ℓ, q + 2 + t * τ.ℓ + τ.ℓ - 1, by omega, by omega, hm, ?_, by omega, hmℓ'⟩
  rw [hpv V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal _ _ (by omega) (by omega)]
  intro v hv
  obtain ⟨k, hk, hvk⟩ := Finset.mem_biUnion.1 hv
  rw [Finset.mem_Icc] at hk
  exact hblk k hk.1 (by omega) hvk

theorem lem_slice_or_cycle.step_arc_in_D0 : Paper.Statements.lem_slice_or_cycle.step_arc_in_D0 := by
  intro V _ τ i hi1 hiM Q hQ k u v hk hk1 hu hv
  obtain ⟨j, hj, hpar⟩ := Paper.Lib.Stage2a2.getElem?_auxSeq_eq_some hk
  have hkj : k = 2 * j + 1 := by
    rcases hpar with ⟨-, h⟩ | ⟨h, -⟩
    · simp at h
    · exact h
  have hv' : Q[j + 1]? = some v := by
    have := Paper.Lib.Stage2a2.getElem?_auxSeq_even Q (j + 1)
    rw [show 2 * (j + 1) = k + 1 by omega, hk1] at this
    obtain ⟨y, hy, hyv⟩ := Option.map_eq_some_iff.1 this.symm
    simp only [auxNeg, Prod.mk.injEq, and_true] at hyv
    rw [hy, hyv]
  have harcQ : (u, v) ∈ listArcs Q := Paper.Lib.Stage2a2.mem_listArcs_iff_getElem?.2 ⟨j, hj, hv'⟩
  refine ⟨harcQ, ?_⟩
  by_contra hnot
  have hpath : IsPath (linkUnion τ.R0 τ.D0) Q := τ.hR.1.1 Q hQ
  have huv : u ≠ v := Paper.Lib.IsWalk.fst_ne_snd hpath.1 harcQ
  have hRarc : (u, v) ∈ (linkGraph τ.R).arcs :=
    Paper.Lib.mem_linkGraph_arcs.2 ⟨Q, hQ, Paper.Lib.mem_listGraph_arcs.2 ⟨harcQ, huv⟩⟩
  obtain ⟨i', hi', hu', hv''⟩ := τ.hsep (u, v) hRarc hnot
  rw [Finset.mem_Icc] at hi'
  have hchain : ∀ a b, a ≤ b → b ≤ τ.M → τ.Ω a ⊆ τ.Ω b :=
    fun a b hab hb => Paper.Lib.Stage2a2.chain_mono τ.hchain.2.2.1 hab hb
  rcases Nat.lt_or_ge i' i with h | h
  · exact (Finset.mem_sdiff.1 hu).2 (hchain i' (i - 1) (by omega) (by omega) hu')
  · exact hv'' (hchain i i' h hi'.2 (Finset.mem_sdiff.1 hv).1)

theorem lem_slice_or_cycle.step_high_suffix (harc : Paper.Statements.lem_slice_or_cycle.step_arc_in_D0)
    (hai : Paper.Statements.sec_stage2_base.arc_index) :
    Paper.Statements.lem_slice_or_cycle.step_high_suffix := by
  intro V _ τ i m hi1 hiM Q hQ a b hseg k k' x x' hk hk' hak hkk hk'b hx
  have hH : ∀ (y : V × Bool), y ∈ τ.highCopies m ↔ y.1 ∈ τ.D0.verts ∧ m < τ.f y.1 := by
    rintro ⟨y, c⟩; simp [Stage2Rows.highCopies]
  induction k', hkk using Nat.le_induction generalizing x' with
  | base =>
    rw [hk] at hk'
    cases hk'
    exact hx
  | succ n hn ih =>
    have hnlt : n < (auxSeq Q).length := by
      have := (List.getElem?_eq_some_iff.1 hk').1; omega
    obtain ⟨y, hy⟩ : ∃ y, (auxSeq Q)[n]? = some y := ⟨_, List.getElem?_eq_getElem hnlt⟩
    have hyH := ih y hy (by omega)
    obtain ⟨j, hj, hpar⟩ := Paper.Lib.Stage2a2.getElem?_auxSeq_eq_some hy
    rcases hpar with ⟨hn2, hb⟩ | ⟨hn2, hb⟩
    · have h1 := Paper.Lib.Stage2a2.getElem?_auxSeq_odd Q j
      rw [← hn2, hk', hj] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      rw [hH] at hyH ⊢
      rw [h1]
      exact hyH
    · obtain ⟨u, c⟩ := y
      simp only at hb hj
      subst hb
      have h1 := Paper.Lib.Stage2a2.getElem?_auxSeq_even Q (j + 1)
      rw [show 2 * (j + 1) = n + 1 by omega, hk'] at h1
      obtain ⟨v, hv, hxv⟩ := Option.map_eq_some_iff.1 h1.symm
      rw [← hxv] at hk' ⊢
      have hin1 := (hseg n _ hy).2 ⟨by omega, by omega⟩
      have hin2 := (hseg (n + 1) _ hk').2 ⟨by omega, hk'b⟩
      obtain ⟨-, hD0⟩ := harc V τ i hi1 hiM Q hQ n u v hy hk' hin1 hin2
      rw [hH] at hyH ⊢
      refine ⟨(τ.D0.arcs_sub _ hD0).2, ?_⟩
      rcases hai V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal u v hD0 with h | ⟨h, -⟩
      · show m < τ.f v
        simp only [Stage2Normal.f] at h ⊢
        have := hyH.2
        simp only [Stage2Normal.f] at this
        omega
      · show m < τ.f v
        simp only [Stage2Normal.f] at h ⊢
        have := hyH.2
        simp only [Stage2Normal.f] at this
        omega

open Paper.Lib.Stage2a2 in
/-- Proof of `lem_slice_or_cycle.step_nonsimple` (lines 7343-7347). Entries of `seq(R)` before the
segment `Δ = Ω_i ∖ Ω_{i-1}` lie in `Ω_{i-1}` and entries after it outside `Ω_i` (initial segments,
`lem:order-at-cut`(iii)); inside `Δ` an entry lies in the splice iff it is high (`step_splice_def`).
Without a low-to-high transition inside `Δ`, the positions of the entries in the splice are downward
closed, hence an initial segment; so a non-simple row has a transition `u^+, v^-`, which comes from an
arc of `D_0` (`step_arc_in_D0`) with `f(u) = m`, `f(v) = m+1`, `u ∈ B(S_m)` (`arc_index`).

The paper's argument concludes from the suffix property ("Hence, the high entries form a suffix of the
segment", `step_high_suffix`, line 7341) to "Therefore, a row can fail to be simple at `Ω^m` only if its
segment contains a low-to-high transition" (line 7345), so `step_high_suffix` is a hypothesis. The Lean
argument does not need it: whatever the order of the high and low entries inside `Δ`, if there is no
low-to-high transition then the positions of the entries of the splice are downward closed. The
hypothesis `_hhs` is therefore unused (the suffix property is used, and needed, in `step_close.meet`). -/
theorem lem_slice_or_cycle.step_nonsimple (hseg : Paper.Statements.lem_slice_or_cycle.step_segment)
    (hiii : Paper.Statements.lem_order_at_cut.iii)
    (harc : Paper.Statements.lem_slice_or_cycle.step_arc_in_D0)
    (hsd : Paper.Statements.lem_slice_or_cycle.step_splice_def)
    (hai : Paper.Statements.sec_stage2_base.arc_index)
    (_hhs : Paper.Statements.lem_slice_or_cycle.step_high_suffix) :
    Paper.Statements.lem_slice_or_cycle.step_nonsimple := by
  classical
  intro V _ τ i m hi1 hiM Q hQ hns
  have hc1 : τ.Cut (τ.Ω (i - 1)) := τ.hchain.2.2.2 (i - 1) (by omega)
  have hc2 : τ.Cut (τ.Ω i) := τ.hchain.2.2.2 i hiM
  have hsub : τ.Ω (i - 1) ⊆ τ.Ω i := by
    have := τ.hchain.2.2.1 (i - 1) (by omega)
    rwa [show i - 1 + 1 = i by omega] at this
  obtain ⟨a, b, hab, hb, hsegQ⟩ := hseg V τ.toStage2Rows _ _ hc1 hc2 hsub Q hQ
  have hG : τ.D0.IsSubgraph (linkUnion τ.R0 τ.D0) := Paper.Lib.isSubgraph_union_right _ _
  obtain ⟨L, hL, hLs⟩ := (hiii V _ τ.D0 τ.R (τ.Ω (i - 1)) hG τ.hR.1 hc1.1 hc1).1 Q hQ
  obtain ⟨L', hL', hL's⟩ := (hiii V _ τ.D0 τ.R (τ.Ω i) hG τ.hR.1 hc2.1 hc2).1 Q hQ
  obtain ⟨hhigh, hlow, -, -⟩ := hsd V τ.toStage2Rows _ _ m hsub
  have hH : ∀ (y : V × Bool), y ∈ τ.highCopies m ↔ y.1 ∈ τ.D0.verts ∧ m < τ.f y.1 := by
    rintro ⟨y, c⟩; simp [Stage2Rows.highCopies]
  have hmem : ∀ y : V × Bool, y ∈ τ.splice (τ.Ω (i - 1)) (τ.Ω i) m ↔
      y ∈ τ.Ω (i - 1) ∨ (y ∈ τ.Ω i \ τ.Ω (i - 1) ∧ y ∈ τ.highCopies m) := by
    rintro ⟨y, c⟩
    by_cases hy : y ∈ τ.D0.verts ∧ m < τ.f y
    · rw [hhigh y c hy.1 hy.2]
      have h1 : (y, c) ∈ τ.highCopies m := (hH _).2 hy
      constructor
      · intro h
        by_cases h' : (y, c) ∈ τ.Ω (i - 1)
        · exact Or.inl h'
        · exact Or.inr ⟨Finset.mem_sdiff.2 ⟨h, h'⟩, h1⟩
      · rintro (h | ⟨h, -⟩)
        · exact hsub h
        · exact (Finset.mem_sdiff.1 h).1
    · rw [hlow y c hy]
      have h1 : (y, c) ∉ τ.highCopies m := fun h => hy ((hH _).1 h)
      constructor
      · exact Or.inl
      · rintro (h | ⟨-, h⟩)
        · exact h
        · exact absurd h h1
  by_contra hcon
  apply hns
  set n := (auxSeq Q).length with hn
  -- a low-to-high transition inside `Δ` gives the conclusion
  have htrans : ∀ p (y y' : V × Bool), (auxSeq Q)[p]? = some y → (auxSeq Q)[p + 1]? = some y' →
      y ∈ τ.Ω i \ τ.Ω (i - 1) → y' ∈ τ.Ω i \ τ.Ω (i - 1) → y ∉ τ.highCopies m →
      y' ∈ τ.highCopies m → False := by
    intro p y y' hy hy' hyΔ hy'Δ hyl hy'h
    obtain ⟨j, hj, hpar⟩ := getElem?_auxSeq_eq_some hy
    rcases hpar with ⟨hp2, hb⟩ | ⟨hp2, hb⟩
    · have h1 := getElem?_auxSeq_odd Q j
      rw [← hp2, hy', hj] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      apply hyl
      rw [hH] at hy'h ⊢
      rw [h1] at hy'h
      exact hy'h
    · obtain ⟨u, c⟩ := y
      simp only at hb hj
      subst hb
      have h1 := getElem?_auxSeq_even Q (j + 1)
      rw [show 2 * (j + 1) = p + 1 by omega, hy'] at h1
      obtain ⟨v, hv, hxv⟩ := Option.map_eq_some_iff.1 h1.symm
      rw [← hxv] at hy' hy'Δ hy'h
      obtain ⟨-, hD0⟩ := harc V τ i hi1 hiM Q hQ p u v hy hy' hyΔ hy'Δ
      apply hcon
      refine ⟨p, u, v, hy, hy', hyΔ, hy'Δ, hyl, hy'h, ?_⟩
      rw [hH] at hyl hy'h
      have huD0 : u ∈ τ.D0.verts := (τ.D0.arcs_sub _ hD0).1
      simp only at hyl hy'h
      have hfu : τ.f u ≤ m := by
        by_contra h
        exact hyl ⟨huD0, by omega⟩
      rcases hai V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal u v hD0 with h | ⟨h, -, huB, -⟩
      · exfalso
        have := hy'h.2
        simp only [Stage2Normal.f] at h this hfu
        omega
      · have := hy'h.2
        simp only [Stage2Normal.f] at h this hfu ⊢
        have hm : nfIndex τ.nf τ.ℓ' u = m := by omega
        refine ⟨hm, by omega, ?_⟩
        rw [← hm]; exact huB
  -- the high entries of `Δ` below a high entry of `Δ`
  have hdownH : ∀ d p p', p' + d = p → a ≤ p' → p < b → ∀ hp : p < n,
      (auxSeq Q)[p] ∈ τ.highCopies m → ∀ hp' : p' < n, (auxSeq Q)[p'] ∈ τ.highCopies m := by
    intro d
    induction d with
    | zero =>
      intro p p' h _ _ hp hpH hp'
      have : p' = p := by omega
      subst this
      exact hpH
    | succ d ih =>
      intro p p' h ha hpb hp hpH hp'
      have h1 := ih p (p' + 1) (by omega) (by omega) hpb hp hpH (by omega)
      by_contra hlow'
      exact htrans p' _ _ (List.getElem?_eq_getElem hp') (List.getElem?_eq_getElem (by omega))
        ((hsegQ p' _ (List.getElem?_eq_getElem hp')).2 ⟨ha, by omega⟩)
        ((hsegQ (p' + 1) _ (List.getElem?_eq_getElem (by omega))).2 ⟨by omega, by omega⟩)
        hlow' h1
  have hdown : ∀ p p', p' ≤ p → p < n →
      (∃ h : p < n, (auxSeq Q)[p] ∈ τ.splice (τ.Ω (i - 1)) (τ.Ω i) m) →
      (∃ h : p' < n, (auxSeq Q)[p'] ∈ τ.splice (τ.Ω (i - 1)) (τ.Ω i) m) := by
    rintro p p' hpp' hp ⟨hp0, hpin⟩
    have hp' : p' < n := by omega
    refine ⟨hp', ?_⟩
    rw [hmem] at hpin ⊢
    rcases hpin with h1 | ⟨hΔ, hHi⟩
    · left
      exact (hLs p' hp').2 (lt_of_le_of_lt hpp' ((hLs p hp).1 h1))
    · have hpab := (hsegQ p _ (List.getElem?_eq_getElem hp)).1 hΔ
      by_cases hp'a : a ≤ p'
      · right
        exact ⟨(hsegQ p' _ (List.getElem?_eq_getElem hp')).2 ⟨hp'a, by omega⟩,
          hdownH (p - p') p p' (by omega) hp'a hpab.2 hp hHi hp'⟩
      · left
        have hpL' := (hL's p hp).1 (Finset.mem_sdiff.1 hΔ).1
        have h2 : (auxSeq Q)[p'] ∈ τ.Ω i := (hL's p' hp').2 (by omega)
        by_contra h3
        have := (hsegQ p' _ (List.getElem?_eq_getElem hp')).1 (Finset.mem_sdiff.2 ⟨h2, h3⟩)
        omega
  obtain ⟨L0, hL0, hL0s⟩ := exists_initial_of_downward
    (fun p => ∃ h : p < n, (auxSeq Q)[p] ∈ τ.splice (τ.Ω (i - 1)) (τ.Ω i) m) hdown
  refine ⟨L0, hL0, fun p hp => ?_⟩
  rw [← hL0s p hp]
  exact ⟨fun h => ⟨hp, h⟩, fun ⟨_, h⟩ => h⟩

/-- Proof of the claim of the caption of `fig:stage2-splice` (b) (line 7311). The two consecutive entries
`u^+, v^-` in `Δ` come from an arc `(u,v)` of `D₀` (`step_arc_in_D0`); along an arc of `D₀` the index
stays fixed, or increases by one and the arc is a path `[u,v]` of `𝓟_{f(u)}` (`sec_stage2_base.arc_index`,
the reason the paper gives at line 7340, "Along such an arc, the index stays fixed or increases by one").
Since `u` is low and `v` is high, `f(u) ≤ m < f(v)`; hence `f(v) = f(u)+1`, `f(u) = m` and
`[u,v] ∈ 𝓟_m`. -/
theorem fig_stage2_splice.caption_arc
    (harc : Paper.Statements.lem_slice_or_cycle.step_arc_in_D0)
    (hai : Paper.Statements.sec_stage2_base.arc_index) :
    Paper.Statements.fig_stage2_splice.caption_arc := by
  intro V _ τ i m hi1 hiM Q hQ k u v hu hv huΔ hvΔ hul hvh
  obtain ⟨-, hD0⟩ := harc V τ i hi1 hiM Q hQ k u v hu hv huΔ hvΔ
  have hH : ∀ (y : V × Bool), y ∈ τ.highCopies m ↔ y.1 ∈ τ.D0.verts ∧ m < τ.f y.1 := by
    rintro ⟨y, c⟩; simp [Stage2Rows.highCopies]
  rw [hH] at hul hvh
  simp only at hul hvh
  have huD0 : u ∈ τ.D0.verts := (τ.D0.arcs_sub _ hD0).1
  have hfu : τ.f u ≤ m := by
    by_contra h
    exact hul ⟨huD0, by omega⟩
  have hfv := hvh.2
  rcases hai V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal u v hD0 with h | ⟨h, hP, -, -⟩
  · simp only [Stage2Normal.f] at h hfu hfv
    omega
  · simp only [Stage2Normal.f] at h hfu hfv
    have hm : nfIndex τ.nf τ.ℓ' u = m := by omega
    rw [← hm]
    exact hP

/-- The computed values of the sample of `fig:stage2-splice` (a) (lines 7299, 7303): evaluation of the
formula `stage2SOf` at `r = 1`, `ℓ = 2`, and arithmetic. -/
theorem fig_stage2_splice.caption_sample : Paper.Statements.fig_stage2_splice.caption_sample := by
  have h10 : stage2SOf 1 2 = 10 := by decide
  refine ⟨h10, fun q => ?_⟩
  rw [h10]
  exact ⟨by ring, by ring, by ring, by norm_num⟩

open Paper.Lib.Stage2a2 in
/-- Proof of `lem_slice_or_cycle.step_close.meet` (lines 7349-7350). The positions of the copies of
the vertices of the row are read off the list `R` (a row is a path, so its vertices are distinct), so
the distinctness of the entries of `seq(R)` is not used separately. The case `m ≥ ℓ'`, which the
hypotheses of the step do not exclude, is covered by `f ≤ ℓ'`. -/
theorem lem_slice_or_cycle.step_close.meet (hseg : Paper.Statements.lem_slice_or_cycle.step_segment)
    (hhs : Paper.Statements.lem_slice_or_cycle.step_high_suffix)
    (hpv : Paper.Statements.sec_stage2_base.part_vertices)
    (hiii : Paper.Statements.lem_order_at_cut.iii) :
    Paper.Statements.lem_slice_or_cycle.step_close.meet := by
  intro V _ τ i m y₁ hi1 hiM hy hsubY Q hQ k u v hk hk1 hu hv hul hvh x hx hxY
  have hc1 : τ.Cut (τ.Ω (i - 1)) := τ.hchain.2.2.2 (i - 1) (by omega)
  have hc2 : τ.Cut (τ.Ω i) := τ.hchain.2.2.2 i hiM
  have hsub : τ.Ω (i - 1) ⊆ τ.Ω i := by
    have := τ.hchain.2.2.1 (i - 1) (by omega)
    rwa [show i - 1 + 1 = i by omega] at this
  have hnd : Q.Nodup := (τ.hR.1.1 Q hQ).2
  obtain ⟨j, hj, hpar⟩ := getElem?_auxSeq_eq_some hk
  have hkj : k = 2 * j + 1 := by
    rcases hpar with ⟨-, h⟩ | ⟨h, -⟩
    · simp at h
    · exact h
  simp only at hj
  have hjlt : j < Q.length := (List.getElem?_eq_some_iff.1 hj).1
  have hidx : Q.idxOf u = j := by
    have hQj : Q[j] = u := (List.getElem?_eq_some_iff.1 hj).2
    rw [← hQj]
    exact List.Nodup.idxOf_getElem hnd j hjlt
  unfold densSuffixFrom at hx
  rw [hidx] at hx
  obtain ⟨j'', hj''⟩ := List.mem_iff_getElem?.1 hx
  rw [List.getElem?_drop] at hj''
  rcases Nat.eq_zero_or_pos j'' with h0 | hpos
  · subst h0
    rw [add_zero, hj] at hj''
    exact (Option.some.inj hj'').symm
  · exfalso
    obtain ⟨a, b, hab, hb, hsegQ⟩ := hseg V τ.toStage2Rows _ _ hc1 hc2 hsub Q hQ
    have hp : (auxSeq Q)[2 * (j + j'') + 1]? = some (auxPos x) := by
      rw [getElem?_auxSeq_odd, hj'']; rfl
    have hk1seg := (hsegQ (k + 1) _ hk1).1 hv
    by_cases hpb : 2 * (j + j'') + 1 < b
    · have hxH := hhs V τ i m hi1 hiM Q hQ a b hsegQ (k + 1) (2 * (j + j'') + 1) _ _ hk1 hp
        hk1seg.1 (by omega) hpb hvh
      simp only [Stage2Rows.highCopies, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        and_true] at hxH
      have hfx : τ.f x ≤ m := by
        rcases Nat.lt_or_ge m τ.ℓ' with hmℓ | hmℓ
        · rw [hpv V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal y₁ m (by have := τ.hℓ; omega) hmℓ.le]
            at hxY
          obtain ⟨k', hk', hxk'⟩ := Finset.mem_biUnion.1 hxY
          rw [Finset.mem_Icc] at hk'
          have := (nfIndex_spec (by omega : k' ≤ τ.ℓ') hxk').2
          simp only [Stage2Normal.f]
          omega
        · have := nfIndex_le τ.nf τ.ℓ' x
          simp only [Stage2Normal.f]
          omega
      omega
    · have hG : τ.D0.IsSubgraph (linkUnion τ.R0 τ.D0) := Paper.Lib.isSubgraph_union_right _ _
      obtain ⟨L, hL, hLs⟩ := (hiii V _ τ.D0 τ.R (τ.Ω (i - 1)) hG τ.hR.1 hc1.1 hc1).1 Q hQ
      have hk1lt : k + 1 < (auxSeq Q).length := (List.getElem?_eq_some_iff.1 hk1).1
      have hplt : 2 * (j + j'') + 1 < (auxSeq Q).length := (List.getElem?_eq_some_iff.1 hp).1
      have hk1L : ¬ k + 1 < L := by
        intro h
        have := (hLs (k + 1) hk1lt).2 h
        rw [show (auxSeq Q)[k + 1] = auxNeg v from (List.getElem?_eq_some_iff.1 hk1).2] at this
        exact (Finset.mem_sdiff.1 hv).2 this
      have hnot1 : auxPos x ∉ τ.Ω (i - 1) := by
        intro h
        rw [← (List.getElem?_eq_some_iff.1 hp).2] at h
        have := (hLs _ hplt).1 h
        omega
      have hnotΔ : auxPos x ∉ τ.Ω i \ τ.Ω (i - 1) := fun h => by
        have := (hsegQ _ _ hp).1 h
        omega
      have hnot : auxPos x ∉ τ.Ω i := fun h => hnotΔ (Finset.mem_sdiff.2 ⟨h, hnot1⟩)
      exact hnot (Finset.mem_filter.1 (hsubY hxY)).2

theorem lem_slice_or_cycle.step_close (hns : Paper.Statements.lem_slice_or_cycle.step_nonsimple)
    (hmeet : Paper.Statements.lem_slice_or_cycle.step_close.meet)
    (hcr : Paper.Statements.lem_close_rows) :
    Paper.Statements.lem_slice_or_cycle.step_close := by
  classical
  intro V _ τ i m y₁ hi1 hiM hy hy1 hm hsub hcard
  obtain ⟨R', hR'sub, hR'c⟩ := Finset.exists_subset_card_eq hcard
  apply hcr V τ.toStage2Rows y₁ m hy1 hm hy R' (hR'sub.trans (Finset.filter_subset _ _)) hR'c
  right
  intro Q hQ
  have hQns := Finset.mem_filter.1 (hR'sub hQ)
  obtain ⟨k, u, v, hk, hk1, hu, hv, hul, hvh, -, -, huB⟩ := hns V τ i m hi1 hiM Q hQns.1 hQns.2
  refine ⟨u, huB, ?_, hmeet V τ i m y₁ hi1 hiM hy hsub Q hQns.1 k u v hk hk1 hu hv hul hvh⟩
  exact Paper.Lib.Stage2a2.mem_auxSeq.1 (List.mem_of_getElem? hk)

theorem lem_slice_or_cycle.step_single (hends : Paper.Statements.lem_slice_or_cycle.step_ends)
    (hc1 : Paper.Statements.lem_slice_or_cycle.step_case1)
    (hc2 : Paper.Statements.lem_slice_or_cycle.step_case2_Y)
    (hscl : Paper.Statements.lem_slice_or_cycle.step_splice_closed)
    (hsX : Paper.Statements.lem_slice_or_cycle.step_splice_X)
    (hss : Paper.Statements.lem_slice_or_cycle.step_splice_slice)
    (hcl : Paper.Statements.lem_slice_or_cycle.step_close)
    (hcc : Paper.Statements.sec_time_cuts.cut_closed) :
    Paper.Statements.lem_slice_or_cycle.step_single := by
  classical
  intro V _ τ q hq hqs
  have hs4 : 4 ≤ τ.s := by unfold Stage2Setting.s stage2SOf; omega
  obtain ⟨-, -, hi1, hiM, hfail, hprev⟩ := hends V τ ((q : ℤ) + τ.s - 3) (by omega)
  by_cases hS1q : τ.S1 (τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3))) q
  · obtain ⟨m, hqm, hmq', hsl, hsimple⟩ := hc1 V τ q hq hqs hS1q
    right
    refine ⟨m, _, hqm, by omega, hsl, ?_, Or.inl ⟨hS1q, rfl⟩⟩
    have : τ.nonSimple (τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3))) = ∅ := by
      unfold Stage2Rows.nonSimple
      exact Finset.filter_eq_empty_iff.2 (fun Q hQ h => h (hsimple Q hQ))
    rw [this, Finset.card_empty]
    unfold Stage2Setting.w0 closingW0
    have := τ.hw
    omega
  · obtain ⟨hS2, y₁, m, hym, hqy, hmq', hpart, hy1, hmℓ⟩ := hc2 V τ q hq hqs hS1q
    have hℓ := τ.hℓ
    have hcut1 : τ.Cut (τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3) - 1)) := τ.hchain.2.2.2 _ (by omega)
    have hcut2 : τ.Cut (τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3))) := τ.hchain.2.2.2 _ hiM
    have hsub : τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3) - 1) ⊆
        τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3)) := by
      have := τ.hchain.2.2.1 (τ.firstFailS1 ((q : ℤ) + τ.s - 3) - 1) (by omega)
      rwa [show τ.firstFailS1 ((q : ℤ) + τ.s - 3) - 1 + 1 = τ.firstFailS1 ((q : ℤ) + τ.s - 3) by
        omega] at this
    have hG : τ.D0.IsSubgraph (linkUnion τ.R0 τ.D0) := Paper.Lib.isSubgraph_union_right _ _
    have hcl1 := hcc V _ τ.D0 τ.R _ hG τ.hR.1 hcut1
    have hcl2 := hcc V _ τ.D0 τ.R _ hG τ.hR.1 hcut2
    have hclosed := hscl V τ.toStage2Rows _ _ m hcl1 hcl2
    have hX := (hsX V τ.toStage2Rows _ _ m hcut1 hcut2 hsub).2
    have hslice := hss V τ.toStage2Rows _ _ m q ((q : ℤ) + τ.s - 3) hsub hclosed hX hprev hmq' hS2
      (by omega)
    by_cases hns : (τ.nonSimple (τ.splice (τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3) - 1))
        (τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3))) m)).card < τ.w0
    · right
      exact ⟨m, _, by omega, by omega, hslice, hns, Or.inr ⟨hS1q, rfl⟩⟩
    · left
      exact hcl V τ _ m y₁ hi1 hiM hym hy1 hmℓ hpart (by omega)

open Paper.Lib.Stage2a2 in
theorem lem_locate_cut.step_choose (hf : Paper.Statements.sec_stage2_base.f_well_defined) :
    Paper.Statements.lem_locate_cut.step_choose := by
  classical
  intro V _ τ m Ω hcut hS1 hS2
  have build : ∀ (I : Finset ℕ) (P : V → Prop), 2 * τ.r + 1 ≤ I.card →
      (∀ i ∈ I, i ≤ τ.ℓ' ∧ ∃ v ∈ (τ.nf.S i).verts, P v) →
      ∃ U : Finset V, τ.Spaced U ∧ U.card = τ.r + 1 ∧ (∀ x ∈ U, P x) ∧
        ∀ x ∈ U, ∃ i ∈ I, τ.f x = i := by
    intro I P hI hP
    obtain ⟨J, hJI, hJc, hJs⟩ := exists_spaced_subset τ.r I hI
    obtain ⟨i0, hi0⟩ : I.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨v0, -, -⟩ := (hP i0 hi0).2
    have : Nonempty V := ⟨v0⟩
    choose! c hc using fun i (hi : i ∈ I) => (hP i hi).2
    have hcD0 : ∀ i ∈ I, c i ∈ τ.D0.verts := fun i hi =>
      (S_isSubgraph_part (Nat.zero_le _) (hP i hi).1).1 (hc i hi).1
    have hfc : ∀ i ∈ I, τ.f (c i) = i := fun i hi =>
      (hf V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal (c i) (hcD0 i hi)).2 i (hP i hi).1 (hc i hi).1
    have hinj : Set.InjOn c J := fun i hi i' hi' h => by
      rw [← hfc i (hJI hi), ← hfc i' (hJI hi'), h]
    refine ⟨J.image c, ⟨?_, ?_⟩, by rw [Finset.card_image_of_injOn hinj, hJc], ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact hcD0 i (hJI hi)
    · intro x hx x' hx' hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hx'
      have h1 := hfc i (hJI hi)
      have h2 := hfc i' (hJI hi')
      simp only [Stage2Normal.f] at h1 h2
      rw [h1, h2]
      exact hJs i hi i' hi' (fun h => hne (by rw [h]))
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact (hc i (hJI hi)).2
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨i, hJI hi, hfc i (hJI hi)⟩
  unfold Stage2Rows.S1 at hS1
  unfold Stage2Rows.S2 at hS2
  rw [not_le] at hS1 hS2
  obtain ⟨U, hU, hUc, hUB, hUf⟩ := build ((Finset.range (τ.ℓ' + 1)).filter
      (fun i : ℕ => (i : ℤ) ≤ m + 1 ∧ ∃ v ∈ (τ.nf.S i).verts, v ∈ τ.Bef Ω))
      (fun v => v ∈ τ.Bef Ω) (by omega) (by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨by omega, hi.2.2⟩)
  obtain ⟨U', hU', hU'c, hU'B, hU'f⟩ := build ((Finset.range (τ.ℓ' + 1)).filter
      (fun i : ℕ => m + 3 ≤ (i : ℤ) ∧ ∃ v ∈ (τ.nf.S i).verts, v ∉ τ.Bef Ω))
      (fun v => v ∉ τ.Bef Ω) (by omega) (by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨by omega, hi.2.2⟩)
  refine ⟨U, U', hU, hUc, hUB, ?_, hU', hU'c, Finset.disjoint_left.2 hU'B, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hfi⟩ := hUf x hx
    rw [hfi]
    exact (Finset.mem_filter.1 hi).2.1
  · intro x hx
    obtain ⟨i, hi, hfi⟩ := hU'f x hx
    rw [hfi]
    exact (Finset.mem_filter.1 hi).2.1

open Paper.Lib.Stage2a2 in
/-- Proof of `lem_close_congestion.step_cycle` (lines 6955-6956). The consistent restriction with the
prescribed outer interfaces `en(𝓡^*)` and `st(𝓡^*)` is provided by the existence part of `rem:restrict`
(`rem_restrict.exists`), and its properties by `rem_restrict`; the restriction, with clusters numbered
`1, …, ℓ`, is renumbered `0, …, ℓ-1` for `def:wl-cycle` by the convention of line 3510
(`sec_prelim_wl.index_shift`). Both uses are tacit in the paper's sentence. Further tacit uses:
`|st(𝓡^*)| = |en(𝓡^*)| = w` (`sec_prelim_digraphs.linkage_card`), needed for the prescribed outer
interfaces of size `w`; and `D(𝓢'',𝓟'') ⊆ D`, since the joining paths are subgraphs of `D`
(`sec_prelim_digraphs.path_subgraph`), needed to apply `obs:wl-basic`(iii) to the union of
`D(𝓢'',𝓟'')` and the walks. (The union of the walks is a subgraph of `D` by the definition of a walk.) -/
theorem lem_close_congestion.step_cycle (hrr : Paper.Statements.rem_restrict)
    (hre : Paper.Statements.rem_restrict.exists) (hwb : Paper.Statements.obs_wl_basic.iii)
    (hsh : Paper.Statements.sec_prelim_wl.index_shift)
    (hcard : Paper.Statements.sec_prelim_digraphs.linkage_card)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.lem_close_congestion.step_cycle := by
  intro V _ D w ℓ hw hℓ p ŵ hŵ hp W hWc hWw hWs hWsi hWe hWei Rs hRs hRsc hmeet
  have hwŵ : w ≤ ŵ := by unfold closingW0 at hŵ; omega
  have hRsL := hRs.1
  have hsRs : (starts Rs).card = w := by rw [Paper.Lib.IsLinkage.card_starts hcard hRsL, hRsc]
  have heRs : (ends Rs).card = w := by rw [Paper.Lib.IsLinkage.card_ends hcard hRsL, hRsc]
  have hsRsB : starts Rs ⊆ p.B ℓ := by
    refine (Paper.Lib.IsXYLinkage.starts_subset hRs).trans ?_
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := Paper.Lib.mem_starts.1 hx
    obtain ⟨b, hb, hbQ⟩ := hWs Q hQ
    rw [Paper.Lib.StartsAt.unique hxQ hbQ]; exact hb
  have heRsA : ends Rs ⊆ p.A 1 := by
    refine (Paper.Lib.IsXYLinkage.ends_subset hRs).trans ?_
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := Paper.Lib.mem_ends.1 hx
    obtain ⟨a, ha, haQ⟩ := hWe Q hQ
    rw [Paper.Lib.EndsAt.unique hxQ haQ]; exact ha
  obtain ⟨⟨-, -, P', -, -, -, -, hP'⟩, -, hall⟩ := hre V D p ŵ w 1 ℓ hp hw hwŵ
  obtain ⟨q, hq, hqA, hqB, -⟩ := hall (ends Rs) (starts Rs) heRsA heRs hsRsB hsRs P' hP'
  obtain ⟨hqwl, hqpart, -⟩ := hrr V D p q ŵ w 1 ℓ hp hq
  have hWD : (linkGraph W).IsSubgraph D :=
    Paper.Lib.biUnion_isSubgraph fun Q hQ => Paper.Lib.listGraph_isSubgraph_iff.2
      ⟨fun v hv => Paper.Lib.IsWalk.mem_verts (hWw Q hQ) hv,
        fun e he _ => Paper.Lib.IsWalk.mem_arcs (hWw Q hQ) he⟩
  have hFD : (linkUnion W (p.part 1 ℓ)).IsSubgraph D :=
    Paper.Lib.union_isSubgraph hWD (part_isSubgraph_of_isWLPath hps hp)
  have hqF : IsWLPath (linkUnion W (p.part 1 ℓ)) q w 1 ℓ :=
    (hwb V D _ q w 1 ℓ hFD).2.1 hqwl
      (Paper.Lib.IsSubgraph.trans hqpart (Paper.Lib.isSubgraph_union_right _ _))
  obtain ⟨hsh1, -, hsh3⟩ := hsh V (linkUnion W (p.part 1 ℓ)) q w 1 ℓ
  obtain ⟨-, hqF'⟩ := hsh1.1 hqF
  let c : WLData V := WLData.mk (q.shift 1).S (q.shift 1).A (q.shift 1).B
    (fun i => if i = ℓ - 1 then Rs else (q.shift 1).P i)
  have hcP : ∀ i, 0 ≤ i → i < ℓ - 1 → (q.shift 1).P i = c.P i := fun i _ hi => by
    simp only [c, ite_eq_right (show i ≠ ℓ - 1 by omega)]
  have hcwl : IsWLPath (linkUnion W (p.part 1 ℓ)) c w 0 (ℓ - 1) :=
    (isWLPath_congr (p := q.shift 1) (q := c) rfl rfl rfl hcP).1 hqF'
  have hcpart : c.part 0 (ℓ - 1) = q.part 1 ℓ := by
    rw [← part_congr (p := q.shift 1) (q := c) rfl hcP, hsh3, show ℓ - 1 + 1 = ℓ by omega]
  have hcRs : c.P (ℓ - 1) = Rs := by simp [c]
  have hcB : c.B (ℓ - 1) = starts Rs := by
    show q.B (ℓ - 1 + 1) = _
    rw [show ℓ - 1 + 1 = ℓ by omega, hqB]
  have hcA : c.A 0 = ends Rs := by
    show q.A (0 + 1) = _
    rw [hqA]
  refine ⟨c, by omega, hcwl, ?_, by rw [hcRs, hRsc], ?_⟩
  · rw [hcB, hcA, hcRs]
    exact Paper.Lib.IsXYLinkage.mono (Paper.Lib.isSubgraph_union_left _ _)
      (Paper.Lib.IsLinkage.isXYLinkage_starts_ends hRs.1)
  · intro R hR v hv hvc
    rw [hcRs] at hR
    rw [hcpart] at hvc
    exact hmeet R hR v hv (hqpart.1 hvc)

open Paper.Lib.Stage2a2 in
/-- Proof of `lem_close_rows.step_apply` (lines 7027-7028). The path of well-linked sets from `S_{y_1}`
to `S_{y_2}` is renumbered `S''_1, …, S''_ℓ` for `lem:close-congestion` by the convention of line 3510
(`sec_prelim_wl.index_shift`, a tacit use); `obs:wl-basic`(iii) moves the path into `Γ` and, tacitly for
cycles (its return linkage is a linkage of the larger digraph), the cycle from `D(𝓡 ∪ D_0)` to `D̄`.
Tacit use: `Γ ⊆ D`, since the paths of `𝓡₀` and the joining paths of the base path are subgraphs of `D`
(`sec_prelim_digraphs.path_subgraph`), needed to apply `obs:wl-basic`(iii) with `F = Γ`. (The union of
the walks `W_R` is a subgraph of `Γ` by the definition of a walk.) -/
theorem lem_close_rows.step_apply (hcc : Paper.Statements.lem_close_congestion)
    (hwb2 : Paper.Statements.obs_wl_basic.ii) (hwb3 : Paper.Statements.obs_wl_basic.iii)
    (hrows : Paper.Statements.eq_stage2_rows) (hpar : Paper.Statements.lem_close_rows.step_params)
    (hsh : Paper.Statements.sec_prelim_wl.index_shift)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.lem_close_rows.step_apply := by
  intro V _ τ y₁ y₂ hy1 hy2 hyl W hWc hWw hWs hWsi hWe hWei hcong hvis
  obtain ⟨hw0, -, hy12, -⟩ := hpar V τ y₁ y₂ hy1 hy2 hyl
  obtain ⟨-, -, -, -, hsub1, hsub2⟩ := hrows V τ
  have hℓ := τ.hℓ
  have hR0D : (linkGraph τ.R0).IsSubgraph τ.D :=
    Paper.Lib.IsLinkage.linkGraph_isSubgraph hps (Paper.Lib.IsLinkage.subset τ.hK.1 τ.hR0)
  have hΓD : τ.Gamma.IsSubgraph τ.D :=
    Paper.Lib.IsSubgraph.trans hsub1
      (Paper.Lib.union_isSubgraph hR0D (part_isSubgraph_of_isWLPath hps τ.hnf))
  have hpY : IsWLPath τ.D τ.nf τ.w' y₁ y₂ :=
    hwb2 V τ.D τ.nf τ.w' 0 τ.ℓ' τ.hnf y₁ y₂ (Nat.zero_le _) hy12.le (by omega)
  have hYΓ : (τ.nf.part y₁ y₂).IsSubgraph τ.Gamma :=
    Paper.Lib.IsSubgraph.trans (part_mono (Nat.zero_le _) (by omega)) (Paper.Lib.isSubgraph_union_right _ _)
  have hpΓ : IsWLPath τ.Gamma τ.nf τ.w' y₁ y₂ := (hwb3 V τ.D τ.Gamma τ.nf τ.w' y₁ y₂ hΓD).2.1 hpY hYΓ
  obtain ⟨hs1, -, -⟩ := hsh V τ.Gamma τ.nf τ.w' y₁ y₂
  obtain ⟨-, h0⟩ := hs1.1 hpΓ
  obtain ⟨hs1', -, -⟩ := hsh V τ.Gamma (τ.nf.shift (y₁ - 1)) τ.w' 1 τ.ℓ
  have hs3' := (hsh V τ.Gamma τ.nf τ.w' (y₁ - 1) y₂).2.2
  have hshift : (τ.nf.shift (y₁ - 1)).shift 1 = τ.nf.shift y₁ := by
    simp only [WLData.shift, show ∀ i, i + 1 + (y₁ - 1) = i + y₁ from fun i => by omega]
  have hp' : IsWLPath τ.Gamma (τ.nf.shift (y₁ - 1)) τ.w' 1 τ.ℓ := by
    refine hs1'.2 ⟨by omega, ?_⟩
    rw [hshift, show τ.ℓ - 1 = y₂ - y₁ by omega]
    exact h0
  have hpart' : (τ.nf.shift (y₁ - 1)).part 1 τ.ℓ = τ.nf.part y₁ y₂ := by
    rw [hs3', show 1 + (y₁ - 1) = y₁ by omega, show τ.ℓ + (y₁ - 1) = y₂ by omega]
  have hB : (τ.nf.shift (y₁ - 1)).B τ.ℓ = τ.nf.B y₂ := by
    show τ.nf.B (τ.ℓ + (y₁ - 1)) = _
    rw [show τ.ℓ + (y₁ - 1) = y₂ by omega]
  have hA : (τ.nf.shift (y₁ - 1)).A 1 = τ.nf.A y₁ := by
    show τ.nf.A (1 + (y₁ - 1)) = _
    rw [show 1 + (y₁ - 1) = y₁ by omega]
  have hcyc := hcc V τ.Gamma τ.w τ.ℓ τ.hw τ.hℓ (τ.nf.shift (y₁ - 1)) τ.w' hw0 hp' W hWc hWw
    (by rw [hB]; exact hWs) hWsi (by rw [hA]; exact hWe) hWei
    (fun v => le_trans (hcong v) (by norm_num)) (by rw [hpart']; exact hvis)
  rw [hpart'] at hcyc
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := hcyc
  have hWΓ : (linkGraph W).IsSubgraph τ.Gamma :=
    Paper.Lib.biUnion_isSubgraph fun Q hQ => Paper.Lib.listGraph_isSubgraph_iff.2
      ⟨fun v hv => Paper.Lib.IsWalk.mem_verts (hWw Q hQ) hv,
        fun e he _ => Paper.Lib.IsWalk.mem_arcs (hWw Q hQ) he⟩
  have hFΓ : (linkUnion W (τ.nf.part y₁ y₂)).IsSubgraph τ.Gamma :=
    Paper.Lib.union_isSubgraph hWΓ hYΓ
  have hFD : (linkUnion W (τ.nf.part y₁ y₂)).IsSubgraph τ.Dbar :=
    Paper.Lib.IsSubgraph.trans hFΓ (Paper.Lib.IsSubgraph.trans hsub1 hsub2)
  exact ⟨c, h1, (hwb3 V τ.Dbar _ c τ.w 0 (τ.ℓ - 1) hFD).1 h2, Paper.Lib.IsXYLinkage.mono hFD h3, h4, h5⟩

open Paper.Lib.Stage2a2 in
/-- Proof of `lem_close_rows.step_walks` (lines 7013-7023). The auxiliary linkages are given with
`st(𝓧_1) = en(𝓡')` and `en(𝓧_2) = st(𝓡')` (`IsAuxX1`, `IsAuxX2`), so the paths `X_1(R)`, `X_2(R)`
exist, and the rows are paths of `D(𝓡_0 ∪ D_0)` by the setting; distinct rows have distinct starts and
ends, and so do distinct paths of a linkage. Tacit uses: the concatenations `X₂(R)·R·X₁(R)` and
`R[z_R,en(R)]·X₁(R)` are walks with the expected start and end (`sec_prelim_digraphs.concat_wd`),
the subpath `R[z_R,en(R)]` of case (b) is a path from `z_R` to `en(R)`
(`sec_prelim_digraphs.subpath_wd`), and distinct paths of a linkage (the rows, `𝓧₁`, `𝓧₂`) have
distinct starts and distinct ends (`sec_prelim_digraphs.linkage_distinct_ends`). -/
theorem lem_close_rows.step_walks (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd)
    (hdist : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends)
    (hsub : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_close_rows.step_walks := by
  intro V _ τ y₁ y₂ hy1 hy2 hyl R' hR' hR'c X₁ hX₁ W hWf
  obtain ⟨hX1L, -, hX1s, -⟩ := hX₁
  have hRL : IsLinkage (linkUnion τ.R0 τ.D0) τ.R := τ.hR.1
  have hRΓ : ∀ R ∈ τ.R, IsPath τ.Gamma R := fun R hR =>
    Paper.Lib.IsPath.mono (Paper.Lib.isSubgraph_union_left _ _)
      (Paper.Lib.isPath_linkGraph hR (hRL.1 R hR))
  have hD0Γ : ∀ i j, j ≤ τ.ℓ' → (τ.nf.part i j).IsSubgraph τ.Gamma := fun i j hj =>
    Paper.Lib.IsSubgraph.trans (part_mono (Nat.zero_le _) hj) (Paper.Lib.isSubgraph_union_right _ _)
  have hX1Γ : ∀ Q ∈ X₁, IsPath τ.Gamma Q := fun Q hQ =>
    Paper.Lib.IsPath.mono (hD0Γ 0 y₁ (by omega)) (hX1L.1.1 Q hQ)
  have hX1 : ∀ R ∈ R', ∃ y, EndsAt R y ∧ linkPathFrom X₁ R.getLast? ∈ X₁ ∧
      StartsAt (linkPathFrom X₁ R.getLast?) y := by
    intro R hR
    obtain ⟨y, hy⟩ := Paper.Lib.exists_endsAt (Paper.Lib.IsPath.ne_nil (hRΓ R (hR' hR)))
    have hys : y ∈ starts X₁ := by rw [hX1s]; exact Paper.Lib.mem_ends_of_endsAt hR hy
    obtain ⟨Q, hQ, hQy⟩ := Paper.Lib.mem_starts.1 hys
    obtain ⟨h1, h2⟩ := linkPathFrom_spec (X := X₁) (o := R.getLast?) ⟨Q, hQ, by rw [hQy, hy]⟩
    exact ⟨y, hy, h1, by rw [StartsAt, h2]; exact hy⟩
  have generic : ∀ f : List V → List V,
      (∀ R ∈ R', IsWalk τ.Gamma (f R)) → (∀ R ∈ R', ∃ b ∈ τ.nf.B y₂, StartsAt (f R) b) →
      (∀ R ∈ R', ∀ R'' ∈ R', (f R).head? = (f R'').head? → R = R'') →
      (∀ R ∈ R', (f R).getLast? = (linkPathFrom X₁ R.getLast?).getLast?) →
      (R'.image f).card = τ.w0 ∧ (∀ Q ∈ R'.image f, IsWalk τ.Gamma Q) ∧
        (∀ Q ∈ R'.image f, ∃ b ∈ τ.nf.B y₂, StartsAt Q b) ∧
        Set.InjOn List.head? ((R'.image f : Finset (List V)) : Set (List V)) ∧
        (∀ Q ∈ R'.image f, ∃ a ∈ τ.nf.A y₁, EndsAt Q a) ∧
        Set.InjOn List.getLast? ((R'.image f : Finset (List V)) : Set (List V)) := by
    intro f hw hs hinj hl
    have hlast : ∀ R ∈ R', ∀ R'' ∈ R', (f R).getLast? = (f R'').getLast? → R = R'' := by
      intro R hR R'' hR'' h
      rw [hl R hR, hl R'' hR''] at h
      obtain ⟨y, hy, hm, hst⟩ := hX1 R hR
      obtain ⟨y'', hy'', hm'', hst''⟩ := hX1 R'' hR''
      obtain ⟨a, ha⟩ := Paper.Lib.exists_endsAt (Paper.Lib.IsPath.ne_nil (hX1Γ _ hm))
      have ha'' : EndsAt (linkPathFrom X₁ R''.getLast?) a := by rw [EndsAt, ← h]; exact ha
      have heq := Paper.Lib.IsLinkage.eq_of_endsAt hdist hX1L.1 hm hm'' ha ha''
      rw [heq] at hst
      have : y = y'' := Paper.Lib.StartsAt.unique hst hst''
      subst this
      exact Paper.Lib.IsLinkage.eq_of_endsAt hdist hRL (hR' hR) (hR' hR'') hy hy''
    have hfinj : Set.InjOn f R' := fun R hR R'' hR'' h => hinj R hR R'' hR'' (by rw [h])
    refine ⟨by rw [Finset.card_image_of_injOn hfinj, hR'c], ?_, ?_, ?_, ?_, ?_⟩
    · intro Q hQ
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hQ
      exact hw R hR
    · intro Q hQ
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hQ
      exact hs R hR
    · intro Q hQ Q' hQ' h
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
      obtain ⟨R'', hR'', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
      rw [hinj R hR R'' hR'' h]
    · intro Q hQ
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hQ
      obtain ⟨y, hy, hm, hst⟩ := hX1 R hR
      obtain ⟨a, haA, ha⟩ := (hX1L.2 _ hm).2
      exact ⟨a, haA, by rw [EndsAt, hl R hR]; exact ha⟩
    · intro Q hQ Q' hQ' h
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
      obtain ⟨R'', hR'', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
      rw [hlast R hR R'' hR'' h]
  rcases hWf with ⟨X₂, -, hX₂, rfl⟩ | ⟨z, hB, rfl⟩
  · obtain ⟨hX2L, -, hX2e, -⟩ := hX₂
    have hX2Γ : ∀ Q ∈ X₂, IsPath τ.Gamma Q := fun Q hQ =>
      Paper.Lib.IsPath.mono (hD0Γ y₂ τ.ℓ' le_rfl) (hX2L.1.1 Q hQ)
    have hX2 : ∀ R ∈ R', ∃ x, StartsAt R x ∧ linkPathTo X₂ R.head? ∈ X₂ ∧
        EndsAt (linkPathTo X₂ R.head?) x := by
      intro R hR
      obtain ⟨x, hx⟩ := Paper.Lib.exists_startsAt (Paper.Lib.IsPath.ne_nil (hRΓ R (hR' hR)))
      have hxe : x ∈ ends X₂ := by rw [hX2e]; exact Paper.Lib.mem_starts_of_startsAt hR hx
      obtain ⟨Q, hQ, hQx⟩ := Paper.Lib.mem_ends.1 hxe
      obtain ⟨h1, h2⟩ := linkPathTo_spec (X := X₂) (o := R.head?) ⟨Q, hQ, by rw [hQx, hx]⟩
      exact ⟨x, hx, h1, by rw [EndsAt, h2]; exact hx⟩
    -- the inner walk `X₂(R)·R` and the return walk `X₂(R)·R·X₁(R)` (`concat_wd`)
    have hinner : ∀ R ∈ R', ∀ x y, StartsAt R x → EndsAt R y →
        EndsAt (linkPathTo X₂ R.head?) x → linkPathTo X₂ R.head? ∈ X₂ →
        IsWalk τ.Gamma (concat (linkPathTo X₂ R.head?) R) ∧
          EndsAt (concat (linkPathTo X₂ R.head?) R) y ∧
          ∀ b, StartsAt (linkPathTo X₂ R.head?) b → StartsAt (concat (linkPathTo X₂ R.head?) R) b :=
      fun R hR x y hx hy hen2 hm2 => by
        obtain ⟨h1, h2, h3⟩ := hcw V τ.Gamma _ R x (hX2Γ _ hm2).1 (hRΓ R (hR' hR)).1 hen2 hx
        exact ⟨h1, h3 y hy, h2⟩
    have hwalkA : ∀ R ∈ R', IsWalk τ.Gamma (closeRowsWalkA X₁ X₂ R) ∧
        (∀ b, StartsAt (linkPathTo X₂ R.head?) b → StartsAt (closeRowsWalkA X₁ X₂ R) b) ∧
        ∀ a, EndsAt (linkPathFrom X₁ R.getLast?) a → EndsAt (closeRowsWalkA X₁ X₂ R) a := by
      intro R hR
      obtain ⟨y, hy, hm, hst⟩ := hX1 R hR
      obtain ⟨x, hx, hm2, hen2⟩ := hX2 R hR
      obtain ⟨hiW, hiE, hiS⟩ := hinner R hR x y hx hy hen2 hm2
      obtain ⟨h1, h2, h3⟩ := hcw V τ.Gamma _ _ y hiW (hX1Γ _ hm).1 hiE hst
      exact ⟨h1, fun b hb => h2 b (hiS b hb), h3⟩
    apply generic
    · intro R hR
      exact (hwalkA R hR).1
    · intro R hR
      obtain ⟨x, hx, hm2, hen2⟩ := hX2 R hR
      obtain ⟨b, hbB, hb⟩ := (hX2L.2 _ hm2).1
      exact ⟨b, hbB, (hwalkA R hR).2.1 b hb⟩
    · intro R hR R'' hR'' h
      obtain ⟨x, hx, hm2, hen2⟩ := hX2 R hR
      obtain ⟨x'', hx'', hm2'', hen2''⟩ := hX2 R'' hR''
      obtain ⟨b, hb⟩ := Paper.Lib.exists_startsAt (Paper.Lib.IsPath.ne_nil (hX2Γ _ hm2))
      have hb1 : StartsAt (closeRowsWalkA X₁ X₂ R) b := (hwalkA R hR).2.1 b hb
      obtain ⟨b'', hb''⟩ := Paper.Lib.exists_startsAt (Paper.Lib.IsPath.ne_nil (hX2Γ _ hm2''))
      have hb3 : StartsAt (closeRowsWalkA X₁ X₂ R'') b'' := (hwalkA R'' hR'').2.1 b'' hb''
      rw [StartsAt, ← h] at hb3
      have hbb : b = b'' := Paper.Lib.StartsAt.unique hb1 hb3
      rw [← hbb] at hb''
      have heq := Paper.Lib.IsLinkage.eq_of_startsAt hdist hX2L.1 hm2 hm2'' hb hb''
      rw [heq] at hen2
      have : x = x'' := Paper.Lib.EndsAt.unique hen2 hen2''
      subst this
      exact Paper.Lib.IsLinkage.eq_of_startsAt hdist hRL (hR' hR) (hR' hR'') hx hx''
    · intro R hR
      obtain ⟨y, hy, hm, hst⟩ := hX1 R hR
      obtain ⟨a, ha⟩ := Paper.Lib.exists_endsAt (Paper.Lib.IsPath.ne_nil (hX1Γ _ hm))
      have h1 : (closeRowsWalkA X₁ X₂ R).getLast? = some a := (hwalkA R hR).2.2 a ha
      rw [h1]
      exact ha.symm
  · -- the return walk `R[z_R,en(R)]·X₁(R)` (`concat_wd`)
    have hwalkB : ∀ R ∈ R', IsWalk τ.Gamma (closeRowsWalkB X₁ z R) ∧
        StartsAt (closeRowsWalkB X₁ z R) (z R) ∧
        ∀ a, EndsAt (linkPathFrom X₁ R.getLast?) a → EndsAt (closeRowsWalkB X₁ z R) a := by
      intro R hR
      obtain ⟨y, hy, hm, hst⟩ := hX1 R hR
      have hz := (hB R hR).2.1
      have hRnd := (hRΓ R (hR' hR)).2
      obtain ⟨h1, h2, h3⟩ := hcw V τ.Gamma _ _ y (isPath_densSuffixFrom hsub (hRΓ R (hR' hR)) hz).1
        (hX1Γ _ hm).1 (endsAt_densSuffixFrom hsub hRnd hz hy) hst
      exact ⟨h1, h2 _ (startsAt_densSuffixFrom hsub hRnd hz), h3⟩
    apply generic
    · intro R hR
      exact (hwalkB R hR).1
    · intro R hR
      exact ⟨z R, (hB R hR).1, (hwalkB R hR).2.1⟩
    · intro R hR R'' hR'' h
      have h1 : StartsAt (closeRowsWalkB X₁ z R) (z R) := (hwalkB R hR).2.1
      have h2 : StartsAt (closeRowsWalkB X₁ z R'') (z R'') := (hwalkB R'' hR'').2.1
      rw [StartsAt, ← h] at h2
      have hzz : z R = z R'' := Paper.Lib.StartsAt.unique h1 h2
      have hz2 := (hB R'' hR'').2.1
      rw [← hzz] at hz2
      exact Paper.Lib.IsLinkage.eq_of_mem hRL (hR' hR) (hR' hR'') (hB R hR).2.1 hz2
    · intro R hR
      obtain ⟨y, hy, hm, hst⟩ := hX1 R hR
      obtain ⟨a, ha⟩ := Paper.Lib.exists_endsAt (Paper.Lib.IsPath.ne_nil (hX1Γ _ hm))
      have h1 : (closeRowsWalkB X₁ z R).getLast? = some a := (hwalkB R hR).2.2 a ha
      rw [h1]
      exact ha.symm

open Paper.Lib.Stage2a2 in
/-- Proof of `lem_close_rows.step_visits` (line 7024): by case (a) or (b) and by the conditions on the
auxiliary linkages in `IsAuxX1` and `IsAuxX2` (they meet `D_0[I]` only at their ends, respectively
starts); the positions are those of paths, whose vertices are distinct. Tacit use: in case (b), the
subpath `R[z_R,en(R)]` is a path that starts at `z_R` (`sec_prelim_digraphs.subpath_wd`), so `z_R` is
its only vertex in `D_0[I]` and occurs only at its first position. -/
theorem lem_close_rows.step_visits (hsub : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_close_rows.step_visits := by
  intro V _ τ y₁ y₂ hy1 hy2 hyl R' hR' hR'c X₁ hX₁ W hWf Q hQ
  obtain ⟨hX1L, -, hX1s, hX1m⟩ := hX₁
  have hRL : IsLinkage (linkUnion τ.R0 τ.D0) τ.R := τ.hR.1
  have hX1 : ∀ R ∈ R', ∃ y, EndsAt R y ∧ linkPathFrom X₁ R.getLast? ∈ X₁ ∧
      StartsAt (linkPathFrom X₁ R.getLast?) y := by
    intro R hR
    obtain ⟨y, hy⟩ := Paper.Lib.exists_endsAt (Paper.Lib.IsPath.ne_nil (hRL.1 R (hR' hR)))
    have hys : y ∈ starts X₁ := by rw [hX1s]; exact Paper.Lib.mem_ends_of_endsAt hR hy
    obtain ⟨Q, hQ, hQy⟩ := Paper.Lib.mem_starts.1 hys
    obtain ⟨h1, h2⟩ := linkPathFrom_spec (X := X₁) (o := R.getLast?) ⟨Q, hQ, by rw [hQy, hy]⟩
    exact ⟨y, hy, h1, by rw [StartsAt, h2]; exact hy⟩
  have tailX1 : ∀ R ∈ R', ∀ (P : List V) (k : ℕ) (v : V),
      (P ++ (linkPathFrom X₁ R.getLast?).tail)[k]? = some v → P.length ≤ k →
      v ∈ (τ.nf.part y₁ y₂).verts → k + 1 = (P ++ (linkPathFrom X₁ R.getLast?).tail).length := by
    intro R hR P k v hk hPk hv
    obtain ⟨y, hy, hm, hst⟩ := hX1 R hR
    rw [List.getElem?_append_right hPk, List.getElem?_tail] at hk
    have hlt := (List.getElem?_eq_some_iff.1 hk).1
    have hnd := (hX1L.1.1 _ hm).2
    have hv' : v ∈ linkPathFrom X₁ R.getLast? := List.mem_of_getElem? hk
    have hend := hX1m _ hm v hv' hv
    rw [EndsAt, List.getLast?_eq_getElem?] at hend
    have := nodup_getElem?_inj hnd hk hend
    rw [List.length_append, List.length_tail]
    omega
  rcases hWf with ⟨X₂, hA, hX₂, rfl⟩ | ⟨z, hB, rfl⟩
  · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨hX2L, -, hX2e, hX2m⟩ := hX₂
    have hRpath := hRL.1 R (hR' hR)
    obtain ⟨x, hx⟩ := Paper.Lib.exists_startsAt (Paper.Lib.IsPath.ne_nil hRpath)
    have hxe : x ∈ ends X₂ := by rw [hX2e]; exact Paper.Lib.mem_starts_of_startsAt hR hx
    obtain ⟨Q2, hQ2, hQ2x⟩ := Paper.Lib.mem_ends.1 hxe
    obtain ⟨hm2, -⟩ := linkPathTo_spec (X := X₂) (o := R.head?) ⟨Q2, hQ2, by rw [hQ2x, hx]⟩
    intro k v hk hv
    have hW : closeRowsWalkA X₁ X₂ R =
        (linkPathTo X₂ R.head? ++ R.tail) ++ (linkPathFrom X₁ R.getLast?).tail := rfl
    rw [hW] at hk ⊢
    by_cases hk1 : k < (linkPathTo X₂ R.head? ++ R.tail).length
    · rw [List.getElem?_append_left hk1] at hk
      by_cases hk2 : k < (linkPathTo X₂ R.head?).length
      · rw [List.getElem?_append_left hk2] at hk
        left
        have hv' : v ∈ linkPathTo X₂ R.head? := List.mem_of_getElem? hk
        have hst := hX2m _ hm2 v hv' hv
        rw [StartsAt, List.head?_eq_getElem?] at hst
        exact nodup_getElem?_inj (hX2L.1.1 _ hm2).2 hk hst
      · rw [List.getElem?_append_right (by omega)] at hk
        exact absurd hv (hA R hR v (List.mem_of_mem_tail (List.mem_of_getElem? hk)))
    · right
      exact tailX1 R hR _ k v hk (by omega) hv
  · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨hzB, hzR, hzs⟩ := hB R hR
    have hRpath := hRL.1 R (hR' hR)
    intro k v hk hv
    have hW : closeRowsWalkB X₁ z R = densSuffixFrom R (z R) ++ (linkPathFrom X₁ R.getLast?).tail := rfl
    rw [hW] at hk ⊢
    by_cases hk1 : k < (densSuffixFrom R (z R)).length
    · rw [List.getElem?_append_left hk1] at hk
      left
      have hv' : v ∈ densSuffixFrom R (z R) := List.mem_of_getElem? hk
      have hvz := hzs v hv' hv
      subst hvz
      have hst := startsAt_densSuffixFrom hsub hRpath.2 hzR
      rw [StartsAt, List.head?_eq_getElem?] at hst
      exact nodup_getElem?_inj (isPath_densSuffixFrom hsub hRpath hzR).2 hk hst
    · right
      exact tailX1 R hR _ k v hk (by omega) hv

open Paper.Lib.Stage2a2 in
/-- Proof of `lem_close_rows.step_congestion` (lines 7025-7026): every vertex lies on at most one row and
on at most one auxiliary path, since `𝓧₁` and `𝓧₂` occupy disjoint index intervals
(`sec_stage2_base.part_disjoint`). Tacit use: the auxiliary path `X₁(R)` (resp. `X₂(R)`) determines the
row `R`, because distinct rows have distinct ends (resp. starts)
(`sec_prelim_digraphs.linkage_distinct_ends`). -/
theorem lem_close_rows.step_congestion (hpd : Paper.Statements.sec_stage2_base.part_disjoint)
    (hdist : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends) :
    Paper.Statements.lem_close_rows.step_congestion := by
  intro V _ τ y₁ y₂ hy1 hy2 hyl R' hR' hR'c X₁ hX₁ W hWf v
  obtain ⟨hX1L, -, hX1s, -⟩ := hX₁
  have hRL : IsLinkage (linkUnion τ.R0 τ.D0) τ.R := τ.hR.1
  have hℓ := τ.hℓ
  have count : ∀ (f g : List V → List V), (∀ R ∈ R', ∀ x ∈ f R, x ∈ R ∨ x ∈ g R) →
      (∀ R ∈ R', ∀ R'' ∈ R', v ∈ g R → v ∈ g R'' → R = R'') →
      ((R'.image f).filter (fun Q => v ∈ Q)).card ≤ 2 := by
    intro f g hfg hg
    have h1 : (R'.image f).filter (fun Q => v ∈ Q) ⊆ (R'.filter (fun R => v ∈ f R)).image f := by
      intro Q hQ
      rw [Finset.mem_filter] at hQ
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hQ.1
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hR, hQ.2⟩)
    have h2 : R'.filter (fun R => v ∈ f R) ⊆
        R'.filter (fun R => v ∈ R) ∪ R'.filter (fun R => v ∈ g R) := by
      intro R hR
      rw [Finset.mem_filter] at hR
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hfg R hR.1 v hR.2 with h | h
      · exact Or.inl ⟨hR.1, h⟩
      · exact Or.inr ⟨hR.1, h⟩
    have h3 : (R'.filter (fun R => v ∈ R)).card ≤ 1 := Finset.card_le_one.2 (fun R hR R'' hR'' =>
      Paper.Lib.IsLinkage.eq_of_mem hRL (hR' (Finset.mem_filter.1 hR).1)
        (hR' (Finset.mem_filter.1 hR'').1) (Finset.mem_filter.1 hR).2 (Finset.mem_filter.1 hR'').2)
    have h4 : (R'.filter (fun R => v ∈ g R)).card ≤ 1 := Finset.card_le_one.2 (fun R hR R'' hR'' =>
      hg R (Finset.mem_filter.1 hR).1 R'' (Finset.mem_filter.1 hR'').1 (Finset.mem_filter.1 hR).2
        (Finset.mem_filter.1 hR'').2)
    calc _ ≤ _ := Finset.card_le_card h1
      _ ≤ _ := Finset.card_image_le
      _ ≤ _ := Finset.card_le_card h2
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 2 := by omega
  have hX1 : ∀ R ∈ R', ∃ y, EndsAt R y ∧ linkPathFrom X₁ R.getLast? ∈ X₁ ∧
      StartsAt (linkPathFrom X₁ R.getLast?) y := by
    intro R hR
    obtain ⟨y, hy⟩ := Paper.Lib.exists_endsAt (Paper.Lib.IsPath.ne_nil (hRL.1 R (hR' hR)))
    have hys : y ∈ starts X₁ := by rw [hX1s]; exact Paper.Lib.mem_ends_of_endsAt hR hy
    obtain ⟨Q, hQ, hQy⟩ := Paper.Lib.mem_starts.1 hys
    obtain ⟨h1, h2⟩ := linkPathFrom_spec (X := X₁) (o := R.getLast?) ⟨Q, hQ, by rw [hQy, hy]⟩
    exact ⟨y, hy, h1, by rw [StartsAt, h2]; exact hy⟩
  have hX1u : ∀ R ∈ R', ∀ R'' ∈ R', v ∈ linkPathFrom X₁ R.getLast? →
      v ∈ linkPathFrom X₁ R''.getLast? → R = R'' := by
    intro R hR R'' hR'' h h''
    obtain ⟨y, hy, hm, hst⟩ := hX1 R hR
    obtain ⟨y'', hy'', hm'', hst''⟩ := hX1 R'' hR''
    have heq := Paper.Lib.IsLinkage.eq_of_mem hX1L.1 hm hm'' h h''
    rw [heq] at hst
    have : y = y'' := Paper.Lib.StartsAt.unique hst hst''
    subst this
    exact Paper.Lib.IsLinkage.eq_of_endsAt hdist hRL (hR' hR) (hR' hR'') hy hy''

  rcases hWf with ⟨X₂, -, hX₂, rfl⟩ | ⟨z, hB, rfl⟩
  · obtain ⟨hX2L, -, hX2e, -⟩ := hX₂
    have hX2 : ∀ R ∈ R', ∃ x, StartsAt R x ∧ linkPathTo X₂ R.head? ∈ X₂ ∧
        EndsAt (linkPathTo X₂ R.head?) x := by
      intro R hR
      obtain ⟨x, hx⟩ := Paper.Lib.exists_startsAt (Paper.Lib.IsPath.ne_nil (hRL.1 R (hR' hR)))
      have hxe : x ∈ ends X₂ := by rw [hX2e]; exact Paper.Lib.mem_starts_of_startsAt hR hx
      obtain ⟨Q, hQ, hQx⟩ := Paper.Lib.mem_ends.1 hxe
      obtain ⟨h1, h2⟩ := linkPathTo_spec (X := X₂) (o := R.head?) ⟨Q, hQ, by rw [hQx, hx]⟩
      exact ⟨x, hx, h1, by rw [EndsAt, h2]; exact hx⟩
    have hdisj : VDisjoint (τ.nf.part 0 y₁) (τ.nf.part y₂ τ.ℓ') :=
      hpd V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal 0 y₁ y₂ τ.ℓ' (Nat.zero_le _) (by omega) (by omega)
        le_rfl (Finset.disjoint_left.2 (fun a ha hb => by
          rw [Finset.mem_Icc] at ha hb; omega))
    apply count (closeRowsWalkA X₁ X₂) (fun R => linkPathTo X₂ R.head? ++ linkPathFrom X₁ R.getLast?)
    · intro R hR x hx
      have hW : closeRowsWalkA X₁ X₂ R =
          (linkPathTo X₂ R.head? ++ R.tail) ++ (linkPathFrom X₁ R.getLast?).tail := rfl
      rw [hW] at hx
      simp only [List.mem_append] at hx
      rcases hx with (h | h) | h
      · exact Or.inr (List.mem_append_left _ h)
      · exact Or.inl (List.mem_of_mem_tail h)
      · exact Or.inr (List.mem_append_right _ (List.mem_of_mem_tail h))
    · intro R hR R'' hR'' h h''
      obtain ⟨x, hx, hm2, hen2⟩ := hX2 R hR
      obtain ⟨x'', hx'', hm2'', hen2''⟩ := hX2 R'' hR''
      obtain ⟨-, hm1, -⟩ := (hX1 R hR).choose_spec
      obtain ⟨-, hm1'', -⟩ := (hX1 R'' hR'').choose_spec
      have hin1 : ∀ R0 ∈ R', v ∈ linkPathFrom X₁ R0.getLast? → v ∈ (τ.nf.part 0 y₁).verts :=
        fun R0 hR0 hv => Paper.Lib.IsPath.mem_verts (hX1L.1.1 _ (hX1 R0 hR0).choose_spec.2.1) hv
      have hin2 : ∀ R0 ∈ R', v ∈ linkPathTo X₂ R0.head? → v ∈ (τ.nf.part y₂ τ.ℓ').verts :=
        fun R0 hR0 hv => Paper.Lib.IsPath.mem_verts (hX2L.1.1 _ (hX2 R0 hR0).choose_spec.2.1) hv
      rw [List.mem_append] at h h''
      rcases h with h | h <;> rcases h'' with h'' | h''
      · have heq := Paper.Lib.IsLinkage.eq_of_mem hX2L.1 hm2 hm2'' h h''
        rw [heq] at hen2
        have : x = x'' := Paper.Lib.EndsAt.unique hen2 hen2''
        subst this
        exact Paper.Lib.IsLinkage.eq_of_startsAt hdist hRL (hR' hR) (hR' hR'') hx hx''
      · exact absurd (hin2 R hR h) (Finset.disjoint_left.1 hdisj (hin1 R'' hR'' h''))
      · exact absurd (hin2 R'' hR'' h'') (Finset.disjoint_left.1 hdisj (hin1 R hR h))
      · exact hX1u R hR R'' hR'' h h''
  · apply count (closeRowsWalkB X₁ z) (fun R => linkPathFrom X₁ R.getLast?)
    · intro R hR x hx
      have hW : closeRowsWalkB X₁ z R = densSuffixFrom R (z R) ++ (linkPathFrom X₁ R.getLast?).tail :=
        rfl
      rw [hW, List.mem_append] at hx
      rcases hx with h | h
      · exact Or.inl (List.mem_of_mem_drop h)
      · exact Or.inr (List.mem_of_mem_tail h)
    · exact hX1u

open Paper.Lib.Stage2a2 in
/-- Proof of `lem_close_rows.step_X1` (lines 7007-7008, with the remark 7011): `lem:consecutive` routes a
linkage of order `w₀` from `en(𝓡')` to `B(S_{y_1-1})` through `D_0[0,y_1-1]` (with `st` given by
`obs:full-linkage`), and the arcs of `𝓟_{y_1-1}` that leave its ends are appended
(`sec_stage2_base.joining_arcs`); parts with disjoint index intervals are disjoint
(`sec_stage2_base.part_disjoint`). Tacit uses: `|en(𝓡')| = |𝓡'| = w₀`
(`sec_prelim_digraphs.linkage_card`); the appended head is a trivial path, so the extended path is a path
(`sec_prelim_digraphs.trivial_path`); two paths of the routed linkage with the same end are equal
(`sec_prelim_digraphs.linkage_distinct_ends`). -/
theorem lem_close_rows.step_X1 (hc : Paper.Statements.lem_consecutive)
    (hj : Paper.Statements.sec_stage2_base.joining_arcs) (hrows : Paper.Statements.eq_stage2_rows)
    (hpar : Paper.Statements.lem_close_rows.step_params)
    (hpd : Paper.Statements.sec_stage2_base.part_disjoint)
    (hfl : Paper.Statements.obs_full_linkage)
    (hcard : Paper.Statements.sec_prelim_digraphs.linkage_card)
    (htriv : Paper.Statements.sec_prelim_digraphs.trivial_path)
    (hdist : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends) :
    Paper.Statements.lem_close_rows.step_X1 := by
  classical
  intro V _ τ y₁ y₂ hy1 hy2 hyl R' hR' hR'c
  obtain ⟨hw0, -, hy12, -⟩ := hpar V τ y₁ y₂ hy1 hy2 hyl
  obtain ⟨-, -, hRe, hR0e, -, -⟩ := hrows V τ
  have hRL : IsLinkage (linkUnion τ.R0 τ.D0) τ.R := τ.hR.1
  have hR'L : IsLinkage (linkUnion τ.R0 τ.D0) R' := Paper.Lib.IsLinkage.subset hRL hR'
  have hER : ends R' ⊆ τ.nf.A 0 := (Paper.Lib.ends_mono hR').trans (hRe ▸ hR0e)
  have hERc : (ends R').card = τ.w0 := by rw [Paper.Lib.IsLinkage.card_ends hcard hR'L, hR'c]
  have hBc : (τ.nf.B (y₁ - 1)).card = τ.w' :=
    (τ.hnf.2.2.2.2.1 (y₁ - 1) (Nat.zero_le _) (by omega)).2.2.2.2.1
  obtain ⟨Y, hY, hYc⟩ := Finset.exists_subset_card_eq (s := τ.nf.B (y₁ - 1)) (n := τ.w0) (by omega)
  have hwl := hc V τ.D τ.nf τ.w' 0 τ.ℓ' τ.hnf 0 (y₁ - 1) le_rfl (Nat.zero_le _) (by omega)
  obtain ⟨L, hL, hLc⟩ := hwl (ends R') hER Y hY (by rw [hERc, hYc])
  obtain ⟨hLs, -⟩ := hfl V _ (ends R') Y τ.w0 L hERc hYc hL (by rw [hLc, hERc])
  obtain ⟨-, -, hjoin, -⟩ := hj V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal (y₁ - 1) (by omega)
  have hP := (τ.hnf.2.2.2.2.2.2 (y₁ - 1) (Nat.zero_le _) (by omega)).1
  have hy1' : y₁ - 1 + 1 = y₁ := by omega
  have hdisj : VDisjoint (τ.nf.part 0 (y₁ - 1)) (τ.nf.part y₁ y₂) :=
    hpd V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal 0 (y₁ - 1) y₁ y₂ (Nat.zero_le _) (by omega)
      hy12.le (by omega) (Finset.disjoint_left.2 (fun a ha hb => by
        rw [Finset.mem_Icc] at ha hb; omega))
  have hSy : (τ.nf.S y₁).verts ⊆ (τ.nf.part y₁ y₂).verts :=
    (S_isSubgraph_part le_rfl hy12.le).1
  have hpos : 0 < (ends R').card := by
    rw [hERc]; unfold Stage2Setting.w0 closingW0; have := τ.hw; omega
  obtain ⟨x0, hx0⟩ := Finset.card_pos.1 hpos
  have hext : ∀ Q : List V, ∃ a : V, Q ∈ L → ∃ y, EndsAt Q y ∧ [y, a] ∈ τ.nf.P (y₁ - 1) := by
    intro Q
    by_cases hQ : Q ∈ L
    · obtain ⟨y, hyY, hy⟩ := (hL.2 Q hQ).2
      obtain ⟨a, ha, -⟩ := hjoin y (hY hyY)
      exact ⟨a, fun _ => ⟨y, hy, ha⟩⟩
    · exact ⟨x0, fun h => absurd h hQ⟩
  choose e he using hext
  have hQpart : ∀ Q ∈ L, ∀ x ∈ Q, x ∈ (τ.nf.part 0 (y₁ - 1)).verts := fun Q hQ x hx =>
    Paper.Lib.IsPath.mem_verts (hL.1.1 Q hQ) hx
  have hea : ∀ Q ∈ L, e Q ∈ τ.nf.A y₁ ∧ e Q ∉ Q ∧ ∃ y, EndsAt Q y ∧
      (y, e Q) ∈ (τ.nf.part 0 y₁).arcs ∧ [y, e Q] ∈ τ.nf.P (y₁ - 1) := by
    intro Q hQ
    obtain ⟨y, hy, hya⟩ := he Q hQ
    have heA : e Q ∈ τ.nf.A y₁ := by
      have := Paper.Lib.IsXYPath.endsAt_mem (hP.2 _ hya) (show EndsAt [y, e Q] (e Q) by simp [EndsAt])
      rwa [hy1'] at this
    have heS : e Q ∈ (τ.nf.S y₁).verts := (τ.hnf.2.2.2.2.1 y₁ (Nat.zero_le _) (by omega)).1 heA
    have heQ : e Q ∉ Q := fun h =>
      Finset.disjoint_left.1 hdisj (hQpart Q hQ _ h) (hSy heS)
    have hye : y ≠ e Q := fun h => heQ (h ▸ Paper.Lib.EndsAt.mem hy)
    refine ⟨heA, heQ, y, hy, ?_, hya⟩
    exact (P_isSubgraph_part (Nat.zero_le _) (by omega) hya).2
      (Paper.Lib.mem_listGraph_arcs.2 ⟨by simp [listArcs], hye⟩)
  have heS : ∀ Q ∈ L, e Q ∈ (τ.nf.S y₁).verts := fun Q hQ =>
    (τ.hnf.2.2.2.2.1 y₁ (Nat.zero_le _) (by omega)).1 (hea Q hQ).1
  have hinj : Set.InjOn (fun Q => Q ++ [e Q]) (L : Set (List V)) := by
    intro Q1 _ Q2 _ h
    exact (List.append_inj' h rfl).1
  refine ⟨L.image (fun Q => Q ++ [e Q]), ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro Q' hQ'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
    obtain ⟨-, heQ, y, hy, harc, -⟩ := hea Q hQ
    refine Paper.Lib.IsPath.append
      (Paper.Lib.IsPath.mono (part_mono le_rfl (by omega)) (hL.1.1 Q hQ))
      (Paper.Lib.isPath_singleton htriv ((S_isSubgraph_part (Nat.zero_le _) le_rfl).1 (heS Q hQ)))
      hy rfl harc ?_
    intro v hv hv'
    rw [List.mem_singleton] at hv'
    exact heQ (hv' ▸ hv)
  · intro Q1' hQ1' Q2' hQ2' hne
    obtain ⟨Q1, hQ1, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ1')
    obtain ⟨Q2, hQ2, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ2')
    have hQne : Q1 ≠ Q2 := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [List.mem_toFinset, List.mem_append, List.mem_singleton] at hx1 hx2
    rcases hx1 with hx1 | rfl <;> rcases hx2 with hx2 | hx2
    · exact Finset.disjoint_left.1 (Paper.Lib.IsLinkage.disjoint hL.1 hQ1 hQ2 hQne)
        (List.mem_toFinset.2 hx1) (List.mem_toFinset.2 hx2)
    · rw [hx2] at hx1
      exact Finset.disjoint_left.1 hdisj (hQpart Q1 hQ1 _ hx1) (hSy (heS Q2 hQ2))
    · exact Finset.disjoint_left.1 hdisj (hQpart Q2 hQ2 _ hx2) (hSy (heS Q1 hQ1))
    · obtain ⟨-, -, y1, hy1e, -, hP1⟩ := hea Q1 hQ1
      obtain ⟨-, -, y2, hy2e, -, hP2⟩ := hea Q2 hQ2
      rw [hx2] at hP1
      have hPeq := Paper.Lib.IsLinkage.eq_of_mem (x := e Q2) hP.1 hP1 hP2 (by simp) (by simp)
      simp only [List.cons.injEq, and_true] at hPeq
      rw [hPeq] at hy1e
      exact hQne (Paper.Lib.IsLinkage.eq_of_endsAt hdist hL.1 hQ1 hQ2 hy1e hy2e)
  · intro Q' hQ'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
    obtain ⟨x, hx, hxQ⟩ := (hL.2 Q hQ).1
    exact ⟨⟨x, hx, Paper.Lib.StartsAt.append hxQ _⟩,
      ⟨e Q, (hea Q hQ).1, Paper.Lib.EndsAt.append (by simp [EndsAt]) _⟩⟩
  · rw [Finset.card_image_of_injOn hinj, hLc, hERc]
  · ext x
    simp only [Paper.Lib.mem_starts, Finset.mem_image]
    rw [← hLs]
    simp only [Paper.Lib.mem_starts]
    constructor
    · rintro ⟨Q', ⟨Q, hQ, rfl⟩, hx⟩
      exact ⟨Q, hQ, (Paper.Lib.startsAt_append_of_ne_nil (Paper.Lib.IsPath.ne_nil (hL.1.1 Q hQ))).1 hx⟩
    · rintro ⟨Q, hQ, hx⟩
      exact ⟨Q ++ [e Q], ⟨Q, hQ, rfl⟩, Paper.Lib.StartsAt.append hx _⟩
  · intro Q' hQ' v hv hvY
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
    rw [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact absurd hvY (Finset.disjoint_left.1 hdisj (hQpart Q hQ _ hv))
    · exact Paper.Lib.EndsAt.append (by simp [EndsAt]) _

open Paper.Lib.Stage2a2 in
/-- Proof of `lem_close_rows.step_X2` (lines 7009-7010). The construction does not use the hypothesis
of case (a); the paper builds `𝓧_2` only in that case because it is used only there. Tacit uses, as for
`step_X1`: `|st(𝓡')| = |𝓡'| = w₀` (`sec_prelim_digraphs.linkage_card`); two paths of the routed linkage
with the same start are equal (`sec_prelim_digraphs.linkage_distinct_ends`). -/
theorem lem_close_rows.step_X2 (hc : Paper.Statements.lem_consecutive)
    (hj : Paper.Statements.sec_stage2_base.joining_arcs) (hrows : Paper.Statements.eq_stage2_rows)
    (hpar : Paper.Statements.lem_close_rows.step_params)
    (hpd : Paper.Statements.sec_stage2_base.part_disjoint)
    (hfl : Paper.Statements.obs_full_linkage)
    (hcard : Paper.Statements.sec_prelim_digraphs.linkage_card)
    (hdist : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends) :
    Paper.Statements.lem_close_rows.step_X2 := by
  classical
  intro V _ τ y₁ y₂ hy1 hy2 hyl R' hR' hR'c _
  obtain ⟨hw0, -, hy12, -⟩ := hpar V τ y₁ y₂ hy1 hy2 hyl
  obtain ⟨hRs, hR0s, -, -, -, -⟩ := hrows V τ
  have hRL : IsLinkage (linkUnion τ.R0 τ.D0) τ.R := τ.hR.1
  have hR'L : IsLinkage (linkUnion τ.R0 τ.D0) R' := Paper.Lib.IsLinkage.subset hRL hR'
  have hSR : starts R' ⊆ τ.nf.B τ.ℓ' := (Paper.Lib.starts_mono hR').trans (hRs ▸ hR0s)
  have hSRc : (starts R').card = τ.w0 := by rw [Paper.Lib.IsLinkage.card_starts hcard hR'L, hR'c]
  have hAc : (τ.nf.A (y₂ + 1)).card = τ.w' :=
    (τ.hnf.2.2.2.2.1 (y₂ + 1) (Nat.zero_le _) (by omega)).2.2.2.1
  obtain ⟨X, hX, hXc⟩ := Finset.exists_subset_card_eq (s := τ.nf.A (y₂ + 1)) (n := τ.w0) (by omega)
  have hwl := hc V τ.D τ.nf τ.w' 0 τ.ℓ' τ.hnf (y₂ + 1) τ.ℓ' (Nat.zero_le _) (by omega) le_rfl
  obtain ⟨L, hL, hLc⟩ := hwl X hX (starts R') hSR (by rw [hXc, hSRc])
  obtain ⟨-, hLe⟩ := hfl V _ X (starts R') τ.w0 L hXc hSRc hL (by rw [hLc, hXc])
  obtain ⟨-, -, -, hjoin⟩ := hj V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal y₂ (by omega)
  have hP := (τ.hnf.2.2.2.2.2.2 y₂ (Nat.zero_le _) (by omega)).1
  have hdisj : VDisjoint (τ.nf.part (y₂ + 1) τ.ℓ') (τ.nf.part y₁ y₂) :=
    hpd V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal (y₂ + 1) τ.ℓ' y₁ y₂ (by omega) le_rfl
      hy12.le (by omega) (Finset.disjoint_left.2 (fun a ha hb => by
        rw [Finset.mem_Icc] at ha hb; omega))
  have hSy : (τ.nf.S y₂).verts ⊆ (τ.nf.part y₁ y₂).verts :=
    (S_isSubgraph_part hy12.le le_rfl).1
  have hpos : 0 < (starts R').card := by
    rw [hSRc]; unfold Stage2Setting.w0 closingW0; have := τ.hw; omega
  obtain ⟨x0, hx0⟩ := Finset.card_pos.1 hpos
  have hext : ∀ Q : List V, ∃ b : V, Q ∈ L → ∃ x, StartsAt Q x ∧ [b, x] ∈ τ.nf.P y₂ := by
    intro Q
    by_cases hQ : Q ∈ L
    · obtain ⟨x, hxX, hx⟩ := (hL.2 Q hQ).1
      obtain ⟨b, hb, -⟩ := hjoin x (hX hxX)
      exact ⟨b, fun _ => ⟨x, hx, hb⟩⟩
    · exact ⟨x0, fun h => absurd h hQ⟩
  choose e he using hext
  have hQpart : ∀ Q ∈ L, ∀ x ∈ Q, x ∈ (τ.nf.part (y₂ + 1) τ.ℓ').verts := fun Q hQ x hx =>
    Paper.Lib.IsPath.mem_verts (hL.1.1 Q hQ) hx
  have hea : ∀ Q ∈ L, e Q ∈ τ.nf.B y₂ ∧ e Q ∉ Q ∧ ∃ x, StartsAt Q x ∧
      (e Q, x) ∈ (τ.nf.part y₂ τ.ℓ').arcs ∧ [e Q, x] ∈ τ.nf.P y₂ := by
    intro Q hQ
    obtain ⟨x, hx, hbx⟩ := he Q hQ
    have heB : e Q ∈ τ.nf.B y₂ :=
      Paper.Lib.IsXYPath.startsAt_mem (hP.2 _ hbx) (show StartsAt [e Q, x] (e Q) by simp [StartsAt])
    have heS : e Q ∈ (τ.nf.S y₂).verts := (τ.hnf.2.2.2.2.1 y₂ (Nat.zero_le _) (by omega)).2.1 heB
    have heQ : e Q ∉ Q := fun h =>
      Finset.disjoint_left.1 hdisj (hQpart Q hQ _ h) (hSy heS)
    have hex : e Q ≠ x := fun h => heQ (h ▸ Paper.Lib.StartsAt.mem hx)
    refine ⟨heB, heQ, x, hx, ?_, hbx⟩
    exact (P_isSubgraph_part le_rfl (by omega) hbx).2
      (Paper.Lib.mem_listGraph_arcs.2 ⟨by simp [listArcs], hex⟩)
  have heS : ∀ Q ∈ L, e Q ∈ (τ.nf.S y₂).verts := fun Q hQ =>
    (τ.hnf.2.2.2.2.1 y₂ (Nat.zero_le _) (by omega)).2.1 (hea Q hQ).1
  have hinj : Set.InjOn (fun Q => e Q :: Q) (L : Set (List V)) := by
    intro Q1 _ Q2 _ h
    exact (List.cons.inj h).2
  refine ⟨L.image (fun Q => e Q :: Q), ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro Q' hQ'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
    obtain ⟨-, heQ, x, hx, harc, -⟩ := hea Q hQ
    exact Paper.Lib.IsPath.cons (Paper.Lib.IsPath.mono (part_mono (by omega) le_rfl) (hL.1.1 Q hQ))
      hx harc heQ
  · intro Q1' hQ1' Q2' hQ2' hne
    obtain ⟨Q1, hQ1, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ1')
    obtain ⟨Q2, hQ2, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ2')
    have hQne : Q1 ≠ Q2 := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [List.mem_toFinset, List.mem_cons] at hx1 hx2
    rcases hx1 with rfl | hx1 <;> rcases hx2 with hx2 | hx2
    · obtain ⟨-, -, x1, hx1s, -, hP1⟩ := hea Q1 hQ1
      obtain ⟨-, -, x2, hx2s, -, hP2⟩ := hea Q2 hQ2
      rw [hx2] at hP1
      have hPeq := Paper.Lib.IsLinkage.eq_of_mem (x := e Q2) hP.1 hP1 hP2 (by simp) (by simp)
      simp only [List.cons.injEq, true_and] at hPeq
      rw [hPeq.1] at hx1s
      exact hQne (Paper.Lib.IsLinkage.eq_of_startsAt hdist hL.1 hQ1 hQ2 hx1s hx2s)
    · exact Finset.disjoint_left.1 hdisj (hQpart Q2 hQ2 _ hx2) (hSy (heS Q1 hQ1))
    · rw [hx2] at hx1
      exact Finset.disjoint_left.1 hdisj (hQpart Q1 hQ1 _ hx1) (hSy (heS Q2 hQ2))
    · exact Finset.disjoint_left.1 (Paper.Lib.IsLinkage.disjoint hL.1 hQ1 hQ2 hQne)
        (List.mem_toFinset.2 hx1) (List.mem_toFinset.2 hx2)
  · intro Q' hQ'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
    obtain ⟨y, hy, hyQ⟩ := (hL.2 Q hQ).2
    exact ⟨⟨e Q, (hea Q hQ).1, by simp [StartsAt]⟩,
      ⟨y, hy, (Paper.Lib.endsAt_cons_of_ne_nil (Paper.Lib.IsPath.ne_nil (hL.1.1 Q hQ))).2 hyQ⟩⟩
  · rw [Finset.card_image_of_injOn hinj, hLc, hXc]
  · ext y
    simp only [Paper.Lib.mem_ends, Finset.mem_image]
    rw [← hLe]
    simp only [Paper.Lib.mem_ends]
    constructor
    · rintro ⟨Q', ⟨Q, hQ, rfl⟩, hy⟩
      exact ⟨Q, hQ, (Paper.Lib.endsAt_cons_of_ne_nil (Paper.Lib.IsPath.ne_nil (hL.1.1 Q hQ))).1 hy⟩
    · rintro ⟨Q, hQ, hy⟩
      exact ⟨e Q :: Q, ⟨Q, hQ, rfl⟩,
        (Paper.Lib.endsAt_cons_of_ne_nil (Paper.Lib.IsPath.ne_nil (hL.1.1 Q hQ))).2 hy⟩
  · intro Q' hQ' v hv hvY
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
    rw [List.mem_cons] at hv
    rcases hv with rfl | hv
    · simp [StartsAt]
    · exact absurd hvY (Finset.disjoint_left.1 hdisj (hQpart Q hQ _ hv))

open Paper.Lib.Stage2a2 in
/-- Proof of `lem_spaced_path.step_concat` (lines 6927-6929), by induction on the number of
concatenated pieces; the pieces lie in parts with pairwise disjoint index intervals, which are disjoint
(`part_disjoint`), and each cluster `S_j` lies in the part `D_0[j,j]` by the definition of parts. -/
theorem lem_spaced_path.step_concat (hpd : Paper.Statements.sec_stage2_base.part_disjoint) :
    Paper.Statements.lem_spaced_path.step_concat := by
  intro V _ τ t u ht hu hf Qs Cs hQs hCs
  have hfle : ∀ v, τ.f v ≤ τ.ℓ' := fun v => nfIndex_le _ _ v
  have hPD := hpd V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal
  have hdj : ∀ i j i' j', i ≤ j → j ≤ τ.ℓ' → i' ≤ j' → j' ≤ τ.ℓ' → j < i' →
      ∀ x, x ∈ (τ.nf.part i j).verts → x ∉ (τ.nf.part i' j').verts := by
    intro i j i' j' h1 h2 h3 h4 h5 x hx hx'
    exact Finset.disjoint_left.1 (hPD i j i' j' h1 h2 h3 h4
      (Finset.disjoint_left.2 (fun a ha hb => by rw [Finset.mem_Icc] at ha hb; omega))) hx hx'
  have key : ∀ k, 1 ≤ k → k ≤ t → τ.f (u 1) ≤ τ.f (u k) ∧
      ∃ P, IsPath (τ.nf.part (τ.f (u 1)) (τ.f (u k))) P ∧
        (∃ a ∈ τ.nf.A (τ.f (u 1)), StartsAt P a) ∧ (∀ x, EndsAt (Qs k) x → EndsAt P x) ∧
        (∀ i, 1 ≤ i → i ≤ k → u i ∈ P) ∧ (∀ i, 1 ≤ i → i < k → Precedes P (u i) (u (i + 1))) := by
    intro k hk1 hkt
    induction k, hk1 using Nat.le_induction with
    | base =>
      obtain ⟨hQp, ⟨⟨a, ha, haQ⟩, -⟩, hu1⟩ := hQs 1 le_rfl ht
      refine ⟨le_rfl, Qs 1, Paper.Lib.IsPath.mono (S_isSubgraph_part le_rfl le_rfl) hQp,
        ⟨a, ha, haQ⟩, fun x hx => hx, fun i h1 h2 => ?_, fun i h1 h2 => by omega⟩
      have : i = 1 := by omega
      subst this
      exact hu1
    | succ k hk ih =>
      obtain ⟨hj1k, P, hP, hPs, hPe, hPu, hPp⟩ := ih (by omega)
      have hjk := hf k hk (by omega)
      obtain ⟨hC, x, a, b, y, hx, ha, hb, hy, hxa, hby⟩ := hCs k hk (by omega)
      obtain ⟨hQp, -, huk1⟩ := hQs (k + 1) (by omega) hkt
      have hfk1 := hfle (u (k + 1))
      have hfk := hfle (u k)
      have hPv : ∀ v ∈ P, v ∈ (τ.nf.part (τ.f (u 1)) (τ.f (u k))).verts := fun v hv =>
        Paper.Lib.IsPath.mem_verts hP hv
      have hCv : ∀ v ∈ Cs k, v ∈ (τ.nf.part (τ.f (u k) + 1) (τ.f (u (k + 1)) - 1)).verts :=
        fun v hv => Paper.Lib.IsPath.mem_verts hC hv
      have hQv : ∀ v ∈ Qs (k + 1), v ∈ (τ.nf.part (τ.f (u (k + 1))) (τ.f (u (k + 1)))).verts :=
        fun v hv => (S_isSubgraph_part le_rfl le_rfl).1 (Paper.Lib.IsPath.mem_verts hQp hv)
      have hPa := (τ.hnf.2.2.2.2.2.2 (τ.f (u k)) (Nat.zero_le _) (by omega)).1
      have hxa' : (x, a) ∈ (τ.nf.part (τ.f (u 1)) (τ.f (u (k + 1)))).arcs := by
        refine (P_isSubgraph_part hj1k (by omega) hxa).2 (Paper.Lib.mem_listGraph_arcs.2 ⟨by simp [listArcs], ?_⟩)
        have := (hPa.1.1 _ hxa).2
        simpa using this
      have hPb := (τ.hnf.2.2.2.2.2.2 (τ.f (u (k + 1)) - 1) (Nat.zero_le _) (by omega)).1
      have hby' : (b, y) ∈ (τ.nf.part (τ.f (u 1)) (τ.f (u (k + 1)))).arcs := by
        refine (P_isSubgraph_part (by omega) (by omega) hby).2 (Paper.Lib.mem_listGraph_arcs.2 ⟨by simp [listArcs], ?_⟩)
        have := (hPb.1.1 _ hby).2
        simpa using this
      have hm1 : (τ.nf.part (τ.f (u 1)) (τ.f (u k))).IsSubgraph
          (τ.nf.part (τ.f (u 1)) (τ.f (u (k + 1)))) := part_mono le_rfl (by omega)
      have hm2 : (τ.nf.part (τ.f (u k) + 1) (τ.f (u (k + 1)) - 1)).IsSubgraph
          (τ.nf.part (τ.f (u 1)) (τ.f (u (k + 1)))) := part_mono (by omega) (by omega)
      have hm3 : (τ.nf.S (τ.f (u (k + 1)))).IsSubgraph (τ.nf.part (τ.f (u 1)) (τ.f (u (k + 1)))) :=
        S_isSubgraph_part (by omega) le_rfl
      have hPC : IsPath (τ.nf.part (τ.f (u 1)) (τ.f (u (k + 1)))) (P ++ Cs k) :=
        Paper.Lib.IsPath.append (Paper.Lib.IsPath.mono hm1 hP) (Paper.Lib.IsPath.mono hm2 hC) (hPe x hx)
          ha hxa' (fun v hv hv' => hdj _ _ _ _ hj1k hfk (by omega) (by omega) (by omega) v (hPv v hv)
            (hCv v hv'))
      have hPCQ : IsPath (τ.nf.part (τ.f (u 1)) (τ.f (u (k + 1)))) (P ++ Cs k ++ Qs (k + 1)) := by
        refine Paper.Lib.IsPath.append hPC (Paper.Lib.IsPath.mono hm3 hQp) (Paper.Lib.EndsAt.append hb P) hy
          hby' (fun v hv hv' => ?_)
        rcases List.mem_append.1 hv with hv | hv
        · exact hdj _ _ _ _ hj1k hfk le_rfl hfk1 (by omega) v (hPv v hv) (hQv v hv')
        · exact hdj _ _ _ _ (by omega) (by omega) le_rfl hfk1 (by omega) v (hCv v hv) (hQv v hv')
      refine ⟨by omega, P ++ Cs k ++ Qs (k + 1), hPCQ, ?_, ?_, ?_, ?_⟩
      · obtain ⟨a0, ha0, ha0P⟩ := hPs
        exact ⟨a0, ha0, Paper.Lib.StartsAt.append (Paper.Lib.StartsAt.append ha0P _) _⟩
      · intro x' hx'
        exact Paper.Lib.EndsAt.append hx' _
      · intro i h1 h2
        rcases Nat.lt_or_ge i (k + 1) with h | h
        · exact List.mem_append_left _ (List.mem_append_left _ (hPu i h1 (by omega)))
        · have : i = k + 1 := by omega
          subst this
          exact List.mem_append_right _ huk1
      · intro i h1 h2
        rcases Nat.lt_or_ge i k with h | h
        · refine Paper.Lib.Precedes.of_infix ?_ (hPp i h1 h)
          exact ((List.prefix_append P (Cs k)).trans (List.prefix_append _ _)).isInfix
        · have : i = k := by omega
          subst this
          have hne : u i ≠ u (i + 1) := fun h =>
            hdj _ _ _ _ hj1k hfk le_rfl hfk1 (by omega) _ (hPv _ (hPu i h1 le_rfl)) (h ▸ hQv _ huk1)
          exact precedes_append (List.mem_append_left _ (hPu i h1 le_rfl)) huk1 hne
  obtain ⟨-, P, hP, hPs, hPe, hPu, hPp⟩ := key t ht le_rfl
  obtain ⟨-, ⟨-, ⟨b, hb, hbQ⟩⟩, -⟩ := hQs t ht le_rfl
  exact ⟨P, hP, hPs, ⟨b, hb, hPe b hbQ⟩, hPu, hPp⟩

open Paper.Lib.Stage2a2 in
theorem lem_spaced_path (hQ : Paper.Statements.lem_spaced_path.step_Q)
    (harcs : Paper.Statements.lem_spaced_path.step_arcs)
    (hcon : Paper.Statements.lem_spaced_path.step_connect)
    (hcat : Paper.Statements.lem_spaced_path.step_concat) :
    Paper.Statements.lem_spaced_path := by
  intro V _ τ t u ht hu hf
  have hfle : ∀ v, τ.f v ≤ τ.ℓ' := fun v => nfIndex_le _ _ v
  have hQex : ∀ i, ∃ Q : List V, 1 ≤ i → i ≤ t → IsPath (τ.nf.S (τ.f (u i))) Q ∧
      IsXYPath (τ.nf.A (τ.f (u i))) (τ.nf.B (τ.f (u i))) Q ∧ u i ∈ Q := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ t
    · obtain ⟨Q, hQ1, hQ2, hQ3⟩ := hQ V τ (u i) (hu i hi.1 hi.2)
      exact ⟨Q, fun _ _ => ⟨hQ1, hQ2, hQ3⟩⟩
    · exact ⟨[], fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose Qs hQs using hQex
  have hCex : ∀ i, ∃ C : List V, 1 ≤ i → i < t →
      IsPath (τ.nf.part (τ.f (u i) + 1) (τ.f (u (i + 1)) - 1)) C ∧
        ∃ x a b y : V, EndsAt (Qs i) x ∧ StartsAt C a ∧ EndsAt C b ∧
          StartsAt (Qs (i + 1)) y ∧ [x, a] ∈ τ.nf.P (τ.f (u i)) ∧
          [b, y] ∈ τ.nf.P (τ.f (u (i + 1)) - 1) := by
    intro i
    by_cases hi : 1 ≤ i ∧ i < t
    · have hfi := hf i hi.1 hi.2
      have hfi1 := hfle (u (i + 1))
      obtain ⟨x, hxB, hx⟩ := (hQs i hi.1 hi.2.le).2.1.2
      obtain ⟨⟨y, hyA, hy⟩, -⟩ := (hQs (i + 1) (by omega) (by omega)).2.1
      obtain ⟨h1, h2, -, -⟩ := harcs V τ (τ.f (u i)) (by omega)
      obtain ⟨-, -, h3, h4⟩ := harcs V τ (τ.f (u (i + 1)) - 1) (by omega)
      obtain ⟨a, ha, -⟩ := h1 x hxB
      have haA := h2 x a ha
      rw [show τ.f (u (i + 1)) - 1 + 1 = τ.f (u (i + 1)) by omega] at h3
      obtain ⟨b, hb, -⟩ := h3 y hyA
      have hbB := h4 b y hb
      obtain ⟨C, hC, hCa, hCb⟩ := hcon V τ (τ.f (u i)) (τ.f (u (i + 1))) hfi hfi1 a haA b hbB
      exact ⟨C, fun _ _ => ⟨hC, x, a, b, y, hx, hCa, hCb, hy, ha, hb⟩⟩
    · exact ⟨[], fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose Cs hCs using hCex
  exact hcat V τ t u ht hu hf Qs Cs (fun i h1 h2 => hQs i h1 h2) (fun i h1 h2 => hCs i h1 h2)

open Paper.Lib.Stage2a2 in
/-- Proof of the claim of the top panel of `fig:stage2-spaced` (lines 6852-6856): `Q[v,z]` is an
initial segment of the final segment of `Q` from `v`, ending at the first vertex `z` of `V(𝓛)`, and
`T[z,en(T)]` a final segment of `T`; `st(𝓛) = A(S_e)` and `en(𝓛) = B(S_e)` by `obs:full-linkage`, so
`Q` meets `V(𝓛)` and `v ∉ A(S_e)`. Strictness is the hypothesis `IsNormalForm`. Tacit uses:
the subpaths `Q[v,en(Q)]`, `Q[v,z]` (an initial segment of it) and `T[z,en(T)]` are paths with the
named ends (`sec_prelim_digraphs.subpath_wd`); `Q[v,z]·T[z,en(T)]` is a path from `v` to `en(T)`,
since the two pieces meet only in `z` (`sec_prelim_digraphs.concat_wd`), and the other paths of `𝓛` do
not start at `st(T)` (`sec_prelim_digraphs.linkage_distinct_ends`). -/
theorem fig_stage2_spaced.caption_top (hfl : Paper.Statements.obs_full_linkage)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd)
    (hdist : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends)
    (hsub : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.fig_stage2_spaced.caption_top := by
  classical
  intro V _ D p ŵ len hp hn e v he hv L hL hLc hvL
  obtain ⟨hAS, hBS, hAB, hAc, hBc, -⟩ := hp.2.2.2.2.1 e (Nat.zero_le _) he
  obtain ⟨hLs, hLe⟩ := hfl V (p.S e) (p.A e) (p.B e) ŵ L hAc hBc hL hLc
  obtain ⟨Q, hQ, ⟨⟨a, haA, haQ⟩, ⟨b, hbB, hbQ⟩⟩, hvQ⟩ := hn.1 e (Nat.zero_le _) he v hv
  have hvA : v ∉ p.A e := fun h => hvL (Paper.Lib.starts_subset_linkVerts (hLs ▸ h))
  have hQ'p : IsPath (p.S e) (Q.drop (Q.idxOf v)) := isPath_densSuffixFrom hsub hQ hvQ
  have hQ'v : StartsAt (Q.drop (Q.idxOf v)) v := startsAt_densSuffixFrom hsub hQ.2 hvQ
  have hQ'b : EndsAt (Q.drop (Q.idxOf v)) b := endsAt_densSuffixFrom hsub hQ.2 hvQ hbQ
  have hbL : b ∈ linkVerts L := Paper.Lib.ends_subset_linkVerts (hLe ▸ hbB)
  generalize Q.drop (Q.idxOf v) = Q' at hQ'p hQ'v hQ'b
  have hex : ∃ i, ∃ h : i < Q'.length, Q'[i] ∈ linkVerts L := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (Paper.Lib.EndsAt.mem hQ'b)
    obtain ⟨hil, hib⟩ := List.getElem?_eq_some_iff.1 hi
    exact ⟨i, hil, hib ▸ hbL⟩
  obtain ⟨hi0, hzL⟩ := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, ∀ h : j < Q'.length, Q'[j] ∉ linkVerts L :=
    fun j hj h hjL => Nat.find_min hex hj ⟨h, hjL⟩
  have hv0 : ∀ h : 0 < Q'.length, Q'[0]'h = v := by
    intro h
    have := hQ'v
    rw [StartsAt, List.head?_eq_getElem?, List.getElem?_eq_getElem h] at this
    exact Option.some.inj this
  have hi0pos : 0 < Nat.find hex := by
    by_contra h0
    have h00 : Nat.find hex = 0 := by omega
    have hz0 : Q'[0]'(by omega) ∈ linkVerts L := by
      have := hzL; simp only [h00] at this; exact this
    exact hvL (hv0 (by omega) ▸ hz0)
  obtain ⟨z, hz⟩ : ∃ z, Q'[Nat.find hex] = z := ⟨_, rfl⟩
  rw [hz] at hzL
  have hQ''p : IsPath (p.S e) (Q'.take (Nat.find hex + 1)) :=
    (Paper.Lib.Stage2a1.isPath_take_subpath hsub hQ'p (by omega)).1
  have hQ''v : StartsAt (Q'.take (Nat.find hex + 1)) v := (Paper.Lib.startsAt_take (by omega)).2 hQ'v
  have hQ''z : EndsAt (Q'.take (Nat.find hex + 1)) z := by
    rw [Paper.Lib.endsAt_take (by omega) (by omega), Nat.add_sub_cancel, ← hz]
    exact List.getElem?_eq_getElem hi0
  have hQ''L : ∀ x ∈ Q'.take (Nat.find hex + 1), x ∈ linkVerts L → x = z := by
    intro x hx hxL
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
    rw [List.getElem?_take] at hj
    split_ifs at hj with hjlt
    obtain ⟨hjl, hjx⟩ := List.getElem?_eq_some_iff.1 hj
    rcases Nat.lt_or_ge j (Nat.find hex) with hlt | hge
    · exact absurd (hjx ▸ hxL) (hmin j hlt hjl)
    · have : j = Nat.find hex := by omega
      subst this
      rw [← hz]
      exact hjx.symm
  obtain ⟨T, hT, hzT⟩ := Paper.Lib.mem_linkVerts.1 hzL
  have hTp : IsPath (p.S e) T := hL.1.1 T hT
  have hTzp : IsPath (p.S e) (T.drop (T.idxOf z)) := isPath_densSuffixFrom hsub hTp hzT
  have hTzz : StartsAt (T.drop (T.idxOf z)) z := startsAt_densSuffixFrom hsub hTp.2 hzT
  obtain ⟨y, hyB, hyT⟩ := (hL.2 T hT).2
  have hTzy : EndsAt (T.drop (T.idxOf z)) y := endsAt_densSuffixFrom hsub hTp.2 hzT hyT
  have hTzsub : ∀ x ∈ T.drop (T.idxOf z), x ∈ T := fun x hx => List.mem_of_mem_drop hx
  have hT'p : IsPath (p.S e) (concat (Q'.take (Nat.find hex + 1)) (T.drop (T.idxOf z))) :=
    Paper.Lib.IsPath.concat hcw hQ''p hTzp hQ''z hTzz (fun x hx hx' =>
      hQ''L x hx (Paper.Lib.mem_linkVerts_of_mem hT (hTzsub x hx')))
  have hT'v : StartsAt (concat (Q'.take (Nat.find hex + 1)) (T.drop (T.idxOf z))) v :=
    Paper.Lib.StartsAt.concat hcw hQ''p.1 hTzp.1 hQ''z hTzz hQ''v
  have hT'y : EndsAt (concat (Q'.take (Nat.find hex + 1)) (T.drop (T.idxOf z))) y :=
    Paper.Lib.EndsAt.concat hcw hQ''p.1 hTzp.1 hQ''z hTzz hTzy
  have hT'L : concat (Q'.take (Nat.find hex + 1)) (T.drop (T.idxOf z)) ∉ L := fun h =>
    hvL (Paper.Lib.mem_linkVerts_of_mem h (Paper.Lib.StartsAt.mem hT'v))
  obtain ⟨s, hsA, hsT⟩ := (hL.2 T hT).1
  have hw1 : 1 ≤ ŵ := hp.1
  refine ⟨insert v ((p.A e).erase s),
    insert (concat (Q'.take (Nat.find hex + 1)) (T.drop (T.idxOf z))) (L.erase T),
    Finset.mem_insert_self _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.erase_eq_of_notMem hvA]
    exact Finset.insert_subset_insert _ (Finset.erase_subset _ _)
  · refine ⟨Paper.Lib.IsLinkage.insert (Paper.Lib.IsLinkage.subset hL.1 (Finset.erase_subset _ _))
      hT'p ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx hxL
      rw [List.mem_toFinset] at hx
      obtain ⟨P, hP, hxP⟩ := Paper.Lib.mem_linkVerts.1 hxL
      obtain ⟨hPT, hPL⟩ := Finset.mem_erase.1 hP
      rcases (Paper.Lib.mem_concat hQ''z hTzz).1 hx with hx | hx
      · have hxz := hQ''L x hx (Paper.Lib.mem_linkVerts_of_mem hPL hxP)
        rw [hxz] at hxP
        exact hPT (Paper.Lib.IsLinkage.eq_of_mem hL.1 hPL hT hxP hzT)
      · exact hPT (Paper.Lib.IsLinkage.eq_of_mem hL.1 hPL hT hxP (hTzsub x hx))
    · intro P hP
      rcases Finset.mem_insert.1 hP with rfl | hP
      · exact ⟨⟨v, Finset.mem_insert_self _ _, hT'v⟩, ⟨y, hyB, hT'y⟩⟩
      · obtain ⟨hPT, hPL⟩ := Finset.mem_erase.1 hP
        obtain ⟨⟨s', hs'A, hs'P⟩, hend⟩ := hL.2 P hPL
        refine ⟨⟨s', Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, hs'A⟩), hs'P⟩, hend⟩
        intro h
        rw [h] at hs'P
        exact hPT (Paper.Lib.IsLinkage.eq_of_startsAt hdist hL.1 hPL hT hs'P hsT)
  · rw [Finset.card_insert_of_notMem (fun h => hT'L (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hT, hLc]
    omega
  · rw [Finset.card_insert_of_notMem (fun h => hvA (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hsA, hAc]
    omega
  · ext x
    rw [Paper.Lib.mem_starts, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨P, hP, hxP⟩
      rcases Finset.mem_insert.1 hP with rfl | hP
      · left; exact Paper.Lib.StartsAt.unique hxP hT'v
      · right
        obtain ⟨hPT, hPL⟩ := Finset.mem_erase.1 hP
        refine ⟨?_, hLs ▸ Paper.Lib.mem_starts_of_startsAt hPL hxP⟩
        intro h
        rw [h] at hxP
        exact hPT (Paper.Lib.IsLinkage.eq_of_startsAt hdist hL.1 hPL hT hxP hsT)
    · rintro (rfl | ⟨hxs, hxA⟩)
      · exact ⟨_, Finset.mem_insert_self _ _, hT'v⟩
      · rw [← hLs] at hxA
        obtain ⟨P, hP, hxP⟩ := Paper.Lib.mem_starts.1 hxA
        refine ⟨P, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, hP⟩), hxP⟩
        intro h
        rw [h] at hxP
        exact hxs (Paper.Lib.StartsAt.unique hxP hsT)

end Paper.Proofs
