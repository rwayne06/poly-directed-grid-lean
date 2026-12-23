import Paper.Statements.Chains
import Paper.Statements.PrelimTextbook
import Paper.Lib.Chains
import Mathlib.Data.Nat.Choose.Cast

/-!
# Proofs of Section 5, first part: windowed webs, chains, `lem:prune` and `lem:levels`

Each theorem `Paper.Proofs.X` proves `Paper.Statements.X` from the claims that the paper's proof of
`X` uses (the proof rule).
-/

namespace Paper.Proofs

open Paper.Defs Paper.Defs.WindowedWeb Paper.Lib Paper.Lib.Chains

theorem sec_chains.meet_in_window : Paper.Statements.sec_chains.meet_in_window := by
  intro V _ D W hW k hk q hq a ha hmeet
  have hin : ∀ v ∈ q, v ∈ W.I k := (hW.2.2.2.1 k hk).2 q hq
  refine ⟨fun v hvq hva => mem_piece.2 ⟨hva, hin v hvq⟩, ?_⟩
  obtain ⟨v, hvq, hva⟩ := hmeet
  exact List.ne_nil_of_mem (mem_piece.2 ⟨hva, hin v hvq⟩)

theorem sec_chains.first_vertices_distinct : Paper.Statements.sec_chains.first_vertices_distinct := by
  intro V _ D W hW k hk q hq a ha b hb hab u hu v hv huv
  subst huv
  exact hab (IsLinkage.eq_of_mem hW.1 ha hb (mem_firstOn hu).2 (mem_firstOn hv).2)

theorem sec_chains.line_order (h_fvd : Paper.Statements.sec_chains.first_vertices_distinct) :
    Paper.Statements.sec_chains.line_order := by
  intro V _ D W hW k hk q hq Y hY hmet
  have hnd : q.Nodup := (IsLinkage.isPath (hW.2.2.2.1 k hk).1 hq).2
  refine ⟨fun a _ h => ?_, ?_, ?_⟩
  · obtain ⟨u, v, hu, hv, h⟩ := sees_iff.1 h
    rw [hu] at hv; cases hv; exact h.1 rfl
  · intro a _ b _ c _ hab hbc
    obtain ⟨u, v, hu, hv, h1⟩ := sees_iff.1 hab
    obtain ⟨v', w, hv', hw, h2⟩ := sees_iff.1 hbc
    rw [hv] at hv'; cases hv'
    exact sees_iff.2 ⟨u, w, hu, hw, Precedes.trans hnd h1 h2⟩
  · intro a ha b hb hab
    obtain ⟨u, hu⟩ := firstOn_isSome (hmet a ha)
    obtain ⟨v, hv⟩ := firstOn_isSome (hmet b hb)
    have huv : u ≠ v := h_fvd V D W hW k hk q hq a (hY ha) b (hY hb) hab u hu v hv
    rcases precedes_or_precedes (firstOn_eq_some hu).1 (firstOn_eq_some hv).1 huv with h | h
    · exact Or.inl (sees_iff.2 ⟨u, v, hu, hv, h⟩)
    · exact Or.inr (sees_iff.2 ⟨v, u, hv, hu, h⟩)

theorem sec_chains_def.windows_increase : Paper.Statements.sec_chains_def.windows_increase := by
  intro V _ D W w₀ hW hw₀ l hl
  have h2 : l.IsChain (fun s s' : WebState V => s.c.k < s'.c.k) :=
    hl.2.imp (fun _ _ h => h.1)
  exact List.isChain_iff_pairwise.1 h2

theorem sec_chains_def.chain_subset : Paper.Statements.sec_chains_def.chain_subset := by
  intro V _ D W w₀ hW hw₀ k q Y Y' hc hY'
  obtain ⟨hk, hq, hYA, hmeet, hseen⟩ := hc
  exact ⟨hk, hq, hY'.trans hYA, fun a ha => hmeet a (hY' ha),
    fun a ha b hb h => hseen a (hY' ha) b (hY' hb) h⟩


/-- The elements of rank less than `x ≤ |Y|` in a finite strict linear order `Y` are `x` in number
(used for `|Low(c,x)| = x` in `def_chain.low_wd`). -/
private theorem card_filter_rk_lt {α : Type} {r : α → α → Prop} [DecidableRel r] {Y : Finset α}
    (hirr : ∀ a ∈ Y, ¬ r a a)
    (htr : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, r a b → r b c → r a c)
    (htot : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → r a b ∨ r b a) {x : ℕ} (hx : x ≤ Y.card) :
    (Y.filter (fun a => rk r Y a < x)).card = x := by
  have hinj : Set.InjOn (rk r Y) (Y.filter (fun a => rk r Y a < x) : Finset α) :=
    (rk_injOn hirr htr htot).mono (by intro a ha; exact (Finset.mem_filter.1 ha).1)
  have himg : (Y.filter (fun a => rk r Y a < x)).image (rk r Y) =
      (Y.image (rk r Y)).filter (fun n => n < x) := by
    ext n; simp only [Finset.mem_image, Finset.mem_filter]; constructor
    · rintro ⟨a, ⟨ha, h⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, h⟩
    · rintro ⟨⟨a, ha, rfl⟩, h⟩; exact ⟨a, ⟨ha, h⟩, rfl⟩
  rw [← Finset.card_image_of_injOn hinj, himg, image_rk hirr htr htot]
  have : (Finset.range Y.card).filter (fun n => n < x) = Finset.range x := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

theorem def_chain.low_wd (h_lo : Paper.Statements.sec_chains.line_order) :
    Paper.Statements.def_chain.low_wd := by
  intro V _ D W w₀ hW hw₀ c hc x hx
  obtain ⟨hirr, htr, htot⟩ := h_lo V D W hW c.k hc.1 c.q hc.2.1 c.Y hc.2.2.1 hc.2.2.2.1
  refine ⟨Finset.filter_subset _ _, card_filter_rk_lt hirr htr htot hx, fun a ha b hb => ?_⟩
  obtain ⟨haY, hax⟩ := mem_low.1 ha
  obtain ⟨hbY, hbx⟩ := mem_up.1 hb
  exact rel_of_rk_lt hirr htr htot haY hbY (show c.rank a < c.rank b by omega)

theorem lem_prune.step_subset : Paper.Statements.lem_prune.step_subset := by
  intro V _ D W w₀ hW hw₀ k hk Ycal hY q hq
  refine ⟨Finset.filter_subset _ _, fun a ha => ?_⟩
  exact (Finset.mem_filter.1 (Finset.filter_subset _ _ ha)).2

theorem lem_prune.step_not_rare : Paper.Statements.lem_prune.step_not_rare := by
  intro V _ D W w₀ hW hw₀ k hk Ycal hY q hq a ha b hb hab
  have hrare : (a, b) ∉ W.rarePairs w₀ k Ycal := by
    intro h
    exact (Finset.mem_filter.1 ha).2 ⟨(a, b), h, rfl, hab⟩
  refine ⟨hrare, ?_⟩
  have haY : a ∈ Ycal := (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).1
  have hbY : b ∈ Ycal := (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).1
  by_contra hlt
  exact hrare (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨haY, hbY⟩, by simpa using hlt⟩)

theorem lem_prune.step_chain (h_sub : Paper.Statements.lem_prune.step_subset)
    (h_nr : Paper.Statements.lem_prune.step_not_rare) : Paper.Statements.lem_prune.step_chain := by
  intro V _ D W w₀ hW hw₀ k hk Ycal hY q hq
  obtain ⟨hs, hm⟩ := h_sub V D W w₀ hW hw₀ k hk Ycal hY q hq
  refine ⟨hk, hq, fun a ha => hY (Finset.mem_filter.1 (hs ha)).1, hm, ?_⟩
  intro a ha b hb hab
  exact (h_nr V D W w₀ hW hw₀ k hk Ycal hY q hq a ha b hb hab).2

theorem lem_prune.step_injection : Paper.Statements.lem_prune.step_injection := by
  intro V _ D W w₀ hW hw₀ k hk Ycal hY q hq
  have h1 : ∀ a ∈ metLines Ycal q \ W.pruned w₀ k Ycal q,
      ∃ π ∈ W.rarePairs w₀ k Ycal, π.1 = a ∧ Sees q π.1 π.2 := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.1 ha
    by_contra h
    exact ha2 (Finset.mem_filter.2 ⟨ha1, h⟩)
  refine ⟨h1, ?_⟩
  calc (metLines Ycal q \ W.pruned w₀ k Ycal q).card
      ≤ (((W.rarePairs w₀ k Ycal).filter (fun π => Sees q π.1 π.2)).image Prod.fst).card := by
        apply Finset.card_le_card
        intro a ha
        obtain ⟨π, hπ, h1, h2⟩ := h1 a ha
        exact Finset.mem_image.2 ⟨π, Finset.mem_filter.2 ⟨hπ, h2⟩, h1⟩
    _ ≤ _ := Finset.card_image_le

theorem lem_prune.step_sum (h_inj : Paper.Statements.lem_prune.step_injection) :
    Paper.Statements.lem_prune.step_sum := by
  intro V _ D W w₀ hW hw₀ k hk Ycal hY
  have hcount : ((W.rarePairs w₀ k Ycal ×ˢ W.Q k).filter (fun t => Sees t.2 t.1.1 t.1.2)).card =
      ∑ q ∈ W.Q k, ((W.rarePairs w₀ k Ycal).filter (fun π => Sees q π.1 π.2)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.card_filter]
  rw [hcount]
  exact Finset.sum_le_sum fun q hq => (h_inj V D W w₀ hW hw₀ k hk Ycal hY q hq).2

theorem lem_prune.step_count : Paper.Statements.lem_prune.step_count := by
  intro V _ D W w₀ hW hw₀ k hk Ycal hY
  have h1 : (W.rarePairs w₀ k Ycal).card ≤ Ycal.card ^ 2 := by
    calc (W.rarePairs w₀ k Ycal).card ≤ (Ycal ×ˢ Ycal).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = Ycal.card ^ 2 := by rw [Finset.card_product, sq]
  have h2 : ∀ π ∈ W.rarePairs w₀ k Ycal, W.seenBy k π.1 π.2 ≤ w₀ - 1 := by
    intro π hπ
    have := (Finset.mem_filter.1 hπ).2
    omega
  refine ⟨h1, h2, ?_⟩
  have hcount : ((W.rarePairs w₀ k Ycal ×ˢ W.Q k).filter (fun t => Sees t.2 t.1.1 t.1.2)).card =
      ∑ π ∈ W.rarePairs w₀ k Ycal, W.seenBy k π.1 π.2 := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun π _ => ?_
    unfold WindowedWeb.seenBy
    rw [Finset.card_filter]
  rw [hcount]
  calc ∑ π ∈ W.rarePairs w₀ k Ycal, W.seenBy k π.1 π.2
      ≤ ∑ π ∈ W.rarePairs w₀ k Ycal, (w₀ - 1) := Finset.sum_le_sum h2
    _ = (W.rarePairs w₀ k Ycal).card * (w₀ - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Ycal.card ^ 2 * (w₀ - 1) := Nat.mul_le_mul_right _ h1
    _ = (w₀ - 1) * Ycal.card ^ 2 := Nat.mul_comm _ _

theorem lem_prune (h_chain : Paper.Statements.lem_prune.step_chain)
    (h_sum : Paper.Statements.lem_prune.step_sum) (h_count : Paper.Statements.lem_prune.step_count) :
    Paper.Statements.lem_prune := by
  intro V _ D W w₀ hW hw₀ k hk Ycal hY
  exact ⟨fun q hq => h_chain V D W w₀ hW hw₀ k hk Ycal hY q hq,
    (h_sum V D W w₀ hW hw₀ k hk Ycal hY).trans (h_count V D W w₀ hW hw₀ k hk Ycal hY).2.2⟩

theorem lem_levels.step_H_no_loops : Paper.Statements.lem_levels.step_H_no_loops := by
  intro V _ D W w₀ hW hw₀
  have h1 : ∀ s s' : WebState V, WebState.Legal w₀ s s' → s.c.k < s'.c.k ∧ s ≠ s' := by
    intro s s' h
    exact ⟨h.1, fun hss => by subst hss; exact lt_irrefl _ h.1⟩
  refine ⟨h1, fun C => ?_⟩
  show ((statesOf C) ×ˢ (statesOf C)).filter (fun e => WebState.Legal w₀ e.1 e.2 ∧ e.1 ≠ e.2) = _
  exact Finset.filter_congr fun e _ => ⟨fun h => h.1, fun h => ⟨h, (h1 _ _ h).2⟩⟩

theorem lem_levels.step_no_long_path : Paper.Statements.lem_levels.step_no_long_path := by
  intro V _ D W w₀ L hW hw₀ hL C hC P hP hlen
  have hmem : ∀ st ∈ P, st.c ∈ C ∧ st.x ≤ st.c.Y.card := fun st hst =>
    mem_statesDigraph_verts.1 (IsPath.mem_verts hP hst)
  refine ⟨⟨fun st hst => ⟨hC _ (hmem st hst).1, (hmem st hst).2⟩, ?_⟩, fun st hst => (hmem st hst).1⟩
  exact (IsWalk.isChain hP.1).imp fun a b h => (mem_statesDigraph_arcs.1 h).2.1

theorem lem_levels.step_grv (h_grv : Paper.Statements.prop_grv)
    (h_nlp : Paper.Statements.lem_levels.step_no_long_path)
    (h_nl : Paper.Statements.lem_levels.step_H_no_loops) : Paper.Statements.lem_levels.step_grv := by
  intro V _ D W w₀ L hW hw₀ hL C hC hno
  have hnp : ¬ ∃ Q, IsPath (statesDigraph w₀ C) Q ∧ Q.length = L + 1 := by
    rintro ⟨Q, hQ, hlen⟩
    exact hno ⟨Q, hlen, h_nlp V D W w₀ L hW hw₀ hL C hC Q hQ hlen⟩
  obtain ⟨lam, hlam1, hlam2⟩ := h_grv (WebState V) (statesDigraph w₀ C) L (by omega) hnp
  refine ⟨lam, hlam1, fun s hs s' hs' hleg => ?_⟩
  have harc : (s, s') ∈ (statesDigraph w₀ C).arcs := by
    rw [(h_nl V D W w₀ hW hw₀).2 C]
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs, hs'⟩, hleg⟩
  exact hlam2 _ harc


theorem lem_levels.level_wd (h_lo : Paper.Statements.sec_chains.line_order) :
    Paper.Statements.lem_levels.level_wd := by
  intro V _ D W w₀ hW hw₀ c hc a ha
  obtain ⟨hirr, htr, htot⟩ := h_lo V D W hW c.k hc.1 c.q hc.2.1 c.Y hc.2.2.1 hc.2.2.2.1
  refine ⟨rk_lt_card hirr ha, mem_up.2 ⟨ha, le_rfl⟩, fun b hb hba => ?_⟩
  obtain ⟨hbY, hle⟩ := mem_up.1 hb
  have hne : c.rank a ≠ c.rank b := fun h => hba (rk_injOn hirr htr htot ha hbY h).symm
  exact rel_of_rk_lt hirr htr htot ha hbY (lt_of_le_of_ne hle hne)

theorem lem_levels.step_claim_up (h_lo : Paper.Statements.sec_chains.line_order) :
    Paper.Statements.lem_levels.step_claim_up := by
  intro V _ D W w₀ hW hw₀ c hc Ystar hYs a ha hfirst b hb
  obtain ⟨hirr, htr, htot⟩ := h_lo V D W hW c.k hc.1 c.q hc.2.1 c.Y hc.2.2.1 hc.2.2.2.1
  refine mem_up.2 ⟨hYs hb, ?_⟩
  by_cases hba : b = a
  · rw [hba]
  · exact (rk_lt_rk hirr htr (hYs ha) (hYs hb) (hfirst b hb hba)).le

theorem lem_levels.step_claim_low (h_lo : Paper.Statements.sec_chains.line_order) :
    Paper.Statements.lem_levels.step_claim_low := by
  intro V _ D W w₀ hW hw₀ c hc Ystar hYs b hb hlast a ha
  obtain ⟨hirr, htr, htot⟩ := h_lo V D W hW c.k hc.1 c.q hc.2.1 c.Y hc.2.2.1 hc.2.2.2.1
  obtain ⟨hab, ha'⟩ := Finset.mem_erase.1 ha
  exact mem_low.2 ⟨hYs ha', rk_lt_rk hirr htr (hYs ha') (hYs hb) (hlast a ha' hab)⟩

theorem lem_levels.step_claim_legal (h_up : Paper.Statements.lem_levels.step_claim_up)
    (h_low : Paper.Statements.lem_levels.step_claim_low) :
    Paper.Statements.lem_levels.step_claim_legal := by
  intro V _ D W w₀ hW hw₀ c c' hc hc' hk Ystar hYs hcard a ha hfirst b hb hlast
  have h1 := h_up V D W w₀ hW hw₀ c hc Ystar (fun x hx => (Finset.mem_inter.1 (hYs hx)).1) a ha hfirst
  have h2 := h_low V D W w₀ hW hw₀ c' hc' Ystar (fun x hx => (Finset.mem_inter.1 (hYs hx)).2) b hb hlast
  refine ⟨hk, ?_⟩
  have hsub : Ystar.erase b ⊆ (⟨c, c.rank a⟩ : WebState V).up ∩ (⟨c', c'.rank b⟩ : WebState V).low :=
    fun x hx => Finset.mem_inter.2 ⟨h1 (Finset.mem_of_mem_erase hx), h2 hx⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hb, hcard] at this
  simpa using this

theorem lem_levels.step_claim (h_legal : Paper.Statements.lem_levels.step_claim_legal)
    (h_wd : Paper.Statements.lem_levels.level_wd) (h_lo : Paper.Statements.sec_chains.line_order) :
    Paper.Statements.lem_levels.step_claim := by
  intro V _ D W w₀ L hW hw₀ hL C hC lam hcol c hcC c' hc'C hk j hj
  by_contra hgt'
  have hgt : w₀ + 1 ≤ ((c.Y ∩ c'.Y).filter (fun a => level lam c a = j ∧ level lam c' a = j)).card :=
    not_le.1 hgt'
  set F := (c.Y ∩ c'.Y).filter (fun a => level lam c a = j ∧ level lam c' a = j) with hF
  obtain ⟨Ystar, hYsF, hYcard⟩ := Finset.exists_subset_card_eq (s := F) (n := w₀ + 1) hgt
  have hYs : Ystar ⊆ c.Y ∩ c'.Y := hYsF.trans (Finset.filter_subset _ _)
  have hne : Ystar.Nonempty := Finset.card_pos.1 (by omega)
  have hc := hC c hcC
  have hc' := hC c' hc'C
  obtain ⟨hirr, htr, htot⟩ := h_lo V D W hW c.k hc.1 c.q hc.2.1 c.Y hc.2.2.1 hc.2.2.2.1
  obtain ⟨hirr', htr', htot'⟩ := h_lo V D W hW c'.k hc'.1 c'.q hc'.2.1 c'.Y hc'.2.2.1 hc'.2.2.2.1
  obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image Ystar c.rank hne
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image Ystar c'.rank hne
  have hfirst : ∀ x ∈ Ystar, x ≠ a → Sees c.q a x := by
    intro x hx hxa
    have hxY := (Finset.mem_inter.1 (hYs hx)).1
    have haY := (Finset.mem_inter.1 (hYs ha)).1
    have hne' : c.rank a ≠ c.rank x := fun h => hxa (rk_injOn hirr htr htot haY hxY h).symm
    exact rel_of_rk_lt hirr htr htot haY hxY (lt_of_le_of_ne (hamin x hx) hne')
  have hlast : ∀ x ∈ Ystar, x ≠ b → Sees c'.q x b := by
    intro x hx hxb
    have hxY := (Finset.mem_inter.1 (hYs hx)).2
    have hbY := (Finset.mem_inter.1 (hYs hb)).2
    have hne' : c'.rank x ≠ c'.rank b := fun h => hxb (rk_injOn hirr' htr' htot' hxY hbY h)
    exact rel_of_rk_lt hirr' htr' htot' hxY hbY (lt_of_le_of_ne (hbmax x hx) hne')
  have hleg := h_legal V D W w₀ hW hw₀ c c' hc hc' hk Ystar hYs hYcard a ha hfirst b hb hlast
  have hv1 : (⟨c, c.rank a⟩ : WebState V) ∈ (statesDigraph w₀ C).verts :=
    mem_statesDigraph_verts.2 ⟨hcC, (h_wd V D W w₀ hW hw₀ c hc a (Finset.mem_inter.1 (hYs ha)).1).1.le⟩
  have hv2 : (⟨c', c'.rank b⟩ : WebState V) ∈ (statesDigraph w₀ C).verts :=
    mem_statesDigraph_verts.2 ⟨hc'C, (h_wd V D W w₀ hW hw₀ c' hc' b (Finset.mem_inter.1 (hYs hb)).2).1.le⟩
  have hla : level lam c a = j := ((Finset.mem_filter.1 (hYsF ha)).2).1
  have hlb : level lam c' b = j := ((Finset.mem_filter.1 (hYsF hb)).2).2
  exact hcol.2 _ hv1 _ hv2 hleg (hla.trans hlb.symm)


theorem lem_levels.step_pair_count : Paper.Statements.lem_levels.step_pair_count := by
  intro V _ D W w₀ L hW hw₀ hL C Ycal y' hin lam hcol
  set T := (C ×ˢ C ×ˢ Ycal).filter (fun t => t.1.k < t.2.1.k ∧ t.2.2 ∈ t.1.Y ∧ t.2.2 ∈ t.2.1.Y ∧
    level lam t.1 t.2.2 = level lam t.2.1 t.2.2) with hT
  have hmaps : Set.MapsTo (fun t : WebChain V × WebChain V × List V => (t.2.2, level lam t.1 t.2.2))
      (T : Set _) ((Ycal ×ˢ Finset.Icc 1 L : Finset _) : Set _) := by
    intro t ht
    have ht' := Finset.mem_filter.1 ht
    simp only [Finset.mem_product] at ht'
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
    exact ⟨ht'.1.2.2, level_mem_Icc hcol ht'.1.1 _⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun j hj => ?_
  set S := C.filter (fun c => a ∈ c.Y ∧ level lam c a = j) with hS
  have hinj : Set.InjOn (fun c : WebChain V => c.k) (S : Set (WebChain V)) := by
    intro c hc c' hc' h
    have hc1 := Finset.mem_filter.1 hc
    have hc2 := Finset.mem_filter.1 hc'
    exact hin.2.2.2.2 c hc1.1 c' hc2.1 h a hc1.2.1 hc2.2.1
  unfold nLev
  rw [← hS, ← card_pairs_lt_eq_choose S (fun c => c.k) hinj]
  have hfib : T.filter (fun t => (t.2.2, level lam t.1 t.2.2) = (a, j)) =
      ((S ×ˢ S).filter (fun p => p.1.k < p.2.k)).image (fun p => (p.1, p.2, a)) := by
    ext ⟨c, c', b⟩
    simp only [hT, hS, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq,
      Prod.exists]
    constructor
    · rintro ⟨⟨⟨hc, hc', hb⟩, hk, hbc, hbc', hlev⟩, rfl, hj'⟩
      exact ⟨c, c', ⟨⟨⟨hc, hbc, hj'⟩, hc', hbc', hlev ▸ hj'⟩, hk⟩, rfl, rfl, rfl⟩
    · rintro ⟨d, d', ⟨⟨⟨hd, hbd, hjd⟩, hd', hbd', hjd'⟩, hk⟩, rfl, rfl, rfl⟩
      exact ⟨⟨⟨hd, hd', ha⟩, hk, hbd, hbd', hjd.trans hjd'.symm⟩, rfl, hjd⟩
  rw [hfib, Finset.card_image_of_injective]
  intro p q h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 h.2.1

theorem lem_levels.step_sum_bound (h_pc : Paper.Statements.lem_levels.step_pair_count)
    (h_claim : Paper.Statements.lem_levels.step_claim) : Paper.Statements.lem_levels.step_sum_bound := by
  intro V _ D W w₀ L hW hw₀ hL C Ycal y' hin lam hcol
  rw [h_pc V D W w₀ L hW hw₀ hL C Ycal y' hin lam hcol]
  set P := (C ×ˢ C).filter (fun p => p.1.k < p.2.k) with hP
  set T := (C ×ˢ C ×ˢ Ycal).filter (fun t => t.1.k < t.2.1.k ∧ t.2.2 ∈ t.1.Y ∧ t.2.2 ∈ t.2.1.Y ∧
    level lam t.1 t.2.2 = level lam t.2.1 t.2.2) with hT
  let G : WebChain V × WebChain V → Finset (WebChain V × WebChain V × List V) := fun p =>
    (Finset.Icc 1 L).biUnion (fun j => ((p.1.Y ∩ p.2.Y).filter
      (fun a => level lam p.1 a = j ∧ level lam p.2 a = j)).image (fun a => (p.1, p.2, a)))
  have hsub : T ⊆ P.biUnion G := by
    rintro ⟨c, c', a⟩ ht
    simp only [hT, Finset.mem_filter, Finset.mem_product] at ht
    obtain ⟨⟨hc, hc', ha⟩, hk, hac, hac', hlev⟩ := ht
    refine Finset.mem_biUnion.2 ⟨(c, c'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hc, hc'⟩, hk⟩, ?_⟩
    refine Finset.mem_biUnion.2 ⟨level lam c a, level_mem_Icc hcol hc a, ?_⟩
    exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨hac, hac'⟩, rfl, hlev.symm⟩, rfl⟩
  have hG : ∀ p ∈ P, (G p).card ≤ w₀ * L := by
    intro p hp
    obtain ⟨hp1, hk⟩ := Finset.mem_filter.1 hp
    obtain ⟨hc, hc'⟩ := Finset.mem_product.1 hp1
    calc (G p).card ≤ ∑ j ∈ Finset.Icc 1 L, (((p.1.Y ∩ p.2.Y).filter
          (fun a => level lam p.1 a = j ∧ level lam p.2 a = j)).image (fun a => (p.1, p.2, a))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.Icc 1 L, w₀ := by
          refine Finset.sum_le_sum fun j hj => Finset.card_image_le.trans ?_
          exact h_claim V D W w₀ L hW hw₀ hL C hin.1 lam hcol p.1 hc p.2 hc' hk j hj
      _ = w₀ * L := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp [Nat.mul_comm]
  calc T.card ≤ (P.biUnion G).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ P, (G p).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ P, w₀ * L := Finset.sum_le_sum hG
    _ = P.card * (w₀ * L) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ C.card.choose 2 * (w₀ * L) := Nat.mul_le_mul_right _ (card_pairs_lt_le_choose C (fun c => c.k))
    _ = w₀ * L * C.card.choose 2 := Nat.mul_comm _ _

theorem lem_levels.step_sum_s : Paper.Statements.lem_levels.step_sum_s := by
  intro V _ D W w₀ L hW hw₀ hL C Ycal y' hin lam hcol
  have h1 : ∀ a ∈ Ycal, ∑ j ∈ Finset.Icc 1 L, nLev C lam a j = (C.filter (fun c => a ∈ c.Y)).card := by
    intro a ha
    have hmaps : Set.MapsTo (fun c => level lam c a) ((C.filter (fun c => a ∈ c.Y) : Finset _) : Set _)
        ((Finset.Icc 1 L : Finset ℕ) : Set ℕ) := fun c hc =>
      level_mem_Icc hcol (Finset.mem_filter.1 hc).1 a
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold nLev
    rw [Finset.filter_filter]
  rw [Finset.sum_congr rfl h1]
  have h2 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (a : List V) (c : WebChain V) => a ∈ c.Y) (s := Ycal) (t := C)
  unfold Finset.bipartiteAbove Finset.bipartiteBelow at h2
  rw [h2]
  unfold chainSizeSum
  refine Finset.sum_congr rfl fun c hc => ?_
  congr 1
  ext a
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  exact fun ha => hin.2.2.2.1 c hc ha

theorem lem_levels.step_s_pos : Paper.Statements.lem_levels.step_s_pos := by
  intro V _ D W w₀ L hW hw₀ hL C Ycal y' hin hlt
  have hy0 : (0 : ℝ) ≤ y' := le_trans (Nat.cast_nonneg _) hin.2.2.1
  have hs : 0 < chainSizeSum C := by
    by_contra h0
    have h0' : chainSizeSum C = 0 := by omega
    rw [h0'] at hlt
    have : (0 : ℝ) ≤ 2 * (w₀ : ℝ) * (L : ℝ) ^ 2 * y' * (C.card : ℝ) ^ 2 := by positivity
    simp at hlt; linarith
  obtain ⟨c, hc, hcY⟩ : ∃ c ∈ C, 0 < c.Y.card := by
    by_contra h
    push Not at h
    have : chainSizeSum C = 0 := Finset.sum_eq_zero fun c hc => by have := h c hc; omega
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.1 hcY
  have hY1 : 1 ≤ Ycal.card := Finset.card_pos.2 ⟨a, hin.2.2.2.1 c hc ha⟩
  refine ⟨hs, hY1, le_trans ?_ hin.2.2.1⟩
  exact_mod_cast hY1

theorem lem_levels.step_contradiction : Paper.Statements.lem_levels.step_contradiction := by
  intro w₀ L y' M s hL hy h hlt
  have hpos : 0 < 4 * L * y' := by positivity
  rw [div_le_iff₀ hpos] at h
  nlinarith


theorem lem_levels.step_chain_ineq (h_sb : Paper.Statements.lem_levels.step_sum_bound)
    (h_ss : Paper.Statements.lem_levels.step_sum_s)
    (h_cs : Paper.Statements.sec_prelim_textbook.cauchy_schwarz) :
    Paper.Statements.lem_levels.step_chain_ineq := by
  intro V _ D W w₀ L hW hw₀ hL C Ycal y' M s hin hM hs h2L hy1 lam hcol
  have hsb := h_sb V D W w₀ L hW hw₀ hL C Ycal y' hin lam hcol
  have hss := h_ss V D W w₀ L hW hw₀ hL C Ycal y' hin lam hcol
  rw [hM] at hsb
  rw [hs] at hss
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hYy : (Ycal.card : ℝ) ≤ y' := hin.2.2.1
  have hcard : ((Ycal ×ˢ Finset.Icc 1 L).card : ℝ) = Ycal.card * L := by
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]; push_cast; ring
  have hsR : (∑ a ∈ Ycal, ∑ j ∈ Finset.Icc 1 L, (nLev C lam a j : ℝ)) = s := by exact_mod_cast hss
  set Q := ∑ a ∈ Ycal, ∑ j ∈ Finset.Icc 1 L, (nLev C lam a j : ℝ) ^ 2 with hQ
  have e1 : ∀ a j, ((nLev C lam a j).choose 2 : ℝ) =
      (1 / 2) * (nLev C lam a j : ℝ) ^ 2 - (nLev C lam a j : ℝ) / 2 := by
    intro a j; rw [Nat.cast_choose_two]; ring
  have h3 : (∑ a ∈ Ycal, ∑ j ∈ Finset.Icc 1 L, ((nLev C lam a j).choose 2 : ℝ)) =
      (1 / 2) * Q - (s : ℝ) / 2 := by
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun j _ => e1 a j))]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    rw [hsR]
  refine ⟨by rw [hcard]; nlinarith, ?_, h3, ?_, ?_⟩
  · have hcast : (∑ a ∈ Ycal, ∑ j ∈ Finset.Icc 1 L, ((nLev C lam a j).choose 2 : ℝ)) ≤
        (w₀ : ℝ) * L * (M.choose 2 : ℝ) := by exact_mod_cast hsb
    have hM2 : (M.choose 2 : ℝ) ≤ (M : ℝ) ^ 2 / 2 := by
      rw [Nat.cast_choose_two]; nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    have hwL : (0 : ℝ) ≤ (w₀ : ℝ) * L := by positivity
    calc _ ≤ (w₀ : ℝ) * L * (M.choose 2 : ℝ) := hcast
      _ ≤ (w₀ : ℝ) * L * ((M : ℝ) ^ 2 / 2) := mul_le_mul_of_nonneg_left hM2 hwL
      _ = (w₀ : ℝ) * L * (M : ℝ) ^ 2 / 2 := by ring
  · have hcs := h_cs (List V × ℕ) (Ycal ×ˢ Finset.Icc 1 L) (fun p => (nLev C lam p.1 p.2 : ℝ))
      (fun _ => 1)
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
    rw [Finset.sum_product, Finset.sum_product, hsR, ← hQ, hcard] at hcs
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hP : 0 < 2 * (L : ℝ) * y' := by positivity
    have : (s : ℝ) ^ 2 ≤ Q * (L * y') := by
      calc (s : ℝ) ^ 2 ≤ Q * (Ycal.card * L) := by simpa using hcs
        _ ≤ Q * (L * y') := mul_le_mul_of_nonneg_left (by nlinarith) hQ0
    have : (s : ℝ) ^ 2 / (2 * L * y') ≤ (1 / 2) * Q := by
      rw [div_le_iff₀ hP]; nlinarith
    linarith
  · have hy0 : (0 : ℝ) < y' := by linarith
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have key : (s : ℝ) ^ 2 / (2 * L * y') - (s : ℝ) / 2 - (s : ℝ) ^ 2 / (4 * L * y') =
        (s : ℝ) * ((s : ℝ) - 2 * L * y') / (4 * L * y') := by
      field_simp; ring
    have : 0 ≤ (s : ℝ) * ((s : ℝ) - 2 * L * y') / (4 * L * y') := by
      apply div_nonneg (mul_nonneg hs0 (by linarith)); positivity
    linarith

theorem lem_levels (h_grv : Paper.Statements.lem_levels.step_grv)
    (h_ci : Paper.Statements.lem_levels.step_chain_ineq)
    (h_sp : Paper.Statements.lem_levels.step_s_pos)
    (h_con : Paper.Statements.lem_levels.step_contradiction) : Paper.Statements.lem_levels := by
  intro V _ D W w₀ L hW hw₀ hL C Ycal y' M s hin hM hs h2L hlt
  by_contra hno
  obtain ⟨lam, hcol⟩ := h_grv V D W w₀ L hW hw₀ hL C hin.1 hno
  have hsp := h_sp V D W w₀ L hW hw₀ hL C Ycal y' hin (by rw [hM, hs]; exact hlt)
  obtain ⟨-, h2, h3, h4, h5⟩ :=
    h_ci V D W w₀ L hW hw₀ hL C Ycal y' M s hin hM hs h2L hsp.2.2 lam hcol
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  exact h_con w₀ L y' M s hLpos (by linarith [hsp.2.2]) (by linarith) hlt

theorem sec_chains_levels.kst_remark (h_claim : Paper.Statements.lem_levels.step_claim) :
    Paper.Statements.sec_chains_levels.kst_remark := by
  intro V _ D W w₀ L hW hw₀ hL C Ycal y' hin lam hcol c hc c' hc' hne
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · have hbound : ∀ j ∈ Finset.Icc 1 L, ((c.Y ∩ c'.Y).filter
        (fun a => level lam c a = j ∧ level lam c' a = j)).card ≤ w₀ := by
      intro j hj
      rcases lt_or_gt_of_ne hk with h | h
      · exact h_claim V D W w₀ L hW hw₀ hL C hin.1 lam hcol c hc c' hc' h j hj
      · have := h_claim V D W w₀ L hW hw₀ hL C hin.1 lam hcol c' hc' c hc h j hj
        have heq : (c'.Y ∩ c.Y).filter (fun a => level lam c' a = j ∧ level lam c a = j) =
            (c.Y ∩ c'.Y).filter (fun a => level lam c a = j ∧ level lam c' a = j) := by
          rw [Finset.inter_comm]
          exact Finset.filter_congr fun a _ => and_comm
        rwa [heq] at this
    have hsub : commonNbrs Ycal L lam c c' ⊆ (Finset.Icc 1 L).biUnion (fun j =>
        ((c.Y ∩ c'.Y).filter (fun a => level lam c a = j ∧ level lam c' a = j)).image
          (fun a => (a, j))) := by
      rintro ⟨a, j⟩ h
      simp only [commonNbrs, Finset.mem_filter, Finset.mem_product] at h
      obtain ⟨⟨-, hj⟩, h1, h2, h3, h4⟩ := h
      exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_image.2
        ⟨a, Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨h1, h2⟩, h3, h4⟩, rfl⟩⟩
    calc (commonNbrs Ycal L lam c c').card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.Icc 1 L, (((c.Y ∩ c'.Y).filter
            (fun a => level lam c a = j ∧ level lam c' a = j)).image (fun a => (a, j))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.Icc 1 L, w₀ :=
          Finset.sum_le_sum fun j hj => Finset.card_image_le.trans (hbound j hj)
      _ = w₀ * L := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp [Nat.mul_comm]
  · ext ⟨a, j⟩
    simp only [commonNbrs, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ h1 h2 _
    exact absurd (hin.2.2.2.2 c hc c' hc' hk a h1 h2) hne

end Paper.Proofs
