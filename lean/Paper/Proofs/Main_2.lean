import Paper.Statements.Main
import Paper.Statements.PrelimGrid
import Paper.Lib.Main

/-!
# Proofs of Section 14: packing and covering cycles (`def:nu-tau`, `prop:cycle-packing`, `cor:younger`)
-/

open Paper.Defs Paper.Lib Paper.Lib.Main Polynomial

namespace Paper.Proofs

theorem def_nu_tau.nu_well_defined : Paper.Statements.def_nu_tau.nu_well_defined := by
  intro V _ D
  have hne : {n | ∃ C, IsCyclePacking D C ∧ C.card = n}.Nonempty :=
    ⟨0, ∅, isCyclePacking_empty D, rfl⟩
  have hbdd : BddAbove {n | ∃ C, IsCyclePacking D C ∧ C.card = n} :=
    ⟨D.verts.card, by rintro n ⟨C, hC, rfl⟩; exact IsCyclePacking.card_le hC⟩
  exact ⟨Nat.sSup_mem hne hbdd, fun C hC => le_csSup hbdd ⟨C, hC, rfl⟩⟩

theorem def_nu_tau.nu_zero_iff_acyclic (hn : Paper.Statements.def_nu_tau.nu_well_defined) :
    Paper.Statements.def_nu_tau.nu_zero_iff_acyclic := by
  intro V _ D
  constructor
  · intro h0 c hc
    have := (hn V D).2 {c} (isCyclePacking_singleton hc)
    rw [Finset.card_singleton, h0] at this
    omega
  · intro hac
    obtain ⟨C, hC, hcard⟩ := (hn V D).1
    by_contra hne
    obtain ⟨c, hc⟩ : C.Nonempty := Finset.card_pos.1 (by omega)
    exact hac c (hC.1 c hc)

theorem sec_main_younger.tau_well_defined : Paper.Statements.sec_main_younger.tau_well_defined := by
  intro V _ D
  have hV : IsFeedbackVertexSet D D.verts := by
    refine ⟨subset_rfl, fun C hC => ?_⟩
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (IsCycle.ne_nil' hC)
    have := IsCycle.mem_verts' hC hx
    rw [Paper.Lib.Digraph.deleteVerts_verts, Finset.sdiff_self] at this
    exact Finset.notMem_empty _ this
  have hne : {n | ∃ X, IsFeedbackVertexSet D X ∧ X.card = n}.Nonempty := ⟨_, _, hV, rfl⟩
  exact ⟨hV, Nat.sInf_mem hne, fun X hX => Nat.sInf_le ⟨X, hX, rfl⟩⟩

/-- Line 9967: a feedback vertex set `X` meets every cycle `c` of `D`, since otherwise `c` would be a cycle
of the acyclic digraph `D - X`. -/
theorem sec_main_younger.nu_le_tau.step_meets :
    Paper.Statements.sec_main_younger.nu_le_tau.step_meets := by
  intro V _ D X C hX hC c hc
  by_contra h
  push Not at h
  exact hX.2 c (isCycle_deleteVerts_iff.2 ⟨hC.1 c hc, fun v hv hvX => h v hvX hv⟩)

/-- Line 9967: a minimum feedback vertex set contains a vertex of each of `ν(D)` pairwise disjoint cycles
(`step_meets`), and these vertices are distinct. -/
theorem sec_main_younger.nu_le_tau (hn : Paper.Statements.def_nu_tau.nu_well_defined)
    (ht : Paper.Statements.sec_main_younger.tau_well_defined)
    (hm : Paper.Statements.sec_main_younger.nu_le_tau.step_meets) :
    Paper.Statements.sec_main_younger.nu_le_tau := by
  intro V _ D
  obtain ⟨C, hC, hcard⟩ := (hn V D).1
  obtain ⟨-, ⟨X, hX, hXc⟩, -⟩ := ht V D
  rw [← hcard, ← hXc]
  have hmeet : ∀ c ∈ C, ∃ x ∈ X, x ∈ c := hm V D X C hX hC
  have hdisj : (C : Set (List V)).PairwiseDisjoint (fun c => c.toFinset ∩ X) := by
    intro c hc c' hc' hne
    exact Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left (hC.2 hc hc' hne))
  have h1 := Finset.card_biUnion hdisj
  have h2 : ∑ c ∈ C, (1 : ℕ) ≤ ∑ c ∈ C, (c.toFinset ∩ X).card := by
    apply Finset.sum_le_sum
    intro c hc
    obtain ⟨x, hx, hxc⟩ := hmeet c hc
    exact Finset.card_pos.2 ⟨x, Finset.mem_inter.2 ⟨List.mem_toFinset.2 hxc, hx⟩⟩
  have h3 : C.biUnion (fun c => c.toFinset ∩ X) ⊆ X := by
    intro v hv
    obtain ⟨c, -, hv⟩ := Finset.mem_biUnion.1 hv
    exact (Finset.mem_inter.1 hv).2
  have h4 := Finset.card_le_card h3
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
  omega

theorem prop_cycle_packing.step_empty : Paper.Statements.prop_cycle_packing.step_empty := by
  intro V _ D hD
  have hnocyc : ∀ c, ¬ IsCycle D c := by
    intro c hc
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (IsCycle.ne_nil' hc)
    have := IsCycle.mem_verts' hc hx
    rw [hD] at this
    exact Finset.notMem_empty _ this
  refine ⟨?_, ?_, ?_⟩
  · refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, ⟨Finset.empty_subset _, fun c hc => ?_⟩, rfl⟩)
    exact hnocyc c (IsCycle.mono (Paper.Lib.deleteVerts_isSubgraph D ∅) hc)
  · refine Nat.eq_zero_of_le_zero (csSup_le ⟨0, ∅, isCyclePacking_empty D, rfl⟩ ?_)
    rintro n ⟨C, hC, rfl⟩
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    exact hnocyc c (hC.1 c hc)
  · rw [dtw_of_empty hD]; norm_num

/-- Lines 9989-9990: (1) an arboreal decomposition of width `dtw(D)` exists ("see `def:dtw`": the first
part of `def_dtw.wd`); (2) `|Γ_y| ≤ w + 1` by the definition of the width. -/
theorem prop_cycle_packing.step_gamma (hdtw : Paper.Statements.def_dtw.wd) :
    Paper.Statements.prop_cycle_packing.step_gamma := by
  intro V _ D
  refine ⟨fun hD => (hdtw V D hD).1, fun Y Θ Ω hd y hy => ?_⟩
  · unfold decompWidth nodeBag incidentGuards
    have := Finset.le_sup (f := fun y => (Ω y ∪ (Y.arcs.filter (fun e => e.1 = y ∨ e.2 = y)).biUnion Θ).card) hy
    omega

theorem prop_cycle_packing.step_whole : Paper.Statements.prop_cycle_packing.step_whole :=
  fun _ _ D => Paper.Lib.Digraph.induce_verts_self D

theorem prop_cycle_packing.step_acyclic : Paper.Statements.prop_cycle_packing.step_acyclic := by
  intro V _ D h
  refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, ⟨Finset.empty_subset _, ?_⟩, rfl⟩)
  rw [Paper.Lib.Digraph.deleteVerts_empty]; exact h

theorem prop_cycle_packing.step_root : Paper.Statements.prop_cycle_packing.step_root := by
  classical
  intro V _ D Y Θ Ω r hd hr
  unfold reachBags
  ext v
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨z, hz, hv⟩
    exact (hd.2.2.1 z (Finset.mem_filter.1 hz).1).2 hv
  · intro hv
    obtain ⟨y, hy, hvy⟩ := hd.2.2.2.2.1 v hv
    exact ⟨y, Finset.mem_filter.2 ⟨hy, hr.2.2.2 y hy⟩, hvy⟩

/-- Line 9997: "`z` is farther from `r` than `y`", for an arc `yz` of the arborescence `Y` with root `r`.
A path `P` from `r` to `y` followed by `z` is a walk from `r` to `z` (`yz` is an arc). In an arborescence,
walks from the root are unique (the underlying multigraph is a tree: the in-tree characterization of
`IsArborescence`, `Paper.Lib.Main.isArborescence_iff_inArb`, and `Paper.Lib.Main.InArb.walk_unique`, both
derived from `def:dtw`'s definition of arborescences), so a shortest path `Q` from `r` to `z` is `P ++ [z]`;
hence `arcDist(r, y) ≤ |P| - 1 = |Q| - 2 < arcDist(r, z)`. The paper gives no argument for this fact, which
follows from the definition of arborescences; the proof uses no claim. -/
theorem prop_cycle_packing.step_farther : Paper.Statements.prop_cycle_packing.step_farther := by
  classical
  intro Y r y z hr hyz
  have hI := (Paper.Lib.Main.isArborescence_iff_inArb Y r).1 hr
  have hz : z ∈ Y.verts := (Y.arcs_sub _ hyz).2
  -- a shortest path `Q` from `r` to `z`
  have hne : {n | ∃ P, IsPath Y P ∧ StartsAt P r ∧ EndsAt P z ∧ P.length = n + 1}.Nonempty := by
    obtain ⟨Q, hQ, hs, he⟩ := hr.2.2.2 z hz
    exact ⟨Q.length - 1, Q, hQ, hs, he, by have := List.length_pos_iff.2 hQ.1.1; omega⟩
  obtain ⟨Q, hQ, hs, he, hlen⟩ := Nat.sInf_mem hne
  -- a path `P` from `r` to `y`, extended by the arc `yz`
  obtain ⟨P, hP, hPs, hPe⟩ := hr.2.2.2 y (Y.arcs_sub _ hyz).1
  have hW : IsWalk Y (P ++ [z]) := IsWalk.append hP.1 (isWalk_singleton hz) hPe rfl hyz
  have heq := Paper.Lib.Main.InArb.walk_unique hI _ Q (P ++ [z]) z le_rfl hQ.1 hs he hW
    (StartsAt.append hPs _) (EndsAt.append (W₂ := [z]) rfl _)
  have hl := congrArg List.length heq
  simp only [List.length_append, List.length_singleton] at hl
  have hP1 := List.length_pos_iff.2 hP.1.1
  have hPd : arcDist Y r y ≤ P.length - 1 :=
    Nat.sInf_le ⟨P, hP, hPs, hPe, by omega⟩
  have hzd : arcDist Y r z = sInf {n | ∃ P, IsPath Y P ∧ StartsAt P r ∧ EndsAt P z ∧
      P.length = n + 1} := rfl
  omega

/-- Lines 9994-9997: the root `r` is a vertex `y` with a cycle in `D[S ∩ V_y]` (`step_root`: `V_r = V(D)`,
and `D[S]` contains a cycle), so among these finitely many vertices we can choose `y` at maximum distance
from `r`; for an out-neighbour `z` of `y`, `z` is farther from `r` than `y` (`step_farther`), so by the
maximality `D[S ∩ V_z]` contains no cycle. This is the paper's argument; the root of `Y` is the vertex `r`
of the statement. -/
theorem prop_cycle_packing.step_choose_y (hroot : Paper.Statements.prop_cycle_packing.step_root)
    (hfar : Paper.Statements.prop_cycle_packing.step_farther) :
    Paper.Statements.prop_cycle_packing.step_choose_y := by
  classical
  intro V _ D Y Θ Ω S r hd hr hS hnac
  set good := Y.verts.filter (fun y => ∃ C₀, IsCycle (D.induce (S ∩ reachBags Y Ω y)) C₀) with hgood
  have hrgood : r ∈ good := by
    refine Finset.mem_filter.2 ⟨hr.2.2.1, ?_⟩
    rw [hroot V D Y Θ Ω r hd hr]
    unfold IsAcyclic at hnac
    push Not at hnac
    obtain ⟨C, hC⟩ := hnac
    obtain ⟨hC1, hCS⟩ := isCycle_induce_iff.1 hC
    exact ⟨C, isCycle_induce_iff.2 ⟨hC1, fun v hv =>
      Finset.mem_inter.2 ⟨hCS v hv, IsCycle.mem_verts' hC1 hv⟩⟩⟩
  -- `y` at maximum distance from `r` among the vertices with a cycle
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image good (fun y => arcDist Y r y) ⟨r, hrgood⟩
  refine ⟨y, (Finset.mem_filter.1 hy).1, (Finset.mem_filter.1 hy).2,
    fun y' hy' hc => hmax y' (Finset.mem_filter.2 ⟨hy', hc⟩), fun z hyz C hC => ?_⟩
  have hz : z ∈ Y.verts := (Y.arcs_sub _ hyz).2
  have hle := hmax z (Finset.mem_filter.2 ⟨hz, C, hC⟩)
  have hlt := hfar Y r y z hr hyz
  omega


/-- Lines 10000-10001: `V_y = Ω_y ∪ ⋃_{yz} V_z`. Tacit uses (Section 3.1): `y` reaches itself
(`sec_prelim_digraphs.reach_self`), and a vertex reachable from an out-neighbour of `y` is reachable from
`y` (`sec_prelim_digraphs.reach_iff_walk`, `sec_prelim_digraphs.concat_wd`). -/
theorem prop_cycle_packing.step_claim_decomp (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk) (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.prop_cycle_packing.step_claim_decomp := by
  classical
  intro V _ D Y Θ Ω y hd hy
  unfold reachBags
  ext x
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨z, ⟨hz, hyz⟩, hx⟩
    by_cases hzy : z = y
    · subst hzy; exact Or.inl hx
    · right
      obtain ⟨Q, hQ, hs, he⟩ := hyz
      rw [StartsAt.eq_cons hs] at hQ he
      cases hQt : Q.tail with
      | nil =>
        rw [hQt] at he
        exact absurd ((endsAt_singleton.1 he).symm) hzy
      | cons q R =>
        rw [hQt] at hQ he
        obtain ⟨harc, -, hQ'⟩ := isPath_cons_cons.1 hQ
        exact ⟨(y, q), ⟨harc, rfl⟩, z, ⟨hz, ⟨q :: R, hQ', rfl,
          (endsAt_cons_of_ne_nil (by simp)).1 he⟩⟩, hx⟩
  · rintro (hx | ⟨e, ⟨he, he1⟩, z, ⟨hz, hez⟩, hx⟩)
    · exact ⟨y, ⟨hy, Reachable.refl hrs hy⟩, hx⟩
    · refine ⟨z, ⟨hz, Reachable.arc_trans hrw hcw ?_ hez⟩, hx⟩
      rw [← he1]; exact he

/-- Lines 10002-10004: (1) `V_z` is `Θ_{yz}`-normal by `def:dtw` (the decomposition property of the arc
`yz`); (2) a cycle avoiding `Θ_{yz}` that meets `V_z` lies in `V_z` ("see `fig:normal`": the caption
claim `fig_normal.cycle_in_normal`, applied to the cycle as a cycle of `D - Θ`). -/
theorem prop_cycle_packing.step_claim_normal
    (hcin : Paper.Statements.fig_normal.cycle_in_normal) :
    Paper.Statements.prop_cycle_packing.step_claim_normal := by
  refine ⟨fun V _ D Y Θ Ω e hd he => hd.2.2.2.2.2 e he, ?_⟩
  intro V _ D Θ Ω C hN hC hΘ hΩ
  obtain ⟨x, hxC, hxΩ⟩ := Finset.not_disjoint_iff.1 hΩ
  have hC' : IsCycle (D.deleteVerts Θ) C :=
    isCycle_deleteVerts_iff.2 ⟨hC, fun u hu huΘ => Finset.disjoint_left.1 hΘ (List.mem_toFinset.2 hu) huΘ⟩
  intro v hv
  exact hcin V D Θ Ω hN C hC' ⟨x, List.mem_toFinset.1 hxC, hxΩ⟩ v (List.mem_toFinset.1 hv)

theorem prop_cycle_packing.step_claim (hdec : Paper.Statements.prop_cycle_packing.step_claim_decomp)
    (hnorm : Paper.Statements.prop_cycle_packing.step_claim_normal) :
    Paper.Statements.prop_cycle_packing.step_claim := by
  intro V _ D Y Θ Ω S y hd hS hy hacyc C hC
  rw [Finset.disjoint_left]
  intro x hxC hxV
  obtain ⟨hC1, hCΓ⟩ := isCycle_deleteVerts_iff.1 hC
  obtain ⟨hC2, hCS⟩ := isCycle_induce_iff.1 hC1
  rw [hdec V D Y Θ Ω y hd hy, Finset.mem_union] at hxV
  rcases hxV with hxΩ | hxz
  · exact hCΓ x (List.mem_toFinset.1 hxC) (Finset.mem_union_left _ hxΩ)
  · obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.1 hxz
    obtain ⟨heY, he1⟩ := Finset.mem_filter.1 he
    have hN := hnorm.1 V D Y Θ Ω e hd heY
    have hΘ : ∀ v ∈ C, v ∉ Θ e := by
      intro v hv hvΘ
      apply hCΓ v hv
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨heY, Or.inl he1⟩, hvΘ⟩)
    have hsub := hnorm.2 V D (Θ e) (reachBags Y Ω e.2) C hN hC2
      (Finset.disjoint_left.2 fun v hv hvΘ => hΘ v (List.mem_toFinset.1 hv) hvΘ)
      (Finset.not_disjoint_iff.2 ⟨x, hxC, hxe⟩)
    apply hacyc e.2 (by rw [← he1]; exact heY) C
    exact isCycle_induce_iff.2 ⟨hC2, fun v hv =>
      Finset.mem_inter.2 ⟨hCS v hv, hsub (List.mem_toFinset.2 hv)⟩⟩

theorem prop_cycle_packing.step_cycles_in_S' :
    Paper.Statements.prop_cycle_packing.step_cycles_in_S' := by
  intro V _ D S Γ Vy hdisj C hC
  have hd := hdisj C hC
  obtain ⟨hC1, hCΓ⟩ := isCycle_deleteVerts_iff.1 hC
  obtain ⟨hC2, hCS⟩ := isCycle_induce_iff.1 hC1
  refine isCycle_induce_iff.2 ⟨hC2, fun v hv => Finset.mem_sdiff.2 ⟨hCS v hv, fun hv' => ?_⟩⟩
  rcases Finset.mem_union.1 hv' with h | h
  · exact Finset.disjoint_left.1 hd (List.mem_toFinset.2 hv) h
  · exact hCΓ v hv h

theorem prop_cycle_packing.step_nu_drop (hn : Paper.Statements.def_nu_tau.nu_well_defined) :
    Paper.Statements.prop_cycle_packing.step_nu_drop := by
  intro V _ D S S' C₀ hSS' hC₀ hdisj
  obtain ⟨P, hP, hPc⟩ := (hn V (D.induce S')).1
  have hP' : IsCyclePacking (D.induce S) P := IsCyclePacking.mono (Paper.Lib.induce_mono D hSS') hP
  have hin : ∀ c ∈ P, ∀ v ∈ c, v ∈ S' := fun c hc => (isCycle_induce_iff.1 (hP.1 c hc)).2
  have hd : ∀ c ∈ P, Disjoint C₀.toFinset c.toFinset := by
    intro c hc
    rw [Finset.disjoint_left]
    intro v hv hvc
    exact Finset.disjoint_left.1 hdisj hv (hin c hc v (List.mem_toFinset.1 hvc))
  have hnot : C₀ ∉ P := by
    intro hC₀P
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (IsCycle.ne_nil' hC₀)
    exact Finset.disjoint_left.1 hdisj (List.mem_toFinset.2 hx) (hin C₀ hC₀P x hx)
  have := (hn V (D.induce S)).2 _ (IsCyclePacking.insert hP' hC₀ hd)
  rw [Finset.card_insert_of_notMem hnot, hPc] at this
  exact this

theorem prop_cycle_packing.step_IH (ht : Paper.Statements.sec_main_younger.tau_well_defined) :
    Paper.Statements.prop_cycle_packing.step_IH := by
  intro V _ D S S' w hw hτ hν
  obtain ⟨-, ⟨F, hF, hFc⟩, -⟩ := ht V (D.induce S')
  refine ⟨F, hF, ?_⟩
  rw [hFc]
  have hν' : ((nu (D.induce S') : ℕ) : ℤ) ≤ (nu (D.induce S) : ℤ) - 1 := by
    have : ((nu (D.induce S') + 1 : ℕ) : ℤ) ≤ (nu (D.induce S) : ℤ) := by exact_mod_cast hν
    push_cast at this
    omega
  exact hτ.trans (mul_le_mul_of_nonneg_left hν' hw)

theorem prop_cycle_packing.step_fvs : Paper.Statements.prop_cycle_packing.step_fvs := by
  intro V _ D S Γ Vy F w hS hΓ hcyc hF hFc
  refine ⟨⟨?_, fun C hC => ?_⟩, ?_⟩
  · intro v hv
    rw [Paper.Lib.Digraph.induce_verts, Finset.mem_inter]
    rcases Finset.mem_union.1 hv with h | h
    · exact ⟨hS (Finset.mem_inter.1 h).2, (Finset.mem_inter.1 h).2⟩
    · have := hF.1 h
      rw [Paper.Lib.Digraph.induce_verts, Finset.mem_inter] at this
      exact ⟨this.1, (Finset.mem_sdiff.1 this.2).1⟩
  · obtain ⟨hC1, hCX⟩ := isCycle_deleteVerts_iff.1 hC
    obtain ⟨hC2, hCS⟩ := isCycle_induce_iff.1 hC1
    have hCΓ : IsCycle ((D.induce S).deleteVerts Γ) C :=
      isCycle_deleteVerts_iff.2 ⟨hC1, fun v hv hvΓ =>
        hCX v hv (Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hvΓ, hCS v hv⟩))⟩
    exact hF.2 C (isCycle_deleteVerts_iff.2 ⟨hcyc C hCΓ, fun v hv hvF =>
      hCX v hv (Finset.mem_union_right _ hvF)⟩)
  · have h1 : (((Γ ∩ S) ∪ F).card : ℤ) ≤ (Γ ∩ S).card + F.card := by
      exact_mod_cast Finset.card_union_le _ _
    have h2 : ((Γ ∩ S).card : ℤ) ≤ Γ.card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    linarith

theorem prop_cycle_packing.step_induction (hac : Paper.Statements.prop_cycle_packing.step_acyclic)
    (hch : Paper.Statements.prop_cycle_packing.step_choose_y)
    (hcl : Paper.Statements.prop_cycle_packing.step_claim)
    (hcy : Paper.Statements.prop_cycle_packing.step_cycles_in_S')
    (hnd : Paper.Statements.prop_cycle_packing.step_nu_drop)
    (hih : Paper.Statements.prop_cycle_packing.step_IH)
    (hfvs : Paper.Statements.prop_cycle_packing.step_fvs)
    (hg : Paper.Statements.prop_cycle_packing.step_gamma) :
    Paper.Statements.prop_cycle_packing.step_induction := by
  intro V _ D Y Θ Ω hd
  have hw : 0 ≤ decompWidth Y Θ Ω + 1 := by
    have := neg_one_le_decompWidth Y Θ Ω; omega
  suffices h : ∀ n, ∀ S ⊆ D.verts, nu (D.induce S) = n →
      (tau (D.induce S) : ℤ) ≤ (decompWidth Y Θ Ω + 1) * (nu (D.induce S) : ℤ) from
    fun S hS => h _ S hS rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS hn
  by_cases hA : IsAcyclic (D.induce S)
  · rw [hac V _ hA, Nat.cast_zero]
    exact mul_nonneg hw (Nat.cast_nonneg _)
  · obtain ⟨r, hr⟩ := hd.1
    obtain ⟨y, hy, ⟨C₀, hC₀⟩, -, hz⟩ := hch V D Y Θ Ω S r hd hr hS hA
    have hclaim := hcl V D Y Θ Ω S y hd hS hy hz
    have hcyc := hcy V D S (nodeBag Y Θ Ω y) (reachBags Y Ω y) hclaim
    have hS'S : S \ (reachBags Y Ω y ∪ nodeBag Y Θ Ω y) ⊆ S := Finset.sdiff_subset
    obtain ⟨hC₀1, hC₀2⟩ := isCycle_induce_iff.1 hC₀
    have hC₀S : IsCycle (D.induce S) C₀ :=
      isCycle_induce_iff.2 ⟨hC₀1, fun v hv => (Finset.mem_inter.1 (hC₀2 v hv)).1⟩
    have hC₀d : Disjoint C₀.toFinset (S \ (reachBags Y Ω y ∪ nodeBag Y Θ Ω y)) := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      exact (Finset.mem_sdiff.1 hv').2
        (Finset.mem_union_left _ (Finset.mem_inter.1 (hC₀2 v (List.mem_toFinset.1 hv))).2)
    have hdrop := hnd V D S _ C₀ hS'S hC₀S hC₀d
    have hIH := ih _ (by omega) _ (hS'S.trans hS) rfl
    obtain ⟨F, hF, hFc⟩ := hih V D S _ _ hw hIH hdrop
    have hΓ := (hg V D).2 Y Θ Ω hd y hy
    obtain ⟨hFVS, hcard⟩ := hfvs V D S _ _ F _ hS hΓ hcyc hF hFc
    have hτ : tau (D.induce S) ≤ ((nodeBag Y Θ Ω y ∩ S) ∪ F).card := Nat.sInf_le ⟨_, hFVS, rfl⟩
    calc (tau (D.induce S) : ℤ) ≤ (((nodeBag Y Θ Ω y ∩ S) ∪ F).card : ℤ) := by exact_mod_cast hτ
      _ ≤ _ := hcard

theorem prop_cycle_packing (he : Paper.Statements.prop_cycle_packing.step_empty)
    (hg : Paper.Statements.prop_cycle_packing.step_gamma)
    (hi : Paper.Statements.prop_cycle_packing.step_induction)
    (hw : Paper.Statements.prop_cycle_packing.step_whole) : Paper.Statements.prop_cycle_packing := by
  intro V _ D
  by_cases hD : D.verts = ∅
  · obtain ⟨h1, h2, h3⟩ := he V D hD
    rw [h1, h2, h3]; simp
  · obtain ⟨Y, Θ, Ω, hd, hwd⟩ := (hg V D).1 (Finset.nonempty_iff_ne_empty.2 hD)
    have := hi V D Y Θ Ω hd D.verts subset_rfl
    rw [hw V D, hwd] at this
    exact this


theorem cor_younger.step_acyclic : Paper.Statements.cor_younger.step_acyclic := by
  refine ⟨fun k hk V _ D hA => ?_, fun V _ D h C hC => h ⟨{C}, isCyclePacking_singleton hC, rfl⟩⟩
  have h0 : tau D = 0 :=
    Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, ⟨Finset.empty_subset _, by
      rw [Paper.Lib.Digraph.deleteVerts_empty]; exact hA⟩, rfl⟩)
  rw [h0, Nat.cast_zero]
  have : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
  exact mul_nonneg this (Nat.cast_nonneg _)

theorem cor_younger.step_k_ge_2 : Paper.Statements.cor_younger.step_k_ge_2 := by
  intro k hk V _ D hno hA
  by_contra h
  have hk1 : k = 1 := by omega
  subst hk1
  apply hA
  intro C hC
  exact hno ⟨{C}, isCyclePacking_singleton hC, rfl⟩

/-- Line 10044: "`G_k` contains `k` pairwise disjoint cycles": the cycles `C_1, …, C_k` of `def:cyl-grid`,
for `G_k` (tacit uses: `G_k` is a cylindrical grid of order `k`, `sec_prelim_grid.Gk`, and the vertices
`v_{i,j}` of a cylindrical grid are distinct, `sec_prelim_grid.vertices_distinct`, so each `C_i` has
`2k ≥ 2` vertices). -/
theorem cor_younger.step_grid_cycles (hGk : Paper.Statements.sec_prelim_grid.Gk)
    (hvd : Paper.Statements.sec_prelim_grid.vertices_distinct) :
    Paper.Statements.cor_younger.step_grid_cycles := by
  intro k hk
  obtain ⟨-, C, P, v, hdata⟩ := (hGk k hk).1
  have hinj : ∀ i ∈ Finset.Icc 1 k, Set.InjOn (v i) (Finset.Icc 1 (2 * k)) :=
    fun i hi j hj j' hj' h => (hvd _ (cylGrid k) k C P v hk hdata i hi j hj i hi j' hj' h).2
  obtain ⟨Cs, hCs, hcard, hlen⟩ := IsCylGridData.hasLongCyclePacking hdata hinj (le_refl k)
  exact ⟨Cs, hCs, hcard, fun c hc => le_trans (by omega) (hlen c hc)⟩

theorem cor_younger.step_no_grid (hbc : Paper.Statements.lem_butterfly_cycles)
    (hgc : Paper.Statements.cor_younger.step_grid_cycles) : Paper.Statements.cor_younger.step_no_grid := by
  intro k hk V _ D hno hm
  obtain ⟨C, hC, hcard, -⟩ := hbc k 2 (by omega) le_rfl V (ℕ × ℕ) D (cylGrid k) hm (hgc k hk)
  exact hno ⟨C, hC, hcard⟩

theorem cor_younger.step_dtw_lt (hg : Paper.Statements.sec_main.grid_main_p) :
    Paper.Statements.cor_younger.step_dtw_lt := by
  intro k hk V _ D hno
  by_contra h
  exact hno (hg k hk V D (by omega))

/-- Line 10046: `ν(D)` pairwise disjoint cycles exist (`def_nu_tau.nu_well_defined`), so `ν(D) ≥ k` would
give `k` of them. -/
theorem cor_younger.step_nu_le (hn : Paper.Statements.def_nu_tau.nu_well_defined) :
    Paper.Statements.cor_younger.step_nu_le := by
  intro k hk V _ D hno
  by_contra h
  obtain ⟨C, hC, hcard⟩ := (hn V D).1
  obtain ⟨C', hC'C, hC'⟩ := Finset.exists_subset_card_eq (show k ≤ C.card by omega)
  exact hno ⟨C', IsCyclePacking.subset hC hC'C, hC'⟩

/-- Lines 10046-10049: by `prop:cycle-packing` and `ν(D) ≤ k - 1` (`step_nu_le`). -/
theorem cor_younger.step_bound (hcp : Paper.Statements.prop_cycle_packing)
    (hnu : Paper.Statements.cor_younger.step_nu_le) : Paper.Statements.cor_younger.step_bound := by
  intro k hk V _ D hno hdtw
  have hν : (nu D : ℤ) ≤ (k : ℤ) - 1 := hnu k hk V D hno
  have h1 := hcp V D
  have hν0 : (0 : ℤ) ≤ nu D := Nat.cast_nonneg _
  have hp0 : (0 : ℤ) ≤ pk k := Nat.cast_nonneg _
  nlinarith

theorem cor_younger.step_nu_form (hi : Paper.Statements.cor_younger.i)
    (hn : Paper.Statements.def_nu_tau.nu_well_defined) : Paper.Statements.cor_younger.step_nu_form := by
  intro V _ D
  have hno : ¬ HasCyclePacking D (nu D + 1) := by
    rintro ⟨C, hC, hc⟩
    have := (hn V D).2 C hC
    omega
  have := hi (nu D + 1) (by omega) V D hno
  push_cast at this
  rw [add_sub_cancel_right] at this
  exact_mod_cast this

theorem cor_younger.step_degree (hpk : Paper.Statements.lem_pk_degree) :
    Paper.Statements.cor_younger.step_degree := by
  obtain ⟨P, hP, hPe⟩ := hpk.2.2.1
  refine ⟨X * P.comp (X + 1), ?_, fun n _ => ?_⟩
  · have hcomp : (P.comp (X + 1)).natDegree = 20031568 := by
      rw [natDegree_comp, hP, ← C_1, natDegree_X_add_C, mul_one]
    have hne : P.comp (X + 1) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hcomp]; norm_num)
    rw [natDegree_X_mul hne, hcomp]
  · simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have := hPe (n + 1) (by omega)
      push_cast at this ⊢
      rw [this]

/-- Lines 10041-10049. The proof also states "Then `p(k)` is a positive integer, by `lem:pk-degree`"
(line 10043); `lem_pk_degree` is kept as a hypothesis, although `dtw(D) + 1 ≤ p(k)` from `dtw(D) < p(k)`
needs no more than `p(k) ∈ ℕ` (`pk` is `ℕ`-valued). -/
theorem cor_younger.i (ha : Paper.Statements.cor_younger.step_acyclic)
    (hk2 : Paper.Statements.cor_younger.step_k_ge_2) (hng : Paper.Statements.cor_younger.step_no_grid)
    (hdl : Paper.Statements.cor_younger.step_dtw_lt) (hb : Paper.Statements.cor_younger.step_bound)
    (_hpk : Paper.Statements.lem_pk_degree) :
    Paper.Statements.cor_younger.i := by
  intro k hk V _ D hno
  by_cases hA : IsAcyclic D
  · exact ha.1 k hk V D hA
  · have h2 := hk2 k hk V D hno hA
    exact hb k h2 V D hno (hdl k h2 V D (hng k h2 V D hno))

theorem cor_younger (hi : Paper.Statements.cor_younger.i)
    (hnf : Paper.Statements.cor_younger.step_nu_form) (hd : Paper.Statements.cor_younger.step_degree) :
    Paper.Statements.cor_younger :=
  ⟨hi, hnf, hd⟩

end Paper.Proofs
