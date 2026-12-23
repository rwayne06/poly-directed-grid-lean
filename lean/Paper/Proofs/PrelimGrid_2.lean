import Paper.Lib.PrelimGrid
import Paper.Statements.PrelimGrid
import Paper.Cited.Prelim

/-!
# Proofs of the claims of Section 3.6 (`sec:prelim-dtw`): directed treewidth, `fig:normal`,
`prop:linked-path` and `rem:clms`

Each theorem `Paper.Proofs.X` proves `Paper.Statements.X` from the claims that the paper's proof of `X`
uses (the proof rule); helper lemmas are in `Paper.Lib.PrelimGrid`.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib.PrelimGrid

/-- `def:dtw`: the minimum exists. Tacit use of `sec_prelim_digraphs.reach_self` ("every vertex is
reachable from itself"): the arborescence with one vertex and no arc, whose root reaches itself, gives
an arboreal decomposition of every digraph with a vertex. -/
theorem def_dtw.wd (hself : Paper.Statements.sec_prelim_digraphs.reach_self) :
    Paper.Statements.def_dtw.wd := by
  intro V _ D hD
  have hne : {k : ℤ | ∃ Y Θ Ω, IsArborealDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω = k}.Nonempty :=
    ⟨_, ptY, fun _ => ∅, fun _ => D.verts, isArborealDecomp_ptY hself D hD, rfl⟩
  have hbdd : BddBelow {k : ℤ | ∃ Y Θ Ω, IsArborealDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω = k} :=
    ⟨0, by rintro k ⟨Y, Θ, Ω, h, rfl⟩; exact decompWidth_nonneg h⟩
  have hdtw : dtw D = sInf {k : ℤ | ∃ Y Θ Ω, IsArborealDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω = k} := by
    simp [dtw, Finset.nonempty_iff_ne_empty.1 hD]
  refine ⟨?_, ?_⟩
  · rw [hdtw]; exact Int.csInf_mem hne hbdd
  · intro Y Θ Ω h
    rw [hdtw]; exact csInf_le hbdd ⟨Y, Θ, Ω, h, rfl⟩

theorem fig_normal.reformulation : Paper.Statements.fig_normal.reformulation := by
  intro V _ D Θ Ω _ _ hdisj
  constructor
  · rintro ⟨-, hN⟩ W hW hs he ⟨u, hu, huΩ⟩
    by_contra hno
    push Not at hno
    have hW' : IsWalk (D.deleteVerts Θ) W := by
      refine ⟨hW.1, fun v hv => ?_, ?_⟩
      · simp only [Digraph.deleteVerts, Digraph.induce, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨hW.2.1 v hv, hW.2.1 v hv, hno v hv⟩
      · refine hW.2.2.imp_of_mem_imp ?_
        intro a b ha hb hab
        simp only [Digraph.deleteVerts, Digraph.induce, Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨hab, ⟨hW.2.1 a ha, hno a ha⟩, ⟨hW.2.1 b hb, hno b hb⟩⟩
    have := hN W hW' hs he u hu
    rcases Finset.mem_union.1 this with h | h
    · exact hno u hu h
    · exact huΩ h
  · intro h
    refine ⟨hdisj, fun W hW hs he v hv => ?_⟩
    by_contra hv'
    have hWD : IsWalk D W := Paper.Lib.IsWalk.mono (Paper.Lib.deleteVerts_isSubgraph D Θ) hW
    have hvΩ : v ∉ Ω := fun h' => hv' (Finset.mem_union_right _ h')
    obtain ⟨t, ht, htΘ⟩ := h W hWD hs he ⟨v, hv, hvΩ⟩
    have := hW.2.1 t ht
    simp only [Digraph.deleteVerts, Digraph.induce, Finset.mem_inter, Finset.mem_sdiff] at this
    exact this.2.2 htΘ

theorem rem_clms.guarded_iff_normal : Paper.Statements.rem_clms.guarded_iff_normal := by
  intro V _ D Z S hZ hS
  constructor
  · rintro ⟨-, hSZ, hno⟩
    refine ⟨Finset.disjoint_left.2 fun x hx hxZ => (Finset.mem_sdiff.1 (hSZ hx)).2 hxZ, ?_⟩
    intro W hW hs he v hv
    by_contra hv'
    exact hno ⟨W, hW, hs, he, v, hv, hv'⟩
  · rintro ⟨hdisj, hN⟩
    refine ⟨hZ, fun x hx => Finset.mem_sdiff.2 ⟨hS hx, Finset.disjoint_left.1 hdisj hx⟩, ?_⟩
    rintro ⟨W, hW, hs, he, u, hu, hu'⟩
    exact hu' (hN W hW hs he u hu)

/-- `rem:clms`, arborescences. Tacit use of `sec_prelim_digraphs.reach_self`: CLMS22 ask for paths
from the root to the other vertices only, `def:dtw` for all vertices, and the root reaches itself. -/
theorem rem_clms.arborescence_iff (hself : Paper.Statements.sec_prelim_digraphs.reach_self) :
    Paper.Statements.rem_clms.arborescence_iff := by
  intro R r₀
  have key : ∀ T : SimpleGraph R.verts,
      (∀ a b : R.verts, T.Adj a b ↔ ((a.1, b.1) ∈ R.arcs ∨ (b.1, a.1) ∈ R.arcs)) →
      T = underlyingGraph R := by
    intro T hT
    ext a b
    rw [hT, underlyingGraph, SimpleGraph.fromRel_adj]
    constructor
    · intro h
      refine ⟨?_, h⟩
      intro hab
      subst hab
      rcases h with h | h <;> exact R.loopless _ h rfl
    · exact fun h => h.2
  constructor
  · rintro ⟨⟨T, hT, hadj⟩, hanti, hr, hreach⟩
    refine ⟨hanti, key T hadj ▸ hT, hr, fun y hy => ?_⟩
    by_cases hyr : y = r₀
    · subst hyr; exact Paper.Lib.Reachable.refl hself hr
    · exact hreach y hy hyr
  · rintro ⟨hanti, hT, hr, hreach⟩
    refine ⟨⟨underlyingGraph R, hT, fun a b => ?_⟩, hanti, hr, fun v hv _ => hreach v hv⟩
    rw [underlyingGraph, SimpleGraph.fromRel_adj]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      intro hab
      subst hab
      rcases h with h | h <;> exact R.loopless _ h rfl

theorem rem_clms.gt_iff_subtree : Paper.Statements.rem_clms.gt_iff_subtree := by
  classical
  intro R r₀ _ e _ r hr
  unfold subtreeBelow
  rw [Finset.mem_filter]
  exact ⟨fun h => ⟨hr, h⟩, fun h => h.2⟩

theorem rem_clms.arboreal_iff (hg : Paper.Statements.rem_clms.guarded_iff_normal)
    (ha : Paper.Statements.rem_clms.arborescence_iff)
    (hs : Paper.Statements.rem_clms.gt_iff_subtree) : Paper.Statements.rem_clms.arboreal_iff := by
  classical
  intro V _ D R X W
  -- the two unions agree once `R` is an arborescence
  have hbelow : ∀ r₀, IsArborescence R r₀ → ∀ e ∈ R.arcs,
      CLMS22.belowUnion R W e = (subtreeBelow R e).biUnion W := by
    intro r₀ hr e he
    have hset : R.verts.filter (fun r => CLMS22.GtArc R r e) = subtreeBelow R e := by
      ext r
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hrv, hgt⟩; exact (hs R r₀ hr e he r hrv).1 hgt
      · intro hr'
        have hrv : r ∈ R.verts := by unfold subtreeBelow at hr'; exact (Finset.mem_filter.1 hr').1
        exact ⟨hrv, (hs R r₀ hr e he r hrv).2 hr'⟩
    unfold CLMS22.belowUnion
    rw [hset]
  have hsub : (∀ r ∈ R.verts, (W r).Nonempty ∧ W r ⊆ D.verts) → ∀ e,
      (subtreeBelow R e).biUnion W ⊆ D.verts := by
    intro hW e x hx
    obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.1 hx
    unfold subtreeBelow at hr
    exact (hW r (Finset.mem_filter.1 hr).1).2 hxr
  constructor
  · rintro ⟨⟨r₀, hr⟩, hX, hW, hdisj, hcov, hguard⟩
    have hr' := (ha R r₀).1 hr
    refine ⟨⟨r₀, hr'⟩, hX, hW, hdisj, hcov, fun e he => ?_⟩
    have := hguard e he
    rw [hbelow r₀ hr' e he] at this
    exact (hg V D (X e) _ (hX e he) (hsub hW e)).1 this
  · rintro ⟨⟨r₀, hr⟩, hX, hW, hdisj, hcov, hnorm⟩
    refine ⟨⟨r₀, (ha R r₀).2 hr⟩, hX, hW, hdisj, hcov, fun e he => ?_⟩
    rw [hbelow r₀ hr e he]
    exact (hg V D (X e) _ (hX e he) (hsub hW e)).2 (hnorm e he)

theorem rem_clms.width_eq : Paper.Statements.rem_clms.width_eq := by
  intro V _ D R X W h
  obtain ⟨r₀, hr⟩ := h.1
  have hne : R.verts.Nonempty := ⟨r₀, hr.2.2.1⟩
  refine ⟨fun r hr' => ?_, fun k' hk' => ?_⟩
  · unfold CLMS22.vtxWidth decompWidth
    have := Finset.le_sup (f := fun y =>
      (W y ∪ (R.arcs.filter (fun e => e.1 = y ∨ e.2 = y)).biUnion X).card) hr'
    omega
  · obtain ⟨r, hr', hreq⟩ := Finset.exists_mem_eq_sup R.verts hne (fun y =>
      (W y ∪ (R.arcs.filter (fun e => e.1 = y ∨ e.2 = y)).biUnion X).card)
    have := hk' r hr'
    unfold CLMS22.vtxWidth at this
    unfold decompWidth
    rw [hreq]
    omega

theorem rem_clms.dtw_eq (hwd : Paper.Statements.def_dtw.wd)
    (ha : Paper.Statements.rem_clms.arboreal_iff) (hw : Paper.Statements.rem_clms.width_eq) :
    Paper.Statements.rem_clms.dtw_eq := by
  intro V _ D hD
  obtain ⟨⟨Y, Θ, Ω, h, hwidth⟩, hmin⟩ := hwd V D hD
  refine ⟨⟨Y, Θ, Ω, (ha V D Y Θ Ω).2 h, hwidth ▸ hw V D Y Θ Ω h⟩, ?_⟩
  rintro k' ⟨R, X, W, h', hk'⟩
  have h'' := (ha V D R X W).1 h'
  rw [clms_isWidth_unique hk' (hw V D R X W h'')]
  exact hmin R X W h''

theorem rem_clms.wl_iff_linked : Paper.Statements.rem_clms.wl_iff_linked := by
  intro V _ D A hA
  refine ⟨⟨fun h => ?_, fun h => ⟨hA, ?_⟩⟩, ⟨fun h => ?_, fun h => ⟨hA, ?_⟩⟩⟩
  · intro X₁ h₁ X₂ h₂ hd hc
    obtain ⟨P, hP, hP'⟩ := h.2 X₁ h₁ X₂ h₂ hd hc
    exact ⟨P, hP', hP⟩
  · intro X₁ h₁ X₂ h₂ hd hc
    obtain ⟨P, hP, hP'⟩ := h X₁ h₁ X₂ h₂ hd hc
    exact ⟨P, hP', hP⟩
  · intro X₁ h₁ X₂ h₂ hd hc
    obtain ⟨P, hP, hP'⟩ := h.2 X₁ h₁ X₂ h₂ hd hc
    exact ⟨P, hP', hP⟩
  · intro X₁ h₁ X₂ h₂ hd hc
    obtain ⟨P, hP, hP'⟩ := h X₁ h₁ X₂ h₂ hd hc
    exact ⟨P, hP', hP⟩

theorem rem_clms.nice_is_arboreal (ha : Paper.Statements.rem_clms.arboreal_iff) :
    Paper.Statements.rem_clms.nice_is_arboreal := by
  intro V _ D R X W h
  exact (ha V D R X W).1 h.1

theorem rem_clms.width_arith : Paper.Statements.rem_clms.width_arith := by
  intro N
  have h1 : 1 ≤ (N + 1) * (N / 2 + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold clmsG
  rw [Nat.cast_sub h1]
  push_cast
  ring

theorem rem_clms.dichotomy (h : Paper.Cited.CLMS22_thm_2_17) : Paper.Statements.rem_clms.dichotomy := by
  intro V _ D N hN hD
  have h6 : 6 ≤ (N + 1) * (N / 2 + 1) := by
    have := Nat.mul_le_mul (show 3 ≤ N + 1 by omega) (show 2 ≤ N / 2 + 1 by omega)
    omega
  have hg : 2 ≤ clmsG N := by unfold clmsG; omega
  exact h V D (clmsG N) hD hg

theorem rem_clms.exclude (hn : Paper.Statements.rem_clms.nice_is_arboreal)
    (hw : Paper.Statements.rem_clms.width_eq) (hwd : Paper.Statements.def_dtw.wd)
    (har : Paper.Statements.rem_clms.width_arith) : Paper.Statements.rem_clms.exclude := by
  intro V _ D N _ hdtw
  rintro ⟨R, X, W, hnice, k₀, hk₀, hle⟩
  have harb := hn V D R X W hnice
  have hD := IsArborealDecomp.verts_nonempty harb
  have h1 := (hwd V D hD).2 R X W harb
  have h2 : decompWidth R X W ≤ k₀ := (hw V D R X W harb).2 k₀ hk₀.1
  have h3 := har N
  linarith

theorem rem_clms.second_case (h : Paper.Cited.CLMS22_thm_2_23)
    (hwl : Paper.Statements.rem_clms.wl_iff_linked) : Paper.Statements.rem_clms.second_case := by
  intro V _ D N hN ⟨T, _, hT, hK⟩
  obtain ⟨P, A, hP, hA, hcard, hsub⟩ := h V D N hN T hT hK
  exact ⟨P, A, hP, ((hwl V D A hA.1).1).1 hA, hsub, hcard⟩

theorem prop_linked_path (hd : Paper.Statements.rem_clms.dichotomy)
    (he : Paper.Statements.rem_clms.exclude) (hs : Paper.Statements.rem_clms.second_case) :
    Paper.Statements.prop_linked_path := by
  intro V _ D N hN hdtw
  have hpos : (0 : ℤ) ≤ 3 * ((N : ℤ) + 1) * (((N / 2 : ℕ) : ℤ) + 1) - 4 := by
    have h1 : (1 : ℤ) ≤ ((N / 2 : ℕ) : ℤ) := by exact_mod_cast (show 1 ≤ N / 2 by omega)
    have h2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    nlinarith
  have hD := verts_nonempty_of_dtw (le_trans hpos hdtw)
  rcases hd V D N hN hD with h1 | h2
  · exact absurd h1 (he V D N hN hdtw)
  · exact hs V D N hN h2

theorem fig_normal.subtree : Paper.Statements.fig_normal.subtree := by
  classical
  have hsub : subtreeBelow figNormalY (0, 2) = {2, 3, 4} := by
    unfold subtreeBelow
    ext y
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, Q, hQ, hs, he⟩
      exact mem_of_walk_closed (S := {2, 3, 4}) (by decide) Q 2 y hQ.1 hs he (by decide)
    · intro hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨by decide, [2], by rw [isPath_iff_listArcs]; decide, rfl, rfl⟩
      · exact ⟨by decide, [2, 3], by rw [isPath_iff_listArcs]; decide, rfl, rfl⟩
      · exact ⟨by decide, [2, 4], by rw [isPath_iff_listArcs]; decide, rfl, rfl⟩
  refine ⟨?_, hsub, ?_⟩
  · rw [isArborescence_iff_inArb]
    refine ⟨by decide, fun y hy => ?_, by decide, by decide⟩
    simp only [figNormalY, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[0], by rw [isPath_iff_listArcs]; decide, rfl, rfl⟩
    · exact ⟨[0, 1], by rw [isPath_iff_listArcs]; decide, rfl, rfl⟩
    · exact ⟨[0, 2], by rw [isPath_iff_listArcs]; decide, rfl, rfl⟩
    · exact ⟨[0, 2, 3], by rw [isPath_iff_listArcs]; decide, rfl, rfl⟩
    · exact ⟨[0, 2, 4], by rw [isPath_iff_listArcs]; decide, rfl, rfl⟩
    · exact ⟨[0, 1, 5], by rw [isPath_iff_listArcs]; decide, rfl, rfl⟩
    · exact ⟨[0, 1, 6], by rw [isPath_iff_listArcs]; decide, rfl, rfl⟩
  · rw [hsub]
    decide

/-- `fig:normal`, "Hence, every cycle of `D - Θ_e` that meets `V_z` lies in `V_z`". The caption derives
this from the reformulation ("Hence"), which is therefore a hypothesis (a claim that the paper's
proof invokes explicitly stays a hypothesis), but the Lean proof does not use it: it applies the definition of normality directly to the closed walk
around the cycle. (The statement of the reformulation assumes `Θ, Ω ⊆ V(D)`, which this claim, like
the caption, does not need.) -/
theorem fig_normal.cycle_in_normal (_href : Paper.Statements.fig_normal.reformulation) :
    Paper.Statements.fig_normal.cycle_in_normal := by
  intro V _ D Θ Ω hN C hC ⟨v, hv, hvΩ⟩ u hu
  obtain ⟨l₁, t, hsplit⟩ := List.append_of_mem hv
  -- the closed walk through `C` that starts and ends at `v`
  set W := (v :: t) ++ l₁ ++ [v] with hWdef
  have hWinf : W <:+: C ++ C := ⟨l₁, t, by rw [hsplit, hWdef]; simp⟩
  have hCw : IsWalk (D.deleteVerts Θ) C := hC.2.1.1
  have hW : IsWalk (D.deleteVerts Θ) W := by
    rw [Paper.Lib.isWalk_iff_listArcs]
    refine ⟨by simp [hWdef], fun x hx => ?_, fun e he => ?_⟩
    · apply Paper.Lib.IsWalk.mem_verts hCw
      have : x ∈ C ++ C := hWinf.subset hx
      rw [List.mem_append] at this
      rcases this with h | h <;> exact h
    · have he' := Paper.Lib.listArcs_subset_of_infix hWinf he
      rw [Paper.Lib.mem_listArcs_append] at he'
      rcases he' with h | h | ⟨h1, h2⟩
      · exact Paper.Lib.IsWalk.mem_arcs hCw h
      · exact Paper.Lib.IsWalk.mem_arcs hCw h
      · obtain ⟨a, b, ha, hb, hab⟩ := hC.2.2
        rw [ha] at h1; rw [hb] at h2
        simp only [Option.some.injEq] at h1 h2
        have : e = (a, b) := Prod.ext h1.symm h2.symm
        rw [this]; exact hab
  have hus : u ∈ W := by
    rw [hsplit, List.mem_append] at hu
    rw [hWdef]
    rcases hu with h | h
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact List.mem_append_left _ (List.mem_append_left _ h)
  have := hN.2 W hW ⟨v, hvΩ, rfl⟩ ⟨v, hvΩ, by rw [hWdef]; exact Paper.Lib.EndsAt.append (show EndsAt [v] v from rfl) _⟩ u hus
  rcases Finset.mem_union.1 this with h | h
  · have := Paper.Lib.IsWalk.mem_verts hW hus
    simp only [Digraph.deleteVerts, Digraph.induce, Finset.mem_inter, Finset.mem_sdiff] at this
    exact absurd h this.2.2
  · exact h

/-- The paper's `dtw` is the tree-width of Johnson et al. Tacit uses of
`sec_prelim_digraphs.reach_iff_walk` (Johnson et al. define arborescences and the subtree below an arc
by walks from the root, the paper by paths; the bridge is "`v` is reachable from `u` if and only if the
digraph contains a walk from `u` to `v`", line 3288) and of `sec_prelim_digraphs.reach_self` (the head
of an arc lies in the subtree below it, as it reaches itself). -/
theorem prop_dtw_bidirected.jrst_dtw (hwd : Paper.Statements.def_dtw.wd)
    (hwalk : Paper.Statements.sec_prelim_digraphs.reach_iff_walk)
    (hself : Paper.Statements.sec_prelim_digraphs.reach_self) :
    Paper.Statements.prop_dtw_bidirected.jrst_dtw := by
  classical
  intro V _ D hD
  -- `JRST.belowUnion` is the union over the subtree below `e`
  have hbelow : ∀ (R : Digraph ℕ) (W : ℕ → Finset V) (e : ℕ × ℕ), e ∈ R.arcs →
      JRST.belowUnion R W e = (subtreeBelow R e).biUnion W := by
    intro R W e he
    have he2 : e.2 ∈ R.verts := (R.arcs_sub e he).2
    unfold JRST.belowUnion subtreeBelow
    congr 1
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hr, h | ⟨-, W', hW', hs, he'⟩⟩
      · subst h; exact ⟨hr, Paper.Lib.Reachable.refl hself hr⟩
      · exact ⟨hr, Paper.Lib.IsWalk.reachable hwalk hW' hs he'⟩
    · rintro ⟨hr, Q, hQ, hs, he'⟩
      by_cases h : r = e.2
      · exact ⟨hr, Or.inl h⟩
      · exact ⟨hr, Or.inr ⟨h, Q, hQ.1, hs, he'⟩⟩
  -- the width in the sense of Johnson et al. is `decompWidth`
  have hwidth : ∀ (R : Digraph ℕ) (X : ℕ × ℕ → Finset V) (W : ℕ → Finset V), R.verts.Nonempty →
      JRST.IsWidth R X W (decompWidth R X W) := by
    intro R X W hne
    refine ⟨fun r hr' => ?_, fun k' hk' => ?_⟩
    · unfold decompWidth
      have := Finset.le_sup (f := fun y =>
        (W y ∪ (R.arcs.filter (fun e => e.1 = y ∨ e.2 = y)).biUnion X).card) hr'
      omega
    · obtain ⟨r, hr', hreq⟩ := Finset.exists_mem_eq_sup R.verts hne (fun y =>
        (W y ∪ (R.arcs.filter (fun e => e.1 = y ∨ e.2 = y)).biUnion X).card)
      have := hk' r hr'
      unfold decompWidth
      rw [hreq]
      omega
  obtain ⟨⟨Y, Θ, Ω, h, hw⟩, hmin⟩ := hwd V D hD
  obtain ⟨⟨r, hr⟩, hX, hW, hdisj, hcov, hnorm⟩ := h
  refine ⟨⟨Y, Θ, Ω, ⟨⟨r, ?_⟩, hX, hW, hdisj, hcov, fun e he => ?_⟩, ?_⟩, ?_⟩
  · exact (jrst_isArborescence_iff_inArb hwalk Y r).2 ((isArborescence_iff_inArb Y r).1 hr)
  · rw [hbelow Y Ω e he]; exact hnorm e he
  · rw [← hw]; exact hwidth Y Θ Ω ⟨r, hr.2.2.1⟩
  · rintro w' ⟨R, X, W, ⟨⟨r', hr'⟩, hX', hW', hdisj', hcov', hnorm'⟩, hw'⟩
    have hr'' := (isArborescence_iff_inArb R r').2 ((jrst_isArborescence_iff_inArb hwalk R r').1 hr')
    have h'' : IsArborealDecomp D R X W :=
      ⟨⟨r', hr''⟩, hX', hW', hdisj', hcov', fun e he => by rw [← hbelow R W e he]; exact hnorm' e he⟩
    have hne : R.verts.Nonempty := ⟨r', hr''.2.2.1⟩
    have heq : w' = decompWidth R X W :=
      le_antisymm (hw'.2 _ (hwidth R X W hne).1) ((hwidth R X W hne).2 _ hw'.1)
    rw [heq]
    exact hmin R X W h''

end Paper.Proofs
