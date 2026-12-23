import Paper.Statements.PrelimWL
import Paper.Statements.PrelimDigraphs
import Paper.Cited.Prelim
import Paper.Lib.PrelimTextbookWL_2
import Paper.Lib.PrelimDigraphs

/-!
# Proofs of the claims of Sections 3.3 and 3.4 (`sec:prelim-wl`, `sec:prelim-parts`)

Linked sets, paths and cycles of well-linked sets, their parts, and `lem:consecutive`.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib.PrelimTextbookWL2


/-- `obs:linked` (i), "immediate from the definitions": subsets of subsets of `X` and `Y` (of `X`)
are subsets of `X` and `Y` (of `X`), so the required linkages exist. -/
theorem obs_linked.i : Paper.Statements.obs_linked.i := by
  intro V _ F X Y _ _
  exact ⟨fun h X' hX' Y' hY' X₀ hX₀ Y₀ hY₀ hc => h X₀ (hX₀.trans hX') Y₀ (hY₀.trans hY') hc,
    fun h X' hX' X₁ h₁ X₂ h₂ hd hc => h X₁ (h₁.trans hX') X₂ (h₂.trans hX') hd hc⟩

/-- `obs:linked` (ii), "immediate from the definitions": a linkage of `F` is a linkage of every
supergraph `F'` of `F` (its paths are paths of `F'`). -/
theorem obs_linked.ii : Paper.Statements.obs_linked.ii := by
  intro V _ F F' X Y hF _ _
  exact ⟨fun h X₀ hX₀ Y₀ hY₀ hc =>
      let ⟨R, hR, hRc⟩ := h X₀ hX₀ Y₀ hY₀ hc; ⟨R, Paper.Lib.IsXYLinkage.mono hF hR, hRc⟩,
    fun h X₁ h₁ X₂ h₂ hd hc =>
      let ⟨R, hR, hRc⟩ := h X₁ h₁ X₂ h₂ hd hc; ⟨R, Paper.Lib.IsXYLinkage.mono hF hR, hRc⟩⟩

theorem obs_linked.iii (hrev : Paper.Statements.sec_prelim_digraphs.linkage_rev) :
    Paper.Statements.obs_linked.iii := by
  intro V _ F X Y _ _
  have key : ∀ (G : Digraph V) (X Y : Finset V), WellLinkedTo G X Y → WellLinkedTo G.rev Y X := by
    intro G X Y h Y' hY' X' hX' hc
    obtain ⟨R, hR, hRc⟩ := h X' hX' Y' hY' hc.symm
    obtain ⟨hR', hc', -⟩ := hrev V G X' Y' R hR
    exact ⟨linkRev R, hR', by rw [hc', hRc, hc]⟩
  refine ⟨key F X Y, fun h => ?_⟩
  have := key F.rev Y X h
  rwa [Paper.Lib.Digraph.rev_rev] at this

/-- Line 3562 (no proof in the paper): distinct indices give distinct clusters, since the clusters are
pairwise disjoint and non-empty (each contains an interface of size `w ≥ 1`); so the clusters of a path
with clusters `S_a, …, S_b` are `b - a + 1` subgraphs, and those of a cycle of length `ℓ` are `ℓ`. -/
theorem sec_prelim_wl.cluster_count : Paper.Statements.sec_prelim_wl.cluster_count := by
  intro V _ D p w
  have hinj : ∀ a b, IsWLPath D p w a b → Set.InjOn p.S (Set.Icc a b) := by
    intro a b hp i hi j hj hij
    by_contra hne
    obtain ⟨hw, -, -, hdisj, hint, -, -⟩ := hp
    obtain ⟨x, hx⟩ := Finset.card_pos.1
      (by rw [(hint i hi.1 hi.2).2.2.2.1]; omega : 0 < (p.A i).card)
    have hxS : x ∈ (p.S i).verts := (hint i hi.1 hi.2).1 hx
    have hd := hdisj i j hi.1 hi.2 hj.1 hj.2 hne
    rw [VDisjoint, hij] at hd
    rw [hij] at hxS
    exact Finset.disjoint_left.1 hd hxS hxS
  refine ⟨fun a b hp => ?_, fun ℓ hc => ?_⟩
  · rw [(hinj a b hp).ncard_image, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    have := hp.2.1
    omega
  · obtain ⟨hℓ, hp, -⟩ := hc
    have hset : Set.Iio ℓ = Set.Icc 0 (ℓ - 1) := by
      ext i
      simp only [Set.mem_Iio, Set.mem_Icc]
      omega
    rw [hset, (hinj 0 (ℓ - 1) hp).ncard_image, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    omega

theorem def_part.special : Paper.Statements.def_part.special := by
  intro V _ D p w a b _ i _ _
  refine Paper.Lib.Digraph.ext' ?_ ?_
  · ext v
    rw [mem_part_verts]
    constructor
    · rintro (⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, -⟩)
      · rwa [show h = i by omega] at h3
      · omega
    · intro hv; exact Or.inl ⟨i, le_rfl, le_rfl, hv⟩
  · ext e
    rw [mem_part_arcs]
    constructor
    · rintro (⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, -⟩)
      · rwa [show h = i by omega] at h3
      · omega
    · intro he; exact Or.inl ⟨i, le_rfl, le_rfl, he⟩

theorem lem_consecutive.case_eq (hspec : Paper.Statements.def_part.special) :
    Paper.Statements.lem_consecutive.case_eq := by
  intro V _ D p w a b hp i hi1 hi2
  rw [hspec V D p w a b hp i hi1 hi2]
  exact (hp.2.2.2.2.1 i hi1 hi2).2.2.2.2.2

theorem obs_wl_basic.i : Paper.Statements.obs_wl_basic.i := by
  intro V _ D p w a b hcl i hai hib R hR hXY
  obtain ⟨-, -, -, hdisj, hint⟩ := hcl
  obtain ⟨⟨x, hx, hxs⟩, ⟨y, hy, hye⟩⟩ := hXY
  have hxS : x ∈ (p.S i).verts := (hint i hai hib.le).2.1 hx
  have hyS : y ∈ (p.S (i + 1)).verts := (hint (i + 1) (by omega) hib).1 hy
  have hnd := hR.2
  have hdisj' : ∀ h h', a ≤ h → h ≤ b → a ≤ h' → h' ≤ b → ∀ v, v ∈ (p.S h).verts →
      v ∈ (p.S h').verts → h = h' := by
    intro h h' h1 h2 h3 h4 v hv hv'
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj h h' h1 h2 h3 h4 hne) hv hv'
  have hmeets : MeetsOnlyInEnds R (clusterVerts p a b) → (∀ v ∈ R, v ∈ (p.S i).verts → v = x) ∧
      (∀ v ∈ R, v ∈ (p.S (i + 1)).verts → v = y) := by
    intro hm
    constructor
    · intro v hv hvS
      rcases hm v hv (mem_clusterVerts.2 ⟨i, hai, hib.le, hvS⟩) with h | h
      · exact Paper.Lib.StartsAt.unique h hxs
      · have := Paper.Lib.EndsAt.unique h hye
        subst this
        exact absurd (hdisj' i (i + 1) hai hib.le (by omega) hib v hvS hyS) (by omega)
    · intro v hv hvS
      rcases hm v hv (mem_clusterVerts.2 ⟨i + 1, by omega, hib, hvS⟩) with h | h
      · have := Paper.Lib.StartsAt.unique h hxs
        subst this
        exact absurd (hdisj' i (i + 1) hai hib.le (by omega) hib v hxS hvS) (by omega)
      · exact Paper.Lib.EndsAt.unique h hye
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨h1, h2, h3⟩ v hv hvc
    obtain ⟨h, ha, hb, hvS⟩ := mem_clusterVerts.1 hvc
    by_cases hhi : h = i
    · subst hhi
      exact (Paper.Lib.internallyDisjoint_iff hnd).1 h1 v hv hvS
    by_cases hhi1 : h = i + 1
    · subst hhi1
      exact (Paper.Lib.internallyDisjoint_iff hnd).1 h2 v hv hvS
    exact absurd hvS (Finset.disjoint_left.1 (h3 h ha hb hhi hhi1) (List.mem_toFinset.2 hv))
  · intro hm
    have hends : ∀ v ∈ R, v ∈ clusterVerts p a b → v = x ∨ v = y := by
      intro v hv hvc
      rcases hm v hv hvc with h | h
      · exact Or.inl (Paper.Lib.StartsAt.unique h hxs)
      · exact Or.inr (Paper.Lib.EndsAt.unique h hye)
    refine ⟨?_, ?_, ?_⟩
    · rw [Paper.Lib.internallyDisjoint_iff hnd]
      intro v hv hvS
      exact hm v hv (mem_clusterVerts.2 ⟨i, hai, hib.le, hvS⟩)
    · rw [Paper.Lib.internallyDisjoint_iff hnd]
      intro v hv hvS
      exact hm v hv (mem_clusterVerts.2 ⟨i + 1, by omega, hib, hvS⟩)
    · intro h ha hb hhi hhi1
      rw [Finset.disjoint_left]
      intro v hv hvS
      rw [List.mem_toFinset] at hv
      rcases hends v hv (mem_clusterVerts.2 ⟨h, ha, hb, hvS⟩) with rfl | rfl
      · exact hhi (hdisj' h i ha hb hai hib.le v hvS hxS)
      · exact hhi1 (hdisj' h (i + 1) ha hb (by omega) hib v hvS hyS)
  · intro hm
    obtain ⟨hm1, hm2⟩ := hmeets hm
    refine ⟨fun x' hx' => ?_, fun y' hy' => ?_⟩
    · rw [Paper.Lib.StartsAt.unique hx' hxs]
      ext v
      simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton]
      exact ⟨fun ⟨hv, hvS⟩ => hm1 v hv hvS, fun h => h ▸ ⟨Paper.Lib.StartsAt.mem hxs, hxS⟩⟩
    · rw [Paper.Lib.EndsAt.unique hy' hye]
      ext v
      simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton]
      exact ⟨fun ⟨hv, hvS⟩ => hm2 v hv hvS, fun h => h ▸ ⟨Paper.Lib.EndsAt.mem hye, hyS⟩⟩

theorem obs_wl_basic.i_particular (hi : Paper.Statements.obs_wl_basic.i) :
    Paper.Statements.obs_wl_basic.i_particular := by
  intro V _ D p w a b hp i hai hib R hR
  have hcl : IsWLClusters D p w a b := ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
  obtain ⟨hlink, -, hcond⟩ := hp.2.2.2.2.2.2 i hai hib
  exact ((hi V D p w a b hcl i hai hib R (hlink.1.1 R hR) (hlink.2 R hR)).1.1 (hcond R hR))

theorem obs_wl_basic.ii : Paper.Statements.obs_wl_basic.ii := by
  intro V _ D p w a b hp i j hai hij hjb
  obtain ⟨hw, -, hsub, hdisj, hint, hldisj, hlink⟩ := hp
  refine ⟨hw, hij, fun h h1 h2 => hsub h (by omega) (by omega),
    fun h h' h1 h2 h3 h4 hne => hdisj h h' (by omega) (by omega) (by omega) (by omega) hne,
    fun h h1 h2 => hint h (by omega) (by omega),
    fun g g' h1 h2 h3 h4 hne => hldisj g g' (by omega) (by omega) (by omega) (by omega) hne,
    fun g h1 h2 => ?_⟩
  obtain ⟨hl, hc, hQ⟩ := hlink g (by omega) (by omega)
  refine ⟨hl, hc, fun Q hQ' => ?_⟩
  obtain ⟨q1, q2, q3⟩ := hQ Q hQ'
  exact ⟨q1, q2, fun h h1 h2 h3 h4 => q3 h (by omega) (by omega) h3 h4⟩

theorem obs_wl_basic.iii (hsuper : Paper.Statements.obs_linked.ii) :
    Paper.Statements.obs_wl_basic.iii := by
  intro V _ D F p w a b hFD
  refine ⟨fun hp => ?_, fun hp hU => ?_, fun hg => ?_⟩
  · obtain ⟨hw, hab, hsub, hdisj, hint, hldisj, hlink⟩ := hp
    refine ⟨hw, hab, fun i h1 h2 => Paper.Lib.IsSubgraph.trans (hsub i h1 h2) hFD, hdisj, hint,
      hldisj, fun i h1 h2 => ?_⟩
    obtain ⟨hl, hc, hQ⟩ := hlink i h1 h2
    exact ⟨Paper.Lib.IsXYLinkage.mono hFD hl, hc, hQ⟩
  · obtain ⟨hw, hab, hsub, hdisj, hint, hldisj, hlink⟩ := hp
    refine ⟨hw, hab, fun i h1 h2 => Paper.Lib.IsSubgraph.trans
      (cluster_isSubgraph_part p h1 h2) hU, hdisj, hint, hldisj, fun i h1 h2 => ?_⟩
    obtain ⟨hl, hc, hQ⟩ := hlink i h1 h2
    refine ⟨⟨⟨fun Q hQ' => ?_, hl.1.2⟩, hl.2⟩, hc, hQ⟩
    have hpath := hl.1.1 Q hQ'
    have hsubQ : (listGraph Q).IsSubgraph F :=
      Paper.Lib.IsSubgraph.trans (listGraph_isSubgraph_part p h1 h2 hQ') hU
    refine ⟨⟨hpath.1.1, fun v hv => hsubQ.1 (Paper.Lib.mem_listGraph_verts.2 hv), ?_⟩, hpath.2⟩
    rw [Paper.Lib.isChain_iff_listArcs]
    intro e he
    exact hsubQ.2 (Paper.Lib.mem_listGraph_arcs.2 ⟨he, Paper.Lib.IsWalk.fst_ne_snd hpath.1 he⟩)
  · obtain ⟨hp, hgood⟩ := hg
    refine ⟨?_, ?_⟩
    · obtain ⟨hw, hab, hsub, hdisj, hint, hldisj, hlink⟩ := hp
      refine ⟨hw, hab, fun i h1 h2 => Paper.Lib.IsSubgraph.trans (hsub i h1 h2) hFD, hdisj, hint,
        hldisj, fun i h1 h2 => ?_⟩
      obtain ⟨hl, hc, hQ⟩ := hlink i h1 h2
      exact ⟨Paper.Lib.IsXYLinkage.mono hFD hl, hc, hQ⟩
    · have hB : p.B b ⊆ F.verts :=
        fun v hv => (hp.2.2.1 b hp.2.1 le_rfl).1 ((hp.2.2.2.2.1 b hp.2.1 le_rfl).2.1 hv)
      have hA : p.A a ⊆ F.verts :=
        fun v hv => (hp.2.2.1 a le_rfl hp.2.1).1 ((hp.2.2.2.2.1 a le_rfl hp.2.1).1 hv)
      exact (hsuper V F D (p.B b) (p.A a) hFD hB hA).1 hgood


theorem sec_prelim_wl.index_shift : Paper.Statements.sec_prelim_wl.index_shift := by
  intro V _ D p w a b
  have hpath : IsWLPath D p w a b ↔ a ≤ b ∧ IsWLPath D (p.shift a) w 0 (b - a) := by
    constructor
    · intro hp
      obtain ⟨hw, hab, hsub, hdisj, hint, hldisj, hlink⟩ := hp
      refine ⟨hab, hw, Nat.zero_le _, fun i _ hi => hsub (i + a) (by omega) (by omega),
        fun i j _ hi _ hj hij => hdisj (i + a) (j + a) (by omega) (by omega) (by omega) (by omega)
          (by omega),
        fun i _ hi => hint (i + a) (by omega) (by omega),
        fun i j _ hi _ hj hij => hldisj (i + a) (j + a) (by omega) (by omega) (by omega)
          (by omega) (by omega), fun i _ hi => ?_⟩
      obtain ⟨hl, hc, hQ⟩ := hlink (i + a) (by omega) (by omega)
      simp only [WLData.shift]
      rw [show i + 1 + a = i + a + 1 by omega]
      refine ⟨hl, hc, fun Q hQ' => ?_⟩
      obtain ⟨q1, q2, q3⟩ := hQ Q hQ'
      exact ⟨q1, q2, fun h _ hh hhi hhi1 => q3 (h + a) (by omega) (by omega) (by omega) (by omega)⟩
    · rintro ⟨hab, hp⟩
      obtain ⟨hw, -, hsub, hdisj, hint, hldisj, hlink⟩ := hp
      simp only [WLData.shift] at hsub hdisj hint hldisj hlink
      refine ⟨hw, hab, fun i hi1 hi2 => ?_, fun i j hi1 hi2 hj1 hj2 hij => ?_,
        fun i hi1 hi2 => ?_, fun i j hi1 hi2 hj1 hj2 hij => ?_, fun i hi1 hi2 => ?_⟩
      · have := hsub (i - a) (Nat.zero_le _) (by omega)
        rwa [Nat.sub_add_cancel hi1] at this
      · have := hdisj (i - a) (j - a) (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)
          (by omega)
        rwa [Nat.sub_add_cancel hi1, Nat.sub_add_cancel hj1] at this
      · have := hint (i - a) (Nat.zero_le _) (by omega)
        rwa [Nat.sub_add_cancel hi1] at this
      · have := hldisj (i - a) (j - a) (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)
          (by omega)
        rwa [Nat.sub_add_cancel hi1, Nat.sub_add_cancel hj1] at this
      · obtain ⟨hl, hc, hQ⟩ := hlink (i - a) (Nat.zero_le _) (by omega)
        rw [show i - a + 1 + a = i + 1 by omega, Nat.sub_add_cancel hi1] at hl
        rw [Nat.sub_add_cancel hi1] at hc hQ
        refine ⟨hl, hc, fun Q hQ' => ?_⟩
        obtain ⟨q1, q2, q3⟩ := hQ Q hQ'
        rw [show i - a + 1 + a = i + 1 by omega] at q2
        refine ⟨q1, q2, fun h hh1 hh2 hhi hhi1 => ?_⟩
        have := q3 (h - a) (Nat.zero_le _) (by omega) (by omega) (by omega)
        rwa [Nat.sub_add_cancel hh1] at this
  refine ⟨hpath, ?_, ?_⟩
  · constructor
    · rintro ⟨hp, hg⟩
      obtain ⟨hab, hp'⟩ := hpath.1 hp
      refine ⟨hab, hp', ?_⟩
      simp only [WLData.shift]
      rwa [Nat.sub_add_cancel hab, Nat.zero_add]
    · rintro ⟨hab, hp', hg⟩
      refine ⟨hpath.2 ⟨hab, hp'⟩, ?_⟩
      simp only [WLData.shift] at hg
      rwa [Nat.sub_add_cancel hab, Nat.zero_add] at hg
  · intro i j
    refine Paper.Lib.Digraph.ext' ?_ ?_
    · ext v
      simp only [mem_part_verts, WLData.shift]
      constructor
      · rintro (⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, hQ, hv⟩)
        · exact Or.inl ⟨h + a, by omega, by omega, h3⟩
        · exact Or.inr ⟨g + a, by omega, by omega, Q, hQ, hv⟩
      · rintro (⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, hQ, hv⟩)
        · refine Or.inl ⟨h - a, by omega, by omega, ?_⟩
          rwa [Nat.sub_add_cancel (by omega : a ≤ h)]
        · refine Or.inr ⟨g - a, by omega, by omega, Q, ?_, hv⟩
          rwa [Nat.sub_add_cancel (by omega : a ≤ g)]
    · ext e
      simp only [mem_part_arcs, WLData.shift]
      constructor
      · rintro (⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, hQ, hv⟩)
        · exact Or.inl ⟨h + a, by omega, by omega, h3⟩
        · exact Or.inr ⟨g + a, by omega, by omega, Q, hQ, hv⟩
      · rintro (⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, hQ, hv⟩)
        · refine Or.inl ⟨h - a, by omega, by omega, ?_⟩
          rwa [Nat.sub_add_cancel (by omega : a ≤ h)]
        · refine Or.inr ⟨g - a, by omega, by omega, Q, ?_, hv⟩
          rwa [Nat.sub_add_cancel (by omega : a ≤ g)]

theorem lem_consecutive (hcited : Paper.Cited.HKMM26a_lem_8_4)
    (heq : Paper.Statements.lem_consecutive.case_eq)
    (hshift : Paper.Statements.sec_prelim_wl.index_shift) : Paper.Statements.lem_consecutive := by
  intro V _ D p w a b hp i j hai hij hjb
  rcases hij.lt_or_eq with hlt | rfl
  · obtain ⟨⟨h1, -⟩, -, hpart⟩ := hshift V D p w a b
    obtain ⟨-, hp'⟩ := h1 hp
    have := hcited V D (p.shift a) w (b - a) hp' (i - a) (j - a) (by omega) (by omega)
    rw [hpart] at this
    simp only [WLData.shift] at this
    rwa [Nat.sub_add_cancel hai, Nat.sub_add_cancel (by omega : a ≤ j)] at this
  · exact heq V D p w a b hp i hai hjb


/-- Justification of `rem:restrict`, line 3538, first part: the clusters are the original ones, and the
new interfaces and linkages are subsets of the original ones (`st(𝓟'_i) ⊆ st(𝓟_i) ⊆ B(S_i)`,
`en(𝓟'_i) ⊆ en(𝓟_i) ⊆ A(S_{i+1})`), so the disjointness conditions of `def:wl-path` are retained. -/
theorem rem_restrict.step_disjoint : Paper.Statements.rem_restrict.step_disjoint := by
  intro V _ D p q w w' a b hp hq
  obtain ⟨-, -, -, hdisj, hint, hldisj, hlink⟩ := hp
  obtain ⟨-, -, hS, hAa, -, hBb, -, hP⟩ := hq
  have hA : ∀ i, a ≤ i → i ≤ b → q.A i ⊆ p.A i := by
    intro i hi1 hi2
    rcases hi1.lt_or_eq with hlt | rfl
    · obtain ⟨hPs, -, -, hPe⟩ := hP (i - 1) (by omega) (by omega)
      rw [show i - 1 + 1 = i by omega] at hPe
      obtain ⟨hl, -, -⟩ := hlink (i - 1) (by omega) (by omega)
      rw [show i - 1 + 1 = i by omega] at hl
      rw [hPe]
      exact le_trans (Paper.Lib.ends_mono hPs) (Paper.Lib.IsXYLinkage.ends_subset hl)
    · exact hAa
  have hB : ∀ i, a ≤ i → i ≤ b → q.B i ⊆ p.B i := by
    intro i hi1 hi2
    rcases hi2.lt_or_eq with hlt | rfl
    · obtain ⟨hPs, -, hPb, -⟩ := hP i hi1 hlt
      obtain ⟨hl, -, -⟩ := hlink i hi1 hlt
      rw [hPb]
      exact le_trans (Paper.Lib.starts_mono hPs) (Paper.Lib.IsXYLinkage.starts_subset hl)
    · exact hBb
  refine ⟨fun i j h1 h2 h3 h4 hij => (hS i h1 h2) ▸ (hS j h3 h4) ▸ hdisj i j h1 h2 h3 h4 hij,
    fun i h1 h2 => ⟨hA i h1 h2, hB i h1 h2,
      Disjoint.mono (hA i h1 h2) (hB i h1 h2) (hint i h1 h2).2.2.1⟩,
    fun i j h1 h2 h3 h4 hij => ?_, fun i h1 h2 Q hQ' => ?_⟩
  · obtain ⟨hPs, -, -, -⟩ := hP i h1 h2
    obtain ⟨hPs', -, -, -⟩ := hP j h3 h4
    exact Disjoint.mono (Paper.Lib.linkVerts_mono hPs) (Paper.Lib.linkVerts_mono hPs')
      (hldisj i j h1 h2 h3 h4 hij)
  · obtain ⟨hPs, -, -, -⟩ := hP i h1 h2
    obtain ⟨-, -, hQ⟩ := hlink i h1 h2
    obtain ⟨q1, q2, q3⟩ := hQ Q (hPs hQ')
    rw [hS i h1 h2.le, hS (i + 1) (by omega) h2]
    refine ⟨q1, q2, fun h hh1 hh2 hhi hhi1 => ?_⟩
    rw [hS h hh1 hh2]
    exact q3 h hh1 hh2 hhi hhi1

/-- `rem:restrict` from the two parts of its justification (line 3538): the disjointness conditions are
retained (`rem_restrict.step_disjoint`), and well-linkedness is inherited by subsets (`obs_linked.i`).
Tacit use of `sec_prelim_digraphs.linkage_card`: the new interfaces `st(𝓟'_i)`, `en(𝓟'_i)` have size
`|𝓟'_i| = w'`. -/
theorem rem_restrict (hstep : Paper.Statements.rem_restrict.step_disjoint)
    (hsub : Paper.Statements.obs_linked.i)
    (hcard : Paper.Statements.sec_prelim_digraphs.linkage_card) : Paper.Statements.rem_restrict := by
  intro V _ D p q w w' a b hp hq
  obtain ⟨hsd, hsi, hsl, hsq⟩ := hstep V D p q w w' a b hp hq
  obtain ⟨hw, hab, hsubg, hdisj, hint, hldisj, hlink⟩ := hp
  obtain ⟨hw1, hww, hS, hAa, hAc, hBb, hBc, hP⟩ := hq
  -- the new interfaces have size `w'`
  have hAc' : ∀ i, a ≤ i → i ≤ b → (q.A i).card = w' := by
    intro i hi1 hi2
    rcases hi1.lt_or_eq with hlt | rfl
    · obtain ⟨hPs, hPc, -, hPe⟩ := hP (i - 1) (by omega) (by omega)
      rw [show i - 1 + 1 = i by omega] at hPe
      obtain ⟨hl, -, -⟩ := hlink (i - 1) (by omega) (by omega)
      rw [hPe, (hcard V D _ (Paper.Lib.IsLinkage.subset hl.1 hPs)).2, hPc]
    · exact hAc
  have hBc' : ∀ i, a ≤ i → i ≤ b → (q.B i).card = w' := by
    intro i hi1 hi2
    rcases hi2.lt_or_eq with hlt | rfl
    · obtain ⟨hPs, hPc, hPb, -⟩ := hP i hi1 hlt
      obtain ⟨hl, -, -⟩ := hlink i hi1 hlt
      rw [hPb, (hcard V D _ (Paper.Lib.IsLinkage.subset hl.1 hPs)).1, hPc]
    · exact hBc
  have hpath : IsWLPath D q w' a b := by
    refine ⟨hw1, hab, fun i h1 h2 => (hS i h1 h2) ▸ hsubg i h1 h2, hsd,
      fun i h1 h2 => ?_, hsl, fun i h1 h2 => ?_⟩
    · obtain ⟨hAs, hBs, -, -, -, hwl⟩ := hint i h1 h2
      obtain ⟨hAi, hBi, hABd⟩ := hsi i h1 h2
      rw [hS i h1 h2]
      exact ⟨le_trans hAi hAs, le_trans hBi hBs, hABd, hAc' i h1 h2, hBc' i h1 h2,
        (hsub V (p.S i) (p.A i) (p.B i) hAs hBs).1 hwl _ hAi _ hBi⟩
    · obtain ⟨hPs, hPc, hPb, hPe⟩ := hP i h1 h2
      obtain ⟨hl, -, -⟩ := hlink i h1 h2
      refine ⟨⟨Paper.Lib.IsLinkage.subset hl.1 hPs, fun Q hQ' => ?_⟩, hPc, hsq i h1 h2⟩
      obtain ⟨x, hx⟩ := Paper.Lib.exists_startsAt (hl.1.1 Q (hPs hQ')).1.1
      obtain ⟨y, hy⟩ := Paper.Lib.exists_endsAt (hl.1.1 Q (hPs hQ')).1.1
      refine ⟨⟨x, ?_, hx⟩, ⟨y, ?_, hy⟩⟩
      · rw [hPb]; exact Paper.Lib.mem_starts_of_startsAt hQ' hx
      · rw [hPe]; exact Paper.Lib.mem_ends_of_endsAt hQ' hy
  refine ⟨hpath, ⟨?_, ?_⟩, ?_⟩
  · intro v hv
    rcases mem_part_verts.1 hv with ⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, hQ, hvQ⟩
    · rw [hS h h1 h2] at h3
      exact mem_part_verts.2 (Or.inl ⟨h, h1, h2, h3⟩)
    · exact mem_part_verts.2 (Or.inr ⟨g, h1, h2, Q, (hP g h1 h2).1 hQ, hvQ⟩)
  · intro e he
    rcases mem_part_arcs.1 he with ⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, hQ, heQ⟩
    · rw [hS h h1 h2] at h3
      exact mem_part_arcs.2 (Or.inl ⟨h, h1, h2, h3⟩)
    · exact mem_part_arcs.2 (Or.inr ⟨g, h1, h2, Q, (hP g h1 h2).1 hQ, heQ⟩)
  · rintro ⟨-, hgood⟩
    refine ⟨hpath, ?_⟩
    have hBD : p.B b ⊆ D.verts :=
      fun v hv => (hsubg b hab le_rfl).1 ((hint b hab le_rfl).2.1 hv)
    have hAD : p.A a ⊆ D.verts :=
      fun v hv => (hsubg a le_rfl hab).1 ((hint a le_rfl hab).1 hv)
    exact (hsub V D (p.B b) (p.A a) hBD hAD).1 hgood _ hBb _ hAa

theorem rem_restrict.exists : Paper.Statements.rem_restrict.exists := by
  intro V _ D p w w' a b hp hw1 hww
  classical
  have h3 : ∀ A' B' : Finset V, A' ⊆ p.A a → A'.card = w' → B' ⊆ p.B b → B'.card = w' →
      ∀ P' : ℕ → Finset (List V), (∀ i, a ≤ i → i < b → P' i ⊆ p.P i ∧ (P' i).card = w') →
      ∃ q : WLData V, IsConsistentRestriction p q w w' a b ∧ q.A a = A' ∧ q.B b = B' ∧
        ∀ i, a ≤ i → i < b → q.P i = P' i := by
    intro A' B' hA' hA'c hB' hB'c P' hP'
    refine ⟨⟨p.S, fun i => if i = a then A' else ends (P' (i - 1)),
      fun i => if i = b then B' else starts (P' i), P'⟩, ⟨hw1, hww, fun _ _ _ => rfl, ?_, ?_, ?_, ?_,
        fun i h1 h2 => ⟨(hP' i h1 h2).1, (hP' i h1 h2).2, ?_, ?_⟩⟩, ?_, ?_, fun _ _ _ => rfl⟩
    · simpa using hA'
    · simpa using hA'c
    · simpa using hB'
    · simpa using hB'c
    · simp [Nat.ne_of_lt h2]
    · simp only [show i + 1 ≠ a by omega, ite_false, Nat.add_sub_cancel]
    · simp
    · simp
  have hAex := Finset.exists_subset_card_eq (s := p.A a) (n := w')
    (by rw [(hp.2.2.2.2.1 a le_rfl hp.2.1).2.2.2.1]; exact hww)
  have hBex := Finset.exists_subset_card_eq (s := p.B b) (n := w')
    (by rw [(hp.2.2.2.2.1 b hp.2.1 le_rfl).2.2.2.2.1]; exact hww)
  have hPex : ∀ i, ∃ P' : Finset (List V), a ≤ i → i < b → P' ⊆ p.P i ∧ P'.card = w' := by
    intro i
    by_cases hi : a ≤ i ∧ i < b
    · obtain ⟨P', h1, h2⟩ := Finset.exists_subset_card_eq (s := p.P i) (n := w')
        (by rw [(hp.2.2.2.2.2.2 i hi.1 hi.2).2.1]; exact hww)
      exact ⟨P', fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose P' hP' using hPex
  obtain ⟨A', hA', hA'c⟩ := hAex
  obtain ⟨B', hB', hB'c⟩ := hBex
  refine ⟨⟨A', B', P', hA', hA'c, hB', hB'c, fun i h1 h2 => hP' i h1 h2⟩, ?_, h3⟩
  obtain ⟨q, hq, -⟩ := h3 A' B' hA' hA'c hB' hB'c P' (fun i h1 h2 => hP' i h1 h2)
  exact ⟨q, hq⟩


/-- Justification of `lem:reverse`, line 3547, first part: reversal preserves disjointness. The
reversed linkages have the same vertex sets (`sec_prelim_digraphs.linkage_rev`), and a reversed path
has the same vertices and the same inner vertices (`sec_prelim_digraphs.rev_path`, line 3254); the
reversed clusters have the same vertex sets as the original ones. -/
theorem lem_reverse.step_disjoint (hlrev : Paper.Statements.sec_prelim_digraphs.linkage_rev)
    (hprev : Paper.Statements.sec_prelim_digraphs.rev_path) :
    Paper.Statements.lem_reverse.step_disjoint := by
  intro V _ D p w a b hp
  obtain ⟨-, -, -, hdisj, hint, hldisj, hlink⟩ := hp
  refine ⟨fun i j h1 h2 h3 h4 hij => ?_, fun i h1 h2 => ?_, fun i j h1 h2 h3 h4 hij => ?_,
    fun i h1 h2 => ?_⟩
  · exact hdisj (a + b - i) (a + b - j) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact (hint (a + b - i) (by omega) (by omega)).2.2.1.symm
  · obtain ⟨hl, -, -⟩ := hlink (a + b - 1 - i) (by omega) (by omega)
    obtain ⟨hl', -, -⟩ := hlink (a + b - 1 - j) (by omega) (by omega)
    show Disjoint (linkVerts (linkRev (p.P (a + b - 1 - i))))
      (linkVerts (linkRev (p.P (a + b - 1 - j))))
    rw [(hlrev V D _ _ _ hl).2.2, (hlrev V D _ _ _ hl').2.2]
    exact hldisj _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro Q' hQ'
    obtain ⟨hl, -, hQ⟩ := hlink (a + b - 1 - i) (by omega) (by omega)
    change Q' ∈ linkRev (p.P (a + b - 1 - i)) at hQ'
    show InternallyDisjoint Q' (p.S (a + b - i)).rev ∧
        InternallyDisjoint Q' (p.S (a + b - (i + 1))).rev ∧
        ∀ h, a ≤ h → h ≤ b → h ≠ i → h ≠ i + 1 → Disjoint Q'.toFinset (p.S (a + b - h)).rev.verts
    rw [show a + b - (i + 1) = a + b - 1 - i by omega,
      show a + b - i = a + b - 1 - i + 1 by omega]
    rw [Paper.Lib.mem_linkRev] at hQ'
    obtain ⟨q1, q2, q3⟩ := hQ _ hQ'
    have hQpath := hl.1.1 _ hQ'
    obtain ⟨-, -, -, hvert, hinner⟩ := hprev V D _ hQpath
    simp only [walkRev, List.reverse_reverse] at hvert hinner
    refine ⟨?_, ?_, fun h hh1 hh2 hhi hhi1 => ?_⟩
    · rw [InternallyDisjoint, Paper.Lib.Digraph.rev_verts, hinner]
      exact q2
    · rw [InternallyDisjoint, Paper.Lib.Digraph.rev_verts, hinner]
      exact q1
    · rw [Paper.Lib.Digraph.rev_verts, hvert]
      exact q3 (a + b - h) (by omega) (by omega) (by omega) (by omega)

/-- `lem:reverse` from the two parts of its justification (line 3547): reversal preserves disjointness
(`lem_reverse.step_disjoint`) and, by `obs:linked` (iii), reverses every well-linkedness relation
(`obs_linked.iii`). Tacit uses: each reversed cluster `S^rev` is a subgraph of `D^rev`
(`sec_prelim_digraphs.rev_subgraph`, line 3252), and each reversed linkage `𝓟^rev` is a linkage of
`D^rev` of the same order between the exchanged interfaces (`sec_prelim_digraphs.linkage_rev`). -/
theorem lem_reverse (hdis : Paper.Statements.lem_reverse.step_disjoint)
    (hwl : Paper.Statements.obs_linked.iii)
    (hlrev : Paper.Statements.sec_prelim_digraphs.linkage_rev)
    (hrsub : Paper.Statements.sec_prelim_digraphs.rev_subgraph) : Paper.Statements.lem_reverse := by
  intro V _ D p w a b hp
  obtain ⟨hsd, hsi, hsl, hsq⟩ := hdis V D p w a b hp
  obtain ⟨hw, hab, hsubg, hdisj, hint, hldisj, hlink⟩ := hp
  have hpath : IsWLPath D.rev (p.reverse a b) w a b := by
    refine ⟨hw, hab, fun i h1 h2 => ?_, hsd, fun i h1 h2 => ?_, hsl, fun i h1 h2 => ?_⟩
    · exact Paper.Lib.IsSubgraph.rev hrsub (hsubg (a + b - i) (by omega) (by omega))
    · obtain ⟨hAs, hBs, -, hAc, hBc, hwli⟩ := hint (a + b - i) (by omega) (by omega)
      exact ⟨hBs, hAs, hsi i h1 h2, hBc, hAc,
        (hwl V (p.S (a + b - i)) (p.A (a + b - i)) (p.B (a + b - i)) hAs hBs).1 hwli⟩
    · obtain ⟨hl, hc, -⟩ := hlink (a + b - 1 - i) (by omega) (by omega)
      obtain ⟨hl', hc', -⟩ := hlrev V D _ _ _ hl
      refine ⟨?_, ?_, hsq i h1 h2⟩
      · show IsXYLinkage D.rev (p.A (a + b - i)) (p.B (a + b - (i + 1)))
          (linkRev (p.P (a + b - 1 - i)))
        rw [show a + b - (i + 1) = a + b - 1 - i by omega,
          show a + b - i = a + b - 1 - i + 1 by omega]
        exact hl'
      · show (linkRev (p.P (a + b - 1 - i))).card = w
        rw [hc', hc]
  refine ⟨hpath, ?_, ?_⟩
  · refine Paper.Lib.Digraph.ext' ?_ ?_
    · ext v
      rw [Paper.Lib.Digraph.rev_verts, mem_part_verts, mem_part_verts]
      constructor
      · rintro (⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, hQ, hv⟩)
        · exact Or.inl ⟨a + b - h, by omega, by omega, h3⟩
        · change Q ∈ linkRev (p.P (a + b - 1 - g)) at hQ
          rw [Paper.Lib.mem_linkRev] at hQ
          exact Or.inr ⟨a + b - 1 - g, by omega, by omega, Q.reverse, hQ, List.mem_reverse.2 hv⟩
      · rintro (⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, hQ, hv⟩)
        · refine Or.inl ⟨a + b - h, by omega, by omega, ?_⟩
          change v ∈ (p.S (a + b - (a + b - h))).rev.verts
          rwa [show a + b - (a + b - h) = h by omega]
        · refine Or.inr ⟨a + b - 1 - g, by omega, by omega, Q.reverse, ?_, List.mem_reverse.2 hv⟩
          change Q.reverse ∈ linkRev (p.P (a + b - 1 - (a + b - 1 - g)))
          rw [show a + b - 1 - (a + b - 1 - g) = g by omega]
          exact Paper.Lib.reverse_mem_linkRev hQ
    · ext e
      rw [Paper.Lib.Digraph.mem_rev_arcs, mem_part_arcs, mem_part_arcs]
      constructor
      · rintro (⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, hQ, he⟩)
        · exact Or.inl ⟨a + b - h, by omega, by omega, Paper.Lib.Digraph.mem_rev_arcs.1 h3⟩
        · change Q ∈ linkRev (p.P (a + b - 1 - g)) at hQ
          rw [Paper.Lib.mem_linkRev] at hQ
          refine Or.inr ⟨a + b - 1 - g, by omega, by omega, Q.reverse, hQ, ?_⟩
          rw [Paper.Lib.listGraph_reverse, Paper.Lib.Digraph.mem_rev_arcs, Prod.swap_swap]
          exact he
      · rintro (⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, hQ, he⟩)
        · refine Or.inl ⟨a + b - h, by omega, by omega, ?_⟩
          change e ∈ (p.S (a + b - (a + b - h))).rev.arcs
          rw [show a + b - (a + b - h) = h by omega, Paper.Lib.Digraph.mem_rev_arcs]
          exact h3
        · refine Or.inr ⟨a + b - 1 - g, by omega, by omega, Q.reverse, ?_, ?_⟩
          · change Q.reverse ∈ linkRev (p.P (a + b - 1 - (a + b - 1 - g)))
            rw [show a + b - 1 - (a + b - 1 - g) = g by omega]
            exact Paper.Lib.reverse_mem_linkRev hQ
          · rw [Paper.Lib.listGraph_reverse, Paper.Lib.Digraph.mem_rev_arcs]
            exact he
  · have hBD : p.B b ⊆ D.verts :=
      fun v hv => (hsubg b hab le_rfl).1 ((hint b hab le_rfl).2.1 hv)
    have hAD : p.A a ⊆ D.verts :=
      fun v hv => (hsubg a le_rfl hab).1 ((hint a le_rfl hab).1 hv)
    have hiff := hwl V D (p.B b) (p.A a) hBD hAD
    have e1 : (p.reverse a b).B b = p.A a := by
      show p.A (a + b - b) = p.A a
      rw [Nat.add_sub_cancel]
    have e2 : (p.reverse a b).A a = p.B b := by
      show p.B (a + b - a) = p.B b
      rw [Nat.add_sub_cancel_left]
    constructor
    · rintro ⟨-, hg⟩
      rw [e1, e2] at hg
      exact ⟨⟨hw, hab, hsubg, hdisj, hint, hldisj, hlink⟩, hiff.2 hg⟩
    · rintro ⟨-, hg⟩
      refine ⟨hpath, ?_⟩
      rw [e1, e2]
      exact hiff.1 hg


theorem rem_cycle.step_path_linkages : Paper.Statements.rem_cycle.step_path_linkages := by
  intro V _ D p w ℓ hc
  obtain ⟨hℓ, hp, -, -, -⟩ := hc
  obtain ⟨-, -, -, -, -, hldisj, hlink⟩ := hp
  refine ⟨fun i j hi hj hij => hldisj i j (Nat.zero_le _) hi (Nat.zero_le _) hj hij,
    fun i hi Q hQ => ?_⟩
  obtain ⟨-, -, hQc⟩ := hlink i (Nat.zero_le _) hi
  obtain ⟨q1, q2, q3⟩ := hQc Q hQ
  rw [Nat.mod_eq_of_lt (by omega : i + 1 < ℓ)]
  exact ⟨q1, q2, fun h hh hhi hhi1 => q3 h (Nat.zero_le _) (by omega) hhi hhi1⟩

theorem rem_cycle.step_return_meets : Paper.Statements.rem_cycle.step_return_meets := by
  intro V _ D p w ℓ hc R hR v hv hvin
  obtain ⟨hℓ, -, hret, -, hmeet⟩ := hc
  have hvpart : v ∈ (p.part 0 (ℓ - 1)).verts := by
    rcases hvin with h | h
    · obtain ⟨k, hk1, hk2, hk3⟩ := mem_clusterVerts.1 h
      exact mem_part_verts.2 (Or.inl ⟨k, hk1, hk2, hk3⟩)
    · obtain ⟨g, hg, hvg⟩ := Finset.mem_biUnion.1 h
      obtain ⟨Q, hQ, hvQ⟩ := Paper.Lib.mem_linkVerts.1 hvg
      exact mem_part_verts.2 (Or.inr ⟨g, Nat.zero_le _, Finset.mem_range.1 hg, Q, hQ, hvQ⟩)
  rcases hmeet R hR v hv hvpart with h | h
  · exact Or.inl ⟨h, Paper.Lib.IsXYPath.startsAt_mem (hret.2 R hR) h⟩
  · exact Or.inr ⟨h, Paper.Lib.IsXYPath.endsAt_mem (hret.2 R hR) h⟩

theorem rem_cycle.step_interfaces : Paper.Statements.rem_cycle.step_interfaces := by
  intro V _ D p w a b hp i j hi1 hi2 hj1 hj2
  obtain ⟨-, -, -, hdisj, hint, -, -⟩ := hp
  obtain ⟨hAs, hBs, hABd, -⟩ := hint i hi1 hi2
  obtain ⟨hAs', hBs', -⟩ := hint j hj1 hj2
  by_cases hij : i = j
  · subst hij
    exact ⟨hABd, fun h => absurd rfl h⟩
  · have hd := hdisj i j hi1 hi2 hj1 hj2 hij
    exact ⟨Disjoint.mono hAs hBs' hd, fun _ => ⟨Disjoint.mono hAs hAs' hd, Disjoint.mono hBs hBs' hd⟩⟩

theorem rem_cycle.step_ends_off_paths (hpart : Paper.Statements.obs_wl_basic.i_particular)
    (hint : Paper.Statements.rem_cycle.step_interfaces) :
    Paper.Statements.rem_cycle.step_ends_off_paths := by
  intro V _ D p w ℓ hc R hR x y hx hy h hh R' hR'
  obtain ⟨hℓ, hp, hret, -, -⟩ := hc
  have hxB : x ∈ p.B (ℓ - 1) := Paper.Lib.IsXYPath.startsAt_mem (hret.2 R hR) hx
  have hyA : y ∈ p.A 0 := Paper.Lib.IsXYPath.endsAt_mem (hret.2 R hR) hy
  have hxS : x ∈ (p.S (ℓ - 1)).verts := (hp.2.2.2.2.1 (ℓ - 1) (Nat.zero_le _) le_rfl).2.1 hxB
  have hyS : y ∈ (p.S 0).verts := (hp.2.2.2.2.1 0 le_rfl (Nat.zero_le _)).1 hyA
  have hmeet := hpart V D p w 0 (ℓ - 1) hp h (Nat.zero_le _) hh R' hR'
  have hR'xy := (hp.2.2.2.2.2.2 h (Nat.zero_le _) hh).1.2 R' hR'
  have hI := hint V D p w 0 (ℓ - 1) hp
  constructor
  · intro hxR'
    rcases hmeet x hxR' (mem_clusterVerts.2 ⟨ℓ - 1, Nat.zero_le _, le_rfl, hxS⟩) with h1 | h1
    · have hxBh := Paper.Lib.IsXYPath.startsAt_mem hR'xy h1
      exact Finset.disjoint_left.1 ((hI h (ℓ - 1) (Nat.zero_le _) (by omega) (Nat.zero_le _) le_rfl).2
        (by omega)).2 hxBh hxB
    · have hxAh := Paper.Lib.IsXYPath.endsAt_mem hR'xy h1
      exact Finset.disjoint_left.1 (hI (h + 1) (ℓ - 1) (Nat.zero_le _) (by omega) (Nat.zero_le _)
        le_rfl).1 hxAh hxB
  · intro hyR'
    rcases hmeet y hyR' (mem_clusterVerts.2 ⟨0, le_rfl, Nat.zero_le _, hyS⟩) with h1 | h1
    · have hyBh := Paper.Lib.IsXYPath.startsAt_mem hR'xy h1
      exact Finset.disjoint_left.1 (hI 0 h le_rfl (Nat.zero_le _) (Nat.zero_le _) (by omega)).1
        hyA hyBh
    · have hyAh := Paper.Lib.IsXYPath.endsAt_mem hR'xy h1
      exact Finset.disjoint_left.1 ((hI (h + 1) 0 (Nat.zero_le _) (by omega) le_rfl
        (Nat.zero_le _)).2 (by omega)).1 hyAh hyA

theorem rem_cycle.step_conclude (hret : Paper.Statements.rem_cycle.step_return_meets)
    (hoff : Paper.Statements.rem_cycle.step_ends_off_paths) :
    Paper.Statements.rem_cycle.step_conclude := by
  intro V _ D p w ℓ hc
  have hrm := hret V D p w ℓ hc
  have hof := hoff V D p w ℓ hc
  obtain ⟨hℓ, hp, hretl, -, -⟩ := hc
  refine ⟨fun h hh => ?_, fun R hR => ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨R, hR, hvR⟩ := Paper.Lib.mem_linkVerts.1 hv
    obtain ⟨R', hR', hvR'⟩ := Paper.Lib.mem_linkVerts.1 hv'
    obtain ⟨x, hx⟩ := Paper.Lib.exists_startsAt (hretl.1.1 R hR).1.1
    obtain ⟨y, hy⟩ := Paper.Lib.exists_endsAt (hretl.1.1 R hR).1.1
    rcases hrm R hR v hvR (Or.inr (Finset.mem_biUnion.2 ⟨h, Finset.mem_range.2 hh, hv'⟩))
      with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [Paper.Lib.StartsAt.unique h1 hx] at hvR'
      exact (hof R hR x y hx hy h hh R' hR').1 hvR'
    · rw [Paper.Lib.EndsAt.unique h1 hy] at hvR'
      exact (hof R hR x y hx hy h hh R' hR').2 hvR'
  · have hnd := (hretl.1.1 R hR).2
    have hdisj := hp.2.2.2.1
    refine ⟨?_, ?_, fun h hh hh1 hh0 => ?_⟩
    · rw [Paper.Lib.internallyDisjoint_iff hnd]
      intro v hv hvS
      rcases hrm R hR v hv (Or.inl (mem_clusterVerts.2 ⟨ℓ - 1, Nat.zero_le _, le_rfl, hvS⟩))
        with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl h1
      · exact Or.inr h1
    · rw [Paper.Lib.internallyDisjoint_iff hnd]
      intro v hv hvS
      rcases hrm R hR v hv (Or.inl (mem_clusterVerts.2 ⟨0, le_rfl, Nat.zero_le _, hvS⟩))
        with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl h1
      · exact Or.inr h1
    · rw [Finset.disjoint_left]
      intro v hv hvS
      rw [List.mem_toFinset] at hv
      rcases hrm R hR v hv (Or.inl (mem_clusterVerts.2 ⟨h, Nat.zero_le _, by omega, hvS⟩))
        with ⟨-, h2⟩ | ⟨-, h2⟩
      · have := (hp.2.2.2.2.1 (ℓ - 1) (Nat.zero_le _) le_rfl).2.1 h2
        exact Finset.disjoint_left.1 (hdisj h (ℓ - 1) (Nat.zero_le _) (by omega) (Nat.zero_le _)
          le_rfl hh1) hvS this
      · have := (hp.2.2.2.2.1 0 le_rfl (Nat.zero_le _)).1 h2
        exact Finset.disjoint_left.1 (hdisj h 0 (Nat.zero_le _) (by omega) le_rfl
          (Nat.zero_le _) hh0) hvS this

theorem rem_cycle (hpl : Paper.Statements.rem_cycle.step_path_linkages)
    (hcon : Paper.Statements.rem_cycle.step_conclude) : Paper.Statements.rem_cycle := by
  intro V _ D p w ℓ hc
  obtain ⟨h1, h2⟩ := hpl V D p w ℓ hc
  obtain ⟨h3, h4⟩ := hcon V D p w ℓ hc
  have hℓ := hc.1
  have hmod : (ℓ - 1 + 1) % ℓ = 0 := by rw [Nat.sub_add_cancel hℓ, Nat.mod_self]
  refine ⟨fun i j hi hj hij => ?_, fun i hi Q hQ => ?_⟩
  · by_cases hi' : i = ℓ - 1
    · subst hi'; exact h3 j (by omega)
    by_cases hj' : j = ℓ - 1
    · subst hj'; exact (h3 i (by omega)).symm
    exact h1 i j (by omega) (by omega) hij
  · by_cases hi' : i = ℓ - 1
    · subst hi'
      rw [hmod]
      obtain ⟨q1, q2, q3⟩ := h4 Q hQ
      exact ⟨q1, q2, fun h hh hh1 hh0 => q3 h hh hh1 hh0⟩
    · exact h2 i (by omega) Q hQ

theorem def_wl_cycle.equiv_source (hcyc : Paper.Statements.rem_cycle) :
    Paper.Statements.def_wl_cycle.equiv_source := by
  intro V _ D p w ℓ
  constructor
  · intro hc
    obtain ⟨hld, hQc⟩ := hcyc V D p w ℓ hc
    obtain ⟨hℓ, hp, hretl, hretc, -⟩ := hc
    obtain ⟨hw, -, hsub, hdisj, hint, -, hlink⟩ := hp
    refine ⟨hw, hℓ, fun i hi => hsub i (Nat.zero_le _) (by omega),
      fun i j hi hj hij => hdisj i j (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) hij,
      fun i hi => hint i (Nat.zero_le _) (by omega), hld, fun i hi => ?_⟩
    refine ⟨?_, ?_, hQc i hi⟩
    · by_cases hi' : i = ℓ - 1
      · subst hi'
        rw [Nat.sub_add_cancel hℓ, Nat.mod_self]
        exact hretl
      · rw [Nat.mod_eq_of_lt (by omega : i + 1 < ℓ)]
        exact (hlink i (Nat.zero_le _) (by omega)).1
    · by_cases hi' : i = ℓ - 1
      · subst hi'; exact hretc
      · exact (hlink i (Nat.zero_le _) (by omega)).2.1
  · rintro ⟨hw, hℓ, hsub, hdisj, hint, hld, hlink⟩
    have hmod : (ℓ - 1 + 1) % ℓ = 0 := by rw [Nat.sub_add_cancel hℓ, Nat.mod_self]
    refine ⟨hℓ, ⟨hw, Nat.zero_le _, fun i _ hi => hsub i (by omega),
      fun i j _ hi _ hj hij => hdisj i j (by omega) (by omega) hij,
      fun i _ hi => hint i (by omega), fun i j _ hi _ hj hij => hld i j (by omega) (by omega) hij,
      fun i _ hi => ?_⟩, ?_, (hlink (ℓ - 1) (by omega)).2.1, fun R hR v hv hvp => ?_⟩
    · obtain ⟨hl, hc, hQ⟩ := hlink i (by omega)
      rw [Nat.mod_eq_of_lt (by omega : i + 1 < ℓ)] at hl hQ
      exact ⟨hl, hc, fun Q hQ' => ⟨(hQ Q hQ').1, (hQ Q hQ').2.1,
        fun h _ hh hhi hhi1 => (hQ Q hQ').2.2 h (by omega) hhi hhi1⟩⟩
    · have := (hlink (ℓ - 1) (by omega)).1
      rwa [hmod] at this
    · obtain ⟨-, -, hQ⟩ := hlink (ℓ - 1) (by omega)
      rw [hmod] at hQ
      obtain ⟨q1, q2, q3⟩ := hQ R hR
      have hnd := ((hlink (ℓ - 1) (by omega)).1.1.1 R hR).2
      rcases mem_part_verts.1 hvp with ⟨h, -, hh, hvS⟩ | ⟨g, -, hg, Q, hQg, hvQ⟩
      · by_cases hh1 : h = ℓ - 1
        · subst hh1; exact (Paper.Lib.internallyDisjoint_iff hnd).1 q1 v hv hvS
        by_cases hh0 : h = 0
        · subst hh0; exact (Paper.Lib.internallyDisjoint_iff hnd).1 q2 v hv hvS
        exact absurd hvS (Finset.disjoint_left.1 (q3 h (by omega) hh1 hh0) (List.mem_toFinset.2 hv))
      · exact absurd (Paper.Lib.mem_linkVerts_of_mem hQg hvQ)
          (Finset.disjoint_left.1 (hld (ℓ - 1) g (by omega) (by omega) (by omega))
            (Paper.Lib.mem_linkVerts_of_mem hR hv))


/-- Footnote to line 3731 (no proof in the paper). Each vertex `x` of `B(S_i)` reaches `A(S_{i+1})`
along its path of `𝓟_i` (a single arc); every vertex reachable from `x` in `D_{i,i+1}` is `x`, the end
of that arc, or in `B(S_{i+1})`, so `x` reaches only one vertex of `A(S_{i+1})`. Tacit uses:
`obs_full_linkage` (every vertex of `B(S_i)` starts a path of the linkage `𝓟_i` of order
`w = |B(S_i)| = |A(S_{i+1})|`) and `sec_prelim_digraphs.linkage_distinct_ends` (only one path of `𝓟_i`
starts at `x`). -/
theorem lem_consecutive.source_false_case.reach (hfull : Paper.Statements.obs_full_linkage)
    (hdist : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends) :
    Paper.Statements.lem_consecutive.source_false_case.reach := by
  intro V _ D p w a b i hp hai hib hshape hlen x hx
  obtain ⟨-, -, -, hdisj, hint, -, hlink⟩ := hp
  obtain ⟨hl, hlc, -⟩ := hlink i hai hib
  refine ⟨?_, fun y hy y' hy' hry hry' => ?_⟩
  · -- existence: the path of `𝓟_i` that starts at `x`
    have hst : starts (p.P i) = p.B i :=
      Paper.Lib.IsXYLinkage.starts_eq hfull hl (by rw [hlc, (hint i hai hib.le).2.2.2.2.1])
        (by rw [hlc, (hint (i + 1) (by omega) hib).2.2.2.1])
    rw [← hst] at hx
    obtain ⟨Q, hQ, hQs⟩ := Paper.Lib.mem_starts.1 hx
    obtain ⟨y, hy, hQe⟩ := (hl.2 Q hQ).2
    have hQpart : IsPath (p.part i (i + 1)) Q :=
      isPath_of_listGraph_isSubgraph (hl.1.1 Q hQ)
        (listGraph_isSubgraph_part p le_rfl (Nat.lt_succ_self i) hQ)
    exact ⟨y, hy, Q, hQpart, hQs, hQe⟩
  have hAi := hint i hai hib.le
  have hAi1 := hint (i + 1) (by omega) hib
  have hdS : VDisjoint (p.S i) (p.S (i + 1)) :=
    hdisj i (i + 1) hai hib.le (by omega) hib (by omega)
  have hnS : ∀ v, v ∈ (p.S i).verts → v ∈ (p.S (i + 1)).verts → False :=
    fun v h1 h2 => Finset.disjoint_left.1 hdS h1 h2
  obtain ⟨hSv, hSa⟩ := hshape i (Or.inl rfl)
  obtain ⟨hSv1, hSa1⟩ := hshape (i + 1) (Or.inr rfl)
  -- the paths of `𝓟_i` are single arcs from `B(S_i)` to `A(S_{i+1})`
  have harc : ∀ Q ∈ p.P i, ∀ e ∈ (listGraph Q).arcs, StartsAt Q e.1 ∧ EndsAt Q e.2 := by
    intro Q hQ e he
    obtain ⟨q0, q1, rfl⟩ := List.length_eq_two.1 (hlen Q hQ)
    rw [Paper.Lib.mem_listGraph_arcs] at he
    have : e = (q0, q1) := by simpa [listArcs] using he.1
    subst this
    exact ⟨by simp [StartsAt], by simp [EndsAt]⟩
  let T : V → Prop := fun v => v = x ∨ (∃ Q ∈ p.P i, StartsAt Q x ∧ EndsAt Q v) ∨ v ∈ p.B (i + 1)
  have hxS : x ∈ (p.S i).verts := hAi.2.1 hx
  have hclosed : ∀ u v, (u, v) ∈ (p.part i (i + 1)).arcs → T u → T v := by
    intro u v huv hu
    rcases mem_part_arcs.1 huv with ⟨h, h1, h2, he⟩ | ⟨g, h1, h2, Q, hQ, he⟩
    · have hh : h = i ∨ h = i + 1 := by omega
      rcases hh with rfl | rfl
      · rw [hSa, Finset.mem_product] at he
        have huS : u ∈ (p.S h).verts := hAi.1 he.1
        rcases hu with rfl | ⟨Q₀, hQ₀, -, hQ₀e⟩ | hu
        · exact absurd he.1 (Finset.disjoint_right.1 hAi.2.2.1 hx)
        · exact (hnS u huS (hAi1.1 (Paper.Lib.IsXYPath.endsAt_mem (hl.2 Q₀ hQ₀) hQ₀e))).elim
        · exact (hnS u huS (hAi1.2.1 hu)).elim
      · rw [hSa1, Finset.mem_product] at he
        have huS : u ∈ (p.S (i + 1)).verts := hAi1.1 he.1
        rcases hu with rfl | ⟨Q₀, hQ₀, -, hQ₀e⟩ | hu
        · exact (hnS u hxS huS).elim
        · exact Or.inr (Or.inr he.2)
        · exact absurd he.1 (Finset.disjoint_right.1 hAi1.2.2.1 hu)
    · have hg : g = i := by omega
      subst hg
      obtain ⟨hs, he'⟩ := harc Q hQ (u, v) he
      have huB : u ∈ p.B g := Paper.Lib.IsXYPath.startsAt_mem (hl.2 Q hQ) hs
      have huS : u ∈ (p.S g).verts := hAi.2.1 huB
      rcases hu with rfl | ⟨Q₀, hQ₀, -, hQ₀e⟩ | hu
      · exact Or.inr (Or.inl ⟨Q, hQ, hs, he'⟩)
      · exact (hnS u huS (hAi1.1 (Paper.Lib.IsXYPath.endsAt_mem (hl.2 Q₀ hQ₀) hQ₀e))).elim
      · exact (hnS u huS (hAi1.2.1 hu)).elim
  have hend : ∀ z ∈ p.A (i + 1), Reachable (p.part i (i + 1)) x z →
      ∃ Q ∈ p.P i, StartsAt Q x ∧ EndsAt Q z := by
    intro z hz hr
    obtain ⟨R, hR, hRs, hRe⟩ := hr
    rcases walk_closed hR.1 hRs (P := T) (Or.inl rfl) hclosed z (Paper.Lib.EndsAt.mem hRe) with
      rfl | h | h
    · exact (hnS z hxS (hAi1.1 hz)).elim
    · exact h
    · exact absurd h (Finset.disjoint_left.1 hAi1.2.2.1 hz)
  obtain ⟨Q, hQ, hQs, hQe⟩ := hend y hy hry
  obtain ⟨Q', hQ', hQ's, hQ'e⟩ := hend y' hy' hry'
  have := Paper.Lib.IsLinkage.eq_of_startsAt hdist hl.1 hQ hQ' hQs hQ's
  subst this
  exact Paper.Lib.EndsAt.unique hQe hQ'e

theorem lem_consecutive.source_false_case
    (hreach : Paper.Statements.lem_consecutive.source_false_case.reach) :
    Paper.Statements.lem_consecutive.source_false_case := by
  intro V _ D p w a b i hp hw hai hib hshape hlen hwl
  have hint := hp.2.2.2.2.1
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.1
    (by rw [(hint (i + 1) (by omega) hib).2.2.2.1]; omega : 1 < (p.A (i + 1)).card)
  obtain ⟨x, hx⟩ := Finset.card_pos.1
    (by rw [(hint i hai hib.le).2.2.2.2.1]; omega : 0 < (p.B i).card)
  have hr : ∀ y ∈ p.A (i + 1), Reachable (p.part i (i + 1)) x y := by
    intro y hy
    obtain ⟨R, hR, hRc⟩ := hwl {x} (Finset.singleton_subset_iff.2 hx) {y}
      (Finset.singleton_subset_iff.2 hy) (by simp)
    rw [Finset.card_singleton] at hRc
    obtain ⟨Q, rfl⟩ := Finset.card_eq_one.1 hRc
    have hQ := hR.2 Q (Finset.mem_singleton_self Q)
    obtain ⟨⟨x', hx', hx's⟩, ⟨y', hy', hy'e⟩⟩ := hQ
    rw [Finset.mem_singleton] at hx' hy'
    subst hx' hy'
    exact ⟨Q, hR.1.1 Q (Finset.mem_singleton_self Q), hx's, hy'e⟩
  exact hne ((hreach V D p w a b i hp hai hib hshape hlen x hx).2 y₁ hy₁ y₂ hy₂ (hr y₁ hy₁)
    (hr y₂ hy₂))


theorem lem_consecutive.source_false_exists
    (hcase : Paper.Statements.lem_consecutive.source_false_case) :
    Paper.Statements.lem_consecutive.source_false_exists := by
  intro w hw
  have hp := bipPath_isWLPath (w := w) (by omega)
  obtain ⟨hshape, hlen⟩ := bipPath_shape w
  exact ⟨BV, inferInstance, bipD w, bipPath w, hp,
    hcase BV (bipD w) (bipPath w) w 0 1 0 hp hw le_rfl zero_lt_one (fun h _ => hshape h) hlen⟩

/-- Line 3469 (no proof in the paper): in the digraph on `{0, 1, 2}` with the arcs `01, 10, 02, 20`,
the set of all vertices is a linked set (disjoint subsets of equal size have at most one vertex, and
any two vertices are joined by a path), but `{0, 1}` cannot be linked to `{0, 2}` by two disjoint
paths. The count of the starts of such a linkage uses `obs_full_linkage`. -/
theorem sec_prelim_wl.linked_not_self_wl (h_full : Paper.Statements.obs_full_linkage) :
    Paper.Statements.sec_prelim_wl.linked_not_self_wl := by
  let arcs : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 0), (0, 2), (2, 0)}
  let D : Digraph (Fin 3) := ⟨Finset.univ, arcs, fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
    by decide⟩
  have harc : ∀ u v : Fin 3, (u, v) ∈ D.arcs ↔ (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0) := by decide
  refine ⟨Fin 3, inferInstance, D, Finset.univ, Finset.subset_univ _, ?_, ?_⟩
  · -- linked: disjoint subsets of equal size have at most one element
    intro X₁ _ X₂ _ hd hc
    have hc2 : X₁.card + X₂.card ≤ 3 := by
      rw [← Finset.card_union_of_disjoint hd]
      exact le_trans (Finset.card_le_univ _) (by simp)
    rcases Nat.lt_or_ge X₁.card 1 with h0 | h1
    · have hX₁ : X₁ = ∅ := Finset.card_eq_zero.1 (by omega)
      exact ⟨∅, Paper.Lib.isXYLinkage_empty, by simp [hX₁]⟩
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (by omega : X₁.card = 1)
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 (by rw [← hc, Finset.card_singleton])
      have hxy : x ≠ y := fun h => by
        subst h
        exact Finset.disjoint_left.1 hd (Finset.mem_singleton_self x) (Finset.mem_singleton_self x)
      -- a path from `x` to `y`
      have hpath : ∃ Q, IsPath D Q ∧ StartsAt Q x ∧ EndsAt Q y := by
        by_cases hx0 : x = 0
        · subst hx0
          exact ⟨[0, y], Paper.Lib.isPath_pair.2 ((harc 0 y).2 (Or.inl ⟨rfl, Ne.symm hxy⟩)),
            rfl, rfl⟩
        by_cases hy0 : y = 0
        · subst hy0
          exact ⟨[x, 0], Paper.Lib.isPath_pair.2 ((harc x 0).2 (Or.inr ⟨hx0, rfl⟩)), rfl, rfl⟩
        refine ⟨[x, 0, y], ⟨⟨by simp, fun v _ => Finset.mem_univ v, ?_⟩, ?_⟩, rfl, rfl⟩
        · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨(harc x 0).2 (Or.inr ⟨hx0, rfl⟩), (harc 0 y).2 (Or.inl ⟨rfl, hy0⟩)⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true]
          exact ⟨⟨hx0, hxy⟩, Ne.symm hy0, not_false⟩
      obtain ⟨Q, hQ, hQs, hQe⟩ := hpath
      refine ⟨{Q}, ⟨Paper.Lib.isLinkage_singleton hQ, fun Q' hQ' => ?_⟩, by simp⟩
      rw [Finset.mem_singleton] at hQ'
      subst hQ'
      exact ⟨⟨x, Finset.mem_singleton_self x, hQs⟩, ⟨y, Finset.mem_singleton_self y, hQe⟩⟩
  · -- not well-linked to itself: `{0, 1}` cannot be linked to `{0, 2}`
    intro hwl
    obtain ⟨R, hR, hRc⟩ := hwl {0, 1} (Finset.subset_univ _) {0, 2} (Finset.subset_univ _)
      (by decide)
    have hst := Paper.Lib.IsXYLinkage.starts_eq h_full hR hRc (by rw [hRc]; decide)
    obtain ⟨Q, hQ, hQs⟩ := Paper.Lib.mem_starts.1 (hst ▸ (by simp : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))))
    obtain ⟨Q', hQ', hQ's⟩ := Paper.Lib.mem_starts.1 (hst ▸ (by simp : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))))
    have hQpath := hR.1.1 Q hQ
    obtain ⟨-, ⟨y, hy, hye⟩⟩ := hR.2 Q hQ
    -- `Q` starts at `1` and ends in `{0, 2}`, so its second vertex is `0`
    have h0Q : (0 : Fin 3) ∈ Q := by
      obtain ⟨t, rfl⟩ : ∃ t, Q = 1 :: t := ⟨Q.tail, Paper.Lib.StartsAt.eq_cons hQs⟩
      cases t with
      | nil =>
        have : y = 1 := by simpa [EndsAt] using hye.symm
        subst this
        simp at hy
      | cons z t' =>
        have hz := hQpath.1.2.2
        rw [List.isChain_cons_cons] at hz
        have : z = 0 := by
          have := (harc 1 z).1 hz.1
          omega
        subst this
        simp
    have hne : Q ≠ Q' := fun h => by
      subst h
      exact absurd (Paper.Lib.StartsAt.unique hQs hQ's) (by decide)
    exact Finset.disjoint_left.1 (hR.1.2 hQ hQ' hne) (List.mem_toFinset.2 h0Q)
      (List.mem_toFinset.2 (Paper.Lib.StartsAt.mem hQ's))


theorem lem_s3_parts.step_joining (hpart : Paper.Statements.obs_wl_basic.i_particular) :
    Paper.Statements.lem_s3_parts.step_joining := by
  intro V _ D p w a b hp
  refine ⟨fun g h hg1 hg2 hh1 hh2 R hR R' hR' hne => ?_,
    fun g hg1 hg2 R hR => hpart V D p w a b hp g hg1 hg2 R hR⟩
  by_cases hgh : g = h
  · subst hgh
    exact (hp.2.2.2.2.2.2 g hg1 hg2).1.1.2 hR hR' hne
  · exact Disjoint.mono (Paper.Lib.toFinset_subset_linkVerts hR)
      (Paper.Lib.toFinset_subset_linkVerts hR') (hp.2.2.2.2.2.1 g h hg1 hg2 hh1 hh2 hgh)

theorem lem_s3_parts.step_vertex_description (hjoin : Paper.Statements.lem_s3_parts.step_joining) :
    Paper.Statements.lem_s3_parts.step_vertex_description := by
  intro V _ D p w a b hp
  obtain ⟨hdisjR, hmeet⟩ := hjoin V D p w a b hp
  obtain ⟨-, -, -, -, hint, -, hlink⟩ := hp
  refine ⟨fun i j hi hij hj => ?_, fun g hg1 hg2 R hR => ?_,
    fun g h hg1 hg2 hh1 hh2 R hR R' hR' hne => ?_⟩
  · ext v
    rw [mem_part_verts, Finset.mem_union, mem_clusterVerts, Finset.mem_biUnion]
    constructor
    · rintro (⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, hQ, hv⟩)
      · exact Or.inl ⟨h, h1, h2, h3⟩
      · have hQp := (hlink g (by omega) (by omega)).1.1.1 Q hQ
        by_cases hin : v ∈ innerVerts Q
        · exact Or.inr ⟨g, Finset.mem_Ico.2 ⟨h1, h2⟩, Finset.mem_biUnion.2 ⟨Q, hQ, hin⟩⟩
        · rcases startsAt_or_endsAt_of_not_inner hQp.2 hv hin with hs | he
          · have := Paper.Lib.IsXYPath.startsAt_mem ((hlink g (by omega) (by omega)).1.2 Q hQ) hs
            exact Or.inl ⟨g, h1, by omega, (hint g (by omega) (by omega)).2.1 this⟩
          · have := Paper.Lib.IsXYPath.endsAt_mem ((hlink g (by omega) (by omega)).1.2 Q hQ) he
            exact Or.inl ⟨g + 1, by omega, by omega, (hint (g + 1) (by omega) (by omega)).1 this⟩
    · rintro (⟨h, h1, h2, h3⟩ | ⟨g, hg, hv⟩)
      · exact Or.inl ⟨h, h1, h2, h3⟩
      · obtain ⟨Q, hQ, hvQ⟩ := Finset.mem_biUnion.1 hv
        rw [Finset.mem_Ico] at hg
        exact Or.inr ⟨g, hg.1, hg.2, Q, hQ,
          List.mem_toFinset.1 (Paper.Lib.innerVerts_subset Q hvQ)⟩
  · have hRp := (hlink g hg1 hg2).1.1.1 R hR
    rw [Finset.disjoint_left]
    intro v hvi hvc
    obtain ⟨hvR, hns, hne⟩ := (Paper.Lib.mem_innerVerts_iff hRp.2).1 hvi
    rcases hmeet g hg1 hg2 R hR v hvR hvc with h | h
    · exact hns h
    · exact hne h
  · exact Disjoint.mono (Paper.Lib.innerVerts_subset R) (Paper.Lib.innerVerts_subset R')
      (hdisjR g h hg1 hg2 hh1 hh2 R hR R' hR' hne)

theorem lem_s3_parts.i (hdesc : Paper.Statements.lem_s3_parts.step_vertex_description) :
    Paper.Statements.lem_s3_parts.i := by
  intro V _ D p w a b hp
  obtain ⟨hvd, hinC, hinI⟩ := hdesc V D p w a b hp
  have hdisjS := hp.2.2.2.1
  -- a common vertex of two parts lies in a cluster or is an inner vertex of a joining path, with
  -- the index in both index ranges
  have key : ∀ i j i' j', a ≤ i → i ≤ j → j ≤ b → a ≤ i' → i' ≤ j' → j' ≤ b → ∀ v,
      v ∈ (p.part i j).verts → v ∈ (p.part i' j').verts →
      (∃ h, i ≤ h ∧ h ≤ j ∧ i' ≤ h ∧ h ≤ j' ∧ v ∈ (p.S h).verts) ∨
        (∃ g, i ≤ g ∧ g < j ∧ i' ≤ g ∧ g < j') := by
    intro i j i' j' hi hij hj hi' hij' hj' v hv hv'
    rw [hvd i j hi hij hj, Finset.mem_union, mem_clusterVerts] at hv
    rw [hvd i' j' hi' hij' hj', Finset.mem_union, mem_clusterVerts] at hv'
    rcases hv with ⟨h, h1, h2, h3⟩ | hv
    · rcases hv' with ⟨h', h1', h2', h3'⟩ | hv'
      · by_cases hhh : h = h'
        · subst hhh; exact Or.inl ⟨h, h1, h2, h1', h2', h3⟩
        · exact absurd h3' (Finset.disjoint_left.1
            (hdisjS h h' (by omega) (by omega) (by omega) (by omega) hhh) h3)
      · obtain ⟨g, hg, hvg⟩ := Finset.mem_biUnion.1 hv'
        obtain ⟨R, hR, hvR⟩ := Finset.mem_biUnion.1 hvg
        rw [Finset.mem_Ico] at hg
        exact absurd (mem_clusterVerts.2 ⟨h, by omega, by omega, h3⟩)
          (Finset.disjoint_left.1 (hinC g (by omega) (by omega) R hR) hvR)
    · obtain ⟨g, hg, hvg⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨R, hR, hvR⟩ := Finset.mem_biUnion.1 hvg
      rw [Finset.mem_Ico] at hg
      rcases hv' with ⟨h', h1', h2', h3'⟩ | hv'
      · exact absurd (mem_clusterVerts.2 ⟨h', by omega, by omega, h3'⟩)
          (Finset.disjoint_left.1 (hinC g (by omega) (by omega) R hR) hvR)
      · obtain ⟨g', hg', hvg'⟩ := Finset.mem_biUnion.1 hv'
        obtain ⟨R', hR', hvR'⟩ := Finset.mem_biUnion.1 hvg'
        rw [Finset.mem_Ico] at hg'
        by_cases hRR : R = R'
        · subst hRR
          have hgg := wl_mem_P_unique hp (by omega) (by omega) (by omega) (by omega) hR hR'
          subst hgg
          exact Or.inr ⟨g, hg.1, hg.2, hg'.1, hg'.2⟩
        · exact absurd hvR' (Finset.disjoint_left.1
            (hinI g g' (by omega) (by omega) (by omega) (by omega) R hR R' hR' hRR) hvR)
  refine ⟨fun i j i' j' hi hij hj hi' hij' hj' hdis => ?_, fun i j j' hi hij hjj' hj' => ?_⟩
  · rw [VDisjoint, Finset.disjoint_left]
    intro v hv hv'
    rcases key i j i' j' hi hij hj hi' hij' hj' v hv hv' with ⟨h, h1, h2, h3, h4, -⟩ |
      ⟨g, g1, g2, g3, g4⟩ <;> omega
  · ext v
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨hv, hv'⟩
      rcases key i j j j' hi hij (by omega) (by omega) hjj' hj' v hv hv' with
        ⟨h, -, h2, h3, -, hvS⟩ | ⟨g, g1, g2, g3, g4⟩
      · rwa [show h = j by omega] at hvS
      · omega
    · intro hv
      exact ⟨(cluster_isSubgraph_part p hij le_rfl).1 hv, (cluster_isSubgraph_part p le_rfl hjj').1 hv⟩


theorem lem_s3_parts.ii (hdesc : Paper.Statements.lem_s3_parts.step_vertex_description)
    (hjoin : Paper.Statements.lem_s3_parts.step_joining) : Paper.Statements.lem_s3_parts.ii := by
  intro V _ D p w a b hp g hg1 hg2 R hR
  obtain ⟨hvd, -, -⟩ := hdesc V D p w a b hp
  obtain ⟨hdisjR, hmeet⟩ := hjoin V D p w a b hp
  have hdisjS := hp.2.2.2.1
  obtain ⟨hl, -, -⟩ := hp.2.2.2.2.2.2 g hg1 hg2
  have hRp := hl.1.1 R hR
  obtain ⟨x, hx⟩ := Paper.Lib.exists_startsAt hRp.1.1
  obtain ⟨y, hy⟩ := Paper.Lib.exists_endsAt hRp.1.1
  have hxS : x ∈ (p.S g).verts :=
    (hp.2.2.2.2.1 g hg1 hg2.le).2.1 (Paper.Lib.IsXYPath.startsAt_mem (hl.2 R hR) hx)
  have hyS : y ∈ (p.S (g + 1)).verts :=
    (hp.2.2.2.2.1 (g + 1) (by omega) hg2).1 (Paper.Lib.IsXYPath.endsAt_mem (hl.2 R hR) hy)
  -- where a vertex of `R` in a part can lie
  have hloc : ∀ c d, a ≤ c → c ≤ d → d ≤ b → ∀ v ∈ R, v ∈ (p.part c d).verts →
      (v = x ∧ c ≤ g ∧ g ≤ d) ∨ (v = y ∧ c ≤ g + 1 ∧ g + 1 ≤ d) ∨ (c ≤ g ∧ g < d) := by
    intro c d hc hcd hd v hvR hv
    rw [hvd c d hc hcd hd, Finset.mem_union, mem_clusterVerts] at hv
    rcases hv with ⟨h, h1, h2, h3⟩ | hv
    · rcases hmeet g hg1 hg2 R hR v hvR (mem_clusterVerts.2 ⟨h, by omega, by omega, h3⟩) with
        hs | he
      · have hvx := Paper.Lib.StartsAt.unique hs hx
        subst hvx
        by_cases hhg : h = g
        · subst hhg; exact Or.inl ⟨rfl, h1, h2⟩
        · exact absurd hxS (Finset.disjoint_left.1
            (hdisjS h g (by omega) (by omega) hg1 hg2.le hhg) h3)
      · have hvy := Paper.Lib.EndsAt.unique he hy
        subst hvy
        by_cases hhg : h = g + 1
        · subst hhg; exact Or.inr (Or.inl ⟨rfl, h1, h2⟩)
        · exact absurd hyS (Finset.disjoint_left.1
            (hdisjS h (g + 1) (by omega) (by omega) (by omega) hg2 hhg) h3)
    · obtain ⟨g', hg', hvg'⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨R', hR', hvR'⟩ := Finset.mem_biUnion.1 hvg'
      rw [Finset.mem_Ico] at hg'
      by_cases hRR : R' = R
      · subst hRR
        have := wl_mem_P_unique hp (by omega) (by omega) hg1 hg2 hR' hR
        subst this
        exact Or.inr (Or.inr ⟨hg'.1, hg'.2⟩)
      · exact absurd (List.mem_toFinset.2 hvR) (Finset.disjoint_left.1
          (hdisjR g' g (by omega) (by omega) hg1 hg2 R' hR' R hR hRR)
          (List.mem_toFinset.2 (List.mem_toFinset.1 (Paper.Lib.innerVerts_subset R' hvR'))))
  refine ⟨fun i hi1 hi2 v hvR hv => ?_, fun j hj1 hj2 v hvR hv => ?_,
    fun c d hc hcd hd hcases => ?_, fun h hh1 hh2 R' hR' hne => hdisjR g h hg1 hg2 hh1 hh2 R hR R' hR'
      (Ne.symm hne)⟩
  · rcases hloc i g hi1 hi2 hg2.le v hvR hv with ⟨rfl, -, -⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
    · exact hx
    · omega
    · omega
  · rcases hloc (g + 1) j (by omega) hj1 hj2 v hvR hv with ⟨-, h, -⟩ | ⟨rfl, -, -⟩ | ⟨h, -⟩
    · omega
    · exact hy
    · omega
  · rw [Finset.disjoint_left]
    intro v hvR hv
    rcases hloc c d hc hcd hd v (List.mem_toFinset.1 hvR) hv with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ |
      ⟨h1, h2⟩ <;> omega


theorem lem_s3_parts.step_concat_hyp (hi : Paper.Statements.lem_s3_parts.i)
    (hii : Paper.Statements.lem_s3_parts.ii)
    (hcard : Paper.Statements.sec_prelim_digraphs.linkage_card) :
    Paper.Statements.lem_s3_parts.step_concat_hyp := by
  intro V _ D p w a b m s α β L M hp hset
  obtain ⟨hm, haα, hβb, hne, hcons, hL, hM⟩ := hset
  have hlt := interval_lt hne hcons
  have hαμ : ∀ μ, 1 ≤ μ → μ ≤ m → α 1 ≤ α μ := fun μ h1 h2 => by
    rcases (by omega : μ = 1 ∨ 1 < μ) with rfl | h
    · exact le_rfl
    · have := hlt 1 μ le_rfl h h2; have := hne 1 le_rfl hm; omega
  have hβμ : ∀ μ, 1 ≤ μ → μ ≤ m → β μ ≤ β m := fun μ h1 h2 => by
    rcases (by omega : μ = m ∨ μ < m) with rfl | h
    · exact le_rfl
    · have := hlt μ m h1 h le_rfl; have := hne m hm le_rfl; omega
  have hMP : ∀ μ, 1 ≤ μ → μ < m → a ≤ β μ ∧ β μ < b ∧ α 1 ≤ β μ ∧ β μ < β m := fun μ h1 h2 => by
    have := hαμ μ h1 h2.le; have := hne μ h1 h2.le; have := hlt μ m h1 h2 le_rfl
    have := hne m hm le_rfl
    omega
  have hLlink : ∀ μ, 1 ≤ μ → μ ≤ m → IsLinkage (p.part (α 1) (β m)) (L μ) ∧ (L μ).card = s :=
    fun μ h1 h2 => ⟨Paper.Lib.IsLinkage.mono (part_mono p (hαμ μ h1 h2) (hβμ μ h1 h2))
      (hL μ h1 h2).1, (hL μ h1 h2).2⟩
  have hMlinkD : ∀ μ, 1 ≤ μ → μ < m → IsLinkage D (M μ) := fun μ h1 h2 =>
    Paper.Lib.IsLinkage.subset (hp.2.2.2.2.2.2 (β μ) (hMP μ h1 h2).1 (hMP μ h1 h2).2.1).1.1
      (hM μ h1 h2).1
  have hMlink : ∀ μ, 1 ≤ μ → μ < m → IsLinkage (p.part (α 1) (β m)) (M μ) ∧ (M μ).card = s := by
    intro μ h1 h2
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hMP μ h1 h2
    refine ⟨⟨fun Q hQ => isPath_of_listGraph_isSubgraph ((hMlinkD μ h1 h2).1 Q hQ)
      (listGraph_isSubgraph_part p hb3 hb4 ((hM μ h1 h2).1 hQ)), (hMlinkD μ h1 h2).2⟩, ?_⟩
    rw [← (hcard V D _ (hMlinkD μ h1 h2)).1, (hM μ h1 h2).2.1,
      (hcard V _ _ (hL μ h1 h2.le).1).2, (hL μ h1 h2.le).2]
  -- `R ∈ 𝓜_μ ⊆ 𝓟_{β_μ}` and `D_{c,d}`: the properties of (ii)
  have hiiM : ∀ μ, 1 ≤ μ → μ < m → ∀ R ∈ M μ, _ := fun μ h1 h2 R hR =>
    hii V D p w a b hp (β μ) (hMP μ h1 h2).1 (hMP μ h1 h2).2.1 R ((hM μ h1 h2).1 hR)
  refine ⟨fun c h1 h2 => ?_, fun c h1 h2 => ?_, ?_⟩
  · rcases odd_or_even h1 with ⟨μ, hμ, rfl⟩ | ⟨μ, hμ, rfl⟩
    · rw [altSeq_odd L M hμ]; exact hLlink μ hμ (by omega)
    · rw [altSeq_even L M]; exact hMlink μ hμ (by omega)
  · rcases odd_or_even h1 with ⟨μ, hμ, rfl⟩ | ⟨μ, hμ, rfl⟩
    · rw [show 2 * μ - 1 + 1 = 2 * μ by omega, altSeq_odd L M hμ, altSeq_even L M]
      refine ⟨(hM μ hμ (by omega)).2.1.symm, ?_⟩
      ext v
      rw [Finset.mem_inter]
      constructor
      · rintro ⟨hv1, hv2⟩
        obtain ⟨R, hR, hvR⟩ := Paper.Lib.mem_linkVerts.1 hv2
        have hvpart := Paper.Lib.IsLinkage.linkVerts_subset (hL μ hμ (by omega)).1 hv1
        have := (hiiM μ hμ (by omega) R hR).1 (α μ) (by have := hαμ μ hμ (by omega); omega)
          (hne μ hμ (by omega)) v hvR hvpart
        rw [← (hM μ hμ (by omega)).2.1]
        exact Paper.Lib.mem_starts_of_startsAt hR this
      · intro hv
        refine ⟨Paper.Lib.ends_subset_linkVerts hv, ?_⟩
        rw [← (hM μ hμ (by omega)).2.1] at hv
        exact Paper.Lib.starts_subset_linkVerts hv
    · rw [show 2 * μ + 1 = 2 * (μ + 1) - 1 by omega, altSeq_odd L M (by omega : 1 ≤ μ + 1),
        altSeq_even L M]
      refine ⟨(hM μ hμ (by omega)).2.2, ?_⟩
      ext v
      rw [Finset.mem_inter]
      constructor
      · rintro ⟨hv1, hv2⟩
        obtain ⟨R, hR, hvR⟩ := Paper.Lib.mem_linkVerts.1 hv1
        have hvpart := Paper.Lib.IsLinkage.linkVerts_subset (hL (μ + 1) (by omega) (by omega)).1 hv2
        rw [hcons μ hμ (by omega)] at hvpart
        have hle1 : β μ + 1 ≤ β (μ + 1) := by
          have := hne (μ + 1) (by omega) (by omega)
          rw [hcons μ hμ (by omega)] at this
          exact this
        have := (hiiM μ hμ (by omega) R hR).2.1 (β (μ + 1)) hle1
          (by have := hβμ (μ + 1) (by omega) (by omega); omega) v hvR hvpart
        exact Paper.Lib.mem_ends_of_endsAt hR this
      · intro hv
        refine ⟨Paper.Lib.ends_subset_linkVerts hv, ?_⟩
        rw [(hM μ hμ (by omega)).2.2] at hv
        exact Paper.Lib.starts_subset_linkVerts hv
  · -- pairs at distance at least two are disjoint
    have key : ∀ c c', 1 ≤ c → c ≤ 2 * m - 1 → 1 ≤ c' → c' ≤ 2 * m - 1 → c + 2 ≤ c' →
        Disjoint (linkVerts (altSeq L M c)) (linkVerts (altSeq L M c')) := by
      intro c c' h1 h2 h3 h4 h5
      rcases odd_or_even h1 with ⟨μ, hμ, rfl⟩ | ⟨μ, hμ, rfl⟩ <;>
        rcases odd_or_even h3 with ⟨μ', hμ', rfl⟩ | ⟨μ', hμ', rfl⟩
      · rw [altSeq_odd L M hμ, altSeq_odd L M hμ']
        have := hlt μ μ' hμ (by omega) (by omega)
        exact Disjoint.mono (Paper.Lib.IsLinkage.linkVerts_subset (hL μ hμ (by omega)).1)
          (Paper.Lib.IsLinkage.linkVerts_subset (hL μ' hμ' (by omega)).1)
          ((hi V D p w a b hp).1 (α μ) (β μ) (α μ') (β μ')
            (by have := hαμ μ hμ (by omega); omega) (hne μ hμ (by omega))
            (by have := hβμ μ hμ (by omega); omega)
            (by have := hαμ μ' hμ' (by omega); omega) (hne μ' hμ' (by omega))
            (by have := hβμ μ' hμ' (by omega); omega) (Or.inl this))
      · rw [altSeq_odd L M hμ, altSeq_even L M]
        rw [Finset.disjoint_left]
        intro v hv hv'
        obtain ⟨R, hR, hvR⟩ := Paper.Lib.mem_linkVerts.1 hv'
        have hvpart := Paper.Lib.IsLinkage.linkVerts_subset (hL μ hμ (by omega)).1 hv
        have hlt' := hlt μ μ' hμ (by omega) (by omega)
        have hne' := hne μ' hμ' (by omega)
        exact Finset.disjoint_left.1 ((hiiM μ' hμ' (by omega) R hR).2.2.1 (α μ) (β μ)
          (by have := hαμ μ hμ (by omega); omega) (hne μ hμ (by omega))
          (by have := hβμ μ hμ (by omega); omega) (Or.inl (by omega)))
          (List.mem_toFinset.2 hvR) hvpart
      · rw [altSeq_even L M, altSeq_odd L M hμ']
        rw [Finset.disjoint_left]
        intro v hv hv'
        obtain ⟨R, hR, hvR⟩ := Paper.Lib.mem_linkVerts.1 hv
        have hvpart := Paper.Lib.IsLinkage.linkVerts_subset (hL μ' hμ' (by omega)).1 hv'
        have hlt' := hlt (μ + 1) μ' (by omega) (by omega) (by omega)
        have hne' := hne (μ + 1) (by omega) (by omega)
        have hc' := hcons μ hμ (by omega)
        exact Finset.disjoint_left.1 ((hiiM μ hμ (by omega) R hR).2.2.1 (α μ') (β μ')
          (by have := hαμ μ' hμ' (by omega); omega) (hne μ' hμ' (by omega))
          (by have := hβμ μ' hμ' (by omega); omega) (Or.inr (by omega)))
          (List.mem_toFinset.2 hvR) hvpart
      · rw [altSeq_even L M, altSeq_even L M]
        have hlt' := hlt μ μ' hμ (by omega) (by omega)
        have hne' := hne μ' hμ' (by omega)
        exact Disjoint.mono (Paper.Lib.linkVerts_mono (hM μ hμ (by omega)).1)
          (Paper.Lib.linkVerts_mono (hM μ' hμ' (by omega)).1)
          (hp.2.2.2.2.2.1 (β μ) (β μ') (hMP μ hμ (by omega)).1 (hMP μ hμ (by omega)).2.1
            (hMP μ' hμ' (by omega)).1 (hMP μ' hμ' (by omega)).2.1 (by omega))
    intro c c' h1 h2 h3 h4 h5
    rcases h5 with h5 | h5
    · exact key c c' h1 h2 h3 h4 h5
    · exact (key c' c h3 h4 h1 h2 h5).symm


/-- `lem:s3-parts` (iii), first assertion (lines 3681-3687, 3712-3714): the hypotheses of `obs:concat`
hold for `𝓛_1, 𝓜_1, …, 𝓛_m` in `D_{α_1,β_m}` (`step_concat_hyp`), and `obs:concat` gives the linkage.
Tacit use of `sec_prelim_digraphs.concat_wd`: the set `linkConcat` of the formalization tests whether
the next piece starts at the last vertex of the concatenation so far, and the last vertex of a
concatenation of walks is the last vertex of its last piece (used to identify `linkConcat` with the
concatenations of `obs:concat`, `mem_linkConcat`). -/
theorem lem_s3_parts.iii_concat (hconc : Paper.Statements.lem_s3_parts.step_concat_hyp)
    (hobs : Paper.Statements.obs_concat)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_s3_parts.iii_concat := by
  intro V _ D p w a b m s α β L M hp hset
  obtain ⟨hA, hB, hC⟩ := hconc V D p w a b m s α β L M hp hset
  have hm := hset.1
  have hr : 1 ≤ 2 * m - 1 := by omega
  have hne : ∀ c, 1 ≤ c → c ≤ 2 * m - 1 → ∀ Q ∈ altSeq L M c, Q ≠ [] :=
    fun c h1 h2 Q hQ => ((hA c h1 h2).1.1 Q hQ).1.1
  have hcc : IsConcatenable (p.part (α 1) (β m)) (altSeq L M) (2 * m - 1) :=
    ⟨hr, fun c h1 h2 => ⟨(hA c h1 h2).1, by rw [(hA c h1 h2).2, (hA 1 le_rfl hr).2]⟩, hB, hC⟩
  have hK : ∀ P, P ∈ linkConcat (altSeq L M) (2 * m - 1) ↔
      ∃ q, IsPieceSeq (altSeq L M) (2 * m - 1) q ∧ P = concatPieces q (2 * m - 1) :=
    fun P => mem_linkConcat hcw (F := p.part (α 1) (β m)) hr
      (fun c h1 h2 Q hQ => ((hA c h1 h2).1.1 Q hQ).1)
  obtain ⟨hKl, hKc, hKs, hKe, hKu⟩ :=
    hobs V (p.part (α 1) (β m)) (altSeq L M) (2 * m - 1) _ hcc hK
  have hbridge : ∀ piece : ℕ → List V,
      concatRange piece 1 (2 * m - 1) = concatPieces piece (2 * m - 1) := by
    intro piece
    rw [concatRange, concatFrom_one_eq_concatPieces]
    congr 1
    omega
  have hpiece := isAltPieces_iff_isPieceSeq (L := L) (M := M) hm
  have h1 : altSeq L M 1 = L 1 := altSeq_odd L M (μ := 1) le_rfl
  have hr' : altSeq L M (2 * m - 1) = L m := altSeq_odd L M hm
  -- the elements of the concatenation, in the language of `lem:s3-parts`
  have hpieceOf : ∀ c Q R, IsPieceOf (altSeq L M) (2 * m - 1) c R Q ↔
      ∃ piece, IsAltPieces L M m piece ∧ Q = concatRange piece 1 (2 * m - 1) ∧ piece c = R := by
    intro c Q R
    constructor
    · rintro ⟨q, hq, rfl, hqc⟩
      exact ⟨q, (hpiece q).2 hq, (hbridge q).symm, hqc⟩
    · rintro ⟨q, hq, rfl, hqc⟩
      exact ⟨q, (hpiece q).1 hq, hbridge q, hqc⟩
  refine ⟨linkConcat (altSeq L M) (2 * m - 1), fun Q => ?_, ⟨hKl, fun Q hQ => ?_⟩, ?_,
    fun μ hμ1 hμ2 L' hL' => ?_, fun μ hμ1 hμ2 M' hM' => ?_⟩
  · rw [hK]
    simp only [altConcatSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, (hpiece q).2 hq, (hbridge q).symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, (hpiece q).1 hq, hbridge q⟩
  · obtain ⟨x, hx⟩ := Paper.Lib.exists_startsAt (hKl.1 Q hQ).1.1
    obtain ⟨y, hy⟩ := Paper.Lib.exists_endsAt (hKl.1 Q hQ).1.1
    refine ⟨⟨x, ?_, hx⟩, ⟨y, ?_, hy⟩⟩
    · rw [← h1, ← hKs]; exact Paper.Lib.mem_starts_of_startsAt hQ hx
    · rw [← hr', ← hKe]; exact Paper.Lib.mem_ends_of_endsAt hQ hy
  · rw [hKc, (hA 1 le_rfl hr).2]
  · have hc := hKu (2 * μ - 1) (by omega) (by omega) L' (by rw [altSeq_odd L M hμ1]; exact hL')
    obtain ⟨P, ⟨hPK, hPp⟩, huniq⟩ := hc
    exact ⟨P, ⟨hPK, (hpieceOf _ _ _).1 hPp⟩,
      fun Q ⟨hQK, hQp⟩ => huniq Q ⟨hQK, (hpieceOf _ _ _).2 hQp⟩⟩
  · have hc := hKu (2 * μ) (by omega) (by omega) M' (by rw [altSeq_even L M]; exact hM')
    obtain ⟨P, ⟨hPK, hPp⟩, huniq⟩ := hc
    exact ⟨P, ⟨hPK, (hpieceOf _ _ _).1 hPp⟩,
      fun Q ⟨hQK, hQp⟩ => huniq Q ⟨hQK, (hpieceOf _ _ _).2 hQp⟩⟩


/-- Proof of `lem:s3-parts` (iii), line 3715. Tacit use of `sec_prelim_digraphs.path_subgraph`: a piece
`L_μ`, a path of `D_{α_μ,β_μ}`, regarded as a subgraph, lies in `D_{α_μ,β_μ}`. Tacit use of
`sec_prelim_digraphs.concat_wd`: consecutive blocks of pieces end and start at their common vertices
(so `Q_{μ,ν}` is a contiguous part of `Q`), and the arc joining two consecutive pieces is an arc of the
later piece (so `Q_{μ,ν}`, as a subgraph, consists of its pieces). The pieces are walks of the digraph
they form (`piecesGraph`), to which `concat_wd` is applied. -/
theorem lem_s3_parts.step_pieces_in_part
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_s3_parts.step_pieces_in_part := by
  intro V _ D p w a b m s α β L M hp hset piece hpc μ ν hμ hμν hνm
  obtain ⟨hm, haα, hβb, hne, hcons, hL, hM⟩ := hset
  obtain ⟨hpL, hpM, hmatch⟩ := hpc
  have hle := interval_le hne hcons
  have hlt := interval_lt hne hcons
  have hMb : ∀ μ', 1 ≤ μ' → μ' < m → a ≤ β μ' ∧ β μ' < b := fun μ' h1 h2 => by
    have := (hle 1 μ' le_rfl h1 h2.le).1; have := hne μ' h1 h2.le
    have := hlt μ' m h1 h2 le_rfl; have := hne m hm le_rfl
    omega
  have hnil : ∀ k, 1 ≤ k → k ≤ 2 * m - 1 → piece k ≠ [] := by
    intro k h1 h2
    rcases odd_or_even h1 with ⟨μ', hμ', rfl⟩ | ⟨μ', hμ', rfl⟩
    · exact ((hL μ' hμ' (by omega)).1.1 _ (hpL μ' hμ' (by omega))).1.1
    · exact ((hp.2.2.2.2.2.2 (β μ') (hMb μ' hμ' (by omega)).1 (hMb μ' hμ' (by omega)).2).1.1.1 _
        ((hM μ' hμ' (by omega)).1 (hpM μ' hμ' (by omega)))).1.1
  have hMt : ∀ c n, 1 ≤ c → c + n ≤ 2 * m - 1 → Matches piece c n :=
    fun c n h1 h2 k hk1 hk2 => hmatch k (by omega) (by omega)
  -- the pieces are paths, hence walks of the digraph that they form
  have hnd : ∀ k, 1 ≤ k → k ≤ 1 + (2 * m - 2) → piece k ≠ [] ∧ (piece k).Nodup := by
    intro k h1 h2
    refine ⟨hnil k h1 (by omega), ?_⟩
    rcases odd_or_even h1 with ⟨μ', hμ', rfl⟩ | ⟨μ', hμ', rfl⟩
    · exact ((hL μ' hμ' (by omega)).1.1 _ (hpL μ' hμ' (by omega))).2
    · exact ((hp.2.2.2.2.2.2 (β μ') (hMb μ' hμ' (by omega)).1 (hMb μ' hμ' (by omega)).2).1.1.1 _
        ((hM μ' hμ' (by omega)).1 (hpM μ' hμ' (by omega)))).2
  have hw : ∀ k, 1 ≤ k → k ≤ 2 * m - 1 → IsWalk (piecesGraph piece 1 (2 * m - 2)) (piece k) :=
    fun k h1 h2 => isWalk_piecesGraph hnd h1 (by omega)
  constructor
  · have := concatFrom_infix hcw (piece := piece) (c := 1) (d := 2 * μ - 2)
      (e := 2 * ν - 1 - (2 * μ - 1)) (n := 2 * m - 1 - (2 * ν - 1))
      (fun j h1 h2 => hw j h1 (by omega)) (hMt 1 _ le_rfl (by omega))
    rw [show 1 + (2 * μ - 2) = 2 * μ - 1 by omega,
      show 2 * μ - 2 + (2 * ν - 1 - (2 * μ - 1)) + (2 * m - 1 - (2 * ν - 1)) = 2 * m - 1 - 1 by
        omega] at this
    exact this
  · rw [concatRange]
    apply listGraph_concatFrom_isSubgraph hcw (fun k h1 h2 => hw k (by omega) (by omega))
      (hMt _ _ (by omega) (by omega))
    intro k hk1 hk2
    rcases odd_or_even (by omega : 1 ≤ k) with ⟨μ', hμ', rfl⟩ | ⟨μ', hμ', rfl⟩
    · have h1 := hle μ μ' hμ (by omega) (by omega)
      have h2 := hle μ' ν hμ' (by omega) hνm
      exact Paper.Lib.IsSubgraph.trans (Paper.Lib.IsPath.listGraph_isSubgraph hps
        ((hL μ' hμ' (by omega)).1.1 _ (hpL μ' hμ' (by omega))))
        (part_mono p h1.1 h2.2)
    · have h1 := hle μ μ' hμ (by omega) (by omega)
      have h2 := hne μ' hμ' (by omega)
      have h3 := hlt μ' ν hμ' (by omega) hνm
      have h4 := hne ν (by omega) hνm
      exact listGraph_isSubgraph_part p (by omega) (by omega)
        ((hM μ' hμ' (by omega)).1 (hpM μ' hμ' (by omega)))

/-- Proof of `lem:s3-parts` (iii), line 3716: by (i), a piece of `𝓛_{μ'}` outside the range lies in a
part disjoint from `D_{α_μ,β_ν}`; by (ii), a piece of `𝓜_{μ'}` outside the range avoids it, except the
piece just before `L_μ` (which meets it only in its last vertex, the first vertex of `Q_{μ,ν}`) and the
piece just after `L_ν` (only in its first vertex, the last vertex of `Q_{μ,ν}`). Tacit use of
`sec_prelim_digraphs.concat_wd`: the first and last vertices of `Q_{μ,ν} = L_μ · M_μ ⋯ L_ν` are the first
vertex of `L_μ` and the last vertex of `L_ν` (applied to the pieces as walks of the digraph they form,
`piecesGraph`). -/
theorem lem_s3_parts.step_other_pieces_avoid (hi : Paper.Statements.lem_s3_parts.i)
    (hii : Paper.Statements.lem_s3_parts.ii)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_s3_parts.step_other_pieces_avoid := by
  intro V _ D p w a b m s α β L M hp hset piece hpc μ ν hμ hμν hνm c hc1 hc2 hcout x hx hxpart
  obtain ⟨hm, haα, hβb, hne, hcons, hL, hM⟩ := hset
  obtain ⟨hpL, hpM, hmatch⟩ := hpc
  have hle := interval_le hne hcons
  have hlt := interval_lt hne hcons
  have hMb : ∀ μ', 1 ≤ μ' → μ' < m → a ≤ β μ' ∧ β μ' < b := fun μ' h1 h2 => by
    have := (hle 1 μ' le_rfl h1 h2.le).1; have := hne μ' h1 h2.le
    have := hlt μ' m h1 h2 le_rfl; have := hne m hm le_rfl
    omega
  have hab : ∀ μ', 1 ≤ μ' → μ' ≤ m → a ≤ α μ' ∧ β μ' ≤ b := fun μ' h1 h2 => by
    have := (hle 1 μ' le_rfl h1 h2).1; have := (hle μ' m h1 h2 le_rfl).2
    omega
  have hμν' := hle μ ν hμ hμν hνm
  have hneμ := hne μ hμ (by omega)
  have hneν := hne ν (by omega) hνm
  -- the pieces are paths, hence walks of the digraph that they form
  have hnd : ∀ k, 1 ≤ k → k ≤ 1 + (2 * m - 2) → piece k ≠ [] ∧ (piece k).Nodup := by
    intro k h1 h2
    rcases odd_or_even h1 with ⟨μ', hμ', rfl⟩ | ⟨μ', hμ', rfl⟩
    · have h := (hL μ' hμ' (by omega)).1.1 _ (hpL μ' hμ' (by omega))
      exact ⟨h.1.1, h.2⟩
    · have h := (hp.2.2.2.2.2.2 (β μ') (hMb μ' hμ' (by omega)).1 (hMb μ' hμ' (by omega)).2).1.1.1 _
        ((hM μ' hμ' (by omega)).1 (hpM μ' hμ' (by omega)))
      exact ⟨h.1.1, h.2⟩
  have hw : ∀ k, 1 ≤ k → k ≤ 2 * m - 1 → IsWalk (piecesGraph piece 1 (2 * m - 2)) (piece k) :=
    fun k h1 h2 => isWalk_piecesGraph hnd h1 (by omega)
  rcases odd_or_even hc1 with ⟨μ', hμ', rfl⟩ | ⟨μ', hμ', rfl⟩
  · -- a piece of `𝓛_{μ'}` lies in its part, which is disjoint from `D_{α_μ,β_ν}`
    exfalso
    have hxpart' : x ∈ (p.part (α μ') (β μ')).verts :=
      ((hL μ' hμ' (by omega)).1.1 _ (hpL μ' hμ' (by omega))).1.2.1 x hx
    have hdis : β μ' < α μ ∨ β ν < α μ' := by
      rcases (by omega : μ' < μ ∨ ν < μ') with h | h
      · exact Or.inl (hlt μ' μ hμ' h (by omega))
      · exact Or.inr (hlt ν μ' (by omega) h (by omega))
    exact Finset.disjoint_left.1 ((hi V D p w a b hp).1 (α μ') (β μ') (α μ) (β ν)
      (hab μ' hμ' (by omega)).1 (hne μ' hμ' (by omega)) (hab μ' hμ' (by omega)).2
      (hab μ hμ (by omega)).1 (by omega) (hab ν (by omega) hνm).2 hdis) hxpart' hxpart
  · -- a piece of `𝓜_{μ'} ⊆ 𝓟_{β_{μ'}}`
    have hR := (hM μ' hμ' (by omega)).1 (hpM μ' hμ' (by omega))
    obtain ⟨hb1, hb2⟩ := hMb μ' hμ' (by omega)
    have hiiR := hii V D p w a b hp (β μ') hb1 hb2 _ hR
    have hneμ' := hne μ' hμ' (by omega)
    rcases (by omega : μ' + 2 ≤ μ ∨ μ' + 1 = μ ∨ μ' = ν ∨ ν < μ') with h | h | h | h
    · exfalso
      have h1 := hlt (μ' + 1) μ (by omega) (by omega) (by omega)
      have h2 := hcons μ' hμ' (by omega)
      have h3 := hne (μ' + 1) (by omega) (by omega)
      exact Finset.disjoint_left.1 (hiiR.2.2.1 (α μ) (β ν) (hab μ hμ (by omega)).1 (by omega)
        (hab ν (by omega) hνm).2 (Or.inr (by omega))) (List.mem_toFinset.2 hx) hxpart
    · -- the piece just before `L_μ`: it meets the part only in its end, the start of `Q_{μ,ν}`
      left
      obtain rfl : μ = μ' + 1 := h.symm
      have h2 := hcons μ' hμ' (by omega)
      rw [h2] at hxpart
      have hend := hiiR.2.1 (β ν) (by omega) (hab ν (by omega) hνm).2 x hx hxpart
      obtain ⟨y, hy1, hy2⟩ := hmatch (2 * μ') (by omega) (by omega)
      rw [Paper.Lib.EndsAt.unique hend hy1, concatRange]
      refine startsAt_concatFrom hcw (fun k hk1 hk2 => hw k (by omega) (by omega))
        (fun k hk1 hk2 => hmatch k (by omega) (by omega)) ?_
      rwa [show 2 * (μ' + 1) - 1 = 2 * μ' + 1 by omega]
    · -- the piece just after `L_ν`: it meets the part only in its start, the end of `Q_{μ,ν}`
      right
      subst h
      have hstart := hiiR.1 (α μ) (hab μ hμ (by omega)).1 (by omega) x hx hxpart
      obtain ⟨y, hy1, hy2⟩ := hmatch (2 * μ' - 1) (by omega) (by omega)
      rw [show 2 * μ' - 1 + 1 = 2 * μ' by omega] at hy2
      rw [Paper.Lib.StartsAt.unique hstart hy2, concatRange]
      refine endsAt_concatFrom hcw (fun k hk1 hk2 => hw k (by omega) (by omega))
        (fun k hk1 hk2 => hmatch k (by omega) (by omega)) ?_
      rwa [show 2 * μ - 1 + (2 * μ' - 1 - (2 * μ - 1)) = 2 * μ' - 1 by omega]
    · exfalso
      have h1 := hlt ν μ' (by omega) h (by omega)
      exact Finset.disjoint_left.1 (hiiR.2.2.1 (α μ) (β ν) (hab μ hμ (by omega)).1 (by omega)
        (hab ν (by omega) hνm).2 (Or.inl (by omega))) (List.mem_toFinset.2 hx) hxpart


/-- `lem:s3-parts` (iii), second assertion (lines 3688-3693, proof lines 3715-3718): `Q_{μ,ν}` is a
subpath of `Q` in `D_{α_μ,β_ν}` (`step_pieces_in_part`), every other piece avoids the part except in the
ends of `Q_{μ,ν}` (`step_other_pieces_avoid`), and `obs:subpath` (i) gives `Q ∩ D_{α_μ,β_ν} = Q_{μ,ν}`.
Tacit use of `sec_prelim_digraphs.subpath_wd`: `Q_{μ,ν}`, a contiguous part of the path `Q`, is a path
(as `obs:subpath` (i) requires). -/
theorem lem_s3_parts.iii_inter (hpieces : Paper.Statements.lem_s3_parts.step_pieces_in_part)
    (havoid : Paper.Statements.lem_s3_parts.step_other_pieces_avoid)
    (hsub : Paper.Statements.obs_subpath.i_inter)
    (hconcat : Paper.Statements.lem_s3_parts.iii_concat)
    (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_s3_parts.iii_inter := by
  intro V _ D p w a b m s α β L M hp hset piece hpc
  have hm := hset.1
  obtain ⟨R, hRmem, hRl, -, -, -⟩ := hconcat V D p w a b m s α β L M hp hset
  have hQR : concatRange piece 1 (2 * m - 1) ∈ R := (hRmem _).2 ⟨piece, hpc, rfl⟩
  have hQ : IsPath (p.part (α 1) (β m)) (concatRange piece 1 (2 * m - 1)) := hRl.1.1 _ hQR
  have hle := interval_le hset.2.2.2.1 hset.2.2.2.2.1
  have hmt : ∀ c n, 1 ≤ c → c + n ≤ 2 * m - 1 → Matches piece c n :=
    fun c n h1 h2 k hk1 hk2 => hpc.2.2 k (by omega) (by omega)
  have main : ∀ μ ν, 1 ≤ μ → μ ≤ ν → ν ≤ m →
      (listGraph (concatRange piece 1 (2 * m - 1))).inter (p.part (α μ) (β ν)) =
        listGraph (concatRange piece (2 * μ - 1) (2 * ν - 1)) := by
    intro μ ν hμ hμν hνm
    obtain ⟨hinf, hYF⟩ := hpieces V D p w a b m s α β L M hp hset piece hpc μ ν hμ hμν hνm
    have hYne : concatRange piece (2 * μ - 1) (2 * ν - 1) ≠ [] :=
      concatFrom_ne_nil ((hset.2.2.2.2.2.1 μ hμ (by omega)).1.1 _ (hpc.1 μ hμ (by omega))).1.1 _
    have hY := Paper.Lib.PrelimDigraphs.isPath_of_infix hsw hQ hinf hYne
    have hFD : (p.part (α μ) (β ν)).IsSubgraph (p.part (α 1) (β m)) :=
      part_mono p (hle 1 μ le_rfl hμ (by omega)).1 (hle ν m (by omega) hνm le_rfl).2
    refine (hsub V _ _ _ hQ hY (Paper.Lib.listGraph_isSubgraph_of_infix hinf) _ hFD ?_).2 hYF
    intro v hv
    rw [Finset.mem_inter, List.mem_toFinset] at hv
    obtain ⟨hvQ, hvF⟩ := hv
    rw [concatRange, mem_concatFrom (hmt 1 _ le_rfl (by omega))] at hvQ
    obtain ⟨k, hk1, hk2, hvk⟩ := hvQ
    rw [List.mem_toFinset]
    by_cases hin : 2 * μ - 1 ≤ k ∧ k ≤ 2 * ν - 1
    · rw [concatRange, mem_concatFrom (hmt _ _ (by omega) (by omega))]
      exact ⟨k, hin.1, by omega, hvk⟩
    · rcases havoid V D p w a b m s α β L M hp hset piece hpc μ ν hμ hμν hνm k hk1 (by omega)
        (by omega) v hvk hvF with h | h
      · exact Paper.Lib.StartsAt.mem h
      · exact Paper.Lib.EndsAt.mem h
  refine ⟨main, fun μ hμ1 hμ2 => ?_⟩
  have := main μ μ hμ1 le_rfl hμ2
  rwa [show concatRange piece (2 * μ - 1) (2 * μ - 1) = piece (2 * μ - 1) by
    rw [concatRange, Nat.sub_self, concatFrom_zero]] at this

/-- `lem:s3-parts` (iii), third assertion (line 3694, proof line 3717): `Q` splits as `X · Z` with
`X = Q_{1,ν}` and `Z` starting at the last vertex of `Q_{μ,ν}`, which is not on `Q_{μ',ν'}` by (i) and
`step_pieces_in_part`; `Q` has no repeated vertex (`iii_concat`), so every vertex of `X` precedes every
vertex of `Z` other than its first. Tacit use of `sec_prelim_digraphs.concat_wd`: the first vertex of the
concatenation `Z` is the first vertex of its first piece, and the last vertex of `Q_{μ,ν}` is the last
vertex of `L_ν` (applied to the pieces as walks of the digraph they form, `piecesGraph`). -/
theorem lem_s3_parts.iii_order (hconcat : Paper.Statements.lem_s3_parts.iii_concat)
    (hpieces : Paper.Statements.lem_s3_parts.step_pieces_in_part)
    (hi : Paper.Statements.lem_s3_parts.i)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_s3_parts.iii_order := by
  intro V _ D p w a b m s α β L M hp hset piece hpc μ ν μ' ν' hμ hμν hνμ' hμ'ν' hν'm x hx y hy
  have hm := hset.1
  have hne := hset.2.2.2.1
  have hcons := hset.2.2.2.2.1
  have hle := interval_le hne hcons
  have hlt := interval_lt hne hcons
  obtain ⟨R, hRmem, hRl, -, -, -⟩ := hconcat V D p w a b m s α β L M hp hset
  have hQR : concatRange piece 1 (2 * m - 1) ∈ R := (hRmem _).2 ⟨piece, hpc, rfl⟩
  have hQnd := (hRl.1.1 _ hQR).2
  have hmt : ∀ c n, 1 ≤ c → c + n ≤ 2 * m - 1 → Matches piece c n :=
    fun c n h1 h2 k hk1 hk2 => hpc.2.2 k (by omega) (by omega)
  have hMb : ∀ μ', 1 ≤ μ' → μ' < m → a ≤ β μ' ∧ β μ' < b := fun μ' h1 h2 => by
    have := (hle 1 μ' le_rfl h1 h2.le).1; have := hne μ' h1 h2.le
    have := hlt μ' m h1 h2 le_rfl; have := hne m hm le_rfl; have := hset.2.1; have := hset.2.2.1
    omega
  have hnil : ∀ k, 1 ≤ k → k ≤ 2 * m - 1 → piece k ≠ [] := by
    intro k h1 h2
    rcases odd_or_even h1 with ⟨μ'', hμ'', rfl⟩ | ⟨μ'', hμ'', rfl⟩
    · exact ((hset.2.2.2.2.2.1 μ'' hμ'' (by omega)).1.1 _ (hpc.1 μ'' hμ'' (by omega))).1.1
    · exact ((hp.2.2.2.2.2.2 (β μ'') (hMb μ'' hμ'' (by omega)).1
        (hMb μ'' hμ'' (by omega)).2).1.1.1 _
        ((hset.2.2.2.2.2.2 μ'' hμ'' (by omega)).1 (hpc.2.1 μ'' hμ'' (by omega)))).1.1
  -- the pieces are paths, hence walks of the digraph that they form
  have hnd : ∀ k, 1 ≤ k → k ≤ 1 + (2 * m - 2) → piece k ≠ [] ∧ (piece k).Nodup := by
    intro k h1 h2
    refine ⟨hnil k h1 (by omega), ?_⟩
    rcases odd_or_even h1 with ⟨μ'', hμ'', rfl⟩ | ⟨μ'', hμ'', rfl⟩
    · exact ((hset.2.2.2.2.2.1 μ'' hμ'' (by omega)).1.1 _ (hpc.1 μ'' hμ'' (by omega))).2
    · exact ((hp.2.2.2.2.2.2 (β μ'') (hMb μ'' hμ'' (by omega)).1
        (hMb μ'' hμ'' (by omega)).2).1.1.1 _
        ((hset.2.2.2.2.2.2 μ'' hμ'' (by omega)).1 (hpc.2.1 μ'' hμ'' (by omega)))).2
  have hw : ∀ k, 1 ≤ k → k ≤ 2 * m - 1 → IsWalk (piecesGraph piece 1 (2 * m - 2)) (piece k) :=
    fun k h1 h2 => isWalk_piecesGraph hnd h1 (by omega)
  -- `Q = X · Z` with `X = Q_{1,ν}` and `Z` the rest, from the piece `M_ν` on
  have hsplit : concatRange piece 1 (2 * m - 1) =
      concat (concatFrom piece 1 (2 * ν - 2)) (concatFrom piece (2 * ν) (2 * m - 1 - 2 * ν)) := by
    rw [concatRange, show 2 * m - 1 - 1 = (2 * ν - 2) + 1 + (2 * m - 1 - 2 * ν) by omega,
      concatFrom_add (fun j h1 h2 => hnil j h1 (by omega))]
    congr 2
    omega
  -- `x` lies in `X`
  have hxX : x ∈ concatFrom piece 1 (2 * ν - 2) := by
    rw [concatRange, mem_concatFrom (hmt _ _ (by omega) (by omega))] at hx
    obtain ⟨k, hk1, hk2, hxk⟩ := hx
    rw [mem_concatFrom (hmt _ _ le_rfl (by omega))]
    exact ⟨k, by omega, by omega, hxk⟩
  -- `y` lies in `Z`
  have hyZ : y ∈ concatFrom piece (2 * ν) (2 * m - 1 - 2 * ν) := by
    rw [concatRange, mem_concatFrom (hmt _ _ (by omega) (by omega))] at hy
    obtain ⟨k, hk1, hk2, hyk⟩ := hy
    rw [mem_concatFrom (hmt _ _ (by omega) (by omega))]
    exact ⟨k, by omega, by omega, hyk⟩
  -- the first vertex `z` of `Z` is the last vertex of `Q_{μ,ν}`, which is not on `Q_{μ',ν'}`
  obtain ⟨z, hz1, hz2⟩ := hpc.2.2 (2 * ν - 1) (by omega) (by omega)
  rw [show 2 * ν - 1 + 1 = 2 * ν by omega] at hz2
  have hZs := startsAt_concatFrom hcw (c := 2 * ν) (n := 2 * m - 1 - 2 * ν)
    (fun k h1 h2 => hw k (by omega) (by omega)) (hmt _ _ (by omega) (by omega)) hz2
  have hY1e : EndsAt (concatRange piece (2 * μ - 1) (2 * ν - 1)) z := by
    rw [concatRange]
    refine endsAt_concatFrom hcw (fun k h1 h2 => hw k (by omega) (by omega))
      (hmt _ _ (by omega) (by omega)) ?_
    rwa [show 2 * μ - 1 + (2 * ν - 1 - (2 * μ - 1)) = 2 * ν - 1 by omega]
  have hyz : y ≠ z := by
    rintro rfl
    have h1 := (hpieces V D p w a b m s α β L M hp hset piece hpc μ ν hμ hμν (by omega)).2.1
      (Paper.Lib.mem_listGraph_verts.2 (Paper.Lib.EndsAt.mem hY1e))
    have h2 := (hpieces V D p w a b m s α β L M hp hset piece hpc μ' ν' (by omega) hμ'ν' hν'm).2.1
      (Paper.Lib.mem_listGraph_verts.2 hy)
    have hb1 := (hle 1 μ le_rfl hμ (by omega)).1
    have hb2 := (hle ν' m (by omega) hν'm le_rfl).2
    have hb3 := (hle μ ν hμ hμν (by omega)).1
    have hb4 := hne ν (by omega) (by omega)
    have hb5 := (hle ν m (by omega) (by omega) le_rfl).2
    have hb6 := (hle 1 μ' le_rfl (by omega) (by omega)).1
    have hb7 := (hle μ' ν' (by omega) hμ'ν' hν'm).1
    have hb8 := hne ν' (by omega) hν'm
    have hb9 := hlt ν μ' (by omega) hνμ' (by omega)
    have ha := hset.2.1
    have hb := hset.2.2.1
    exact Finset.disjoint_left.1 ((hi V D p w a b hp).1 (α μ) (β ν) (α μ') (β ν')
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hb9)) h1 h2
  have hyZt : y ∈ (concatFrom piece (2 * ν) (2 * m - 1 - 2 * ν)).tail := by
    rw [Paper.Lib.StartsAt.eq_cons hZs, List.mem_cons] at hyZ
    rcases hyZ with h | h
    · exact absurd h hyz
    · exact h
  rw [hsplit, Paper.Lib.concat_eq]
  refine precedes_of_append ?_ hxX hyZt
  rw [← Paper.Lib.concat_eq, ← hsplit]
  exact hQnd


/-- Proof of `lem:s3-parts` (iii), line 3719: from `Q ∩ D_{α_μ,β_μ} = L_μ` (`iii_inter`). -/
theorem lem_s3_parts.step_uv_on_pieces (hinter : Paper.Statements.lem_s3_parts.iii_inter) :
    Paper.Statements.lem_s3_parts.step_uv_on_pieces := by
  intro V _ D p w a b m s α β L M hp hset piece hpc μ hμ hμm u hu hupart
  have := congrArg Digraph.verts ((hinter V D p w a b m s α β L M hp hset piece hpc).2 μ hμ hμm)
  have hmem : u ∈ ((listGraph (concatRange piece 1 (2 * m - 1))).inter
      (p.part (α μ) (β μ))).verts :=
    Finset.mem_inter.2 ⟨Paper.Lib.mem_listGraph_verts.2 hu, hupart⟩
  rw [this] at hmem
  exact Paper.Lib.mem_listGraph_verts.1 hmem

/-- Proof of `lem:s3-parts` (iii), line 3720: `u` precedes `v` by the asserted ordering (`iii_order`,
for the pieces `L_μ = Q_{μ,μ}` and `L_ν = Q_{ν,ν}`); `Q[u,v]` is a subpath of `Q_{μ,ν}`, since
`Q_{μ,ν}` is a subpath of `Q` (`step_pieces_in_part`, line 3715) that contains `u` and `v`, and `Q` is a
path of the linkage of `iii_concat` (line 3714, so it has no repeated vertex). -/
theorem lem_s3_parts.step_subpath_in_Q (horder : Paper.Statements.lem_s3_parts.iii_order)
    (hpieces : Paper.Statements.lem_s3_parts.step_pieces_in_part)
    (hconcat : Paper.Statements.lem_s3_parts.iii_concat) :
    Paper.Statements.lem_s3_parts.step_subpath_in_Q := by
  intro V _ D p w a b m s α β L M hp hset piece hpc μ ν hμ hμν hνm u hu' v hv'
  have hm := hset.1
  have hmt : ∀ c n, 1 ≤ c → c + n ≤ 2 * m - 1 → Matches piece c n :=
    fun c n h1 h2 k hk1 hk2 => hpc.2.2 k (by omega) (by omega)
  have hpieceeq : ∀ μ, concatRange piece (2 * μ - 1) (2 * μ - 1) = piece (2 * μ - 1) := fun μ => by
    rw [concatRange, Nat.sub_self, concatFrom_zero]
  have hprec := horder V D p w a b m s α β L M hp hset piece hpc μ μ ν ν hμ le_rfl hμν le_rfl hνm
    u (by rw [hpieceeq]; exact hu') v (by rw [hpieceeq]; exact hv')
  refine ⟨hprec, ?_⟩
  obtain ⟨hinf, -⟩ := hpieces V D p w a b m s α β L M hp hset piece hpc μ ν hμ hμν.le hνm
  obtain ⟨R, hRmem, hRl, -, -, -⟩ := hconcat V D p w a b m s α β L M hp hset
  have hQnd := (hRl.1.1 _ ((hRmem _).2 ⟨piece, hpc, rfl⟩)).2
  have huY : u ∈ concatRange piece (2 * μ - 1) (2 * ν - 1) := by
    rw [concatRange, mem_concatFrom (hmt _ _ (by omega) (by omega))]
    exact ⟨2 * μ - 1, le_rfl, by omega, hu'⟩
  have hvY : v ∈ concatRange piece (2 * μ - 1) (2 * ν - 1) := by
    rw [concatRange, mem_concatFrom (hmt _ _ (by omega) (by omega))]
    exact ⟨2 * ν - 1, by omega, by omega, hv'⟩
  rw [subpath_eq_of_infix hQnd hinf huY hvY]
  exact Paper.Lib.subpath_infix _ u v

/-- `lem:s3-parts` (iii), last assertion, from the two steps of the last paragraph of the proof
(`step_uv_on_pieces`, `step_subpath_in_Q`) and `Q_{μ,ν} ⊆ D_{α_μ,β_ν}` (`step_pieces_in_part`,
line 3715): "Therefore, `Q[u,v] ⊆ D_{α_μ,β_ν}`". -/
theorem lem_s3_parts.iii_subpath (huv : Paper.Statements.lem_s3_parts.step_uv_on_pieces)
    (hsq : Paper.Statements.lem_s3_parts.step_subpath_in_Q)
    (hpieces : Paper.Statements.lem_s3_parts.step_pieces_in_part) :
    Paper.Statements.lem_s3_parts.iii_subpath := by
  intro V _ D p w a b m s α β L M hp hset piece hpc μ ν hμ hμν hνm u hu hupart v hv hvpart
  have hu' := huv V D p w a b m s α β L M hp hset piece hpc μ hμ (by omega) u hu hupart
  have hv' := huv V D p w a b m s α β L M hp hset piece hpc ν (by omega) hνm v hv hvpart
  obtain ⟨hprec, hinf⟩ := hsq V D p w a b m s α β L M hp hset piece hpc μ ν hμ hμν hνm u hu' v hv'
  refine ⟨hprec, ?_⟩
  exact Paper.Lib.IsSubgraph.trans (Paper.Lib.listGraph_isSubgraph_of_infix hinf)
    (hpieces V D p w a b m s α β L M hp hset piece hpc μ ν hμ hμν.le hνm).2

theorem fig_parts_concat (hii : Paper.Statements.lem_s3_parts.ii)
    (hinter : Paper.Statements.lem_s3_parts.iii_inter) : Paper.Statements.fig_parts_concat := by
  intro V _ D p α β L M hp hα1 hβ1 hα2 hβ2 hα3 hβ3 hset
  -- the parts of two clusters with one linkage between them
  have htwo : ∀ i, p.part i (i + 1) = ((p.S i).union (p.S (i + 1))).union (linkGraph (p.P i)) := by
    intro i
    refine Paper.Lib.Digraph.ext' ?_ ?_
    · ext v
      simp only [mem_part_verts, Paper.Lib.Digraph.union_verts, Finset.mem_union, linkGraph,
        Paper.Lib.Digraph.biUnion_verts, Finset.mem_biUnion, Paper.Lib.mem_listGraph_verts]
      constructor
      · rintro (⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, hQ, hv⟩)
        · rcases (by omega : h = i ∨ h = i + 1) with rfl | rfl
          · exact Or.inl (Or.inl h3)
          · exact Or.inl (Or.inr h3)
        · rw [show g = i by omega] at hQ
          exact Or.inr ⟨Q, hQ, hv⟩
      · rintro ((h | h) | ⟨Q, hQ, hv⟩)
        · exact Or.inl ⟨i, le_rfl, by omega, h⟩
        · exact Or.inl ⟨i + 1, by omega, le_rfl, h⟩
        · exact Or.inr ⟨i, le_rfl, by omega, Q, hQ, hv⟩
    · ext e
      simp only [mem_part_arcs, Paper.Lib.Digraph.union_arcs, Finset.mem_union,
        Paper.Lib.mem_linkGraph_arcs]
      constructor
      · rintro (⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, hQ, he⟩)
        · rcases (by omega : h = i ∨ h = i + 1) with rfl | rfl
          · exact Or.inl (Or.inl h3)
          · exact Or.inl (Or.inr h3)
        · rw [show g = i by omega] at hQ
          exact Or.inr ⟨Q, hQ, he⟩
      · rintro ((h | h) | ⟨Q, hQ, he⟩)
        · exact Or.inl ⟨i, le_rfl, by omega, h⟩
        · exact Or.inl ⟨i + 1, by omega, le_rfl, h⟩
        · exact Or.inr ⟨i, le_rfl, by omega, Q, hQ, he⟩
  have hone : p.part 2 2 = p.S 2 := by
    refine Paper.Lib.Digraph.ext' ?_ ?_
    · ext v
      rw [mem_part_verts]
      constructor
      · rintro (⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, -⟩)
        · rwa [show h = 2 by omega] at h3
        · omega
      · intro hv; exact Or.inl ⟨2, le_rfl, le_rfl, hv⟩
    · ext e
      rw [mem_part_arcs]
      constructor
      · rintro (⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, -⟩)
        · rwa [show h = 2 by omega] at h3
        · omega
      · intro he; exact Or.inl ⟨2, le_rfl, le_rfl, he⟩
  refine ⟨htwo 0, hone, htwo 3, fun g hg R hR => ?_, fun μ hμ => ?_,
    part_mono p le_rfl (by omega), part_mono p (by omega) le_rfl, ?_, fun piece hpc => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := hii V D p 3 0 4 hp g (Nat.zero_le _) (by omega) R hR
    intro v hvR hv
    rw [Finset.mem_union, Finset.mem_union] at hv
    rcases hg with rfl | rfl
    · rcases hv with (hv | hv) | hv
      · exact Or.inl (h1 0 le_rfl (by omega) v hvR hv)
      · exact Or.inr (h2 2 le_rfl (by omega) v hvR hv)
      · exact absurd hv (Finset.disjoint_left.1 (h3 3 4 (by omega) (by omega) le_rfl
          (Or.inr (by omega))) (List.mem_toFinset.2 hvR))
    · rcases hv with (hv | hv) | hv
      · exact absurd hv (Finset.disjoint_left.1 (h3 0 1 le_rfl (by omega) (by omega)
          (Or.inl (by omega))) (List.mem_toFinset.2 hvR))
      · exact Or.inl (h1 2 (by omega) le_rfl v hvR hv)
      · exact Or.inr (h2 4 (by omega) le_rfl v hvR hv)
  · obtain ⟨-, -, -, -, hcons, -, hM⟩ := hset
    have hl := fun g (hg1 : 0 ≤ g) (hg2 : g < 4) => (hp.2.2.2.2.2.2 g hg1 hg2).1
    rcases hμ with rfl | rfl
    · have hsub := (hM 1 le_rfl (by omega)).1
      rw [hβ1] at hsub ⊢
      rw [hα2]
      exact ⟨le_trans (Paper.Lib.starts_mono hsub) (Paper.Lib.IsXYLinkage.starts_subset (hl 1
        (Nat.zero_le _) (by omega))), le_trans (Paper.Lib.ends_mono hsub)
        (Paper.Lib.IsXYLinkage.ends_subset (hl 1 (Nat.zero_le _) (by omega)))⟩
    · have hsub := (hM 2 (by omega) (by omega)).1
      rw [hβ2] at hsub ⊢
      rw [hα3]
      exact ⟨le_trans (Paper.Lib.starts_mono hsub) (Paper.Lib.IsXYLinkage.starts_subset (hl 2
        (Nat.zero_le _) (by omega))), le_trans (Paper.Lib.ends_mono hsub)
        (Paper.Lib.IsXYLinkage.ends_subset (hl 2 (Nat.zero_le _) (by omega)))⟩
  · exact Paper.Lib.biUnion_isSubgraph (fun Q hQ => listGraph_isSubgraph_part p (by omega)
      (by omega) hQ)
  · have := (hinter V D p 3 0 4 3 2 α β L M hp hset piece hpc).1 2 3 (by omega) (by omega) le_rfl
    rw [hα2, hβ3] at this
    exact this

end Paper.Proofs
