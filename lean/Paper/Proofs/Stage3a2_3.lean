import Paper.Statements.Stage3a
import Paper.Statements.PrelimWL
import Paper.Statements.PrelimDigraphs
import Paper.Lib.Stage3a2

/-!
# Proofs of Section 13, first part: `lem:s3-assembly` and its steps

One theorem `Paper.Proofs.X` for each claim `Paper.Statements.X`, whose hypotheses are the claims
that the paper's proof of `X` uses.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib Paper.Lib.Stage3a2


theorem lem_s3_assembly.step_outer (hbd : Paper.Statements.lem_s3_assembly.param_bounds) :
    Paper.Statements.lem_s3_assembly.step_outer := by
  intro V _ D p K Lk T hset
  obtain ⟨hK, hp, -⟩ := hset
  obtain ⟨h1, h2⟩ := hbd K hK
  have hKw : K ≤ assemblyW K := by nlinarith
  have hc0 := hp.2.2.2.2.1 0 le_rfl (Nat.zero_le _)
  have hcq := hp.2.2.2.2.1 (2 * assemblyQ K) (Nat.zero_le _) le_rfl
  refine ⟨fun Y hY hYc => ?_, fun X hX hXc => ?_⟩
  · obtain ⟨X, hX, hXc⟩ := Finset.exists_subset_card_eq (s := p.A 0) (n := K) (by rw [hc0.2.2.2.1]; exact hKw)
    obtain ⟨Lo, hLo, hLoc⟩ := hc0.2.2.2.2.2 X hX Y hY (by rw [hXc, hYc])
    exact ⟨X, hX, Lo, hLo, by rw [hLoc, hXc]⟩
  · obtain ⟨Y, hY, hYc⟩ := Finset.exists_subset_card_eq (s := p.B (2 * assemblyQ K)) (n := K)
      (by rw [hcq.2.2.2.2.1]; exact hKw)
    obtain ⟨Lo, hLo, hLoc⟩ := hcq.2.2.2.2.2 X hX Y hY (by rw [hXc, hYc])
    exact ⟨Y, hY, Lo, hLo, by rw [hLoc, hXc]⟩

/-- Tacit uses: `obs_full_linkage` (ends of the linkages around `C_i`) and
`sec_prelim_digraphs.linkage_distinct_ends` (distinct paths of a linkage have distinct starts and ends,
so `e⁻` and `e⁺` are injective). -/
theorem lem_s3_assembly.step_ends (hfull : Paper.Statements.obs_full_linkage)
    (hdist : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends) :
    Paper.Statements.lem_s3_assembly.step_ends := by
  intro V _ D p K Lk T hset i hi
  classical
  obtain ⟨hK, hp, hact⟩ := hset
  obtain ⟨hLk, hLkc, -⟩ := hact i hi
  rw [Finset.mem_Icc] at hi
  -- the clusters and linkages around `C_i`
  have hci := hp.2.2.2.2.1 (2 * i - 1) (Nat.zero_le _) (by omega)
  have hcm := hp.2.2.2.2.1 (2 * i - 2) (Nat.zero_le _) (by omega)
  have hcp := hp.2.2.2.2.1 (2 * i) (Nat.zero_le _) (by omega)
  obtain ⟨hPm, hPmc, -⟩ := hp.2.2.2.2.2.2 (2 * i - 2) (Nat.zero_le _) (by omega)
  obtain ⟨hPp, hPpc, -⟩ := hp.2.2.2.2.2.2 (2 * i - 1) (Nat.zero_le _) (by omega)
  have e1 : 2 * i - 2 + 1 = 2 * i - 1 := by omega
  have e2 : 2 * i - 1 + 1 = 2 * i := by omega
  rw [e1] at hPm
  rw [e2] at hPp
  have hfPm := hfull V D _ _ _ _ hcm.2.2.2.2.1 hci.2.2.2.1 hPm hPmc
  have hfPp := hfull V D _ _ _ _ hci.2.2.2.2.1 hcp.2.2.2.1 hPp hPpc
  have hfL := hfull V _ _ _ _ _ hci.2.2.2.1 hci.2.2.2.2.1 hLk hLkc
  -- existence of the incoming and outgoing paths
  have hin : ∀ ρ ∈ Lk i, ∃ M ∈ p.P (2 * i - 2), ∃ y, StartsAt ρ y ∧ EndsAt M y := by
    intro ρ hρ
    obtain ⟨y, hy, hρy⟩ := (IsXYLinkage.isXYPath hLk hρ).1
    have : y ∈ ends (p.P (2 * i - 2)) := by rw [hfPm.2]; exact hy
    obtain ⟨M, hM, hMy⟩ := mem_ends.1 this
    exact ⟨M, hM, y, hρy, hMy⟩
  have hout : ∀ ρ ∈ Lk i, ∃ M ∈ p.P (2 * i - 1), ∃ y, EndsAt ρ y ∧ StartsAt M y := by
    intro ρ hρ
    obtain ⟨y, hy, hρy⟩ := (IsXYLinkage.isXYPath hLk hρ).2
    have : y ∈ starts (p.P (2 * i - 1)) := by rw [hfPp.1]; exact hy
    obtain ⟨M, hM, hMy⟩ := mem_starts.1 this
    exact ⟨M, hM, y, hρy, hMy⟩
  have hne : (Lk i).Nonempty := by
    rw [← Finset.card_pos, hLkc]; unfold assemblyW; omega
  obtain ⟨ρ0, hρ0⟩ := hne
  obtain ⟨v0, -⟩ := exists_startsAt (IsPath.ne_nil (IsXYLinkage.isPath hLk hρ0))
  refine ⟨⟨fun ρ => if h : ρ ∈ Lk i then ((Classical.choose (hin ρ h))).headD v0 else v0,
    fun ρ => if h : ρ ∈ Lk i then ((Classical.choose (hout ρ h))).getLastD v0 else v0,
    fun ρ hρ => ⟨?_, ?_⟩⟩, fun em ep hE => ⟨?_, ?_⟩⟩
  · obtain ⟨hM, y, hy1, hy2⟩ := Classical.choose_spec (hin ρ hρ)
    refine ⟨_, hM, ?_, y, hy1, hy2⟩
    simp only [dif_pos hρ]
    exact startsAt_headD (IsPath.ne_nil (IsXYLinkage.isPath hPm hM)) v0
  · obtain ⟨hM, y, hy1, hy2⟩ := Classical.choose_spec (hout ρ hρ)
    refine ⟨_, hM, ?_, y, hy1, hy2⟩
    simp only [dif_pos hρ]
    exact endsAt_getLastD (IsPath.ne_nil (IsXYLinkage.isPath hPp hM)) v0
  · -- `e⁻` is a bijection onto `B(R_{i-1})`
    refine ⟨fun ρ hρ => ?_, fun ρ hρ ρ' hρ' he => ?_, fun b hb => ?_⟩
    · obtain ⟨⟨M, hM, hMs, -⟩, -⟩ := hE ρ hρ
      exact IsXYPath.startsAt_mem (IsXYLinkage.isXYPath hPm hM) hMs
    · obtain ⟨⟨M, hM, hMs, y, hy, hMy⟩, -⟩ := hE ρ hρ
      obtain ⟨⟨M', hM', hMs', y', hy', hMy'⟩, -⟩ := hE ρ' hρ'
      rw [he] at hMs
      have hMM : M = M' := IsLinkage.eq_of_startsAt hdist hPm.1 hM hM' hMs hMs'
      subst hMM
      have hyy : y = y' := EndsAt.unique hMy hMy'
      subst hyy
      exact IsLinkage.eq_of_startsAt hdist hLk.1 hρ hρ' hy hy'
    · have : b ∈ starts (p.P (2 * i - 2)) := by rw [hfPm.1]; exact hb
      obtain ⟨M, hM, hMb⟩ := mem_starts.1 this
      obtain ⟨a, ha, hMa⟩ := (IsXYLinkage.isXYPath hPm hM).2
      have : a ∈ starts (Lk i) := by rw [hfL.1]; exact ha
      obtain ⟨ρ, hρ, hρa⟩ := mem_starts.1 this
      refine ⟨ρ, hρ, ?_⟩
      obtain ⟨⟨M', hM', hMs', y', hy', hMy'⟩, -⟩ := hE ρ hρ
      have : y' = a := StartsAt.unique hy' hρa
      subst this
      have : M' = M := IsLinkage.eq_of_endsAt hdist hPm.1 hM' hM hMy' hMa
      subst this
      exact StartsAt.unique hMs' hMb
  · -- `e⁺` is a bijection onto `A(R_i)`
    refine ⟨fun ρ hρ => ?_, fun ρ hρ ρ' hρ' he => ?_, fun b hb => ?_⟩
    · obtain ⟨-, ⟨M, hM, hMe, -⟩⟩ := hE ρ hρ
      exact IsXYPath.endsAt_mem (IsXYLinkage.isXYPath hPp hM) hMe
    · obtain ⟨-, ⟨M, hM, hMe, y, hy, hMy⟩⟩ := hE ρ hρ
      obtain ⟨-, ⟨M', hM', hMe', y', hy', hMy'⟩⟩ := hE ρ' hρ'
      rw [he] at hMe
      have hMM : M = M' := IsLinkage.eq_of_endsAt hdist hPp.1 hM hM' hMe hMe'
      subst hMM
      have hyy : y = y' := StartsAt.unique hMy hMy'
      subst hyy
      exact IsLinkage.eq_of_endsAt hdist hLk.1 hρ hρ' hy hy'
    · have : b ∈ ends (p.P (2 * i - 1)) := by rw [hfPp.2]; exact hb
      obtain ⟨M, hM, hMb⟩ := mem_ends.1 this
      obtain ⟨a, ha, hMa⟩ := (IsXYLinkage.isXYPath hPp hM).1
      have : a ∈ ends (Lk i) := by rw [hfL.2]; exact ha
      obtain ⟨ρ, hρ, hρa⟩ := mem_ends.1 this
      refine ⟨ρ, hρ, ?_⟩
      obtain ⟨-, ⟨M', hM', hMe', y', hy', hMy'⟩⟩ := hE ρ hρ
      have : y' = a := EndsAt.unique hy' hρa
      subst this
      have : M' = M := IsLinkage.eq_of_startsAt hdist hPp.1 hM' hM hMy' hMa
      subst this
      exact EndsAt.unique hMe' hMb


/-- Tacit use of `sec_prelim_digraphs.subpath_wd`: the connections `J_{y,x} = T_i[u,v]` and the segment
`U^y_2 = U_2[en(J_{y,1}), st(J_{y,2})]` are paths with these ends. -/
theorem fig_s3_column (hconn : Paper.Statements.lem_s3_assembly.step_connections)
    (hsubwd : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.fig_s3_column := by
  intro V _ D p Lk T μ U sel J hset hmarks hrows hsel hord hJ y hy
  obtain ⟨hK, hp, hact⟩ := hset
  obtain ⟨hrow, -, hcap, hseg, -⟩ := hrows
  have hy1 : (1 : ℕ) ∈ Finset.Icc 1 (3 - 1) := by simp
  have hy2 : (2 : ℕ) ∈ Finset.Icc 1 (3 - 1) := by simp
  -- the connection `J_{y,x}` for `x = 1, 2`
  have hconnx : ∀ x ∈ Finset.Icc 1 (3 - 1), IsPath (p.S (2 * sel y x - 1)) (J y x) ∧
      ∃ u v, StartsAt (J y x) u ∧ EndsAt (J y x) v ∧ u ∈ U x ∧ v ∈ U (x + 1) ∧
        u ∈ (p.S (2 * sel y x - 1)).verts ∧ v ∈ (p.S (2 * sel y x - 1)).verts := by
    intro x hx
    have hsx := hsel.1 y hy x hx
    obtain ⟨-, -, hTp, -⟩ := (hact (sel y x) hsx).2.2
    obtain ⟨u, v, hu, hv, hJe⟩ := hJ y hy x hx
    have hxI : x + 1 ≤ 3 := by simp only [Finset.mem_Icc] at hx; omega
    have hx1 : 1 ≤ x := by simp only [Finset.mem_Icc] at hx; omega
    obtain ⟨hpre, -⟩ := hconn V _ (T (sel y x)) (fun z => listGraph (μ (sel y x) z)) 3 x u v hTp
      (hord y hy x hx) hx1 (by omega) hu hv
    have hum : u ∈ ((listGraph (U x)).inter (p.S (2 * sel y x - 1))).verts := by
      rw [hcap (sel y x) hsx x (Finset.mem_Icc.2 ⟨hx1, by omega⟩)]; exact hu.1
    have hvm : v ∈ ((listGraph (U (x + 1))).inter (p.S (2 * sel y x - 1))).verts := by
      rw [hcap (sel y x) hsx (x + 1) (Finset.mem_Icc.2 ⟨by omega, hxI⟩)]; exact hv.1
    simp only [Digraph.inter, listGraph, Finset.mem_inter, List.mem_toFinset] at hum hvm
    rw [hJe]
    exact ⟨IsPath.subpath hsubwd hTp (Precedes.mem_left hpre) (Or.inr hpre), u, v,
      startsAt_subpath' hsubwd hTp.2 (Precedes.mem_left hpre) (Or.inr hpre),
      endsAt_subpath' hsubwd hTp.2 (Precedes.mem_left hpre) (Or.inr hpre), hum.1, hvm.1, hum.2, hvm.2⟩
  obtain ⟨hJ1p, u1, v1, hu1s, hv1e, hu1U, hv1U, -, hv1S⟩ := hconnx 1 hy1
  obtain ⟨hJ2p, u2, v2, hu2s, hv2e, hu2U, hv2U, hu2S, -⟩ := hconnx 2 hy2
  have hlt : sel y 1 < sel y 2 := hsel.2 y hy 1 hy1 y hy 2 hy2 (Or.inr ⟨rfl, by norm_num⟩)
  have hs2 := hsel.1 y hy 2 hy2
  have hq2 : 2 * sel y 2 - 1 ≤ 2 * assemblyQ 3 := by
    simp only [Finset.mem_Icc] at hs2; omega
  obtain ⟨hpre, hsub⟩ := hseg 2 (by simp) (2 * sel y 1 - 1) (2 * sel y 2 - 1) (by omega) hq2 v1 hv1U
    hv1S u2 hu2U hu2S
  have hseq : segBetween (U 2) (J y 1) (J y 2) = subpath (U 2) v1 u2 := segBetween_eq hv1e hu2s
  have hU2 := (hrow 2 (by simp)).1
  refine ⟨rfl, ⟨hJ1p, ⟨u1, hu1U, hu1s⟩, ⟨v1, hv1U, hv1e⟩⟩, ⟨hJ2p, ⟨u2, hu2U, hu2s⟩, ⟨v2, hv2U, hv2e⟩⟩,
    ⟨v1, u2, hv1e, hu2s, hpre, hseq⟩, ?_⟩
  rw [hseq]
  exact IsPath.of_listGraph_isSubgraph (IsPath.subpath hsubwd hU2 (Precedes.mem_left hpre) (Or.inr hpre)) hsub

/-- The paper's proof (line 8735) cites `obs:subpath`(ii) for the order of the disjoint paths `T_i ∩ ρ`
on `T_i`; the Lean proof uses this argument in the form of `sec:s3-grids` (lines 8100-8101),
`sec_s3_grids.meets_dichotomy` (tacit), so the cited `obs_subpath.ii` is kept as a hypothesis but is not
used directly. -/
theorem lem_s3_assembly.step_marks (hes : Paper.Statements.lem_erdos_szekeres)
    (hdich : Paper.Statements.sec_s3_grids.meets_dichotomy)
    (_hsub_ii : Paper.Statements.obs_subpath.ii) :
    Paper.Statements.lem_s3_assembly.step_marks := by
  intro V _ F T Fs ord K hK hT hFp hdisj hFT hinj hcard
  classical
  -- the order of the tracks along `T`
  have hex : ∀ ρ ∈ Fs, ∃ v ∈ ρ.toFinset, v ∈ T := by
    intro ρ hρ
    obtain ⟨v, hv, hvT⟩ := IsPathDigraph.exists_mem_inter (hFT ρ hρ)
    exact ⟨v, hv, hvT⟩
  let key : List V → ℕ := fun ρ => if hρ : ∃ v ∈ ρ.toFinset, v ∈ T then
    T.idxOf (Classical.choose (exists_isFirstAlong hρ)) else 0
  have hkey : ∀ ρ ∈ Fs, ∃ v, IsFirstAlong T ρ.toFinset v ∧ key ρ = T.idxOf v := by
    intro ρ hρ
    refine ⟨_, Classical.choose_spec (exists_isFirstAlong (hex ρ hρ)), ?_⟩
    simp only [key, dif_pos (hex ρ hρ)]
  have hmb : ∀ ρ ∈ Fs, ∀ ρ' ∈ Fs, key ρ < key ρ' → MeetsBefore T (listGraph ρ) (listGraph ρ') := by
    intro ρ hρ ρ' hρ' hlt
    have hne : ρ ≠ ρ' := fun he => by rw [he] at hlt; exact lt_irrefl _ hlt
    obtain ⟨v, hv, hkv⟩ := hkey ρ hρ
    obtain ⟨v', hv', hkv'⟩ := hkey ρ' hρ'
    have hdj : Disjoint ((listGraph ρ).verts ∩ T.toFinset) ((listGraph ρ').verts ∩ T.toFinset) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left (hdisj ρ hρ ρ' hρ' hne))
    rcases hdich V F T (listGraph ρ) (listGraph ρ') hT (hFT ρ hρ) (hFT ρ' hρ') hdj with h | h
    · exact h
    · have := Precedes.idxOf_lt hT.2 (h.2.2.2 v' hv'.1 hv'.2.1 v hv.1 hv.2.1)
      rw [hkv, hkv'] at hlt; omega
  have hkinj : Set.InjOn key (Fs : Set (List V)) := by
    intro ρ hρ ρ' hρ' he
    by_contra hne
    obtain ⟨v, hv, hkv⟩ := hkey ρ hρ
    obtain ⟨v', hv', hkv'⟩ := hkey ρ' hρ'
    have : v = v' := eq_of_idxOf_eq hv.2.1 hv'.2.1 (by rw [← hkv, ← hkv']; exact he)
    subst this
    exact Finset.disjoint_left.1 (hdisj ρ hρ ρ' hρ' hne) hv.1 hv'.1
  obtain ⟨t, htm, -, htk⟩ := exists_sorted_enum Fs key hkinj
  set n := Fs.card with hn
  have htinj : ∀ k < n, ∀ k' < n, t k = t k' → k = k' := by
    intro k hk k' hk' he
    rcases lt_trichotomy k k' with h | h | h
    · have := htk k k' h hk'; rw [he] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := htk k' k h hk; rw [he] at this; exact absurd this (lt_irrefl _)
  let x : Fin n → ℝ := fun k => (ord (t k) : ℝ)
  have hxinj : Function.Injective x := by
    intro k k' he
    simp only [x, Nat.cast_inj] at he
    exact Fin.ext (htinj k k.2 k' k'.2 (hinj (htm k k.2) (htm k' k'.2) he))
  rcases hes K K (by omega) (by omega) n x hxinj (by rw [← pow_two]; exact hcard) with ⟨c, hc, hxc⟩ | ⟨c, hc, hxc⟩
  · -- increasing: the marks in the order of `T`
    let μ : ℕ → List V := fun z => if h : z - 1 < K then t (c ⟨z - 1, h⟩) else []
    have hμ : ∀ z, 1 ≤ z → z ≤ K → ∃ h : z - 1 < K, μ z = t (c ⟨z - 1, h⟩) :=
      fun z h1 h2 => ⟨by omega, by simp only [μ, dif_pos (show z - 1 < K by omega)]⟩
    refine ⟨μ, fun z hz => ?_, fun z z' h1 h2 h3 => ?_, Or.inl (fun z z' h1 h2 h3 => ?_)⟩
    · rw [Finset.mem_Icc] at hz
      obtain ⟨h, he⟩ := hμ z hz.1 hz.2
      rw [he]; exact htm _ (c _).2
    · obtain ⟨h, he⟩ := hμ z h1 (by omega)
      obtain ⟨h', he'⟩ := hμ z' (by omega) h3
      rw [he, he']
      have : x (c ⟨z - 1, h⟩) < x (c ⟨z' - 1, h'⟩) := hxc (show (⟨z - 1, h⟩ : Fin K) < ⟨z' - 1, h'⟩ by
        simp only [Fin.mk_lt_mk]; omega)
      simp only [x] at this
      exact_mod_cast this
    · obtain ⟨h, he⟩ := hμ z h1 (by omega)
      obtain ⟨h', he'⟩ := hμ z' (by omega) h3
      beta_reduce
      rw [he, he']
      have hcc : c ⟨z - 1, h⟩ < c ⟨z' - 1, h'⟩ := hc (show (⟨z - 1, h⟩ : Fin K) < ⟨z' - 1, h'⟩ by
        simp only [Fin.mk_lt_mk]; omega)
      exact hmb _ (htm _ (c _).2) _ (htm _ (c _).2) (htk _ _ hcc (c _).2)
  · -- decreasing: the marks in the reverse order of `T`
    let μ : ℕ → List V := fun z => if h : K - z < K then t (c ⟨K - z, h⟩) else []
    have hμ : ∀ z, 1 ≤ z → z ≤ K → ∃ h : K - z < K, μ z = t (c ⟨K - z, h⟩) :=
      fun z h1 h2 => ⟨by omega, by simp only [μ, dif_pos (show K - z < K by omega)]⟩
    refine ⟨μ, fun z hz => ?_, fun z z' h1 h2 h3 => ?_, Or.inr (fun z z' h1 h2 h3 => ?_)⟩
    · rw [Finset.mem_Icc] at hz
      obtain ⟨h, he⟩ := hμ z hz.1 hz.2
      rw [he]; exact htm _ (c _).2
    · obtain ⟨h, he⟩ := hμ z h1 (by omega)
      obtain ⟨h', he'⟩ := hμ z' (by omega) h3
      rw [he, he']
      have : x (c ⟨K - z, h⟩) < x (c ⟨K - z', h'⟩) := hxc (show (⟨K - z', h'⟩ : Fin K) < ⟨K - z, h⟩ by
        simp only [Fin.mk_lt_mk]; omega)
      simp only [x] at this
      exact_mod_cast this
    · obtain ⟨h, he⟩ := hμ (K + 1 - z) (by omega) (by omega)
      obtain ⟨h', he'⟩ := hμ (K + 1 - z') (by omega) (by omega)
      beta_reduce
      rw [he, he']
      have hcc : c ⟨K - (K + 1 - z), h⟩ < c ⟨K - (K + 1 - z'), h'⟩ :=
        hc (show (⟨K - (K + 1 - z), h⟩ : Fin K) < ⟨K - (K + 1 - z'), h'⟩ by
          simp only [Fin.mk_lt_mk]; omega)
      exact hmb _ (htm _ (c _).2) _ (htm _ (c _).2) (htk _ _ hcc (c _).2)


theorem lem_s3_assembly.step_align (hes : Paper.Statements.lem_erdos_szekeres)
    (hrev : Paper.Statements.par_s3_reverse_orders)
    (hends : Paper.Statements.lem_s3_assembly.step_ends)
    (hpar : Paper.Statements.lem_s3_assembly.param_es) :
    Paper.Statements.lem_s3_assembly.step_align := by
  intro V _ D p K Lk T aa bb em ep hset hbuf hE
  classical
  have hK := hset.1
  obtain ⟨hes1, -⟩ := hpar K hK
  -- for each active cluster, `K²` tracks along which the orders agree or are opposite
  have hsel : ∀ i, ∃ (F : Finset (List V)) (d : Bool), i ∈ Finset.Icc 1 (assemblyQ K) →
      F ⊆ Lk i ∧ F.card = K ^ 2 ∧ ∀ ρ ∈ F, ∀ ρ' ∈ F,
        ((bb (i - 1)).idxOf (em i ρ) < (bb (i - 1)).idxOf (em i ρ') ↔
          if d = true then (aa i).idxOf (ep i ρ') < (aa i).idxOf (ep i ρ)
          else (aa i).idxOf (ep i ρ) < (aa i).idxOf (ep i ρ')) := by
    intro i
    by_cases hi : i ∈ Finset.Icc 1 (assemblyQ K)
    swap
    · exact ⟨∅, false, fun h => absurd h hi⟩
    obtain ⟨-, hbij⟩ := hends V D p K Lk T hset i hi
    obtain ⟨hbm, hbp⟩ := hbij (em i) (ep i) (hE i hi)
    have hLkc := (hset.2.2 i hi).2.1
    rw [Finset.mem_Icc] at hi
    have hb1 := hbuf (i - 1) (Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩)
    have hb2 := hbuf i (Finset.mem_Icc.2 ⟨Nat.zero_le _, hi.2⟩)
    have e1 : 2 * (i - 1) = 2 * i - 2 := by omega
    rw [e1] at hb1
    obtain ⟨-, ⟨hbbn, hbbs⟩, -⟩ := hb1
    obtain ⟨⟨haan, haas⟩, -, -⟩ := hb2
    have hemb : ∀ ρ ∈ Lk i, em i ρ ∈ bb (i - 1) := fun ρ hρ => by
      rw [← List.mem_toFinset, hbbs]; exact hbm.mapsTo hρ
    have hepa : ∀ ρ ∈ Lk i, ep i ρ ∈ aa i := fun ρ hρ => by
      rw [← List.mem_toFinset, haas]; exact hbp.mapsTo hρ
    let key : List V → ℕ := fun ρ => (bb (i - 1)).idxOf (em i ρ)
    let f : List V → ℕ := fun ρ => (aa i).idxOf (ep i ρ)
    have hkinj : Set.InjOn key (Lk i : Set (List V)) := fun ρ hρ ρ' hρ' he =>
      hbm.injOn hρ hρ' (idxOf_injOn (hemb ρ hρ) (hemb ρ' hρ') he)
    have hfinj : Set.InjOn f (Lk i : Set (List V)) := fun ρ hρ ρ' hρ' he =>
      hbp.injOn hρ hρ' (idxOf_injOn (hepa ρ hρ) (hepa ρ' hρ') he)
    obtain ⟨t, htm, -, htk⟩ := exists_sorted_enum (Lk i) key hkinj
    set n := (Lk i).card with hn
    have htinj : ∀ k < n, ∀ k' < n, t k = t k' → k = k' := by
      intro k hk k' hk' he
      rcases lt_trichotomy k k' with h | h | h
      · have := htk k k' h hk'; rw [he] at this; exact absurd this (lt_irrefl _)
      · exact h
      · have := htk k' k h hk; rw [he] at this; exact absurd this (lt_irrefl _)
    have hkeylt : ∀ k < n, ∀ k' < n, (key (t k) < key (t k') ↔ k < k') := by
      intro k hk k' hk'
      constructor
      · intro hlt
        by_contra hge
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with he | he
        · subst he; exact lt_irrefl _ hlt
        · exact absurd (htk k' k he hk) (by omega)
      · intro hlt; exact htk k k' hlt hk'
    let x : Fin n → ℝ := fun k => (f (t k) : ℝ)
    have hxinj : Function.Injective x := by
      intro k k' he
      simp only [x, Nat.cast_inj] at he
      exact Fin.ext (htinj k k.2 k' k'.2 (hfinj (htm k k.2) (htm k' k'.2) he))
    have hcard : (K ^ 2 - 1) * (K ^ 2 - 1) < n := by
      rw [hLkc, ← pow_two]; exact hes1
    have hK2 : 1 ≤ K ^ 2 := Nat.one_le_pow _ _ (by omega)
    -- the selected tracks
    have hsub : ∀ (c : Fin (K ^ 2) → Fin n), StrictMono c →
        (Finset.univ.image (fun j => t (c j))) ⊆ Lk i ∧
        (Finset.univ.image (fun j => t (c j))).card = K ^ 2 := by
      intro c hc
      refine ⟨fun ρ hρ => ?_, ?_⟩
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hρ; exact htm _ (c j).2
      · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
        intro j j' he
        exact hc.injective (Fin.ext (htinj _ (c j).2 _ (c j').2 he))
    rcases hes (K ^ 2) (K ^ 2) hK2 hK2 n x hxinj hcard with ⟨c, hc, hxc⟩ | ⟨c, hc, hxc⟩
    · refine ⟨Finset.univ.image (fun j => t (c j)), false, fun _ => ⟨(hsub c hc).1, (hsub c hc).2, ?_⟩⟩
      intro ρ hρ ρ' hρ'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hρ
      obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hρ'
      show key (t (c j)) < key (t (c j')) ↔ f (t (c j)) < f (t (c j'))
      rw [hkeylt _ (c j).2 _ (c j').2]
      have h1 : (c j : ℕ) < c j' ↔ j < j' := by
        rw [← Fin.lt_def]; exact StrictMono.lt_iff_lt hc
      have h2 : x (c j) < x (c j') ↔ j < j' := StrictMono.lt_iff_lt hxc
      simp only [x, Nat.cast_lt] at h2
      rw [h1, h2]
    · refine ⟨Finset.univ.image (fun j => t (c j)), true, fun _ => ⟨(hsub c hc).1, (hsub c hc).2, ?_⟩⟩
      intro ρ hρ ρ' hρ'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hρ
      obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hρ'
      show key (t (c j)) < key (t (c j')) ↔ f (t (c j')) < f (t (c j))
      rw [hkeylt _ (c j).2 _ (c j').2]
      have h1 : (c j : ℕ) < c j' ↔ j < j' := by
        rw [← Fin.lt_def]; exact StrictMono.lt_iff_lt hc
      have h2 : x (c j') < x (c j) ↔ j < j' := StrictAnti.lt_iff_gt hxc
      simp only [x, Nat.cast_lt] at h2
      rw [h1, h2]
  choose F d hF using hsel
  -- the reversals of the buffers
  obtain ⟨rev, -, hrevS⟩ : ∃ rev : ℕ → Bool, rev 0 = false ∧
      ∀ j, rev (j + 1) = xor (rev j) (d (j + 1)) :=
    ⟨fun i => Nat.rec false (fun j r => xor r (d (j + 1))) i, rfl, fun j => rfl⟩
  refine ⟨fun j => if rev j = true then (aa j).reverse else aa j,
    fun j => if rev j = true then (bb j).reverse else bb j, fun j hj => ?_, F, fun i hi => ?_⟩
  · obtain ⟨⟨han, has⟩, ⟨hbn, hbs⟩, hinc⟩ := hbuf j hj
    beta_reduce
    split_ifs with hr
    · exact ⟨⟨List.nodup_reverse.2 han, by rw [List.toFinset_reverse, has]⟩,
        ⟨List.nodup_reverse.2 hbn, by rw [List.toFinset_reverse, hbs]⟩, hrev V _ _ _ K hinc⟩
    · exact ⟨⟨han, has⟩, ⟨hbn, hbs⟩, hinc⟩
  · obtain ⟨hFs, hFc, hFo⟩ := hF i hi
    refine ⟨hFs, hFc, fun ρ hρ ρ' hρ' => ?_⟩
    obtain ⟨-, hbij⟩ := hends V D p K Lk T hset i hi
    obtain ⟨hbm, hbp⟩ := hbij (em i) (ep i) (hE i hi)
    rw [Finset.mem_Icc] at hi
    have hb1 := hbuf (i - 1) (Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩)
    have hb2 := hbuf i (Finset.mem_Icc.2 ⟨Nat.zero_le _, hi.2⟩)
    have e1 : 2 * (i - 1) = 2 * i - 2 := by omega
    rw [e1] at hb1
    obtain ⟨-, ⟨hbbn, hbbs⟩, -⟩ := hb1
    obtain ⟨⟨haan, haas⟩, -, -⟩ := hb2
    have hemb : ∀ ρ ∈ Lk i, em i ρ ∈ bb (i - 1) := fun ρ hρ => by
      rw [← List.mem_toFinset, hbbs]; exact hbm.mapsTo hρ
    have hepa : ∀ ρ ∈ Lk i, ep i ρ ∈ aa i := fun ρ hρ => by
      rw [← List.mem_toFinset, haas]; exact hbp.mapsTo hρ
    have h1 := hFo ρ hρ ρ' hρ'
    have h1' := hFo ρ' hρ' ρ hρ
    have hri : rev i = xor (rev (i - 1)) (d i) := by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; exact hrevS j
    have hB : ((if rev (i - 1) = true then (bb (i - 1)).reverse else bb (i - 1)).idxOf (em i ρ) <
        (if rev (i - 1) = true then (bb (i - 1)).reverse else bb (i - 1)).idxOf (em i ρ')) ↔
        if rev (i - 1) = true then (bb (i - 1)).idxOf (em i ρ') < (bb (i - 1)).idxOf (em i ρ)
        else (bb (i - 1)).idxOf (em i ρ) < (bb (i - 1)).idxOf (em i ρ') := by
      split_ifs with hr
      · exact idxOf_reverse_lt_iff hbbn (hemb ρ (hFs hρ)) (hemb ρ' (hFs hρ'))
      · rfl
    have hA : ((if rev i = true then (aa i).reverse else aa i).idxOf (ep i ρ) <
        (if rev i = true then (aa i).reverse else aa i).idxOf (ep i ρ')) ↔
        if rev i = true then (aa i).idxOf (ep i ρ') < (aa i).idxOf (ep i ρ)
        else (aa i).idxOf (ep i ρ) < (aa i).idxOf (ep i ρ') := by
      split_ifs with hr
      · exact idxOf_reverse_lt_iff haan (hepa ρ (hFs hρ)) (hepa ρ' (hFs hρ'))
      · rfl
    beta_reduce
    rw [hB, hA, hri]
    cases h : rev (i - 1) <;> cases hd : d i <;> simp only [h, hd] at h1 h1' ⊢ <;> simp <;>
      first | exact h1 | exact h1'


/-- Tacit uses: `sec_prelim_digraphs.subpath_wd` (the connections and the row segments `U^y_x` are paths
with the expected ends) and `sec_prelim_digraphs.concat_wd` (their concatenation `Z_y` is a walk). -/
theorem lem_s3_assembly.step_columns (hparts : Paper.Statements.lem_s3_parts.i)
    (hsubwd : Paper.Statements.sec_prelim_digraphs.subpath_wd) (hcatwd : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_s3_assembly.step_columns := by
  intro V _ D p K Lk T μ U sel J hset hmarks hrows hsel hord hJ
  classical
  obtain ⟨hK, hp, hact⟩ := hset
  obtain ⟨hrow, hrdisj, hcap, hseg, hconn⟩ := hrows
  set q := assemblyQ K with hq
  set G : ℕ → ℕ → ℕ := fun y x => 2 * sel y x - 1 with hG
  -- the cluster indices of the connections
  have hGb : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), 1 ≤ G y x ∧ G y x < 2 * q := by
    intro y hy x hx
    have := Finset.mem_Icc.1 (hsel.1 y hy x hx)
    simp only [hG]; omega
  have hGlt : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), ∀ y' ∈ Finset.Icc 1 K,
      ∀ x' ∈ Finset.Icc 1 (K - 1), (y < y' ∨ (y = y' ∧ x < x')) → G y x < G y' x' := by
    intro y hy x hx y' hy' x' hx' hlt
    have h1 := hsel.2 y hy x hx y' hy' x' hx' hlt
    have h2 := Finset.mem_Icc.1 (hsel.1 y hy x hx)
    simp only [hG]; omega
  -- the connections
  have hJx : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), ∃ u v,
      IsPath (p.S (G y x)) (J y x) ∧ StartsAt (J y x) u ∧ EndsAt (J y x) v ∧
      (J y x).toFinset ∩ (U x).toFinset = {u} ∧ (J y x).toFinset ∩ (U (x + 1)).toFinset = {v} ∧
      (∀ z ∈ Finset.Icc 1 K, z ≠ x → z ≠ x + 1 → Disjoint (J y x).toFinset (U z).toFinset) := by
    intro y hy x hx
    have hsx := hsel.1 y hy x hx
    obtain ⟨-, -, hTp, -⟩ := (hact (sel y x) hsx).2.2
    obtain ⟨u, v, hu, hv, hJe⟩ := hJ y hy x hx
    have hx' := Finset.mem_Icc.1 hx
    have hpre : Precedes (T (sel y x)) u v :=
      (hord y hy x hx x (x + 1) hx'.1 (by omega) (by omega)).2.2.2 u hu.1 hu.2.1 v hv.1 hv.2.1
    obtain ⟨h1, h2, h3⟩ := hconn (sel y x) hsx (hord y hy x hx) x hx u v hu hv
    rw [hJe]
    exact ⟨u, v, IsPath.subpath hsubwd hTp (Precedes.mem_left hpre) (Or.inr hpre),
      startsAt_subpath' hsubwd hTp.2 (Precedes.mem_left hpre) (Or.inr hpre),
      endsAt_subpath' hsubwd hTp.2 (Precedes.mem_left hpre) (Or.inr hpre), h1, h2, h3⟩
  have hne : Nonempty V := by
    obtain ⟨u, -⟩ := hJx 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩) 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
    exact ⟨u⟩
  choose! uu vv hJp hJs hJe hJu hJv hJo using hJx
  have huU : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), uu y x ∈ U x := fun y hy x hx => by
    have : uu y x ∈ (J y x).toFinset ∩ (U x).toFinset := by rw [hJu y hy x hx]; simp
    exact List.mem_toFinset.1 (Finset.mem_inter.1 this).2
  have hvU : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), vv y x ∈ U (x + 1) := fun y hy x hx => by
    have : vv y x ∈ (J y x).toFinset ∩ (U (x + 1)).toFinset := by rw [hJv y hy x hx]; simp
    exact List.mem_toFinset.1 (Finset.mem_inter.1 this).2
  have huS : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), uu y x ∈ (p.S (G y x)).verts :=
    fun y hy x hx => IsPath.mem_verts (hJp y hy x hx) (StartsAt.mem (hJs y hy x hx))
  have hvS : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), vv y x ∈ (p.S (G y x)).verts :=
    fun y hy x hx => IsPath.mem_verts (hJp y hy x hx) (EndsAt.mem (hJe y hy x hx))
  -- disjointness of connections in distinct clusters
  have hJJ : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), ∀ y' ∈ Finset.Icc 1 K,
      ∀ x' ∈ Finset.Icc 1 (K - 1), G y x ≠ G y' x' → Disjoint (J y x).toFinset (J y' x').toFinset := by
    intro y hy x hx y' hy' x' hx' hne
    have h1 := hGb y hy x hx
    have h2 := hGb y' hy' x' hx'
    exact Finset.disjoint_of_subset_left (fun a ha => IsPath.mem_verts (hJp y hy x hx)
      (List.mem_toFinset.1 ha)) (Finset.disjoint_of_subset_right (fun a ha => IsPath.mem_verts
        (hJp y' hy' x' hx') (List.mem_toFinset.1 ha))
        (hp.2.2.2.1 _ _ (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) hne))
  -- the row segments
  have hsegx : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 2 (K - 1),
      segBetween (U x) (J y (x - 1)) (J y x) = subpath (U x) (vv y (x - 1)) (uu y x) ∧
      Precedes (U x) (vv y (x - 1)) (uu y x) ∧
      (listGraph (subpath (U x) (vv y (x - 1)) (uu y x))).IsSubgraph
        (p.part (G y (x - 1)) (G y x)) := by
    intro y hy x hx
    have hx' := Finset.mem_Icc.1 hx
    have hx1 : x - 1 ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hx2 : x ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hlt := hGlt y hy (x - 1) hx1 y hy x hx2 (Or.inr ⟨rfl, by omega⟩)
    have hvx : vv y (x - 1) ∈ U x := by
      have := hvU y hy (x - 1) hx1; rwa [Nat.sub_add_cancel (by omega : 1 ≤ x)] at this
    obtain ⟨hpre, hsub⟩ := hseg x (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (G y (x - 1)) (G y x) hlt
      (hGb y hy x hx2).2.le (vv y (x - 1)) hvx (hvS y hy (x - 1) hx1) (uu y x) (huU y hy x hx2)
      (huS y hy x hx2)
    exact ⟨segBetween_eq (hJe y hy (x - 1) hx1) (hJs y hy x hx2), hpre, hsub⟩
  have hUp : ∀ x ∈ Finset.Icc 1 K, IsPath (p.part 0 (2 * q)) (U x) := fun x hx => (hrow x hx).1
  -- the pieces of a column
  have hpiece : ∀ y ∈ Finset.Icc 1 K, ∀ m, 1 ≤ m → m ≤ 2 * K - 3 →
      (∃ x ∈ Finset.Icc 1 (K - 1), m = 2 * x - 1 ∧ colPiece U (J y) m = J y x) ∨
      (∃ x ∈ Finset.Icc 2 (K - 1), m = 2 * x - 2 ∧
        colPiece U (J y) m = subpath (U x) (vv y (x - 1)) (uu y x)) := by
    intro y hy m hm1 hm2
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · right
      refine ⟨r + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega, ?_⟩
      simp only [colPiece, show m % 2 = 0 by omega, show m / 2 = r by omega]
      rw [if_neg (by norm_num)]
      exact (hsegx y hy (r + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).1
    · left
      refine ⟨r + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega, ?_⟩
      simp only [colPiece, show m % 2 = 1 by omega, show (m + 1) / 2 = r + 1 by omega]
      rfl
  -- a column is a chain
  have hchain : ∀ y ∈ Finset.Icc 1 K,
      IsPath (p.part (G y 1) (G y (K - 1))) (assemblyColumn U (J y) K) ∧
      ∀ a, a ∈ assemblyColumn U (J y) K ↔ ∃ m, 1 ≤ m ∧ m ≤ 2 * K - 3 ∧ a ∈ colPiece U (J y) m := by
    intro y hy
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
    have hK1 : K - 1 ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
    have hGmono : ∀ x ∈ Finset.Icc 1 (K - 1), G y 1 ≤ G y x ∧ G y x ≤ G y (K - 1) := by
      intro x hx
      have hx' := Finset.mem_Icc.1 hx
      constructor
      · rcases Nat.eq_or_lt_of_le hx'.1 with h | h
        · rw [← h]
        · exact (hGlt y hy 1 h1 y hy x hx (Or.inr ⟨rfl, h⟩)).le
      · rcases Nat.eq_or_lt_of_le hx'.2 with h | h
        · rw [h]
        · exact (hGlt y hy x hx y hy (K - 1) hK1 (Or.inr ⟨rfl, h⟩)).le
    unfold assemblyColumn
    rw [assemblyColumnAux_eq U (J y) (K - 1) (by omega)]
    have e : 2 * (K - 1) - 2 = 2 * K - 4 := by omega
    rw [e]
    have key := chain_spec hcatwd (D := p.part (G y 1) (G y (K - 1))) (colPiece U (J y)) 1 (2 * K - 4)
      ?_ ?_ ?_ ?_
    · refine ⟨key.1, fun a => ?_⟩
      rw [key.2.1]
      constructor
      · rintro ⟨k, hk, ha⟩; exact ⟨1 + k, by omega, by omega, ha⟩
      · rintro ⟨m, hm1, hm2, ha⟩; exact ⟨m - 1, by omega, by rw [show 1 + (m - 1) = m by omega]; exact ha⟩
    · intro k hk
      rcases hpiece y hy (1 + k) (by omega) (by omega) with ⟨x, hx, -, he⟩ | ⟨x, hx, -, he⟩
      · rw [he]
        exact IsPath.mono (S_isSubgraph_part p (hGmono x hx).1 (hGmono x hx).2) (hJp y hy x hx)
      · rw [he]
        obtain ⟨-, hpre, hsub⟩ := hsegx y hy x hx
        have hx' := Finset.mem_Icc.1 hx
        have hx1 : x - 1 ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
        have hx2 : x ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
        refine IsPath.of_listGraph_isSubgraph (IsPath.subpath hsubwd (hUp x (Finset.mem_Icc.2 ⟨by omega,
          by omega⟩)) (Precedes.mem_left hpre) (Or.inr hpre)) (IsSubgraph.trans hsub ?_)
        exact part_mono p (hGmono _ hx1).1 (hGmono x hx2).2
    · intro k hk
      rcases hpiece y hy (1 + k) (by omega) (by omega) with ⟨x, hx, hm, he⟩ | ⟨x, hx, hm, he⟩
      · -- `J_x` is followed by the segment of `U_{x+1}`
        rcases hpiece y hy (1 + k + 1) (by omega) (by omega) with ⟨x', hx', hm', -⟩ | ⟨x', hx', hm', he'⟩
        · omega
        · have hxx : x' = x + 1 := by omega
          subst hxx
          rw [he, he']
          obtain ⟨-, hpre, -⟩ := hsegx y hy (x + 1) hx'
          refine ⟨vv y x, hJe y hy x hx, ?_⟩
          have := startsAt_subpath' hsubwd (hUp (x + 1) (Finset.mem_Icc.2 ⟨by omega, by
            have := Finset.mem_Icc.1 hx'; omega⟩)).2 (Precedes.mem_left hpre) (Or.inr hpre)
          simpa using this
      · rcases hpiece y hy (1 + k + 1) (by omega) (by omega) with ⟨x', hx', hm', he'⟩ | ⟨x', hx', hm', -⟩
        · have hxx : x' = x := by omega
          subst hxx
          rw [he, he']
          obtain ⟨-, hpre, -⟩ := hsegx y hy x' hx
          refine ⟨uu y x', endsAt_subpath' hsubwd (hUp x' (Finset.mem_Icc.2 ⟨by
            have := Finset.mem_Icc.1 hx; omega, by have := Finset.mem_Icc.1 hx; omega⟩)).2
              (Precedes.mem_left hpre) (Or.inr hpre), hJs y hy x' hx'⟩
        · omega
    · intro k hk a ha1 ha2
      rcases hpiece y hy (1 + k) (by omega) (by omega) with ⟨x, hx, hm, he⟩ | ⟨x, hx, hm, he⟩
      · rcases hpiece y hy (1 + k + 1) (by omega) (by omega) with ⟨x', hx', hm', -⟩ | ⟨x', hx', hm', he'⟩
        · omega
        · have hxx : x' = x + 1 := by omega
          subst hxx
          rw [he] at ha1 ⊢; rw [he'] at ha2
          have : a ∈ (J y x).toFinset ∩ (U (x + 1)).toFinset :=
            Finset.mem_inter.2 ⟨List.mem_toFinset.2 ha1, List.mem_toFinset.2 (mem_of_mem_subpath ha2)⟩
          rw [hJv y hy x hx, Finset.mem_singleton] at this
          rw [this]; exact hJe y hy x hx
      · rcases hpiece y hy (1 + k + 1) (by omega) (by omega) with ⟨x', hx', hm', he'⟩ | ⟨x', hx', hm', -⟩
        · have hxx : x' = x := by omega
          subst hxx
          rw [he] at ha1 ⊢; rw [he'] at ha2
          have : a ∈ (J y x').toFinset ∩ (U x').toFinset :=
            Finset.mem_inter.2 ⟨List.mem_toFinset.2 ha2, List.mem_toFinset.2 (mem_of_mem_subpath ha1)⟩
          rw [hJu y hy x' hx', Finset.mem_singleton] at this
          rw [this]
          obtain ⟨-, hpre, -⟩ := hsegx y hy x' hx
          exact endsAt_subpath' hsubwd (hUp x' (Finset.mem_Icc.2 ⟨by have := Finset.mem_Icc.1 hx; omega,
            by have := Finset.mem_Icc.1 hx; omega⟩)).2 (Precedes.mem_left hpre) (Or.inr hpre)
        · omega
    · intro k l hkl hl
      rcases hpiece y hy (1 + k) (by omega) (by omega) with ⟨x, hx, hm, he⟩ | ⟨x, hx, hm, he⟩ <;>
        rcases hpiece y hy (1 + l) (by omega) (by omega) with ⟨x', hx', hm', he'⟩ | ⟨x', hx', hm', he'⟩
      · rw [he, he']
        refine hJJ y hy x hx y hy x' hx' (ne_of_lt (hGlt y hy x hx y hy x' hx' (Or.inr ⟨rfl, by omega⟩)))
      · rw [he, he']
        have hx'' := Finset.mem_Icc.1 hx'
        exact Finset.disjoint_of_subset_right (fun a ha => List.mem_toFinset.2
          (mem_of_mem_subpath (List.mem_toFinset.1 ha)))
          (hJo y hy x hx x' (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (by omega) (by omega))
      · rw [he, he']
        have hx'' := Finset.mem_Icc.1 hx
        exact (Finset.disjoint_of_subset_right (fun a ha => List.mem_toFinset.2
          (mem_of_mem_subpath (List.mem_toFinset.1 ha)))
          (hJo y hy x' hx' x (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (by omega) (by omega))).symm
      · rw [he, he']
        have h1 := Finset.mem_Icc.1 hx
        have h2 := Finset.mem_Icc.1 hx'
        exact Finset.disjoint_of_subset_left (fun a ha => List.mem_toFinset.2
          (mem_of_mem_subpath (List.mem_toFinset.1 ha))) (Finset.disjoint_of_subset_right
          (fun a ha => List.mem_toFinset.2 (mem_of_mem_subpath (List.mem_toFinset.1 ha)))
          (hrdisj x (Finset.mem_Icc.2 ⟨by omega, by omega⟩) x' (Finset.mem_Icc.2 ⟨by omega,
            by omega⟩) (by omega)))
  -- where a column meets a row
  have hmeet : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 K, ∀ a ∈ assemblyColumn U (J y) K, a ∈ U x →
      (∃ hi ∈ U x, ∃ g, g ≤ G y (K - 1) ∧ hi ∈ (p.S g).verts ∧ (a = hi ∨ Precedes (U x) a hi)) ∧
      (∃ lo ∈ U x, ∃ g, G y 1 ≤ g ∧ g ≤ 2 * q ∧ lo ∈ (p.S g).verts ∧
        (lo = a ∨ Precedes (U x) lo a)) := by
    intro y hy x hxK a ha haU
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
    have hK1 : K - 1 ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
    have hGmono : ∀ x ∈ Finset.Icc 1 (K - 1), G y 1 ≤ G y x ∧ G y x ≤ G y (K - 1) := by
      intro x hx
      have hx' := Finset.mem_Icc.1 hx
      constructor
      · rcases Nat.eq_or_lt_of_le hx'.1 with h | h
        · rw [← h]
        · exact (hGlt y hy 1 h1 y hy x hx (Or.inr ⟨rfl, h⟩)).le
      · rcases Nat.eq_or_lt_of_le hx'.2 with h | h
        · rw [h]
        · exact (hGlt y hy x hx y hy (K - 1) hK1 (Or.inr ⟨rfl, h⟩)).le
    obtain ⟨m, hm1, hm2, ham⟩ := ((hchain y hy).2 a).1 ha
    rcases hpiece y hy m hm1 hm2 with ⟨x', hx', -, he⟩ | ⟨x', hx', -, he⟩
    · rw [he] at ham
      have hS : a ∈ (p.S (G y x')).verts := IsPath.mem_verts (hJp y hy x' hx') ham
      have hg := hGmono x' hx'
      have hb := (hGb y hy x' hx').2
      exact ⟨⟨a, haU, G y x', hg.2, hS, Or.inl rfl⟩, ⟨a, haU, G y x', hg.1, by omega, hS, Or.inl rfl⟩⟩
    · rw [he] at ham
      have hx'' := Finset.mem_Icc.1 hx'
      have hxx : x' = x := by
        by_contra hne
        exact Finset.disjoint_left.1 (hrdisj x' (Finset.mem_Icc.2 ⟨by omega, by omega⟩) x hxK hne)
          (List.mem_toFinset.2 (mem_of_mem_subpath ham)) (List.mem_toFinset.2 haU)
      subst hxx
      obtain ⟨-, hpre, -⟩ := hsegx y hy x' hx'
      have hx1 : x' - 1 ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hx2 : x' ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hU := (hUp x' hxK).2
      rcases (mem_subpath_iff_precedes hU (Precedes.mem_left hpre) (Or.inr hpre)).1 ham with
        h | h | ⟨hlo, hhi⟩
      · refine ⟨⟨uu y x', huU y hy x' hx2, G y x', (hGmono x' hx2).2, huS y hy x' hx2,
          Or.inr (h ▸ hpre)⟩, ⟨a, haU, G y (x' - 1), (hGmono _ hx1).1,
          by have := (hGb y hy _ hx1).2; omega, h ▸ hvS y hy _ hx1, Or.inl rfl⟩⟩
      · refine ⟨⟨a, haU, G y x', (hGmono x' hx2).2, h ▸ huS y hy x' hx2, Or.inl rfl⟩,
          ⟨vv y (x' - 1), Precedes.mem_left hpre, G y (x' - 1), (hGmono _ hx1).1,
          by have := (hGb y hy _ hx1).2; omega, hvS y hy _ hx1, Or.inr (h ▸ hpre)⟩⟩
      · refine ⟨⟨uu y x', huU y hy x' hx2, G y x', (hGmono x' hx2).2, huS y hy x' hx2, Or.inr hhi⟩,
          ⟨vv y (x' - 1), Precedes.mem_left hpre, G y (x' - 1), (hGmono _ hx1).1,
          by have := (hGb y hy _ hx1).2; omega, hvS y hy _ hx1, Or.inr hlo⟩⟩
  refine ⟨fun y hy x hx => ?_, fun y hy => (hchain y hy).1, fun y hy y' hy' hne => ?_,
    fun x hx y y' h1 h2 h3 a ha haU c hc hcU => ?_⟩
  · have hx' := Finset.mem_Icc.1 hx
    have hx1 : x - 1 ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hx2 : x ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    exact ⟨vv y (x - 1), uu y x, hJe y hy (x - 1) hx1, hJs y hy x hx2, (hsegx y hy x hx).2.1⟩
  · have h1 : (1 : ℕ) ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
    have hK1 : K - 1 ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
    have hsubv : ∀ y ∈ Finset.Icc 1 K, (assemblyColumn U (J y) K).toFinset ⊆
        (p.part (G y 1) (G y (K - 1))).verts := fun y hy a ha =>
      IsPath.mem_verts (hchain y hy).1 (List.mem_toFinset.1 ha)
    have hint : ∀ y ∈ Finset.Icc 1 K, ∀ y' ∈ Finset.Icc 1 K, y < y' →
        Disjoint (assemblyColumn U (J y) K).toFinset (assemblyColumn U (J y') K).toFinset := by
      intro y hy y' hy' hlt
      have hl1 := hGlt y hy (K - 1) hK1 y' hy' 1 h1 (Or.inl hlt)
      have hl2 := hGlt y hy 1 h1 y hy (K - 1) hK1
      have hl3 := hGlt y' hy' 1 h1 y' hy' (K - 1) hK1
      have hb1 := hGb y hy 1 h1
      have hb2 := hGb y' hy' (K - 1) hK1
      have hle : ∀ y ∈ Finset.Icc 1 K, G y 1 ≤ G y (K - 1) := by
        intro y hy
        rcases Nat.eq_or_lt_of_le (show 1 ≤ K - 1 by omega) with h | h
        · rw [← h]
        · exact (hGlt y hy 1 h1 y hy (K - 1) hK1 (Or.inr ⟨rfl, h⟩)).le
      exact Finset.disjoint_of_subset_left (hsubv y hy) (Finset.disjoint_of_subset_right
        (hsubv y' hy') ((hparts V D p _ 0 (2 * q) hp).1 _ _ _ _ (Nat.zero_le _) (hle y hy)
          (by have := hGb y hy (K - 1) hK1; omega) (Nat.zero_le _) (hle y' hy')
          (by have := hGb y' hy' (K - 1) hK1; omega) (Or.inl hl1)))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact hint y hy y' hy' hlt
    · exact (hint y' hy' y hy hlt).symm
  · have hy : y ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨h1, by omega⟩
    have hy' : y' ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨by omega, h3⟩
    have h1' : (1 : ℕ) ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
    have hK1 : K - 1 ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
    have hlt := hGlt y hy (K - 1) hK1 y' hy' 1 h1' (Or.inl h2)
    obtain ⟨⟨hi, hhiU, g, hg, hhiS, hahi⟩, -⟩ := hmeet y hy x hx a ha haU
    obtain ⟨-, ⟨lo, hloU, g', hg', hg'q, hloS, hclo⟩⟩ := hmeet y' hy' x hx c hc hcU
    have hU := (hUp x hx).2
    have hmid : Precedes (U x) hi lo :=
      (hseg x hx g g' (by omega) hg'q hi hhiU hhiS lo hloU hloS).1
    rcases hahi with rfl | h <;> rcases hclo with rfl | h'
    · exact hmid
    · exact Precedes.trans hU hmid h'
    · exact Precedes.trans hU h hmid
    · exact Precedes.trans hU (Precedes.trans hU h hmid) h'


/-- Tacit uses: `sec_prelim_digraphs.subpath_wd` (connections and row segments are paths with the
expected ends) and `sec_prelim_digraphs.concat_wd` (the column `Z_y` is their concatenation). -/
theorem lem_s3_assembly.step_grid (hsubwd : Paper.Statements.sec_prelim_digraphs.subpath_wd) (hcatwd : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_s3_assembly.step_grid := by
  intro V _ D p K Lk T μ U sel J hset hmarks hrows hsel hord hJ
  classical
  obtain ⟨hK, hp, hact⟩ := hset
  obtain ⟨hrow, hrdisj, hcap, hseg, hconn⟩ := hrows
  set q := assemblyQ K with hq
  set G : ℕ → ℕ → ℕ := fun y x => 2 * sel y x - 1 with hG
  -- the cluster indices of the connections
  have hGb : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), 1 ≤ G y x ∧ G y x < 2 * q := by
    intro y hy x hx
    have := Finset.mem_Icc.1 (hsel.1 y hy x hx)
    simp only [hG]; omega
  have hGlt : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), ∀ y' ∈ Finset.Icc 1 K,
      ∀ x' ∈ Finset.Icc 1 (K - 1), (y < y' ∨ (y = y' ∧ x < x')) → G y x < G y' x' := by
    intro y hy x hx y' hy' x' hx' hlt
    have h1 := hsel.2 y hy x hx y' hy' x' hx' hlt
    have h2 := Finset.mem_Icc.1 (hsel.1 y hy x hx)
    simp only [hG]; omega
  -- the connections
  have hJx : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), ∃ u v,
      IsPath (p.S (G y x)) (J y x) ∧ StartsAt (J y x) u ∧ EndsAt (J y x) v ∧
      (J y x).toFinset ∩ (U x).toFinset = {u} ∧ (J y x).toFinset ∩ (U (x + 1)).toFinset = {v} ∧
      (∀ z ∈ Finset.Icc 1 K, z ≠ x → z ≠ x + 1 → Disjoint (J y x).toFinset (U z).toFinset) := by
    intro y hy x hx
    have hsx := hsel.1 y hy x hx
    obtain ⟨-, -, hTp, -⟩ := (hact (sel y x) hsx).2.2
    obtain ⟨u, v, hu, hv, hJe⟩ := hJ y hy x hx
    have hx' := Finset.mem_Icc.1 hx
    have hpre : Precedes (T (sel y x)) u v :=
      (hord y hy x hx x (x + 1) hx'.1 (by omega) (by omega)).2.2.2 u hu.1 hu.2.1 v hv.1 hv.2.1
    obtain ⟨h1, h2, h3⟩ := hconn (sel y x) hsx (hord y hy x hx) x hx u v hu hv
    rw [hJe]
    exact ⟨u, v, IsPath.subpath hsubwd hTp (Precedes.mem_left hpre) (Or.inr hpre),
      startsAt_subpath' hsubwd hTp.2 (Precedes.mem_left hpre) (Or.inr hpre),
      endsAt_subpath' hsubwd hTp.2 (Precedes.mem_left hpre) (Or.inr hpre), h1, h2, h3⟩
  have hne : Nonempty V := by
    obtain ⟨u, -⟩ := hJx 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩) 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
    exact ⟨u⟩
  choose! uu vv hJp hJs hJe hJu hJv hJo using hJx
  have huU : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), uu y x ∈ U x := fun y hy x hx => by
    have : uu y x ∈ (J y x).toFinset ∩ (U x).toFinset := by rw [hJu y hy x hx]; simp
    exact List.mem_toFinset.1 (Finset.mem_inter.1 this).2
  have hvU : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), vv y x ∈ U (x + 1) := fun y hy x hx => by
    have : vv y x ∈ (J y x).toFinset ∩ (U (x + 1)).toFinset := by rw [hJv y hy x hx]; simp
    exact List.mem_toFinset.1 (Finset.mem_inter.1 this).2
  have huS : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), uu y x ∈ (p.S (G y x)).verts :=
    fun y hy x hx => IsPath.mem_verts (hJp y hy x hx) (StartsAt.mem (hJs y hy x hx))
  have hvS : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), vv y x ∈ (p.S (G y x)).verts :=
    fun y hy x hx => IsPath.mem_verts (hJp y hy x hx) (EndsAt.mem (hJe y hy x hx))
  -- disjointness of connections in distinct clusters
  have hJJ : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), ∀ y' ∈ Finset.Icc 1 K,
      ∀ x' ∈ Finset.Icc 1 (K - 1), G y x ≠ G y' x' → Disjoint (J y x).toFinset (J y' x').toFinset := by
    intro y hy x hx y' hy' x' hx' hne
    have h1 := hGb y hy x hx
    have h2 := hGb y' hy' x' hx'
    exact Finset.disjoint_of_subset_left (fun a ha => IsPath.mem_verts (hJp y hy x hx)
      (List.mem_toFinset.1 ha)) (Finset.disjoint_of_subset_right (fun a ha => IsPath.mem_verts
        (hJp y' hy' x' hx') (List.mem_toFinset.1 ha))
        (hp.2.2.2.1 _ _ (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) hne))
  -- the row segments
  have hsegx : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 2 (K - 1),
      segBetween (U x) (J y (x - 1)) (J y x) = subpath (U x) (vv y (x - 1)) (uu y x) ∧
      Precedes (U x) (vv y (x - 1)) (uu y x) ∧
      (listGraph (subpath (U x) (vv y (x - 1)) (uu y x))).IsSubgraph
        (p.part (G y (x - 1)) (G y x)) := by
    intro y hy x hx
    have hx' := Finset.mem_Icc.1 hx
    have hx1 : x - 1 ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hx2 : x ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hlt := hGlt y hy (x - 1) hx1 y hy x hx2 (Or.inr ⟨rfl, by omega⟩)
    have hvx : vv y (x - 1) ∈ U x := by
      have := hvU y hy (x - 1) hx1; rwa [Nat.sub_add_cancel (by omega : 1 ≤ x)] at this
    obtain ⟨hpre, hsub⟩ := hseg x (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (G y (x - 1)) (G y x) hlt
      (hGb y hy x hx2).2.le (vv y (x - 1)) hvx (hvS y hy (x - 1) hx1) (uu y x) (huU y hy x hx2)
      (huS y hy x hx2)
    exact ⟨segBetween_eq (hJe y hy (x - 1) hx1) (hJs y hy x hx2), hpre, hsub⟩
  have hUp : ∀ x ∈ Finset.Icc 1 K, IsPath (p.part 0 (2 * q)) (U x) := fun x hx => (hrow x hx).1
  -- the pieces of a column
  have hpiece : ∀ y ∈ Finset.Icc 1 K, ∀ m, 1 ≤ m → m ≤ 2 * K - 3 →
      (∃ x ∈ Finset.Icc 1 (K - 1), m = 2 * x - 1 ∧ colPiece U (J y) m = J y x) ∨
      (∃ x ∈ Finset.Icc 2 (K - 1), m = 2 * x - 2 ∧
        colPiece U (J y) m = subpath (U x) (vv y (x - 1)) (uu y x)) := by
    intro y hy m hm1 hm2
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · right
      refine ⟨r + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega, ?_⟩
      simp only [colPiece, show m % 2 = 0 by omega, show m / 2 = r by omega]
      rw [if_neg (by norm_num)]
      exact (hsegx y hy (r + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).1
    · left
      refine ⟨r + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega, ?_⟩
      simp only [colPiece, show m % 2 = 1 by omega, show (m + 1) / 2 = r + 1 by omega]
      rfl
  have hUn : ∀ x ∈ Finset.Icc 1 K, (U x).Nodup := fun x hx => (hUp x hx).2
  intro y hy
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  have hK1 : K - 1 ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  -- the column as a chain of paths of `D(𝓢,𝓟)`
  have hJpart : ∀ x ∈ Finset.Icc 1 (K - 1), IsPath (p.part 0 (2 * q)) (J y x) := fun x hx =>
    IsPath.mono (S_isSubgraph_part p (Nat.zero_le _) (hGb y hy x hx).2.le) (hJp y hy x hx)
  have hsegpath : ∀ x ∈ Finset.Icc 2 (K - 1),
      IsPath (p.part 0 (2 * q)) (subpath (U x) (vv y (x - 1)) (uu y x)) := by
    intro x hx
    obtain ⟨-, hpre, -⟩ := hsegx y hy x hx
    have hx' := Finset.mem_Icc.1 hx
    exact IsPath.subpath hsubwd (hUp x (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) (Precedes.mem_left hpre)
      (Or.inr hpre)
  have hsegs : ∀ x ∈ Finset.Icc 2 (K - 1), StartsAt (subpath (U x) (vv y (x - 1)) (uu y x)) (vv y (x - 1)) ∧
      EndsAt (subpath (U x) (vv y (x - 1)) (uu y x)) (uu y x) := by
    intro x hx
    obtain ⟨-, hpre, -⟩ := hsegx y hy x hx
    have hx' := Finset.mem_Icc.1 hx
    have hU := hUn x (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    exact ⟨startsAt_subpath' hsubwd hU (Precedes.mem_left hpre) (Or.inr hpre),
      endsAt_subpath' hsubwd hU (Precedes.mem_left hpre) (Or.inr hpre)⟩
  have hZeq : assemblyColumn U (J y) K = concatFrom (colPiece U (J y)) 1 (2 * K - 4) := by
    unfold assemblyColumn
    rw [assemblyColumnAux_eq U (J y) (K - 1) (by omega)]
    congr 1; omega
  have key := chain_spec hcatwd (D := p.part 0 (2 * q)) (colPiece U (J y)) 1 (2 * K - 4) ?_ ?_ ?_ ?_
  rotate_left
  · intro k hk
    rcases hpiece y hy (1 + k) (by omega) (by omega) with ⟨x, hx, -, he⟩ | ⟨x, hx, -, he⟩
    · rw [he]; exact hJpart x hx
    · rw [he]; exact hsegpath x hx
  · intro k hk
    rcases hpiece y hy (1 + k) (by omega) (by omega) with ⟨x, hx, hm, he⟩ | ⟨x, hx, hm, he⟩
    · rcases hpiece y hy (1 + k + 1) (by omega) (by omega) with ⟨x', hx', hm', -⟩ | ⟨x', hx', hm', he'⟩
      · omega
      · have hxx : x' = x + 1 := by omega
        subst hxx
        rw [he, he']
        refine ⟨vv y x, hJe y hy x hx, ?_⟩
        have := (hsegs (x + 1) hx').1
        simpa using this
    · rcases hpiece y hy (1 + k + 1) (by omega) (by omega) with ⟨x', hx', hm', he'⟩ | ⟨x', hx', hm', -⟩
      · have hxx : x' = x := by omega
        subst hxx
        rw [he, he']
        exact ⟨uu y x', (hsegs x' hx).2, hJs y hy x' hx'⟩
      · omega
  · intro k hk a ha1 ha2
    rcases hpiece y hy (1 + k) (by omega) (by omega) with ⟨x, hx, hm, he⟩ | ⟨x, hx, hm, he⟩
    · rcases hpiece y hy (1 + k + 1) (by omega) (by omega) with ⟨x', hx', hm', -⟩ | ⟨x', hx', hm', he'⟩
      · omega
      · have hxx : x' = x + 1 := by omega
        subst hxx
        rw [he] at ha1 ⊢; rw [he'] at ha2
        have : a ∈ (J y x).toFinset ∩ (U (x + 1)).toFinset :=
          Finset.mem_inter.2 ⟨List.mem_toFinset.2 ha1, List.mem_toFinset.2 (mem_of_mem_subpath ha2)⟩
        rw [hJv y hy x hx, Finset.mem_singleton] at this
        rw [this]; exact hJe y hy x hx
    · rcases hpiece y hy (1 + k + 1) (by omega) (by omega) with ⟨x', hx', hm', he'⟩ | ⟨x', hx', hm', -⟩
      · have hxx : x' = x := by omega
        subst hxx
        rw [he] at ha1 ⊢; rw [he'] at ha2
        have : a ∈ (J y x').toFinset ∩ (U x').toFinset :=
          Finset.mem_inter.2 ⟨List.mem_toFinset.2 ha2, List.mem_toFinset.2 (mem_of_mem_subpath ha1)⟩
        rw [hJu y hy x' hx', Finset.mem_singleton] at this
        rw [this]; exact (hsegs x' hx).2
      · omega
  · intro k l hkl hl
    rcases hpiece y hy (1 + k) (by omega) (by omega) with ⟨x, hx, hm, he⟩ | ⟨x, hx, hm, he⟩ <;>
      rcases hpiece y hy (1 + l) (by omega) (by omega) with ⟨x', hx', hm', he'⟩ | ⟨x', hx', hm', he'⟩
    · rw [he, he']
      exact hJJ y hy x hx y hy x' hx' (ne_of_lt (hGlt y hy x hx y hy x' hx' (Or.inr ⟨rfl, by omega⟩)))
    · rw [he, he']
      have hx'' := Finset.mem_Icc.1 hx'
      exact Finset.disjoint_of_subset_right (fun a ha => List.mem_toFinset.2
        (mem_of_mem_subpath (List.mem_toFinset.1 ha)))
        (hJo y hy x hx x' (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (by omega) (by omega))
    · rw [he, he']
      have hx'' := Finset.mem_Icc.1 hx
      exact (Finset.disjoint_of_subset_right (fun a ha => List.mem_toFinset.2
        (mem_of_mem_subpath (List.mem_toFinset.1 ha)))
        (hJo y hy x' hx' x (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (by omega) (by omega))).symm
    · rw [he, he']
      have h1 := Finset.mem_Icc.1 hx
      have h2 := Finset.mem_Icc.1 hx'
      exact Finset.disjoint_of_subset_left (fun a ha => List.mem_toFinset.2
        (mem_of_mem_subpath (List.mem_toFinset.1 ha))) (Finset.disjoint_of_subset_right
        (fun a ha => List.mem_toFinset.2 (mem_of_mem_subpath (List.mem_toFinset.1 ha)))
        (hrdisj x (Finset.mem_Icc.2 ⟨by omega, by omega⟩) x' (Finset.mem_Icc.2 ⟨by omega,
          by omega⟩) (by omega)))
  obtain ⟨-, hZm, hZa, hZo⟩ := key
  rw [← hZeq] at hZm hZa hZo
  set Z := assemblyColumn U (J y) K with hZdef
  -- the ends of the column
  obtain ⟨hcs, hce, -⟩ := concatFrom_spec hcatwd (colPiece U (J y)) 1 (2 * K - 4) (fun k hk => by
    rcases hpiece y hy (1 + k) (by omega) (by omega) with ⟨x, hx, hm, he⟩ | ⟨x, hx, hm, he⟩
    · rcases hpiece y hy (1 + k + 1) (by omega) (by omega) with ⟨x', hx', hm', -⟩ | ⟨x', hx', hm', he'⟩
      · omega
      · have hxx : x' = x + 1 := by omega
        subst hxx
        rw [he, he']
        refine ⟨vv y x, hJe y hy x hx, ?_⟩
        have := (hsegs (x + 1) hx').1
        simpa using this
    · rcases hpiece y hy (1 + k + 1) (by omega) (by omega) with ⟨x', hx', hm', he'⟩ | ⟨x', hx', hm', -⟩
      · have hxx : x' = x := by omega
        subst hxx
        rw [he, he']
        exact ⟨uu y x', (hsegs x' hx).2, hJs y hy x' hx'⟩
      · omega)
  rw [← hZeq] at hcs hce
  have hZs : StartsAt Z (uu y 1) := by
    apply hcs
    show StartsAt (colPiece U (J y) 1) (uu y 1)
    simp only [colPiece]
    exact hJs y hy 1 h1
  have hZe : EndsAt Z (vv y (K - 1)) := by
    apply hce
    have e : 1 + (2 * K - 4) = 2 * (K - 1) - 1 := by omega
    rw [e]
    rcases hpiece y hy (2 * (K - 1) - 1) (by omega) (by omega) with ⟨x, hx, hm, he⟩ | ⟨x, hx, hm, he⟩
    · have : x = K - 1 := by omega
      subst this
      rw [he]; exact hJe y hy _ hx
    · omega
  -- where the column meets a row
  have hmeetZ : ∀ x ∈ Finset.Icc 1 K, ∀ a, a ∈ Z → a ∈ U x →
      (x = 1 → a = uu y 1) ∧ (x = K → a = vv y (K - 1)) ∧
      (2 ≤ x → x ≤ K - 1 → a ∈ subpath (U x) (vv y (x - 1)) (uu y x)) := by
    intro x hxK a ha haU
    have hxK' := Finset.mem_Icc.1 hxK
    obtain ⟨k, hk, ham⟩ := (hZm a).1 ha
    rcases hpiece y hy (1 + k) (by omega) (by omega) with ⟨x', hx', -, he⟩ | ⟨x', hx', -, he⟩
    · rw [he] at ham
      have hx'' := Finset.mem_Icc.1 hx'
      by_cases h1 : x = x'
      · subst h1
        have : a ∈ (J y x).toFinset ∩ (U x).toFinset :=
          Finset.mem_inter.2 ⟨List.mem_toFinset.2 ham, List.mem_toFinset.2 haU⟩
        rw [hJu y hy x hx', Finset.mem_singleton] at this
        subst this
        refine ⟨fun h => by subst h; rfl, fun h => by omega, fun h2 h3 => ?_⟩
        exact EndsAt.mem (hsegs x (Finset.mem_Icc.2 ⟨h2, h3⟩)).2
      · by_cases h2 : x = x' + 1
        · subst h2
          have : a ∈ (J y x').toFinset ∩ (U (x' + 1)).toFinset :=
            Finset.mem_inter.2 ⟨List.mem_toFinset.2 ham, List.mem_toFinset.2 haU⟩
          rw [hJv y hy x' hx', Finset.mem_singleton] at this
          subst this
          refine ⟨fun h => by omega, fun h => by rw [show x' = K - 1 by omega], fun h2 h3 => ?_⟩
          have := (hsegs (x' + 1) (Finset.mem_Icc.2 ⟨h2, h3⟩)).1
          simp only [Nat.add_sub_cancel] at this ⊢
          exact StartsAt.mem this
        · exact absurd (List.mem_toFinset.2 haU) (Finset.disjoint_left.1
            (hJo y hy x' hx' x hxK h1 h2) (List.mem_toFinset.2 ham))
    · rw [he] at ham
      have hx'' := Finset.mem_Icc.1 hx'
      have hxx : x' = x := by
        by_contra hne
        exact Finset.disjoint_left.1 (hrdisj x' (Finset.mem_Icc.2 ⟨by omega, by omega⟩) x hxK hne)
          (List.mem_toFinset.2 (mem_of_mem_subpath ham)) (List.mem_toFinset.2 haU)
      subst hxx
      exact ⟨fun h => by omega, fun h => by omega, fun _ _ => ham⟩
  have hK1m : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  have hKm : K ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  have huZ : uu y 1 ∈ Z := StartsAt.mem hZs
  have hvZ : vv y (K - 1) ∈ Z := EndsAt.mem hZe
  -- intersections
  have hI1 : (listGraph (U 1)).inter (listGraph Z) = listGraph [uu y 1] := by
    have hv : (listGraph (U 1)).verts ∩ (listGraph Z).verts = {uu y 1} := by
      ext a
      simp only [listGraph, Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨haU, haZ⟩; exact (hmeetZ 1 hK1m a haZ haU).1 rfl
      · rintro rfl; exact ⟨huU y hy 1 h1, huZ⟩
    refine Digraph.ext' ?_ ?_
    · rw [show ((listGraph (U 1)).inter (listGraph Z)).verts =
        (listGraph (U 1)).verts ∩ (listGraph Z).verts from rfl, hv]; simp [listGraph]
    · ext e
      simp only [Digraph.inter, Finset.mem_inter, listGraph, List.mem_toFinset, List.mem_filter,
        listArcs, List.zip, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨h1e, hne⟩, h2e, -⟩
        have a1 : e.1 = uu y 1 := (hmeetZ 1 hK1m e.1 (List.of_mem_zip h2e).1
          (List.of_mem_zip h1e).1).1 rfl
        have a2 : e.2 = uu y 1 := (hmeetZ 1 hK1m e.2 (List.mem_of_mem_tail (List.of_mem_zip h2e).2)
          (List.mem_of_mem_tail (List.of_mem_zip h1e).2)).1 rfl
        exact absurd (a1.trans a2.symm) hne
      · intro h; simp at h
  have hIK : (listGraph (U K)).inter (listGraph Z) = listGraph [vv y (K - 1)] := by
    have hv : (listGraph (U K)).verts ∩ (listGraph Z).verts = {vv y (K - 1)} := by
      ext a
      simp only [listGraph, Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨haU, haZ⟩; exact (hmeetZ K hKm a haZ haU).2.1 rfl
      · rintro rfl
        refine ⟨?_, hvZ⟩
        have := hvU y hy (K - 1) hK1
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ K)] at this
    refine Digraph.ext' ?_ ?_
    · rw [show ((listGraph (U K)).inter (listGraph Z)).verts =
        (listGraph (U K)).verts ∩ (listGraph Z).verts from rfl, hv]; simp [listGraph]
    · ext e
      simp only [Digraph.inter, Finset.mem_inter, listGraph, List.mem_toFinset, List.mem_filter,
        listArcs, List.zip, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨h1e, hne⟩, h2e, -⟩
        have a1 : e.1 = vv y (K - 1) := (hmeetZ K hKm e.1 (List.of_mem_zip h2e).1
          (List.of_mem_zip h1e).1).2.1 rfl
        have a2 : e.2 = vv y (K - 1) := (hmeetZ K hKm e.2
          (List.mem_of_mem_tail (List.of_mem_zip h2e).2)
          (List.mem_of_mem_tail (List.of_mem_zip h1e).2)).2.1 rfl
        exact absurd (a1.trans a2.symm) hne
      · intro h; simp at h
  have hIx : ∀ x ∈ Finset.Icc 2 (K - 1), (listGraph (U x)).inter (listGraph Z) =
      listGraph (subpath (U x) (vv y (x - 1)) (uu y x)) := by
    intro x hx
    have hx' := Finset.mem_Icc.1 hx
    have hxK : x ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hsegZ : ∀ a ∈ subpath (U x) (vv y (x - 1)) (uu y x), a ∈ Z := fun a ha =>
      (hZm a).2 ⟨2 * x - 3, by omega, by
        rcases hpiece y hy (1 + (2 * x - 3)) (by omega) (by omega) with ⟨x', -, hm, -⟩ | ⟨x', -, hm, he⟩
        · omega
        · have : x' = x := by omega
          subst this; rw [he]; exact ha⟩
    refine Digraph.ext' ?_ ?_
    · ext a
      simp only [Digraph.inter, listGraph, Finset.mem_inter, List.mem_toFinset]
      constructor
      · rintro ⟨haU, haZ⟩; exact (hmeetZ x hxK a haZ haU).2.2 hx'.1 hx'.2
      · intro ha; exact ⟨mem_of_mem_subpath ha, hsegZ a ha⟩
    · ext e
      simp only [Digraph.inter, Finset.mem_inter, mem_listGraph_arcs]
      constructor
      · rintro ⟨⟨h1e, hne⟩, h2e, -⟩
        refine ⟨?_, hne⟩
        obtain ⟨k, hk, hek⟩ := (hZa e).1 h2e
        rcases hpiece y hy (1 + k) (by omega) (by omega) with ⟨x', hxm, -, he⟩ | ⟨x', hxm, -, he⟩
        · rw [he] at hek
          exfalso
          have hx'' := Finset.mem_Icc.1 hxm
          have m1 := fst_mem_of_mem_listArcs hek
          have m2 := snd_mem_of_mem_listArcs hek
          have u1 := fst_mem_of_mem_listArcs h1e
          have u2 := snd_mem_of_mem_listArcs h1e
          by_cases ha : x = x'
          · subst ha
            have t1 : e.1 ∈ (J y x).toFinset ∩ (U x).toFinset :=
              Finset.mem_inter.2 ⟨List.mem_toFinset.2 m1, List.mem_toFinset.2 u1⟩
            have t2 : e.2 ∈ (J y x).toFinset ∩ (U x).toFinset :=
              Finset.mem_inter.2 ⟨List.mem_toFinset.2 m2, List.mem_toFinset.2 u2⟩
            rw [hJu y hy x hxm, Finset.mem_singleton] at t1 t2
            exact hne (t1.trans t2.symm)
          · by_cases hb : x = x' + 1
            · subst hb
              have t1 : e.1 ∈ (J y x').toFinset ∩ (U (x' + 1)).toFinset :=
                Finset.mem_inter.2 ⟨List.mem_toFinset.2 m1, List.mem_toFinset.2 u1⟩
              have t2 : e.2 ∈ (J y x').toFinset ∩ (U (x' + 1)).toFinset :=
                Finset.mem_inter.2 ⟨List.mem_toFinset.2 m2, List.mem_toFinset.2 u2⟩
              rw [hJv y hy x' hxm, Finset.mem_singleton] at t1 t2
              exact hne (t1.trans t2.symm)
            · exact Finset.disjoint_left.1 (hJo y hy x' hxm x hxK ha hb) (List.mem_toFinset.2 m1)
                (List.mem_toFinset.2 u1)
        · rw [he] at hek
          have hx'' := Finset.mem_Icc.1 hxm
          have hxx : x' = x := by
            by_contra hne'
            exact Finset.disjoint_left.1 (hrdisj x' (Finset.mem_Icc.2 ⟨by omega, by omega⟩) x hxK hne')
              (List.mem_toFinset.2 (mem_of_mem_subpath (fst_mem_of_mem_listArcs hek)))
              (List.mem_toFinset.2 (fst_mem_of_mem_listArcs h1e))
          subst hxx
          exact hek
      · rintro ⟨he, hne⟩
        have hpre := (hsegx y hy x hx).2.1
        have hsubg := (hsubwd V _ (U x) _ _ (hUp x hxK) (Precedes.mem_left hpre) (Or.inr hpre)).2.2.2
        refine ⟨⟨(mem_listGraph_arcs.1 (hsubg.2 (mem_listGraph_arcs.2 ⟨he, hne⟩))).1, hne⟩,
          (hZa e).2 ⟨2 * x - 3,
          by omega, ?_⟩, hne⟩
        rcases hpiece y hy (1 + (2 * x - 3)) (by omega) (by omega) with ⟨x', -, hm, -⟩ | ⟨x', -, hm, he'⟩
        · omega
        · have : x' = x := by omega
          subst this; rw [he']; exact he
  refine ⟨⟨uu y 1, hZs, hI1⟩, ⟨vv y (K - 1), hZe, hIK⟩, fun x hx => ?_, ?_⟩
  · rw [(hsegx y hy x hx).1]; exact hIx x hx
  · -- the order of the rows along the column
    have hpd : ∀ x ∈ Finset.Icc 1 K, IsPathDigraph ((listGraph (U x)).inter (listGraph Z)) := by
      intro x hx
      have hx' := Finset.mem_Icc.1 hx
      by_cases h1x : x = 1
      · subst h1x; rw [hI1]; exact ⟨_, by simp, by simp, rfl⟩
      by_cases hKx : x = K
      · subst hKx; rw [hIK]; exact ⟨_, by simp, by simp, rfl⟩
      have hx2 : x ∈ Finset.Icc 2 (K - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      rw [hIx x hx2]
      obtain ⟨-, hpre, -⟩ := hsegx y hy x hx2
      exact ⟨_, subpath_ne_nil (Precedes.mem_left hpre)
        (idxOf_le_of_eq_or_precedes (hUn x hx) (Or.inr hpre)),
        (subpath_sublist _ _ _).nodup (hUn x hx), rfl⟩
    intro x x' h1x hxx h2x
    have hxK : x ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨h1x, by omega⟩
    have hx'K : x' ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨by omega, h2x⟩
    have hdj := hrdisj x hxK x' hx'K (by omega)
    refine ⟨hpd x hxK, hpd x' hx'K, Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left hdj), fun a ha haZ b hb hbZ => ?_⟩
    have hab : a ≠ b := fun he => Finset.disjoint_left.1 hdj ha (he ▸ hb)
    by_cases h1 : x = 1
    · have := (hmeetZ x hxK a haZ (List.mem_toFinset.1 ha)).1 h1
      subst this
      exact StartsAt.precedes hZs hbZ hab
    by_cases h2 : x' = K
    · have := (hmeetZ x' hx'K b hbZ (List.mem_toFinset.1 hb)).2.1 h2
      subst this
      exact EndsAt.precedes hZe haZ hab
    have ha' := (hmeetZ x hxK a haZ (List.mem_toFinset.1 ha)).2.2 (by omega) (by omega)
    have hb' := (hmeetZ x' hx'K b hbZ (List.mem_toFinset.1 hb)).2.2 (by omega) (by omega)
    refine hZo (2 * x - 3) (2 * x' - 3) (by omega) (by omega) a ?_ b ?_ hab
    · rcases hpiece y hy (1 + (2 * x - 3)) (by omega) (by omega) with ⟨z, -, hm, -⟩ | ⟨z, -, hm, he⟩
      · omega
      · have : z = x := by omega
        subst this; rw [he]; exact ha'
    · rcases hpiece y hy (1 + (2 * x' - 3)) (by omega) (by omega) with ⟨z, -, hm, -⟩ | ⟨z, -, hm, he⟩
      · omega
      · have : z = x' := by omega
        subst this; rw [he]; exact hb'


/-- Tacit uses: `def_part.special` (`D_{g,g} = S_g`, to read `U_z ∩ C_i = μ^i_z` from `lem:s3-parts`(iii)) and
`sec_prelim_digraphs.subpath_wd` (a connection `T_i[u,v]` runs from `u` to `v`). -/
theorem lem_s3_assembly.step_rows (hcat : Paper.Statements.lem_s3_parts.iii_concat)
    (hinter : Paper.Statements.lem_s3_parts.iii_inter)
    (hsubp : Paper.Statements.lem_s3_parts.iii_subpath)
    (hspec : Paper.Statements.def_part.special)
    (hconn : Paper.Statements.lem_s3_assembly.step_connections)
    (hsubwd : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_s3_assembly.step_rows := by
  intro V _ D p K Lk T em ep μ Bp hset hE hmarks hBp
  classical
  obtain ⟨hK, hp, hact⟩ := hset
  obtain ⟨hBpath, hBdisj, hB0, hBmid, hBq⟩ := hBp
  set q := assemblyQ K with hq
  have hq2 : 2 ≤ q := by
    have h1 : 1 ≤ K - 1 := by omega
    have : 2 * 2 * 1 ≤ 2 * K * (K - 1) := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hK) h1
    simp only [hq, assemblyQ]; omega
  choose! mi hmi using (fun i (hi : i ∈ Finset.Icc 1 q) ρ (hρ : ρ ∈ Lk i) => (hE i hi ρ hρ).1)
  choose! pl hpl using (fun i (hi : i ∈ Finset.Icc 1 q) ρ (hρ : ρ ∈ Lk i) => (hE i hi ρ hρ).2)
  have hμL : ∀ i ∈ Finset.Icc 1 q, ∀ z ∈ Finset.Icc 1 K, μ i z ∈ Lk i := fun i hi z hz =>
    (hmarks i hi).1 z hz
  -- the pieces of the rows
  have hL1 : ∀ g ≤ 2 * q, ∀ z ∈ Finset.Icc 1 K, IsPath (p.S g) (rowPieceL Bp μ g z) := by
    intro g hg z hz
    rcases Nat.even_or_odd g with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [show g = 2 * i by omega, rowPieceL_even]
      exact hBpath i (Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩) z hz
    · have hiI : i + 1 ∈ Finset.Icc 1 q := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      rw [show g = 2 * (i + 1) - 1 by omega, rowPieceL_odd _ _ _ _ (by omega)]
      exact IsXYLinkage.isPath (hact (i + 1) hiI).1 (hμL _ hiI z hz)
  have hL2 : ∀ g ≤ 2 * q, ∀ z ∈ Finset.Icc 1 K, ∀ z' ∈ Finset.Icc 1 K, z ≠ z' →
      Disjoint (rowPieceL Bp μ g z).toFinset (rowPieceL Bp μ g z').toFinset := by
    intro g hg z hz z' hz' hne
    rcases Nat.even_or_odd g with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [show g = 2 * i by omega, rowPieceL_even, rowPieceL_even]
      exact hBdisj i (Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩) z hz z' hz' hne
    · have hiI : i + 1 ∈ Finset.Icc 1 q := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      rw [show g = 2 * (i + 1) - 1 by omega, rowPieceL_odd _ _ _ _ (by omega),
        rowPieceL_odd _ _ _ _ (by omega)]
      exact IsLinkage.disjoint (hact (i + 1) hiI).1.1 (hμL _ hiI z hz) (hμL _ hiI z' hz')
        (fun he => hne ((hmarks (i + 1) hiI).2 hz hz' he))
  have hL3 : ∀ g < 2 * q, ∀ z ∈ Finset.Icc 1 K, rowPieceM mi pl μ g z ∈ p.P g ∧
      (∃ x, EndsAt (rowPieceL Bp μ g z) x ∧ StartsAt (rowPieceM mi pl μ g z) x) ∧
      (∃ x, EndsAt (rowPieceM mi pl μ g z) x ∧ StartsAt (rowPieceL Bp μ (g + 1) z) x) := by
    intro g hg z hz
    rcases Nat.even_or_odd g with ⟨r, hr⟩ | ⟨r, hr⟩
    · -- `g = 2i - 2`: the incoming path of `C_i`, `i = r + 1`
      have hiI : r + 1 ∈ Finset.Icc 1 q := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hg' : g = 2 * (r + 1) - 2 := by omega
      obtain ⟨hM, hMs, y, hy, hMy⟩ := hmi (r + 1) hiI (μ (r + 1) z) (hμL _ hiI z hz)
      rw [hg', rowPieceM_even _ _ _ _ _ (by omega)]
      refine ⟨hM, ⟨em (r + 1) (μ (r + 1) z), ?_, hMs⟩, ⟨y, hMy, ?_⟩⟩
      · rw [show 2 * (r + 1) - 2 = 2 * r by omega, rowPieceL_even]
        rcases Nat.eq_zero_or_pos r with h0 | hpos
        · subst h0; exact (hB0 z hz).2
        · have := (hBmid r (Finset.mem_Icc.2 ⟨hpos, by omega⟩) z hz).2
          exact this
      · rw [show 2 * (r + 1) - 2 + 1 = 2 * (r + 1) - 1 by omega, rowPieceL_odd _ _ _ _ (by omega)]
        exact hy
    · -- `g = 2i - 1`: the outgoing path of `C_i`, `i = r + 1`
      have hiI : r + 1 ∈ Finset.Icc 1 q := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hg' : g = 2 * (r + 1) - 1 := by omega
      obtain ⟨hM, hMe, y, hy, hMy⟩ := hpl (r + 1) hiI (μ (r + 1) z) (hμL _ hiI z hz)
      rw [hg', rowPieceM_odd _ _ _ _ _ (by omega)]
      refine ⟨hM, ⟨y, ?_, hMy⟩, ⟨ep (r + 1) (μ (r + 1) z), hMe, ?_⟩⟩
      · rw [rowPieceL_odd _ _ _ _ (by omega)]; exact hy
      · rw [show 2 * (r + 1) - 1 + 1 = 2 * (r + 1) by omega, rowPieceL_even]
        rcases Nat.lt_or_ge (r + 1) q with hlt | hge
        · exact (hBmid (r + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) z hz).1
        · have : r + 1 = q := by omega
          rw [this]; exact (hBq z hz).1
  -- the linkages of `lem:s3-parts`(iii)
  have hends_starts : ∀ f f' : ℕ → List V,
      (∀ z ∈ Finset.Icc 1 K, ∃ x, EndsAt (f z) x ∧ StartsAt (f' z) x) →
      ends ((Finset.Icc 1 K).image f) = starts ((Finset.Icc 1 K).image f') := by
    intro f f' h
    ext x
    simp only [mem_ends, mem_starts, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hx⟩
      obtain ⟨x', h1, h2⟩ := h z hz
      exact ⟨f' z, ⟨z, hz, rfl⟩, (EndsAt.unique hx h1) ▸ h2⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, hx⟩
      obtain ⟨x', h1, h2⟩ := h z hz
      exact ⟨f z, ⟨z, hz, rfl⟩, (StartsAt.unique hx h2) ▸ h1⟩
  set m := 2 * q + 1 with hm
  let α' : ℕ → ℕ := fun μ' => μ' - 1
  let L' : ℕ → Finset (List V) := fun μ' => (Finset.Icc 1 K).image (rowPieceL Bp μ (μ' - 1))
  let M' : ℕ → Finset (List V) := fun μ' => (Finset.Icc 1 K).image (rowPieceM mi pl μ (μ' - 1))
  have hsetup : IsPartsConcatSetup p 0 (2 * q) m K α' α' L' M' := by
    refine ⟨by omega, Nat.zero_le _, by simp only [α']; omega, fun μ' _ _ => le_rfl,
      fun μ' h1 h2 => by simp only [α']; omega, fun μ' h1 h2 => ?_, fun μ' h1 h2 => ?_⟩
    · obtain ⟨hl, hc⟩ := image_linkage (D := p.part (α' μ') (α' μ'))
        (fun z hz => IsPath.mono (S_isSubgraph_part p le_rfl le_rfl) (hL1 (μ' - 1) (by omega) z hz))
        (hL2 (μ' - 1) (by omega))
      exact ⟨hl, by rw [hc]; simp⟩
    · refine ⟨fun Q hQ => ?_, ?_, ?_⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hQ
        exact (hL3 (μ' - 1) (by omega) z hz).1
      · exact (hends_starts _ _ (fun z hz => (hL3 (μ' - 1) (by omega) z hz).2.1)).symm
      · show ends ((Finset.Icc 1 K).image (rowPieceM mi pl μ (μ' - 1))) =
          starts ((Finset.Icc 1 K).image (rowPieceL Bp μ (μ' + 1 - 1)))
        rw [show μ' + 1 - 1 = μ' - 1 + 1 by omega]
        exact hends_starts _ _ (fun z hz => (hL3 (μ' - 1) (by omega) z hz).2.2)
  obtain ⟨R, hRmem, hRl, -, -, -⟩ := hcat V D p _ 0 (2 * q) m K α' α' L' M' hp hsetup
  have hα1 : α' 1 = 0 := rfl
  have hαm : α' m = 2 * q := by simp only [α']; omega
  rw [hα1, hαm] at hRl
  -- the rows
  have halt : ∀ z ∈ Finset.Icc 1 K, IsAltPieces L' M' m (rowPiece Bp μ mi pl z) := by
    intro z hz
    refine ⟨fun μ' h1 h2 => ?_, fun μ' h1 h2 => ?_, fun c h1 h2 => ?_⟩
    · rw [show 2 * μ' - 1 = 2 * (μ' - 1) + 1 by omega, rowPiece_odd]
      exact Finset.mem_image_of_mem _ hz
    · rw [show 2 * μ' = 2 * (μ' - 1) + 2 by omega, rowPiece_even]
      exact Finset.mem_image_of_mem _ hz
    · rcases Nat.even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [show c = 2 * (r - 1) + 2 by omega, rowPiece_even,
          show 2 * (r - 1) + 2 + 1 = 2 * r + 1 by omega, rowPiece_odd]
        have := (hL3 (r - 1) (by omega) z hz).2.2
        rwa [show r - 1 + 1 = r by omega] at this
      · rw [show c = 2 * r + 1 by omega, rowPiece_odd, show 2 * r + 1 + 1 = 2 * r + 2 by omega,
          rowPiece_even]
        exact (hL3 r (by omega) z hz).2.1
  let U : ℕ → List V := fun z => concatRange (rowPiece Bp μ mi pl z) 1 (2 * m - 1)
  have hUR : ∀ z ∈ Finset.Icc 1 K, U z ∈ R := fun z hz =>
    (hRmem _).2 ⟨rowPiece Bp μ mi pl z, halt z hz, rfl⟩
  have hUp : ∀ z ∈ Finset.Icc 1 K, IsPath (p.part 0 (2 * q)) (U z) := fun z hz =>
    IsXYLinkage.isPath hRl (hUR z hz)
  -- the rows meet the clusters in their pieces
  have hcap : ∀ z ∈ Finset.Icc 1 K, ∀ g ≤ 2 * q,
      (listGraph (U z)).inter (p.part g g) = listGraph (rowPieceL Bp μ g z) := by
    intro z hz g hg
    have := (hinter V D p _ 0 (2 * q) m K α' α' L' M' hp hsetup _ (halt z hz)).2 (g + 1) (by omega)
      (by omega)
    simp only [α', Nat.add_sub_cancel] at this
    rw [show 2 * (g + 1) - 1 = 2 * g + 1 by omega, rowPiece_odd] at this
    exact this
  have hcapS : ∀ z ∈ Finset.Icc 1 K, ∀ g ≤ 2 * q,
      (listGraph (U z)).inter (p.S g) = listGraph (rowPieceL Bp μ g z) := by
    intro z hz g hg
    rw [← hcap z hz g hg, hspec V D p _ 0 (2 * q) hp g (Nat.zero_le _) hg]
  refine ⟨U, fun z hz => ⟨hUp z hz, ?_⟩, fun z hz z' hz' hne => ?_, fun i hi z hz => ?_,
    fun z hz g g' hgg hg' u hu huS v hv hvS => ?_, fun i hi hord x hx u v hu hv => ?_⟩
  · -- the ends of a row
    have hxy := IsXYLinkage.isXYPath hRl (hUR z hz)
    refine IsXYPath.mono ?_ ?_ hxy
    · intro a ha
      obtain ⟨Q, hQ, hQa⟩ := mem_starts.1 ha
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hQ
      rw [show 1 - 1 = 2 * 0 by rfl, rowPieceL_even] at hQa
      obtain ⟨s, hs, hs'⟩ := (hB0 z' hz').1
      rw [StartsAt.unique hQa hs']; exact hs
    · intro a ha
      obtain ⟨Q, hQ, hQa⟩ := mem_ends.1 ha
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hQ
      rw [show m - 1 = 2 * q by omega, rowPieceL_even] at hQa
      obtain ⟨t, ht, ht'⟩ := (hBq z' hz').2
      rw [EndsAt.unique hQa ht']; exact ht
  · -- distinct rows are disjoint
    have hne' : U z ≠ U z' := by
      intro he
      have h1 := hcap z hz 0 (Nat.zero_le _)
      have h2 := hcap z' hz' 0 (Nat.zero_le _)
      rw [he, h2] at h1
      have hv := congrArg Digraph.verts h1
      simp only [listGraph] at hv
      rw [show (0 : ℕ) = 2 * 0 by rfl, rowPieceL_even, rowPieceL_even] at hv
      obtain ⟨s, hs⟩ := exists_startsAt (IsPath.ne_nil (hBpath 0 (Finset.mem_Icc.2 ⟨le_rfl,
        Nat.zero_le _⟩) z hz))
      have hs1 : s ∈ (Bp 0 z).toFinset := List.mem_toFinset.2 (StartsAt.mem hs)
      have hs2 : s ∈ (Bp 0 z').toFinset := by rw [hv]; exact hs1
      exact Finset.disjoint_left.1 (hBdisj 0 (Finset.mem_Icc.2 ⟨le_rfl, Nat.zero_le _⟩) z hz z' hz'
        hne) hs1 hs2
    exact IsLinkage.disjoint hRl.1 (hUR z hz) (hUR z' hz') hne'
  · -- `U_z ∩ C_i = μ^i_z`
    have hi' := Finset.mem_Icc.1 hi
    rw [hcapS z hz (2 * i - 1) (by omega), rowPieceL_odd _ _ _ _ hi'.1]
  · -- the order of the clusters along a row
    have := hsubp V D p _ 0 (2 * q) m K α' α' L' M' hp hsetup _ (halt z hz) (g + 1) (g' + 1)
      (by omega) (by omega) (by omega) u hu
      (by simp only [α', Nat.add_sub_cancel]; exact (S_isSubgraph_part p le_rfl le_rfl).1 huS)
      v hv (by simp only [α', Nat.add_sub_cancel]; exact (S_isSubgraph_part p le_rfl le_rfl).1 hvS)
    simp only [α', Nat.add_sub_cancel] at this
    exact this
  · -- the connections
    have hi' := Finset.mem_Icc.1 hi
    have hx' := Finset.mem_Icc.1 hx
    obtain ⟨-, -, hTp, -⟩ := (hact i hi).2.2
    obtain ⟨hpre, honly⟩ := hconn V (p.S (2 * i - 1)) (T i) (fun z => listGraph (μ i z)) K x u v hTp
      hord hx'.1 (by omega) hu hv
    have hJS : ∀ a ∈ subpath (T i) u v, a ∈ (p.S (2 * i - 1)).verts := fun a ha =>
      IsPath.mem_verts hTp (mem_of_mem_subpath ha)
    -- a vertex of the connection on a row lies on the mark of the row
    have hrowmark : ∀ z ∈ Finset.Icc 1 K, ∀ a ∈ subpath (T i) u v, a ∈ U z → a ∈ μ i z := by
      intro z hz a ha haU
      have : a ∈ ((listGraph (U z)).inter (p.S (2 * i - 1))).verts :=
        Finset.mem_inter.2 ⟨List.mem_toFinset.2 haU, hJS a ha⟩
      rw [hcapS z hz (2 * i - 1) (by omega), rowPieceL_odd _ _ _ _ hi'.1] at this
      exact List.mem_toFinset.1 this
    have hmark_disj : ∀ z ∈ Finset.Icc 1 K, ∀ z' ∈ Finset.Icc 1 K, z ≠ z' →
        Disjoint (μ i z).toFinset (μ i z').toFinset := fun z hz z' hz' hne =>
      IsLinkage.disjoint (hact i hi).1.1 (hμL i hi z hz) (hμL i hi z' hz')
        (fun he => hne ((hmarks i hi).2 hz hz' he))
    have hxI : x ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨hx'.1, by omega⟩
    have hx1I : x + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hum : u ∈ μ i x := List.mem_toFinset.1 hu.1
    have hvm : v ∈ μ i (x + 1) := List.mem_toFinset.1 hv.1
    have huU : u ∈ U x := by
      have : u ∈ (listGraph (μ i x)).verts := List.mem_toFinset.2 hum
      rw [← rowPieceL_odd Bp μ i x hi'.1, ← hcapS x hxI (2 * i - 1) (by omega)] at this
      exact List.mem_toFinset.1 (Finset.mem_inter.1 this).1
    have hvU : v ∈ U (x + 1) := by
      have : v ∈ (listGraph (μ i (x + 1))).verts := List.mem_toFinset.2 hvm
      rw [← rowPieceL_odd Bp μ i (x + 1) hi'.1, ← hcapS (x + 1) hx1I (2 * i - 1) (by omega)] at this
      exact List.mem_toFinset.1 (Finset.mem_inter.1 this).1
    have hus : u ∈ subpath (T i) u v :=
      StartsAt.mem (startsAt_subpath' hsubwd hTp.2 (Precedes.mem_left hpre) (Or.inr hpre))
    have hvs : v ∈ subpath (T i) u v :=
      EndsAt.mem (endsAt_subpath' hsubwd hTp.2 (Precedes.mem_left hpre) (Or.inr hpre))
    refine ⟨?_, ?_, fun z hz hzx hzx1 => ?_⟩
    · ext a
      simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, haU⟩
        have ham := hrowmark x hxI a ha haU
        rcases honly a ha x hxI (List.mem_toFinset.2 ham) with h | h
        · exact h
        · subst h
          exact absurd (List.mem_toFinset.2 hvm) (Finset.disjoint_left.1
            (hmark_disj x hxI (x + 1) hx1I (by omega)) (List.mem_toFinset.2 ham))
      · rintro rfl; exact ⟨hus, huU⟩
    · ext a
      simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, haU⟩
        have ham := hrowmark (x + 1) hx1I a ha haU
        rcases honly a ha (x + 1) hx1I (List.mem_toFinset.2 ham) with h | h
        · subst h
          exact absurd (List.mem_toFinset.2 hum) (Finset.disjoint_right.1
            (hmark_disj x hxI (x + 1) hx1I (by omega)) (List.mem_toFinset.2 ham))
        · exact h
      · rintro rfl; exact ⟨hvs, hvU⟩
    · rw [Finset.disjoint_left]
      intro a ha haU
      rw [List.mem_toFinset] at ha haU
      have ham := hrowmark z hz a ha haU
      rcases honly a ha z hz (List.mem_toFinset.2 ham) with h | h
      · subst h
        exact Finset.disjoint_left.1 (hmark_disj x hxI z hz (Ne.symm hzx)) (List.mem_toFinset.2 hum)
          (List.mem_toFinset.2 ham)
      · subst h
        exact Finset.disjoint_left.1 (hmark_disj (x + 1) hx1I z hz (Ne.symm hzx1))
          (List.mem_toFinset.2 hvm) (List.mem_toFinset.2 ham)

/-- Tacit uses: `obs_full_linkage` (the starts and ends of the linkages at the outer buffers),
`sec_prelim_digraphs.linkage_card` (the orders
of the linkages to the outer buffers' interfaces) and `sec_prelim_digraphs.path_subgraph` (rows and columns
lie in `D(𝓢,𝓟)`). -/
theorem lem_s3_assembly (hends : Paper.Statements.lem_s3_assembly.step_ends)
    (halign : Paper.Statements.lem_s3_assembly.step_align)
    (hmarks : Paper.Statements.lem_s3_assembly.step_marks)
    (hdir : Paper.Statements.lem_s3_assembly.step_direction)
    (hrevs : Paper.Statements.lem_s3_assembly.step_reverse)
    (hselect : Paper.Statements.lem_s3_assembly.step_select)
    (hbufm : Paper.Statements.lem_s3_assembly.step_buffer_matching)
    (houter : Paper.Statements.lem_s3_assembly.step_outer)
    (hrows : Paper.Statements.lem_s3_assembly.step_rows)
    (hcols : Paper.Statements.lem_s3_assembly.step_columns)
    (hgrid : Paper.Statements.lem_s3_assembly.step_grid)
    (hrev : Paper.Statements.par_s3_reverse_orders)
    (hpar : Paper.Statements.lem_s3_assembly.param_es)
    (hfull : Paper.Statements.obs_full_linkage)
    (hcardwd : Paper.Statements.sec_prelim_digraphs.linkage_card) (hpswd : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.lem_s3_assembly := by
  intro V _ D p K hK hp hact hbuf
  classical
  set q := assemblyQ K with hq
  have hq2 : 2 ≤ q := by
    have h1 : 1 ≤ K - 1 := by omega
    have : 2 * 2 * 1 ≤ 2 * K * (K - 1) := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hK) h1
    simp only [hq, assemblyQ]; omega
  obtain ⟨hes1, hes2⟩ := hpar K hK
  -- the tracks and the clean columns
  choose! Lk hLk hLkc T hT using hact
  have hset : AssemblySetting D p K Lk T := ⟨hK, hp, fun i hi => ⟨hLk i hi, hLkc i hi, hT i hi⟩⟩
  have h1q : 1 ∈ Finset.Icc 1 q := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  have hLkne : (Lk 1).Nonempty := by
    rw [← Finset.card_pos, hLkc 1 h1q]; unfold assemblyW; omega
  obtain ⟨ρ0, hρ0⟩ := hLkne
  obtain ⟨v0, -⟩ := exists_startsAt (IsPath.ne_nil (IsXYLinkage.isPath (hLk 1 h1q) hρ0))
  have : Inhabited V := ⟨v0⟩
  -- the orders of the buffers
  choose! aa bb haa hbb hab using hbuf
  have hB : BufferOrders p K aa bb := fun i hi => ⟨haa i hi, hbb i hi, hab i hi⟩
  -- the maps `e⁻`, `e⁺`
  have hE0 : ∀ i ∈ Finset.Icc 1 q, ∃ em ep : List V → V, IsEndMaps p i (Lk i) em ep := fun i hi =>
    (hends V D p K Lk T hset i hi).1
  choose! em ep hE using hE0
  -- the alignment
  obtain ⟨aa1, bb1, hB1, Fs, hFs⟩ := halign V D p K Lk T aa bb em ep hset hB hE
  have hbij : ∀ i ∈ Finset.Icc 1 q, Set.BijOn (em i) (Lk i : Set (List V)) (p.B (2 * i - 2) : Set V) ∧
      Set.BijOn (ep i) (Lk i : Set (List V)) (p.A (2 * i) : Set V) := fun i hi =>
    (hends V D p K Lk T hset i hi).2 (em i) (ep i) (hE i hi)
  -- membership of the end vertices in the buffer orders
  have hbb1 : ∀ i ∈ Finset.Icc 1 q, (bb1 (i - 1)).Nodup ∧ ∀ ρ ∈ Lk i, em i ρ ∈ bb1 (i - 1) := by
    intro i hi
    have hi' := Finset.mem_Icc.1 hi
    obtain ⟨-, ⟨hn, hs⟩, -⟩ := hB1 (i - 1) (Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩)
    refine ⟨hn, fun ρ hρ => ?_⟩
    rw [← List.mem_toFinset, hs, show 2 * (i - 1) = 2 * i - 2 by omega]
    exact (hbij i hi).1.mapsTo hρ
  have haa1 : ∀ i ∈ Finset.Icc 1 q, (aa1 i).Nodup ∧ ∀ ρ ∈ Lk i, ep i ρ ∈ aa1 i := by
    intro i hi
    have hi' := Finset.mem_Icc.1 hi
    obtain ⟨⟨hn, hs⟩, -, -⟩ := hB1 i (Finset.mem_Icc.2 ⟨Nat.zero_le _, hi'.2⟩)
    refine ⟨hn, fun ρ hρ => ?_⟩
    rw [← List.mem_toFinset, hs]
    exact (hbij i hi).2.mapsTo hρ
  -- the marks of each active cluster
  have hM0 : ∀ i ∈ Finset.Icc 1 q, ∃ μ0 : ℕ → List V, (∀ z ∈ Finset.Icc 1 K, μ0 z ∈ Fs i) ∧
      (∀ z z', 1 ≤ z → z < z' → z' ≤ K →
        (bb1 (i - 1)).idxOf (em i (μ0 z)) < (bb1 (i - 1)).idxOf (em i (μ0 z'))) ∧
      (MeetsInOrder (T i) (fun z => listGraph (μ0 z)) K ∨
        MeetsInOrder (T i) (fun z => listGraph (μ0 (K + 1 - z))) K) := by
    intro i hi
    obtain ⟨hFsub, hFc, -⟩ := hFs i hi
    obtain ⟨hLl, -, hTp, hTc⟩ := hT i hi
    have hinj : Set.InjOn (fun ρ => (bb1 (i - 1)).idxOf (em i ρ)) (Fs i : Set (List V)) := by
      intro ρ hρ ρ' hρ' he
      exact (hbij i hi).1.injOn (hFsub hρ) (hFsub hρ')
        (idxOf_injOn ((hbb1 i hi).2 ρ (hFsub hρ)) ((hbb1 i hi).2 ρ' (hFsub hρ')) he)
    exact hmarks V (p.S (2 * i - 1)) (T i) (Fs i) (fun ρ => (bb1 (i - 1)).idxOf (em i ρ)) K hK hTp
      (fun ρ hρ => hLl.1 ρ (hFsub hρ))
      (fun ρ hρ ρ' hρ' hne => IsLinkage.disjoint hLl (hFsub hρ) (hFsub hρ') hne)
      (fun ρ hρ => hTc ρ (hFsub hρ)) hinj (by rw [hFc]; exact hes2)
  choose! μ0 hμ0F hμ0o hμ0d using hM0
  -- the direction of each active cluster
  let dir : ℕ → Bool := fun i => decide (MeetsInOrder (T i) (fun z => listGraph (μ0 i z)) K)
  obtain ⟨b, -, hbI⟩ := hdir K hK dir
  set I := (Finset.Icc 1 q).filter (fun i => dir i = b) with hI
  -- the orders and the marks after the global reversal, if the common direction is decreasing
  have hglob : ∃ (aa2 bb2 : ℕ → List V) (μ : ℕ → ℕ → List V), BufferOrders p K aa2 bb2 ∧
      (∀ i ∈ Finset.Icc 1 q, (∀ z ∈ Finset.Icc 1 K, μ i z ∈ Fs i) ∧
        (∀ z z', 1 ≤ z → z < z' → z' ≤ K →
          (bb2 (i - 1)).idxOf (em i (μ i z)) < (bb2 (i - 1)).idxOf (em i (μ i z')) ∧
          (aa2 i).idxOf (ep i (μ i z)) < (aa2 i).idxOf (ep i (μ i z')))) ∧
      (∀ i ∈ I, MeetsInOrder (T i) (fun z => listGraph (μ i z)) K) := by
    cases hb : b
    · -- decreasing: reverse every buffer and renumber the marks
      refine ⟨fun j => (aa1 j).reverse, fun j => (bb1 j).reverse, fun i z => μ0 i (K + 1 - z),
        fun j hj => ?_, fun i hi => ⟨fun z hz => ?_, fun z z' h1 h2 h3 => ?_⟩, fun i hi => ?_⟩
      · obtain ⟨⟨han, has⟩, ⟨hbn, hbs⟩, hinc⟩ := hB1 j hj
        exact ⟨⟨List.nodup_reverse.2 han, by rw [List.toFinset_reverse, has]⟩,
          ⟨List.nodup_reverse.2 hbn, by rw [List.toFinset_reverse, hbs]⟩, hrev V _ _ _ K hinc⟩
      · rw [Finset.mem_Icc] at hz
        exact hμ0F i hi _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      · obtain ⟨hFsub, -, hFal⟩ := hFs i hi
        have hm1 := hμ0F i hi (K + 1 - z) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        have hm2 := hμ0F i hi (K + 1 - z') (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        have hlt := hμ0o i hi (K + 1 - z') (K + 1 - z) (by omega) (by omega) (by omega)
        obtain ⟨hr1, hr2⟩ := hrevs V (bb1 (i - 1)) (aa1 i) (Fs i) (em i) (ep i) (hbb1 i hi).1
          (haa1 i hi).1 (fun ρ hρ => ⟨(hbb1 i hi).2 ρ (hFsub hρ), (haa1 i hi).2 ρ (hFsub hρ)⟩) hFal
        have h1 := (hr2 _ hm2 _ hm1).1 hlt
        exact ⟨h1, (hr1 _ hm1 _ hm2).1 h1⟩
      · have hi' := Finset.mem_filter.1 hi
        have hd : dir i = false := hi'.2.trans hb
        simp only [dir, decide_eq_false_iff_not] at hd
        rcases hμ0d i hi'.1 with h | h
        · exact absurd h hd
        · exact h
    · -- increasing: keep everything
      refine ⟨aa1, bb1, μ0, hB1, fun i hi => ⟨hμ0F i hi, fun z z' h1 h2 h3 => ?_⟩, fun i hi => ?_⟩
      · obtain ⟨hFsub, -, hFal⟩ := hFs i hi
        have hm1 := hμ0F i hi z (Finset.mem_Icc.2 ⟨h1, by omega⟩)
        have hm2 := hμ0F i hi z' (Finset.mem_Icc.2 ⟨by omega, h3⟩)
        have hlt := hμ0o i hi z z' h1 h2 h3
        exact ⟨hlt, (hFal _ hm1 _ hm2).1 hlt⟩
      · have hi' := Finset.mem_filter.1 hi
        have hd : dir i = true := hi'.2.trans hb
        simpa [dir] using hd
  obtain ⟨aa2, bb2, μ, hB2, hμ, hμI⟩ := hglob
  have hμL : ∀ i ∈ Finset.Icc 1 q, ∀ z ∈ Finset.Icc 1 K, μ i z ∈ Lk i := fun i hi z hz =>
    (hFs i hi).1 ((hμ i hi).1 z hz)
  have hmk : AssemblyMarks K Lk μ := by
    intro i hi
    refine ⟨hμL i hi, fun z hz z' hz' he => ?_⟩
    simp only [Finset.coe_Icc, Set.mem_Icc] at hz hz'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := ((hμ i hi).2 z z' hz.1 h hz'.2).1
      rw [he] at this; exact lt_irrefl _ this
    · have := ((hμ i hi).2 z' z hz'.1 h hz.2).1
      rw [he] at this; exact lt_irrefl _ this
  -- the selected active clusters
  obtain ⟨sel, hsel, hselI⟩ := hselect K hK I (Finset.filter_subset _ _) hbI
  have hord : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1),
      MeetsInOrder (T (sel y x)) (fun z => listGraph (μ (sel y x) z)) K := fun y hy x hx =>
    hμI _ (hselI y hy x hx)
  -- the connections
  have hJ0 : ∀ y x, ∃ Jyx : List V, y ∈ Finset.Icc 1 K → x ∈ Finset.Icc 1 (K - 1) →
      ∃ u v, IsLastAlong (T (sel y x)) (μ (sel y x) x).toFinset u ∧
        IsFirstAlong (T (sel y x)) (μ (sel y x) (x + 1)).toFinset v ∧
        Jyx = subpath (T (sel y x)) u v := by
    intro y x
    by_cases h : y ∈ Finset.Icc 1 K ∧ x ∈ Finset.Icc 1 (K - 1)
    · obtain ⟨hy, hx⟩ := h
      have hs := hsel.1 y hy x hx
      have hx' := Finset.mem_Icc.1 hx
      obtain ⟨-, -, -, hTc⟩ := hT (sel y x) hs
      obtain ⟨u, hu⟩ := exists_isLastAlong (IsPathDigraph.exists_mem_inter
        (hTc _ (hμL _ hs x (Finset.mem_Icc.2 ⟨hx'.1, by omega⟩))))
      obtain ⟨v, hv⟩ := exists_isFirstAlong (IsPathDigraph.exists_mem_inter
        (hTc _ (hμL _ hs (x + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))))
      exact ⟨subpath (T (sel y x)) u v, fun _ _ => ⟨u, v, hu, hv, rfl⟩⟩
    · exact ⟨[], fun hy hx => absurd ⟨hy, hx⟩ h⟩
  choose J hJ using hJ0
  have hconn : AssemblyConnections T μ sel J K := fun y hy x hx => hJ y x hy hx
  -- the buffer paths
  have hmono : ∀ i ∈ Finset.Icc 1 q, ∀ z z', 1 ≤ z → z < z' → z' ≤ K →
      (bb2 (i - 1)).idxOf (em i (μ i z)) < (bb2 (i - 1)).idxOf (em i (μ i z')) ∧
      (aa2 i).idxOf (ep i (μ i z)) < (aa2 i).idxOf (ep i (μ i z')) := fun i hi => (hμ i hi).2
  have hBm : ∀ i, ∃ P : V × V → List V, i ∈ Finset.Icc 1 (q - 1) →
      (∀ z ∈ Finset.Icc 1 K, IsPath (p.S (2 * i)) (P (ep i (μ i z), em (i + 1) (μ (i + 1) z))) ∧
        StartsAt (P (ep i (μ i z), em (i + 1) (μ (i + 1) z))) (ep i (μ i z)) ∧
        EndsAt (P (ep i (μ i z), em (i + 1) (μ (i + 1) z))) (em (i + 1) (μ (i + 1) z))) ∧
      (∀ z ∈ Finset.Icc 1 K, ∀ z' ∈ Finset.Icc 1 K, z ≠ z' →
        Disjoint (P (ep i (μ i z), em (i + 1) (μ (i + 1) z))).toFinset
          (P (ep i (μ i z'), em (i + 1) (μ (i + 1) z'))).toFinset) := by
    intro i
    by_cases hi : i ∈ Finset.Icc 1 (q - 1)
    swap
    · exact ⟨fun _ => [], fun h => absurd h hi⟩
    have hi' := Finset.mem_Icc.1 hi
    have hiq : i ∈ Finset.Icc 1 q := Finset.mem_Icc.2 ⟨hi'.1, by omega⟩
    have hi1q : i + 1 ∈ Finset.Icc 1 q := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    obtain ⟨⟨han, has⟩, ⟨hbn, hbs⟩, hinc⟩ := hB2 i (Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩)
    have hxs : ∀ z ∈ Finset.Icc 1 K, ep i (μ i z) ∈ aa2 i ∧ em (i + 1) (μ (i + 1) z) ∈ bb2 i := by
      intro z hz
      refine ⟨?_, ?_⟩
      · rw [← List.mem_toFinset, has]; exact (hbij i hiq).2.mapsTo (hμL i hiq z hz)
      · rw [← List.mem_toFinset, hbs, show 2 * i = 2 * (i + 1) - 2 by omega]
        exact (hbij (i + 1) hi1q).1.mapsTo (hμL (i + 1) hi1q z hz)
    obtain ⟨hpm, -, -, P, hP, hPd⟩ := hbufm V (p.S (2 * i)) (aa2 i) (bb2 i) K (fun z => ep i (μ i z))
      (fun z => em (i + 1) (μ (i + 1) z)) hinc hxs
      (fun z z' h1 h2 h3 => (hmono i hiq z z' h1 h2 h3).2)
      (fun z z' h1 h2 h3 => by
        have := (hmono (i + 1) hi1q z z' h1 h2 h3).1
        simpa using this)
    refine ⟨P, fun _ => ⟨fun z hz => hP _ (Finset.mem_image_of_mem _ hz), fun z hz z' hz' hne => ?_⟩⟩
    refine hPd _ (Finset.mem_image_of_mem _ hz) _ (Finset.mem_image_of_mem _ hz') (fun he => hne ?_)
    have h1 : ep i (μ i z) = ep i (μ i z') := congrArg Prod.fst he
    have h2 := hmk i hiq
    exact h2.2 hz hz' ((hbij i hiq).2.injOn (hμL i hiq z hz) (hμL i hiq z' hz') h1)
  choose Pm hPm using hBm
  -- the outer buffers
  obtain ⟨hout0, houtq⟩ := houter V D p K Lk T hset
  have hc0 := hp.2.2.2.2.1 0 le_rfl (Nat.zero_le _)
  have hcq := hp.2.2.2.2.1 (2 * q) (Nat.zero_le _) le_rfl
  have hinj1 : Set.InjOn (fun z => em 1 (μ 1 z)) (Finset.Icc 1 K : Set ℕ) := fun z hz z' hz' he =>
    (hmk 1 h1q).2 hz hz' ((hbij 1 h1q).1.injOn (hμL 1 h1q z hz) (hμL 1 h1q z' hz') he)
  have hqq : q ∈ Finset.Icc 1 q := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  have hinjq : Set.InjOn (fun z => ep q (μ q z)) (Finset.Icc 1 K : Set ℕ) := fun z hz z' hz' he =>
    (hmk q hqq).2 hz hz' ((hbij q hqq).2.injOn (hμL q hqq z hz) (hμL q hqq z' hz') he)
  obtain ⟨X0, hX0, Lo0, hLo0, hLo0c⟩ := hout0 ((Finset.Icc 1 K).image (fun z => em 1 (μ 1 z)))
    (fun a ha => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ha
      exact (hbij 1 h1q).1.mapsTo (hμL 1 h1q z hz))
    (by rw [Finset.card_image_of_injOn hinj1]; simp)
  obtain ⟨Yq, hYq, Loq, hLoq, hLoqc⟩ := houtq ((Finset.Icc 1 K).image (fun z => ep q (μ q z)))
    (fun a ha => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ha
      exact (hbij q hqq).2.mapsTo (hμL q hqq z hz))
    (by rw [Finset.card_image_of_injOn hinjq]; simp)
  have hLo0e : ends Lo0 = (Finset.Icc 1 K).image (fun z => em 1 (μ 1 z)) :=
    (hfull V _ (starts Lo0) _ K Lo0 (by rw [IsLinkage.card_starts hcardwd hLo0.1, hLo0c])
      (by rw [Finset.card_image_of_injOn hinj1]; simp)
      (IsXYLinkage.mono_sets (fun a ha => ha) (fun a ha => ha)
        ⟨hLo0.1, fun Q hQ => ⟨⟨_, mem_starts_of_startsAt hQ (startsAt_head (IsPath.ne_nil
          (IsXYLinkage.isPath hLo0 hQ))), startsAt_head _⟩, (IsXYLinkage.isXYPath hLo0 hQ).2⟩⟩)
      hLo0c).2
  have hLoqs : starts Loq = (Finset.Icc 1 K).image (fun z => ep q (μ q z)) :=
    (hfull V _ _ (ends Loq) K Loq (by rw [Finset.card_image_of_injOn hinjq]; simp)
      (by rw [IsLinkage.card_ends hcardwd hLoq.1, hLoqc])
      ⟨hLoq.1, fun Q hQ => ⟨(IsXYLinkage.isXYPath hLoq hQ).1, ⟨_, mem_ends_of_endsAt hQ (endsAt_getLast
        (IsPath.ne_nil (IsXYLinkage.isPath hLoq hQ))), endsAt_getLast _⟩⟩⟩ hLoqc).1
  have hB0e : ∀ z, ∃ Q, z ∈ Finset.Icc 1 K → Q ∈ Lo0 ∧ EndsAt Q (em 1 (μ 1 z)) := by
    intro z
    by_cases hz : z ∈ Finset.Icc 1 K
    · have : em 1 (μ 1 z) ∈ ends Lo0 := by rw [hLo0e]; exact Finset.mem_image_of_mem _ hz
      obtain ⟨Q, hQ, hQe⟩ := mem_ends.1 this
      exact ⟨Q, fun _ => ⟨hQ, hQe⟩⟩
    · exact ⟨[], fun h => absurd h hz⟩
  choose B0 hB0 using hB0e
  have hBqe : ∀ z, ∃ Q, z ∈ Finset.Icc 1 K → Q ∈ Loq ∧ StartsAt Q (ep q (μ q z)) := by
    intro z
    by_cases hz : z ∈ Finset.Icc 1 K
    · have : ep q (μ q z) ∈ starts Loq := by rw [hLoqs]; exact Finset.mem_image_of_mem _ hz
      obtain ⟨Q, hQ, hQs⟩ := mem_starts.1 this
      exact ⟨Q, fun _ => ⟨hQ, hQs⟩⟩
    · exact ⟨[], fun h => absurd h hz⟩
  choose Bq hBq using hBqe
  let Bp : ℕ → ℕ → List V := fun i z => if i = 0 then B0 z else if i = q then Bq z
    else Pm i (ep i (μ i z), em (i + 1) (μ (i + 1) z))
  have hBp0 : ∀ z, Bp 0 z = B0 z := fun z => by simp [Bp]
  have hBpq : ∀ z, Bp q z = Bq z := fun z => by simp [Bp, show q ≠ 0 by omega]
  have hBpi : ∀ i, i ≠ 0 → i ≠ q → ∀ z, Bp i z = Pm i (ep i (μ i z), em (i + 1) (μ (i + 1) z)) :=
    fun i h0 hq' z => by simp [Bp, h0, hq']
  have hBpaths : AssemblyBufferPaths p K em ep μ Bp := by
    refine ⟨fun i hi z hz => ?_, fun i hi z hz z' hz' hne => ?_, fun z hz => ?_,
      fun i hi z hz => ?_, fun z hz => ?_⟩
    · rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; rw [hBp0]; exact IsXYLinkage.isPath hLo0 (hB0 z hz).1
      by_cases hiq : i = q
      · subst hiq; rw [hBpq]; exact IsXYLinkage.isPath hLoq (hBq z hz).1
      · have hi' := Finset.mem_Icc.1 hi
        rw [hBpi i (by omega) hiq]
        exact ((hPm i (Finset.mem_Icc.2 ⟨hpos, by omega⟩)).1 z hz).1
    · rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; rw [hBp0, hBp0]
        refine IsLinkage.disjoint hLo0.1 (hB0 z hz).1 (hB0 z' hz').1 (fun he => hne (hinj1 hz hz' ?_))
        exact EndsAt.unique (hB0 z hz).2 (he ▸ (hB0 z' hz').2)
      by_cases hiq : i = q
      · subst hiq; rw [hBpq, hBpq]
        refine IsLinkage.disjoint hLoq.1 (hBq z hz).1 (hBq z' hz').1 (fun he => hne (hinjq hz hz' ?_))
        exact StartsAt.unique (hBq z hz).2 (he ▸ (hBq z' hz').2)
      · have hi' := Finset.mem_Icc.1 hi
        rw [hBpi i (by omega) hiq, hBpi i (by omega) hiq]
        exact (hPm i (Finset.mem_Icc.2 ⟨hpos, by omega⟩)).2 z hz z' hz' hne
    · rw [hBp0]
      obtain ⟨x, hx, hQx⟩ := (IsXYLinkage.isXYPath hLo0 (hB0 z hz).1).1
      exact ⟨⟨x, hX0 hx, hQx⟩, (hB0 z hz).2⟩
    · have hi' := Finset.mem_Icc.1 hi
      rw [hBpi i (by omega) (by omega)]
      exact ⟨((hPm i hi).1 z hz).2.1, ((hPm i hi).1 z hz).2.2⟩
    · rw [hBpq]
      obtain ⟨y, hy, hQy⟩ := (IsXYLinkage.isXYPath hLoq (hBq z hz).1).2
      exact ⟨(hBq z hz).2, y, hYq hy, hQy⟩
  -- the rows
  obtain ⟨U, hU⟩ := hrows V D p K Lk T em ep μ Bp hset hE hmk hBpaths
  -- the columns
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hcols V D p K Lk T μ U sel J hset hmk hU hsel hord hconn
  have hg := hgrid V D p K Lk T μ U sel J hset hmk hU hsel hord hconn
  obtain ⟨hrow, hrdisj, -, -, -⟩ := hU
  let Z : ℕ → List V := fun y => assemblyColumn U (J y) K
  have hZp : ∀ y ∈ Finset.Icc 1 K, IsPath (p.part 0 (2 * q)) (Z y) := by
    intro y hy
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
    have hK1 : K - 1 ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
    have hs := Finset.mem_Icc.1 (hsel.1 y hy (K - 1) hK1)
    exact IsPath.mono (part_mono p (Nat.zero_le _) (by omega)) (hc2 y hy)
  -- (W1)
  have hW1 : GridW1 K U Z := by
    intro x hx y hy
    obtain ⟨⟨s, -, hs⟩, ⟨t, -, ht⟩, hmid, -⟩ := hg y hy
    have hx' := Finset.mem_Icc.1 hx
    by_cases h1 : x = 1
    · subst h1; rw [hs]; exact ⟨_, by simp, by simp, rfl⟩
    by_cases hKx : x = K
    · subst hKx; rw [ht]; exact ⟨_, by simp, by simp, rfl⟩
    have hx2 : x ∈ Finset.Icc 2 (K - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [hmid x hx2]
    obtain ⟨s', t', hs', ht', hpre⟩ := hc1 y hy x hx2
    rw [segBetween_eq hs' ht']
    have hUn := (hrow x hx).1.2
    exact ⟨_, subpath_ne_nil (Precedes.mem_left hpre)
      (idxOf_le_of_eq_or_precedes hUn (Or.inr hpre)), (subpath_sublist _ _ _).nodup hUn, rfl⟩
  refine ⟨U, Z, ⟨by omega, ⟨fun x hx => (hrow x hx).1, hrdisj, hZp, hc3⟩, hW1, ?_, ?_⟩, ?_, ?_⟩
  · -- (W2)
    intro x hx y y' h1 h2 h3
    have hy : y ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨h1, by omega⟩
    have hy' : y' ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨by omega, h3⟩
    refine ⟨by rw [inter_comm]; exact hW1 x hx y hy, by rw [inter_comm]; exact hW1 x hx y' hy',
      Finset.disjoint_of_subset_left Finset.inter_subset_left (Finset.disjoint_of_subset_right
        Finset.inter_subset_left (hc3 y hy y' hy' (by omega))), fun a ha haU c hc hcU => ?_⟩
    exact hc4 x hx y y' h1 h2 h3 a (List.mem_toFinset.1 ha) haU c (List.mem_toFinset.1 hc) hcU
  · -- (W3)
    intro y hy x x' h1 h2 h3
    exact (hg y hy).2.2.2 x x' h1 h2 h3
  · -- the union of the grid lies in `D(𝓢,𝓟)`
    refine union_isSubgraph (biUnion_isSubgraph (fun x hx => IsPath.listGraph_isSubgraph
      hpswd (hrow x hx).1)) (biUnion_isSubgraph (fun y hy => IsPath.listGraph_isSubgraph hpswd (hZp y hy)))
  · intro x hx; exact (hrow x hx).2

end Paper.Proofs
