import Paper.Statements.Prep
import Paper.Statements.Anchor
import Paper.Statements.PrelimDigraphs
import Paper.Statements.PrelimTextbook
import Paper.Statements.Time
import Paper.Cited.Mader
import Paper.Lib.AnchorPrep1

/-!
# Proofs of Section 8 (`sec:prep`): assemblies and the construction of Section 8.1
-/

namespace Paper.Proofs

open Paper.Defs Paper.Statements

/-! ### The preparation theorem: assemblies -/

/-- Proof of `thm:pair-preparation`, line 5865: the choices of Section 8.1 exist: back-linkages
(`sec_prep_ears.back_linkage`), light blocks (`sec_prep_ears.light_block`), the chosen segments
(`par_prep_select.choose`) and the ears (`sec_prep_ears.ears_def`). -/
theorem thm_pair_preparation.step_2 (hback : Paper.Statements.sec_prep_ears.back_linkage)
    (hlight : Paper.Statements.sec_prep_ears.light_block) (hchoose : Paper.Statements.par_prep_select.choose)
    (hears : Paper.Statements.sec_prep_ears.ears_def) : Paper.Statements.thm_pair_preparation.step_2 := by
  intro V _ D I J hS
  classical
  have hL : ∀ i, ∃ L : Finset (List V), i < I.ng → IsBackLinkage D I i L := by
    intro i
    by_cases hi : i < I.ng
    · obtain ⟨L, hL⟩ := hback V D I J hS i hi
      exact ⟨L, fun _ => hL⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose L hLp using hL
  have hBL : I.IsBackLinkages D L := fun i hi => hLp i hi
  have hlb : ∀ i, ∃ j : ℕ, i < I.ng → 1 ≤ j ∧ j ≤ I.K1 ∧ I.r * meetCount (I.block i j) (L i) < I.F := by
    intro i
    by_cases hi : i < I.ng
    · obtain ⟨j, hj⟩ := hlight V D I J hS i hi (L i) (hLp i hi)
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose lb hlbp using hlb
  have hLC : I.IsLightChoice L lb := fun i hi => hlbp i hi
  obtain ⟨σ, hσ⟩ := hchoose V D I J hS L hBL
  obtain ⟨E, hE⟩ := hears V D I J hS L lb σ hBL hLC hσ
  exact ⟨⟨L, lb, σ, E⟩, hBL, hLC, hσ, hE⟩

/-- `thm:pair-preparation` (lines 5465-5470), proved in Section 8.5 (lines 5861-5868): if `D` has no
good path, the standing assumptions hold, the construction of Section 8.1 exists (step 2), and
`lem:prep-conn` gives the two cases, treated by `lem:prep-open-system` and `lem:prep-closed`. -/
theorem thm_pair_preparation (h2 : Paper.Statements.thm_pair_preparation.step_2)
    (hconn : Paper.Statements.lem_prep_conn) (hopen : Paper.Statements.lem_prep_open_system)
    (hclosed : Paper.Statements.lem_prep_closed) : Paper.Statements.thm_pair_preparation := by
  intro V _ D n g w ℓ J hn hg hw hℓ hJ P A hP hAP hlink hNp
  by_cases hgood : HasGoodWLPath D w ℓ
  · exact Or.inl hgood
  right
  let I : PrepInput V := ⟨P, A, n, g, w, ℓ⟩
  have hS : IsPrepStanding D I J := ⟨hn, hg, hw, hℓ, hJ, hP, hAP, hlink, hNp, hgood⟩
  obtain ⟨d, hd⟩ := h2 V D I J hS
  rcases hconn V D I J d hS hd with hq | ⟨S, hSi, hSc⟩
  · obtain ⟨N, hN, -, C, hC⟩ := hopen V D I J d hS hd hq
    exact ⟨N, hN, C, hC⟩
  · obtain ⟨N, hN, -, C, hC⟩ := hclosed V D I J d hS hd S hSi hSc
    exact ⟨N, hN, C, hC⟩

/-- The remark after `thm:pair-preparation` (lines 5472-5473): the proof of the theorem, with the two
lemmas in the forms that record the carriers (`lem_prep_open_system.carriers`, `lem_prep_closed.carriers`).
-/
theorem sec_prep.carriers_remark (h2 : Paper.Statements.thm_pair_preparation.step_2)
    (hconn : Paper.Statements.lem_prep_conn) (hopen : Paper.Statements.lem_prep_open_system.carriers)
    (hclosed : Paper.Statements.lem_prep_closed.carriers) : Paper.Statements.sec_prep.carriers_remark := by
  intro V _ D n g w ℓ J hn hg hw hℓ hJ P A hP hAP hlink hNp
  by_cases hgood : HasGoodWLPath D w ℓ
  · exact Or.inl hgood
  right
  let I : PrepInput V := ⟨P, A, n, g, w, ℓ⟩
  have hS : IsPrepStanding D I J := ⟨hn, hg, hw, hℓ, hJ, hP, hAP, hlink, hNp, hgood⟩
  obtain ⟨d, hd⟩ := h2 V D I J hS
  rcases hconn V D I J d hS hd with hq | ⟨S, hSi, hSc⟩
  · obtain ⟨N, hN, hcar, C, hC⟩ := hopen V D I J d hS hd hq
    exact ⟨N, hN, ⟨C, hC⟩, Or.inl hcar⟩
  · obtain ⟨N, hN, hcar, C, hC⟩ := hclosed V D I J d hS hd S hSi hSc
    exact ⟨N, hN, ⟨C, hC⟩, Or.inr hcar⟩

/-! ### Connected or independent -/

/-- `prop:mader` (lines 5616-5619), from [Diestel17, Theorem 1.4.3] with `k = q`: a graph with average
degree `d(G) = 2|E|/|V| ≥ 4q` has a `(q+1)`-connected subgraph, which is `q`-connected. -/
theorem prop_mader (hD : Paper.Cited.Diestel17_thm_1_4_3) : Paper.Statements.prop_mader := by
  intro W _ _ G _ q hq hW hE
  have hpos : (0 : ℚ) < Fintype.card W := by exact_mod_cast hW
  have hdeg : (4 * q : ℚ) ≤ (∑ v, (G.degree v : ℚ)) / Fintype.card W := by
    rw [le_div_iff₀ hpos]
    have hs : (∑ v, (G.degree v : ℚ)) = 2 * G.edgeFinset.card := by
      have := G.sum_degrees_eq_twice_card_edges
      exact_mod_cast this
    rw [hs]
    exact_mod_cast hE
  obtain ⟨H, hH, -⟩ := hD W G q (by omega) hW hdeg
  exact ⟨H, by have := hH.1; omega, fun X hX hXc => hH.2 X hX (by omega)⟩

/-- `lem:prep-conn` (lines 5623-5634), assembled from its proof: if `Ξ` has no `q₀`-connected subgraph,
then every non-empty subgraph has a vertex of degree at most `4q₀ - 1` (step 1, Mader), greedy colouring
gives an independent set of at least `r/(4q₀) = 2N_I` vertices (step 2 and its parameter identity), and a
subset of exactly `2N_I` of them is independent. -/
theorem lem_prep_conn (h1 : Paper.Statements.lem_prep_conn.step_1)
    (h2 : Paper.Statements.lem_prep_conn.step_2) (h2p : Paper.Statements.lem_prep_conn.step_2_param) :
    Paper.Statements.lem_prep_conn := by
  intro V _ D I J d hS hd
  by_cases hq : ∃ H : (d.Xi I).Subgraph, IsQConnected H I.q0
  · exact Or.inl hq
  right
  have hdeg := fun H hH => (h1 V D I J d hS hd hq H hH).2
  obtain ⟨S, hSi, hSc⟩ := h2 V D I J d hS hd hdeg
  have heq := h2p I.n I.g I.w I.ℓ hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1
  have hle : 2 * I.NI ≤ S.card := by
    have : (2 * (I.NI : ℝ)) ≤ S.card := by
      have := heq ▸ hSc
      exact this
    exact_mod_cast this
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hle
  exact ⟨T, fun a ha b hb => hSi a (hT ha) b (hT hb), hTc⟩

/-! ### Segments, light blocks and ears (Section 8.1) -/

/-- Lines 5560-5561: `A ∩ V(X_{i,K₁+1})` and `A ∩ V(X_{i,0})` are disjoint subsets of the linked set `A`
of size `2F` (the blocks of a segment are disjoint, and each contains exactly `2F` vertices of `A`), so
there is a linkage of order `2F` between them. -/
theorem sec_prep_ears.initial_linkage (hdis : Paper.Statements.sec_prep_ears.segments_disjoint)
    (hA : Paper.Statements.sec_prep_ears.segments_ends_in_A) :
    Paper.Statements.sec_prep_ears.initial_linkage := by
  intro V _ D I J hS i hi
  have hlink : IsLinkedSet D I.A := hS.2.2.2.2.2.2.2.1
  have hb1 := (hA V D I J hS i hi).2 (I.K1 + 1) le_rfl
  have hb0 := (hA V D I J hS i hi).2 0 (by omega)
  have hd := (hdis V D I J hS).2 i hi (I.K1 + 1) le_rfl 0 (by omega) (by omega)
  obtain ⟨R, hR, hRc⟩ := hlink _ Finset.inter_subset_left _ Finset.inter_subset_left
    (Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hd))
    (by rw [hb1.2.2, hb0.2.2])
  exact ⟨R, hR, by rw [hRc, hb1.2.2]⟩

/-- Lines 5568-5569: the other segments and the inner blocks of `W_i` are pairwise disjoint paths, so
`𝓠*_i` is a linkage, and it is anchored by (H2), as its paths start and end in `A`. -/
theorem sec_prep_ears.Qstar (hsb : Paper.Statements.sec_prep_ears.segments_blocks)
    (hdis : Paper.Statements.sec_prep_ears.segments_disjoint)
    (hA : Paper.Statements.sec_prep_ears.segments_ends_in_A) (hH2 : Paper.Statements.item_H2) :
    Paper.Statements.sec_prep_ears.Qstar := by
  intro V _ D I J hS i hi
  obtain ⟨-, hseg, -, hblk, -⟩ := hsb V D I J hS
  obtain ⟨hsd, hbd⟩ := hdis V D I J hS
  have hmem : ∀ Q ∈ I.Qstar i, (∃ i', i' < I.ng ∧ i' ≠ i ∧ Q = I.seg i') ∨
      (∃ j, 1 ≤ j ∧ j ≤ I.K1 ∧ Q = I.block i j) := by
    intro Q hQ
    unfold PrepInput.Qstar at hQ
    rcases Finset.mem_union.1 hQ with h | h
    · obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 h
      rw [Finset.mem_erase, Finset.mem_range] at hi'
      exact Or.inl ⟨i', hi'.2, hi'.1, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      rw [Finset.mem_Icc] at hj
      exact Or.inr ⟨j, hj.1, hj.2, rfl⟩
  have hL : IsLinkage D (I.Qstar i) := by
    refine ⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩
    · rcases hmem Q hQ with ⟨i', hi', -, rfl⟩ | ⟨j, -, hj, rfl⟩
      · exact (hseg i' hi').1
      · exact (hblk i hi j (by omega)).1
    · rcases hmem Q hQ with ⟨i', hi', hii', rfl⟩ | ⟨j, hj1, hj, rfl⟩ <;>
        rcases hmem Q' hQ' with ⟨i'', hi'', hii'', rfl⟩ | ⟨j', hj1', hj', rfl⟩
      · exact hsd i' hi' i'' hi'' (fun h => hne (h ▸ rfl))
      · have hsub : (I.block i j').toFinset ⊆ (I.seg i).toFinset := fun x hx =>
          List.mem_toFinset.2 ((hblk i hi j' (by omega)).2.subset (List.mem_toFinset.1 hx))
        exact Finset.disjoint_of_subset_right hsub (hsd i' hi' i hi hii')
      · have hsub : (I.block i j).toFinset ⊆ (I.seg i).toFinset := fun x hx =>
          List.mem_toFinset.2 ((hblk i hi j (by omega)).2.subset (List.mem_toFinset.1 hx))
        exact Finset.disjoint_of_subset_left hsub (hsd i hi i'' hi'' (Ne.symm hii''))
      · exact hbd i hi j (by omega) j' (by omega) (fun h => hne (h ▸ rfl))
  refine ⟨hL, (hH2 V D I.A (Paper.Lib.AnchorPrep1.standing_A_subset hS) hS.2.2.2.2.2.2.2.1 _ hL ?_ ?_).1⟩
  · intro x hx
    obtain ⟨Q, hQ, hQx⟩ := Paper.Lib.mem_starts.1 hx
    rcases hmem Q hQ with ⟨i', hi', -, rfl⟩ | ⟨j, -, hj, rfl⟩
    · obtain ⟨a, ha, hsa⟩ := (hA V D I J hS i' hi').1.1
      rwa [Paper.Lib.StartsAt.unique hQx hsa]
    · obtain ⟨a, ha, hsa⟩ := ((hA V D I J hS i hi).2 j (by omega)).1
      rwa [Paper.Lib.StartsAt.unique hQx hsa]
  · intro x hx
    obtain ⟨Q, hQ, hQx⟩ := Paper.Lib.mem_ends.1 hx
    rcases hmem Q hQ with ⟨i', hi', -, rfl⟩ | ⟨j, -, hj, rfl⟩
    · obtain ⟨a, ha, hsa⟩ := (hA V D I J hS i' hi').1.2
      rwa [Paper.Lib.EndsAt.unique hQx hsa]
    · obtain ⟨a, ha, hsa⟩ := ((hA V D I J hS i hi).2 j (by omega)).2.1
      rwa [Paper.Lib.EndsAt.unique hQx hsa]

/-- Line 5570: rerouting the linkage of order `2F` of line 5561 against `𝓠*_i` (`lem:reroute-exists`) gives
a `𝓠*_i`-minimal linkage of order `2F` with the same starts and ends, which are the whole sets
`A ∩ V(X_{i,K₁+1})` and `A ∩ V(X_{i,0})` by `obs:full-linkage`. Tacit use of a Section 3.1 claim
(hypothesis): `sec_prelim_digraphs.path_subgraph` (the subgraph `D(𝓠*_i)` formed by the paths of the
linkage `𝓠*_i`, and the one formed by the linkage of line 5561, are subgraphs of `D`, as
`lem:reroute-exists` requires). -/
theorem sec_prep_ears.back_linkage (hinit : Paper.Statements.sec_prep_ears.initial_linkage)
    (hre : Paper.Statements.lem_reroute_exists) (hfull : Paper.Statements.obs_full_linkage)
    (hQ : Paper.Statements.sec_prep_ears.Qstar) (hA : Paper.Statements.sec_prep_ears.segments_ends_in_A)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.sec_prep_ears.back_linkage := by
  intro V _ D I J hS i hi
  obtain ⟨R, hR, hRc⟩ := hinit V D I J hS i hi
  have hQL := (hQ V D I J hS i hi).1
  obtain ⟨⟨R', hR'l, ⟨hc, hst, hen⟩, hmin⟩, -⟩ :=
    hre V D (linkGraph (I.Qstar i)) R (Paper.Lib.IsLinkage.linkGraph_isSubgraph hps hQL) hR.1
  have hb1 := ((hA V D I J hS i hi).2 (I.K1 + 1) le_rfl).2.2
  have hb0 := ((hA V D I J hS i hi).2 0 (by omega)).2.2
  obtain ⟨hs, he⟩ := hfull V D _ _ (2 * I.F) R hb1 hb0 hR hRc
  have hsub : (linkUnion R (linkGraph (I.Qstar i))).IsSubgraph D :=
    Paper.Lib.union_isSubgraph (Paper.Lib.IsLinkage.linkGraph_isSubgraph hps hR.1)
      (Paper.Lib.IsLinkage.linkGraph_isSubgraph hps hQL)
  exact ⟨R', Paper.Lib.IsLinkage.mono hsub hR'l, by rw [hc, hRc], by rw [hst, hs], by rw [hen, he], hmin⟩

/-- Lines 5572-5573: the hypotheses of `lem:dense-anchored` with `𝓠* = 𝓠*_i`, `𝓡 = 𝓛_i`, `δ = δ₁`, `c = 2F`:
`𝓠*_i` is anchored, `𝓛_i` is a `𝓠*_i`-minimal linkage of order `2F` with starts and ends in `A`, `1/δ₁ = 2r`
(`lem:prep-size`), and `2F ≥ F = n_*(4w,δ₁)` (`eq:prep-thresholds`). -/
theorem sec_prep_ears.dense_hypotheses (hQ : Paper.Statements.sec_prep_ears.Qstar)
    (hPS : Paper.Statements.lem_prep_size) (hth : Paper.Statements.eq_prep_thresholds) :
    Paper.Statements.sec_prep_ears.dense_hypotheses := by
  have h1 : Paper.Statements.lem_prep_size.step_1 := (by intro n g w ℓ hn hg hw hℓ; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -⟩ := hPS.1 n g w ℓ hn hg hw hℓ; exact ⟨a1, a2, a5, a7, a8, a9, a10, a11, a3, a4, a6, a12, a13, a14, a15, a16, a17⟩)
  intro V _ D I J hS i hi L hL
  obtain ⟨hn, hg, hw, hℓ, -⟩ := id hS
  obtain ⟨hLl, hLc, hst, hen, hmin⟩ := hL
  obtain ⟨-, -, -, -, -, -, -, -, hδ1, hinv1, -⟩ := h1 I.n I.g I.w I.ℓ hn hg hw hℓ
  obtain ⟨-, hF, -, -⟩ := hth I.n I.g I.w I.ℓ hn hg hw hℓ
  refine ⟨(hQ V D I J hS i hi).2, hLl, hmin, hLc, by rw [hst]; exact Finset.inter_subset_left,
    by rw [hen]; exact Finset.inter_subset_left, hδ1, hinv1, ?_⟩
  change densNStar (4 * I.w) (I.ℓ + 4) (prepDelta1 I.n I.g I.w I.ℓ) ≤ _
  rw [← hF]
  push_cast
  have : (0 : ℝ) ≤ prepF I.n I.g I.w I.ℓ := by positivity
  change (prepF I.n I.g I.w I.ℓ : ℝ) ≤ 2 * (prepF I.n I.g I.w I.ℓ : ℝ)
  linarith

/-- Line 5574: by `lem:dense-anchored` (whose hypotheses hold, `sec_prep_ears.dense_hypotheses`), since `D`
has no good path, fewer than `γ₁·2F = K₁` paths of `𝓠*_i` meet at least `δ₁·2F = F/r` paths of `𝓛_i`. -/
theorem sec_prep_ears.few_heavy (hdh : Paper.Statements.sec_prep_ears.dense_hypotheses)
    (hdense : Paper.Statements.lem_dense_anchored) (hpar : Paper.Statements.sec_prep_ears.few_heavy_params) :
    Paper.Statements.sec_prep_ears.few_heavy := by
  intro V _ D I J hS i hi L hL
  obtain ⟨hQa, hLl, hmin, hLc, hst, hen, hδ, hinv, hn⟩ := hdh V D I J hS i hi L hL
  obtain ⟨hn2, hg, hw, hℓ, -, -, -, hlink, -, hgood⟩ := id hS
  obtain ⟨hγ, hd⟩ := hpar I.n I.g I.w I.ℓ hn2 hg hw hℓ
  have hrpos : (0 : ℝ) < I.r := by
    have := hδ.1
    change (0 : ℝ) < 1 / (2 * (prepR I.n I.g I.w I.ℓ : ℝ)) at this
    have h2 : (0 : ℝ) < 2 * (prepR I.n I.g I.w I.ℓ : ℝ) := by
      by_contra hc
      have hc := not_lt.1 hc
      have : 1 / (2 * (prepR I.n I.g I.w I.ℓ : ℝ)) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hc
      linarith
    change (0 : ℝ) < (prepR I.n I.g I.w I.ℓ : ℝ)
    linarith
  by_contra hcon
  have hcon := not_lt.1 hcon
  apply hgood
  refine hdense V D I.A (Paper.Lib.AnchorPrep1.standing_A_subset hS) hlink I.w I.ℓ I.delta1 hw hℓ hδ (I.Qstar i) L (2 * I.F) hQa hLl hmin hLc hn hst hen ?_
  have hfilt : (I.Qstar i).filter (fun Q => I.delta1 * ((2 * I.F : ℕ) : ℝ) ≤ meetCount Q L) =
      (I.Qstar i).filter (fun Q => I.F ≤ I.r * meetCount Q L) := by
    refine Finset.filter_congr (fun Q _ => ?_)
    change prepDelta1 I.n I.g I.w I.ℓ * ((2 * prepF I.n I.g I.w I.ℓ : ℕ) : ℝ) ≤ _ ↔ _
    have hr' : (0 : ℝ) < (prepR I.n I.g I.w I.ℓ : ℝ) := hrpos
    rw [hd, div_le_iff₀ hr']
    change _ ↔ prepF I.n I.g I.w I.ℓ ≤ prepR I.n I.g I.w I.ℓ * meetCount Q L
    rw [mul_comm]
    exact_mod_cast Iff.rfl
  rw [hfilt]
  change densGamma (4 * I.w) (I.ℓ + 4) (prepDelta1 I.n I.g I.w I.ℓ) *
    ((2 * prepF I.n I.g I.w I.ℓ : ℕ) : ℝ) ≤ _
  rw [hγ]
  exact_mod_cast hcon

/-- Line 5575: fewer than `K₁` paths of `𝓠*_i` are heavy (`sec_prep_ears.few_heavy`), and the `K₁` inner
blocks are distinct members of `𝓠*_i` (heavy blocks are non-empty, and the blocks are pairwise disjoint), so
one of them meets fewer than `F/r` paths of `𝓛_i`. -/
theorem sec_prep_ears.light_block (hfew : Paper.Statements.sec_prep_ears.few_heavy)
    (hdis : Paper.Statements.sec_prep_ears.segments_disjoint) :
    Paper.Statements.sec_prep_ears.light_block := by
  intro V _ D I J hS i hi L hL
  have hfh := hfew V D I J hS i hi L hL
  have hF := Paper.Lib.AnchorPrep1.F_pos_of_K1_pos (I := I) (by omega)
  by_contra hcon
  have hall : ∀ j, 1 ≤ j → j ≤ I.K1 → I.F ≤ I.r * meetCount (I.block i j) L := by
    intro j hj1 hj2
    by_contra h
    exact hcon ⟨j, hj1, hj2, not_le.1 h⟩
  have hsub : (Finset.Icc 1 I.K1).image (I.block i) ⊆
      (I.Qstar i).filter (fun Q => I.F ≤ I.r * meetCount Q L) := by
    intro Q hQ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hQ
    rw [Finset.mem_Icc] at hj
    refine Finset.mem_filter.2 ⟨?_, hall j hj.1 hj.2⟩
    unfold PrepInput.Qstar
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 hj, rfl⟩)
  have hinj : Set.InjOn (I.block i) (Finset.Icc 1 I.K1 : Set ℕ) := by
    intro j hj j' hj' heq
    by_contra hne
    rw [Finset.coe_Icc, Set.mem_Icc] at hj hj'
    have hd := (hdis V D I J hS).2 i hi j (by omega) j' (by omega) hne
    rw [heq, Finset.disjoint_self_iff_empty, List.toFinset_eq_empty_iff] at hd
    exact Paper.Lib.AnchorPrep1.ne_nil_of_heavy hF (hall j' hj'.1 hj'.2) hd
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at this
  omega

/-- Line 5576: the map `i' ↦ W_{i'}` is injective on `Bad_i` (bad segments are non-empty, and segments are
pairwise disjoint) into the heavy paths of `𝓠*_i`, of which there are fewer than `K₁`. -/
theorem sec_prep_ears.bad_small (hfew : Paper.Statements.sec_prep_ears.few_heavy)
    (hdis : Paper.Statements.sec_prep_ears.segments_disjoint) :
    Paper.Statements.sec_prep_ears.bad_small := by
  intro V _ D I J hS i hi L hL
  have hfh := hfew V D I J hS i hi L hL
  have hF := Paper.Lib.AnchorPrep1.F_pos_of_K1_pos (I := I) (by omega)
  have hmemb : ∀ i' ∈ I.badSet i L, i' < I.ng ∧ i' ≠ i ∧ I.F ≤ I.r * meetCount (I.seg i') L := by
    intro i' hi'
    unfold PrepInput.badSet at hi'
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hi'
    exact ⟨hi'.1.2, hi'.1.1, hi'.2⟩
  have hsub : (I.badSet i L).image I.seg ⊆ (I.Qstar i).filter (fun Q => I.F ≤ I.r * meetCount Q L) := by
    intro Q hQ
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨h1, h2, h3⟩ := hmemb i' hi'
    refine Finset.mem_filter.2 ⟨?_, h3⟩
    unfold PrepInput.Qstar
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i', by
      rw [Finset.mem_erase, Finset.mem_range]; exact ⟨h2, h1⟩, rfl⟩)
  have hinj : Set.InjOn I.seg (I.badSet i L : Set ℕ) := by
    intro j hj j' hj' heq
    by_contra hne
    obtain ⟨h1, -, -⟩ := hmemb j hj
    obtain ⟨h1', -, h3'⟩ := hmemb j' hj'
    have hd := (hdis V D I J hS).1 j h1 j' h1' hne
    rw [heq, Finset.disjoint_self_iff_empty, List.toFinset_eq_empty_iff] at hd
    exact Paper.Lib.AnchorPrep1.ne_nil_of_heavy hF h3' hd
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at this
  omega

/-- Lines 5590-5592: the paths of `𝓛_i` that meet `X_i` or another chosen segment: `X_i` and each of the
`r - 1` other chosen segments meet fewer than `F/r` paths of `𝓛_i` (light block; no chosen index is bad for
another), so fewer than `r · F/r = F` paths are discarded, and more than `F` of the `2F` remain.
Hypothesis `lem_prep_size` (the standing assumption of line 5549: "by `lem:prep-size`, all rows of
`tab:prep-params` are well defined"): the proof uses its fact `r > 0` (to multiply the bounds `< F/r` by
`r`). -/
theorem sec_prep_ears.discard (hPS : Paper.Statements.lem_prep_size) :
    Paper.Statements.sec_prep_ears.discard := by
  have h1 : Paper.Statements.lem_prep_size.step_1 := (by intro n g w ℓ hn hg hw hℓ; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -⟩ := hPS.1 n g w ℓ hn hg hw hℓ; exact ⟨a1, a2, a5, a7, a8, a9, a10, a11, a3, a4, a6, a12, a13, a14, a15, a16, a17⟩)
  intro V _ D I J hS L lb σ hBL hLC hσ t ht
  have hr : 0 < I.r := (h1 I.n I.g I.w I.ℓ hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1).2.2.2.2.2.2.2.1
  obtain ⟨hσlt, hσb⟩ := hσ
  set Lt := L (σ t)
  set X := I.block (σ t) (lb (σ t))
  have hLt : Lt.card = 2 * I.F := (hBL (σ t) (hσlt t ht)).2.1
  have hX : I.r * meetCount X Lt < I.F := (hLC (σ t) (hσlt t ht)).2.2
  have hseg : ∀ s ∈ (Finset.range I.r).erase t, I.r * meetCount (I.seg (σ s)) Lt < I.F := by
    intro s hs
    rw [Finset.mem_erase, Finset.mem_range] at hs
    obtain ⟨hne, hb⟩ := hσb t ht s hs.2 (Ne.symm hs.1)
    by_contra hc
    apply hb
    unfold PrepInput.badSet
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    exact ⟨⟨Ne.symm hne, hσlt s hs.2⟩, not_lt.1 hc⟩
  set Dis := Lt.filter (fun Q => ¬ (Disjoint Q.toFinset X.toFinset ∧
    ∀ s < I.r, s ≠ t → Disjoint Q.toFinset (I.seg (σ s)).toFinset))
  have hDsub : Dis ⊆ Lt.filter (fun Q => ¬ Disjoint Q.toFinset X.toFinset) ∪
      ((Finset.range I.r).erase t).biUnion
        (fun s => Lt.filter (fun Q => ¬ Disjoint Q.toFinset (I.seg (σ s)).toFinset)) := by
    intro Q hQ
    rw [Finset.mem_filter] at hQ
    rw [Finset.mem_union, Finset.mem_biUnion]
    by_cases hQX : Disjoint Q.toFinset X.toFinset
    · right
      have : ¬ ∀ s < I.r, s ≠ t → Disjoint Q.toFinset (I.seg (σ s)).toFinset := fun h => hQ.2 ⟨hQX, h⟩
      push Not at this
      obtain ⟨s, hs, hst, hd⟩ := this
      exact ⟨s, by rw [Finset.mem_erase, Finset.mem_range]; exact ⟨hst, hs⟩,
        Finset.mem_filter.2 ⟨hQ.1, hd⟩⟩
    · left; exact Finset.mem_filter.2 ⟨hQ.1, hQX⟩
  have hcard : Dis.card ≤ meetCount X Lt + ∑ s ∈ (Finset.range I.r).erase t, meetCount (I.seg (σ s)) Lt := by
    refine (Finset.card_le_card hDsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Paper.Lib.AnchorPrep1.meetCount_eq_card_filter]
    refine Nat.add_le_add_left (Finset.card_biUnion_le.trans (le_of_eq ?_)) _
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Paper.Lib.AnchorPrep1.meetCount_eq_card_filter]
  -- `r · |Dis| ≤ r (F - 1)`
  have hsum : I.r * (meetCount X Lt + ∑ s ∈ (Finset.range I.r).erase t, meetCount (I.seg (σ s)) Lt) ≤
      I.r * (I.F - 1) := by
    rw [mul_add, Finset.mul_sum]
    have h1' : I.r * meetCount X Lt ≤ I.F - 1 := by omega
    have h2' : ∑ s ∈ (Finset.range I.r).erase t, I.r * meetCount (I.seg (σ s)) Lt ≤
        ∑ s ∈ (Finset.range I.r).erase t, (I.F - 1) :=
      Finset.sum_le_sum fun s hs => by have := hseg s hs; omega
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.2 ht), Finset.card_range,
      smul_eq_mul] at h2'
    calc I.r * meetCount X Lt + ∑ s ∈ (Finset.range I.r).erase t, I.r * meetCount (I.seg (σ s)) Lt
        ≤ (I.F - 1) + (I.r - 1) * (I.F - 1) := Nat.add_le_add h1' h2'
      _ = I.r * (I.F - 1) := by
        obtain ⟨k, hk⟩ : ∃ k, I.r = k + 1 := ⟨I.r - 1, by omega⟩
        rw [hk]; simp; ring
  have hDF : Dis.card < I.F := by
    have := Nat.le_of_mul_le_mul_left (hsum) hr
    omega
  refine ⟨hDF, ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := Lt)
    (fun Q => Disjoint Q.toFinset X.toFinset ∧ ∀ s < I.r, s ≠ t → Disjoint Q.toFinset (I.seg (σ s)).toFinset)
  have hrem : I.remaining L lb σ t = Lt.filter (fun Q => Disjoint Q.toFinset X.toFinset ∧
      ∀ s < I.r, s ≠ t → Disjoint Q.toFinset (I.seg (σ s)).toFinset) := rfl
  rw [hrem]
  have hD' : (Lt.filter (fun Q => ¬ (Disjoint Q.toFinset X.toFinset ∧
      ∀ s < I.r, s ≠ t → Disjoint Q.toFinset (I.seg (σ s)).toFinset))).card = Dis.card := rfl
  omega

/-- Line 5593: a remaining path is a path of `𝓛_i`, which starts in `A ∩ V(X_{i,K₁+1})` and ends in
`A ∩ V(X_{i,0})`; these blocks lie in `W_i^+` and `W_i^-` (`par_prep_select.W_pm`). -/
theorem sec_prep_ears.remaining_ends (hW : Paper.Statements.par_prep_select.W_pm) :
    Paper.Statements.sec_prep_ears.remaining_ends := by
  intro V _ D I J hS L lb σ hBL hLC hσ t ht Q hQ
  have hQL : Q ∈ L (σ t) := (Finset.mem_filter.1 hQ).1
  obtain ⟨hLl, -, hst, hen, -⟩ := hBL (σ t) (hσ.1 t ht)
  obtain ⟨-, h0, h1⟩ := hW V D I J hS L lb σ hBL hLC hσ t ht
  have hne := Paper.Lib.IsLinkage.ne_nil hLl hQL
  obtain ⟨x, hx⟩ := Paper.Lib.exists_startsAt hne
  obtain ⟨y, hy⟩ := Paper.Lib.exists_endsAt hne
  have hxs : x ∈ starts (L (σ t)) := Paper.Lib.mem_starts_of_startsAt hQL hx
  have hye : y ∈ ends (L (σ t)) := Paper.Lib.mem_ends_of_endsAt hQL hy
  rw [hst, Finset.mem_inter, List.mem_toFinset] at hxs
  rw [hen, Finset.mem_inter, List.mem_toFinset] at hye
  exact ⟨⟨x, hxs.2, hx⟩, ⟨y, hye.2, hy⟩, ⟨x, h1.subset hxs.2, hx⟩, ⟨y, h0.subset hye.2, hy⟩⟩

/-- Line 5581: `obs:greedy` with `d = 2K₁ - 2` (every non-empty subgraph of `Θ` has a vertex of degree at
most `2K₁ - 2`) gives an independent set of size at least `n_g/(2K₁-1)`, and `n_g/(2K₁-1) = 8rK₁/(2K₁-1) > 4r`
as `r, K₁ > 0` (`lem:prep-size`). -/
theorem par_prep_select.theta_independent (hdeg : Paper.Statements.par_prep_select.theta_degenerate)
    (hgr : Paper.Statements.obs_greedy) (hPS : Paper.Statements.lem_prep_size) :
    Paper.Statements.par_prep_select.theta_independent := by
  have h1 : Paper.Statements.lem_prep_size.step_1 := (by intro n g w ℓ hn hg hw hℓ; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -⟩ := hPS.1 n g w ℓ hn hg hw hℓ; exact ⟨a1, a2, a5, a7, a8, a9, a10, a11, a3, a4, a6, a12, a13, a14, a15, a16, a17⟩)
  intro V _ D I J hS L hBL
  obtain ⟨-, -, -, -, -, -, -, hr, -, -, -, -, -, hK, -⟩ := h1 I.n I.g I.w I.ℓ hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1
  change 0 < I.r at hr
  change 0 < I.K1 at hK
  obtain ⟨-, T, hT, hTc⟩ := hgr (Fin I.ng) (I.Theta L) (2 * I.K1 - 2) (hdeg V D I J hS L hBL)
  have hcast : ((2 * I.K1 - 2 : ℕ) : ℝ) + 1 = 2 * (I.K1 : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [Fintype.card_fin, hcast] at hTc
  refine ⟨T, fun a ha b hb hab => ?_, hTc, ?_⟩
  · by_cases h : a = b
    · subst h; exact (I.Theta L).irrefl hab
    · exact hT ha hb h hab
  · have hK' : (1 : ℝ) ≤ I.K1 := by exact_mod_cast hK
    have hr' : (0 : ℝ) < I.r := by exact_mod_cast hr
    have hden : (0 : ℝ) < 2 * (I.K1 : ℝ) - 1 := by linarith
    rw [lt_div_iff₀ hden]
    have : (I.ng : ℝ) = 8 * I.r * I.K1 := by
      change ((prepNg I.n I.g I.w I.ℓ : ℕ) : ℝ) = _
      unfold prepNg; push_cast; rfl
    rw [this]
    nlinarith

/-- Line 5582: `r` indices of the independent set of `Θ` (which has more than `4r` elements) are pairwise
non-adjacent, so none of them is bad for another. -/
theorem par_prep_select.choose (hind : Paper.Statements.par_prep_select.theta_independent) :
    Paper.Statements.par_prep_select.choose := by
  intro V _ D I J hS L hBL
  classical
  obtain ⟨S, hSi, hS1, hS2⟩ := hind V D I J hS L hBL
  have hrS : I.r ≤ S.card := by
    have : (I.r : ℝ) ≤ S.card := by
      have h0 : (0 : ℝ) ≤ I.r := by positivity
      linarith
    exact_mod_cast this
  obtain ⟨S', hS', hS'c⟩ := Finset.exists_subset_card_eq hrS
  let e := S'.orderEmbOfFin hS'c
  refine ⟨fun t => if h : t < I.r then (e ⟨t, h⟩ : Fin I.ng).val else 0, ?_, ?_⟩
  · intro t ht
    simp only [ht, dite_true]
    exact (e ⟨t, ht⟩).isLt
  · intro s hs t ht hst
    simp only [hs, ht, dite_true]
    have hne : e ⟨s, hs⟩ ≠ e ⟨t, ht⟩ := fun h => hst (by simpa using e.injective h)
    refine ⟨fun h => hne (Fin.ext h), fun hb => ?_⟩
    have ha : e ⟨s, hs⟩ ∈ S := hS' (S'.orderEmbOfFin_mem hS'c _)
    have hb' : e ⟨t, ht⟩ ∈ S := hS' (S'.orderEmbOfFin_mem hS'c _)
    apply hSi _ ha _ hb'
    rw [PrepInput.Theta, SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl hb⟩

/-- Line 5594: the remaining paths (more than `F`, `sec_prep_ears.discard`) form a `V(W_i^+)`-`V(W_i^-)`-
linkage (`sec_prep_ears.remaining_ends`; `W_i^+` and `W_i^-` are disjoint by `par_prep_select.W_pm`), so their
trims are more than `F` distinct paths (`sec_prelim_digraphs.trim_linkage`), and we fix `F` of them. Tacit
use: `sec_prep_ears.segments_blocks` (the segment `W_i = W_i^- X_i W_i^+` is a path, so it has no repeated
vertex and `W_i^+`, `W_i^-` are disjoint). -/
theorem sec_prep_ears.ears_def (hdisc : Paper.Statements.sec_prep_ears.discard)
    (hrem : Paper.Statements.sec_prep_ears.remaining_ends) (hW : Paper.Statements.par_prep_select.W_pm)
    (htl : Paper.Statements.sec_prelim_digraphs.trim_linkage)
    (hsb : Paper.Statements.sec_prep_ears.segments_blocks) :
    Paper.Statements.sec_prep_ears.ears_def := by
  intro V _ D I J hS L lb σ hBL hLC hσ
  classical
  have key : ∀ t, ∃ E : Finset (List V), t < I.r → E.card = I.F ∧ ∀ e ∈ E, ∃ Q ∈ I.remaining L lb σ t,
      e = trim Q (I.Wplus (σ t) (lb (σ t))).toFinset (I.Wminus (σ t) (lb (σ t))).toFinset := by
    intro t
    by_cases ht : t < I.r
    · set Sp := (I.Wplus (σ t) (lb (σ t))).toFinset
      set Tm := (I.Wminus (σ t) (lb (σ t))).toFinset
      have hseg := (hW V D I J hS L lb σ hBL hLC hσ t ht).1
      have hnd := Paper.Lib.AnchorPrep1.seg_nodup hsb hS (hσ.1 t ht)
      rw [hseg] at hnd
      have hST : Disjoint Sp Tm := (Paper.Lib.AnchorPrep1.disjoint_of_nodup_append3 hnd).symm
      have hRl : IsLinkage D (I.remaining L lb σ t) :=
        Paper.Lib.IsLinkage.subset (hBL (σ t) (hσ.1 t ht)).1 (Finset.filter_subset _ _)
      have hXY : IsXYLinkage D Sp Tm (I.remaining L lb σ t) := by
        refine ⟨hRl, fun Q hQ => ?_⟩
        obtain ⟨-, -, ⟨x, hx, hxs⟩, ⟨y, hy, hye⟩⟩ := hrem V D I J hS L lb σ hBL hLC hσ t ht Q hQ
        exact ⟨⟨x, List.mem_toFinset.2 hx, hxs⟩, ⟨y, List.mem_toFinset.2 hy, hye⟩⟩
      obtain ⟨-, hc, -⟩ := htl V D Sp Tm _ hST hXY
      have hF : I.F ≤ (linkTrim (I.remaining L lb σ t) Sp Tm).card := by
        rw [hc]; exact le_of_lt (hdisc V D I J hS L lb σ hBL hLC hσ t ht).2
      obtain ⟨E, hE, hEc⟩ := Finset.exists_subset_card_eq hF
      refine ⟨E, fun _ => ⟨hEc, fun e he => ?_⟩⟩
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 (hE he)
      exact ⟨Q, hQ, rfl⟩
    · exact ⟨∅, fun h => absurd h ht⟩
  choose E hE using key
  exact ⟨E, fun t ht => hE t ht⟩

/-- Line 5595: the ears of a chosen segment are trims of distinct remaining paths, which form a
`V(W^+)`-`V(W^-)`-linkage; the trims of the paths of such a linkage form a linkage
(`sec_prelim_digraphs.trim_linkage`). Tacit use: `sec_prep_ears.segments_blocks` (the segment is a path, so
`W^+` and `W^-` are disjoint). -/
theorem sec_prep_ears.ears_disjoint (htl : Paper.Statements.sec_prelim_digraphs.trim_linkage)
    (hrem : Paper.Statements.sec_prep_ears.remaining_ends) (hW : Paper.Statements.par_prep_select.W_pm)
    (hsb : Paper.Statements.sec_prep_ears.segments_blocks) :
    Paper.Statements.sec_prep_ears.ears_disjoint := by
  intro V _ D I J d hS hd t ht
  obtain ⟨hBL, hLC, hσ, hE⟩ := hd
  set Sp := (I.Wplus (d.chosen t) (d.light (d.chosen t))).toFinset
  set Tm := (I.Wminus (d.chosen t) (d.light (d.chosen t))).toFinset
  have hseg := (hW V D I J hS _ _ _ hBL hLC hσ t ht).1
  have hnd := Paper.Lib.AnchorPrep1.seg_nodup hsb hS (hσ.1 t ht)
  rw [hseg] at hnd
  have hST : Disjoint Sp Tm := (Paper.Lib.AnchorPrep1.disjoint_of_nodup_append3 hnd).symm
  have hRl : IsLinkage D (I.remaining d.backLink d.light d.chosen t) :=
    Paper.Lib.IsLinkage.subset (hBL (d.chosen t) (hσ.1 t ht)).1 (Finset.filter_subset _ _)
  have hXY : IsXYLinkage D Sp Tm (I.remaining d.backLink d.light d.chosen t) := by
    refine ⟨hRl, fun Q hQ => ?_⟩
    obtain ⟨-, -, ⟨x, hx, hxs⟩, ⟨y, hy, hye⟩⟩ := hrem V D I J hS _ _ _ hBL hLC hσ t ht Q hQ
    exact ⟨⟨x, List.mem_toFinset.2 hx, hxs⟩, ⟨y, List.mem_toFinset.2 hy, hye⟩⟩
  obtain ⟨hTL, -, -⟩ := htl V D Sp Tm _ hST hXY
  refine Paper.Lib.IsLinkage.subset hTL.1 fun e he => ?_
  obtain ⟨Q, hQ, rfl⟩ := (hE t ht).2 e he
  exact Finset.mem_image.2 ⟨Q, hQ, rfl⟩

/-- Line 5596: the trim of a remaining path from `V(W^+)` to `V(W^-)` is defined (the path starts in `W^+`
and ends in `W^-`, `def_trim.starts_in`), and it meets `V(W^+)` only in its start and `V(W^-)` only in its
end (`sec_prelim_digraphs.trim_meets`). Tacit use: `sec_prep_ears.segments_blocks` (the segment is a path,
so `W^+` and `W^-` are disjoint, as `def:trim` requires). -/
theorem sec_prep_ears.ears_trim (htm : Paper.Statements.sec_prelim_digraphs.trim_meets)
    (hsi : Paper.Statements.def_trim.starts_in) (hrem : Paper.Statements.sec_prep_ears.remaining_ends)
    (hW : Paper.Statements.par_prep_select.W_pm) (hsb : Paper.Statements.sec_prep_ears.segments_blocks) :
    Paper.Statements.sec_prep_ears.ears_trim := by
  intro V _ D I J d hS hd t ht e he
  obtain ⟨hBL, hLC, hσ, hE⟩ := hd
  obtain ⟨Q, hQ, rfl⟩ := (hE t ht).2 e he
  have hseg := (hW V D I J hS _ _ _ hBL hLC hσ t ht).1
  have hnd := Paper.Lib.AnchorPrep1.seg_nodup hsb hS (hσ.1 t ht)
  rw [hseg] at hnd
  have hST := (Paper.Lib.AnchorPrep1.disjoint_of_nodup_append3 hnd).symm
  have hQp : IsPath D Q := (hBL (d.chosen t) (hσ.1 t ht)).1.1 Q (Finset.mem_filter.1 hQ).1
  obtain ⟨-, -, ⟨x, hx, hxs⟩, ⟨y, hy, hye⟩⟩ := hrem V D I J hS _ _ _ hBL hLC hσ t ht Q hQ
  have hTH := hsi V D Q _ _ hQp hST ⟨x, List.mem_toFinset.2 hx, hxs⟩
    ⟨y, Paper.Lib.EndsAt.mem hye, List.mem_toFinset.2 hy⟩
  obtain ⟨⟨a, -, ha, ha'⟩, ⟨b, -, hb, hb'⟩⟩ := htm V D Q _ _ hQp hTH
  refine ⟨fun v hv hvp => ?_, fun v hv hvm => ?_⟩
  · rw [ha' v hv (List.mem_toFinset.2 hvp)]; exact ha
  · rw [hb' v hv (List.mem_toFinset.2 hvm)]; exact hb

/-- Line 5597: the vertices of an ear are vertices of its remaining path (by the definition of the trim),
which misses `X_i` and the other chosen segments. -/
theorem sec_prep_ears.ears_miss : Paper.Statements.sec_prep_ears.ears_miss := by
  intro V _ D I J d hS hd t ht e he
  obtain ⟨-, -, -, hE⟩ := hd
  obtain ⟨Q, hQ, rfl⟩ := (hE t ht).2 e he
  obtain ⟨-, hX, hs⟩ := Finset.mem_filter.1 hQ
  have hsub : (trim Q (I.Wplus (d.chosen t) (d.light (d.chosen t))).toFinset
      (I.Wminus (d.chosen t) (d.light (d.chosen t))).toFinset).toFinset ⊆ Q.toFinset := fun v hv =>
    List.mem_toFinset.2 (Paper.Lib.AnchorPrep1.mem_of_mem_trim (List.mem_toFinset.1 hv))
  exact ⟨Finset.disjoint_of_subset_left hsub hX, fun s hs' hst => Finset.disjoint_of_subset_left hsub
    (hs s hs' hst)⟩

/-- `eq:prep-ear` (lines 5598-5601): an ear starts in `W^+` and ends in `W^-` (it is a trim from `V(W^+)` to
`V(W^-)`, `sec_prelim_digraphs.trim_meets`); it meets `W^+` only in its start and `W^-` only in its end
(`sec_prep_ears.ears_trim`) and misses `X_i` and the other chosen segments (`sec_prep_ears.ears_miss`); as
`W_i = W^- X_i W^+` (`par_prep_select.W_pm`), `V(e) ∩ 𝕎 = {st(e), en(e)}`. Tacit use:
`sec_prep_ears.segments_blocks` (the segment is a path, so its three parts are disjoint). -/
theorem eq_prep_ear (hW : Paper.Statements.par_prep_select.W_pm)
    (htr : Paper.Statements.sec_prep_ears.ears_trim) (hmiss : Paper.Statements.sec_prep_ears.ears_miss)
    (htm : Paper.Statements.sec_prelim_digraphs.trim_meets) (hsi : Paper.Statements.def_trim.starts_in)
    (hrem : Paper.Statements.sec_prep_ears.remaining_ends)
    (hsb : Paper.Statements.sec_prep_ears.segments_blocks) : Paper.Statements.eq_prep_ear := by
  intro V _ D I J d hS hd t ht e he
  have htr' := htr V D I J d hS hd t ht e he
  have hmiss' := hmiss V D I J d hS hd t ht e he
  obtain ⟨hBL, hLC, hσ, hE⟩ := hd
  obtain ⟨Q, hQ, hQe⟩ := (hE t ht).2 e he
  have hseg := (hW V D I J hS _ _ _ hBL hLC hσ t ht).1
  have hnd := Paper.Lib.AnchorPrep1.seg_nodup hsb hS (hσ.1 t ht)
  rw [hseg] at hnd
  have hST := (Paper.Lib.AnchorPrep1.disjoint_of_nodup_append3 hnd).symm
  have hQp : IsPath D Q := (hBL (d.chosen t) (hσ.1 t ht)).1.1 Q (Finset.mem_filter.1 hQ).1
  obtain ⟨-, -, ⟨x, hx, hxs⟩, ⟨y, hy, hye⟩⟩ := hrem V D I J hS _ _ _ hBL hLC hσ t ht Q hQ
  have hTH := hsi V D Q _ _ hQp hST ⟨x, List.mem_toFinset.2 hx, hxs⟩
    ⟨y, Paper.Lib.EndsAt.mem hye, List.mem_toFinset.2 hy⟩
  obtain ⟨⟨a, ha, has, -⟩, ⟨b, hb, hbe, -⟩⟩ := htm V D Q _ _ hQp hTH
  rw [← hQe] at has hbe
  rw [List.mem_toFinset] at ha hb
  refine ⟨a, b, has, hbe, ?_, ha, hb⟩
  ext v
  simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hve, hvW⟩
    unfold PrepData.WWall PrepData.WW at hvW
    obtain ⟨s, -, hvs⟩ := Finset.mem_biUnion.1 hvW
    rw [List.mem_toFinset] at hvs
    by_cases hst : s.val = t
    · unfold PrepData.cseg at hvs
      rw [hst, hseg] at hvs
      rcases List.mem_append.1 hvs with hvs | hvs
      · rcases List.mem_append.1 hvs with hvs | hvs
        · exact Or.inr (Paper.Lib.EndsAt.unique (htr'.2 v hve hvs) hbe)
        · exact absurd (List.mem_toFinset.2 hvs) (Finset.disjoint_left.1 hmiss'.1 (List.mem_toFinset.2 hve))
      · exact Or.inl (Paper.Lib.StartsAt.unique (htr'.1 v hve hvs) has)
    · exact absurd (List.mem_toFinset.2 hvs)
        (Finset.disjoint_left.1 (hmiss'.2 s.val s.isLt hst) (List.mem_toFinset.2 hve))
  · rintro (rfl | rfl)
    · refine ⟨Paper.Lib.StartsAt.mem has, ?_⟩
      unfold PrepData.WWall PrepData.WW
      refine Finset.mem_biUnion.2 ⟨⟨t, ht⟩, Finset.mem_univ _, ?_⟩
      unfold PrepData.cseg
      rw [List.mem_toFinset, hseg]
      exact List.mem_append_right _ ha
    · refine ⟨Paper.Lib.EndsAt.mem hbe, ?_⟩
      unfold PrepData.WWall PrepData.WW
      refine Finset.mem_biUnion.2 ⟨⟨t, ht⟩, Finset.mem_univ _, ?_⟩
      unfold PrepData.cseg
      rw [List.mem_toFinset, hseg]
      exact List.mem_append_left _ (List.mem_append_left _ hb)

/-- Line 5580: assign every edge of a subgraph of `Θ` to an end for which the other end is bad; every vertex
receives fewer than `K₁` edges (`sec_prep_ears.bad_small`), so there are at most `(K₁ - 1)|V(H)|` edges. -/
theorem par_prep_select.theta_sparse (hbad : Paper.Statements.sec_prep_ears.bad_small) :
    Paper.Statements.par_prep_select.theta_sparse := by
  intro V _ D I J hS L hBL H
  classical
  let Out : Fin I.ng → Finset (Sym2 (Fin I.ng)) := fun v =>
    (Finset.univ.filter (fun u : Fin I.ng => u.val ∈ I.badSet v.val (L v.val))).image (fun u => s(v, u))
  have hOut : ∀ v, (Out v).card ≤ I.K1 - 1 := by
    intro v
    have h1 : (Out v).card ≤
        (Finset.univ.filter (fun u : Fin I.ng => u.val ∈ I.badSet v.val (L v.val))).card :=
      Finset.card_image_le
    have h2 : (Finset.univ.filter (fun u : Fin I.ng => u.val ∈ I.badSet v.val (L v.val))).card ≤
        (I.badSet v.val (L v.val)).card := by
      apply Finset.card_le_card_of_injOn Fin.val
      · intro u hu
        exact (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2
      · intro a _ b _ h; exact Fin.ext h
    have h3 := hbad V D I J hS v.val v.isLt (L v.val) (hBL v.val v.isLt)
    omega
  have hsub : H.edgeSet ⊆ ↑(H.verts.toFinset.biUnion Out) := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      have hadj : H.Adj a b := he
      have hG := H.adj_sub hadj
      rw [PrepInput.Theta, SimpleGraph.fromRel_adj] at hG
      obtain ⟨-, hab | hba⟩ := hG
      · exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨a, Set.mem_toFinset.2 (H.edge_vert hadj),
          Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩, rfl⟩⟩)
      · exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨b, Set.mem_toFinset.2 (H.edge_vert hadj.symm),
          Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hba⟩, Sym2.eq_swap⟩⟩)
  calc H.edgeSet.ncard ≤ ((H.verts.toFinset.biUnion Out : Finset _) : Set (Sym2 (Fin I.ng))).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (H.verts.toFinset.biUnion Out).card := Set.ncard_coe_finset _
    _ ≤ ∑ v ∈ H.verts.toFinset, (Out v).card := Finset.card_biUnion_le
    _ ≤ ∑ v ∈ H.verts.toFinset, (I.K1 - 1) := Finset.sum_le_sum fun v _ => hOut v
    _ = (I.K1 - 1) * H.verts.ncard := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']

/-- Line 5581, first part: the degrees in a subgraph `H` of `Θ` sum to `2|E(H)| ≤ 2(K₁-1)|V(H)|`
(`par_prep_select.theta_sparse`), so some vertex of a non-empty `H` has degree at most `2K₁ - 2`. -/
theorem par_prep_select.theta_degenerate (hsp : Paper.Statements.par_prep_select.theta_sparse) :
    Paper.Statements.par_prep_select.theta_degenerate := by
  intro V _ D I J hS L hBL H hne
  classical
  by_contra hcon
  have hall : ∀ v ∈ H.verts, 2 * I.K1 - 2 < (H.neighborSet v).ncard := by
    intro v hv
    by_contra h
    exact hcon ⟨v, hv, not_lt.1 h⟩
  have hE := hsp V D I J hS L hBL H
  have hhs : ∑ v : Fin I.ng, (H.neighborSet v).ncard = 2 * H.edgeSet.ncard := by
    have := H.spanningCoe.sum_degrees_eq_twice_card_edges
    have h2 : H.spanningCoe.edgeSet.ncard = H.spanningCoe.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [← SimpleGraph.Subgraph.edgeSet_spanningCoe, h2, ← this]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← SimpleGraph.Subgraph.neighborSet_spanningCoe, ← SimpleGraph.card_neighborSet_eq_degree,
      Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have hout : ∑ v : Fin I.ng, (H.neighborSet v).ncard = ∑ v ∈ H.verts.toFinset, (H.neighborSet v).ncard := by
    rw [← Finset.sum_subset (Finset.subset_univ H.verts.toFinset)]
    intro v _ hv
    rw [Set.mem_toFinset] at hv
    rw [Set.ncard_eq_zero]
    ext u
    simp only [SimpleGraph.Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
    exact fun h => hv (H.edge_vert h)
  have hlow : ∑ v ∈ H.verts.toFinset, (2 * I.K1 - 2 + 1) ≤ ∑ v ∈ H.verts.toFinset, (H.neighborSet v).ncard :=
    Finset.sum_le_sum fun v hv => hall v (Set.mem_toFinset.1 hv)
  rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card', mul_comm] at hlow
  have hpos : 0 < H.verts.ncard := Set.ncard_pos (Set.toFinite _) |>.2 hne
  have : (2 * I.K1 - 2 + 1) * H.verts.ncard ≤ 2 * ((I.K1 - 1) * H.verts.ncard) := by
    calc (2 * I.K1 - 2 + 1) * H.verts.ncard ≤ ∑ v ∈ H.verts.toFinset, (H.neighborSet v).ncard := hlow
      _ = 2 * H.edgeSet.ncard := by rw [← hout, hhs]
      _ ≤ 2 * ((I.K1 - 1) * H.verts.ncard) := by omega
  have h2 : 2 * ((I.K1 - 1) * H.verts.ncard) = (2 * I.K1 - 2) * H.verts.ncard := by
    rw [← mul_assoc, Nat.mul_sub, mul_one]
  rw [h2] at this
  nlinarith

end Paper.Proofs
