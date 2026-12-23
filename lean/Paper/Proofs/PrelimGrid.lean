import Paper.Lib.PrelimGrid
import Paper.Statements.PrelimGrid
import Paper.Statements.PrelimWL

/-!
# Proofs of the claims of Section 3.5 (`sec:prelim-expansions`): `H(w,ℓ)` and `lem:read-path`

Each theorem `Paper.Proofs.X` proves `Paper.Statements.X` from the claims that the paper's proof of `X`
uses (the proof rule); helper lemmas are in `Paper.Lib.PrelimGrid`.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib Paper.Lib.PrelimGrid

theorem sec_prelim_expansions.Hwl_counts.classes : Paper.Statements.sec_prelim_expansions.Hwl_counts.classes := by
  intro w ℓ σ _ _
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [HwlArcsIn, HwlArcsChi, Finset.mem_image] at h1 h2
    obtain ⟨t, _, rfl⟩ := h1
    obtain ⟨s, _, hs⟩ := h2
    simp only [Prod.mk.injEq] at hs
    exact absurd hs.1.2.1 (by simp)
  · rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [HwlArcsIn, HwlArcsRet, Finset.mem_image] at h1 h2
    obtain ⟨t, _, rfl⟩ := h1
    obtain ⟨s, _, hs⟩ := h2
    simp only [Prod.mk.injEq] at hs
    exact absurd hs.1.2.1 (by simp)
  · rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [HwlArcsChi, HwlArcsRet, Finset.mem_image, Finset.mem_product, Finset.mem_range] at h1 h2
    obtain ⟨t, ht, rfl⟩ := h1
    obtain ⟨s, _, hs⟩ := h2
    simp only [Prod.mk.injEq] at hs
    have h3 := hs.2.1
    have h4 := hs.1.1
    omega
  · rw [HwlArcsIn, Finset.card_image_of_injective]
    · simp [Finset.card_product]; ring
    · intro a b h
      simp only [Prod.mk.injEq] at h
      ext <;> simp_all
  · rw [HwlArcsChi, Finset.card_image_of_injective]
    · simp [Finset.card_product]
    · intro a b h
      simp only [Prod.mk.injEq] at h
      ext
      · exact h.1.1
      · exact h.1.2.2
  · rw [HwlArcsRet, Finset.card_image_of_injective]
    · simp [Finset.card_product]; ring
    · intro a b h
      simp only [Prod.mk.injEq] at h
      ext <;> simp_all

theorem sec_prelim_expansions.Hwl_counts
    (h : Paper.Statements.sec_prelim_expansions.Hwl_counts.classes) :
    Paper.Statements.sec_prelim_expansions.Hwl_counts := by
  intro w ℓ σ hw hℓ
  obtain ⟨he, d1, d2, d3, c1, c2, c3⟩ := h w ℓ σ hw hℓ
  refine ⟨?_, ?_⟩
  · simp only [Hwl, HwlVerts, Finset.card_product, Finset.card_range, Finset.card_univ,
      Fintype.card_bool]
    ring
  · rw [he, Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d2, d3⟩),
      Finset.card_union_of_disjoint d1, c1, c2, c3]

theorem eq_Hwl_count (h : Paper.Statements.sec_prelim_expansions.Hwl_counts) :
    Paper.Statements.eq_Hwl_count := by
  intro w ℓ σ hw hℓ
  obtain ⟨hv, ha⟩ := h w ℓ σ hw hℓ
  refine ⟨?_, ?_, by ring⟩
  · rw [kH, hv, ha]; ring
  · have h1 : 2 * (ℓ + 1) * w ≤ 4 * w ^ 2 * ℓ := by nlinarith
    have h2 : (ℓ + 2) * w ^ 2 ≤ 3 * w ^ 2 * ℓ := by nlinarith
    have h3 : ℓ * w ≤ w ^ 2 * ℓ := by nlinarith
    omega

theorem lem_read_path.step_route_exists : Paper.Statements.lem_read_path.step_route_exists := by
  intro V W _ _ H D Z R hE e he
  obtain ⟨⟨s, hs, hst⟩, ⟨t, ht, hen⟩, -⟩ := hE.2.2.2.2 e he
  have h1 := H.arcs_sub e he
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨Q, hQ, hQs, hQe⟩ := (hE.1 e.1 h1.1).2.2 x hx s hs
    exact ⟨Q, hQ, hQs, s, hQe, hst⟩
  · obtain ⟨Q, hQ, hQs, hQe⟩ := (hE.1 e.2 h1.2).2.2 t ht y hy
    exact ⟨Q, hQ, hQe, t, hen, hQs⟩

/-- The route `Q · R_{ab} · Q'` is a path. Tacit use of `sec_prelim_digraphs.concat_wd` (the
concatenation of walks with matching ends is a walk from the first start to the last end, line 3237),
which the paper uses in "we route `x` to `y` along the walk `Q · R_{ab} · Q'`". -/
theorem lem_read_path.step_route (hcat : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_read_path.step_route := by
  intro V W _ _ H D Z R hE e he Q Q' hQ hQ' ⟨s, hQs, hRs⟩ ⟨t, hRt, hQ't⟩
  have h1 := H.arcs_sub e he
  have hne : e.1 ≠ e.2 := H.loopless e he
  set G := ((Z e.1).union (listGraph (R e))).union (Z e.2)
  have hZ1 : (Z e.1).IsSubgraph G :=
    IsSubgraph.trans (isSubgraph_union_left _ _) (isSubgraph_union_left _ _)
  have hRG : (listGraph (R e)).IsSubgraph G :=
    IsSubgraph.trans (isSubgraph_union_right _ _) (isSubgraph_union_left _ _)
  have hZ2 : (Z e.2).IsSubgraph G := isSubgraph_union_right _ _
  have hRp := hE.2.2.1 e he
  have hRpG : IsPath G (R e) := IsPath.mono hRG ⟨IsWalk.isWalk_listGraph hRp.1, hRp.2⟩
  have hP1 : IsPath G (concat Q (R e)) := by
    refine IsPath.concat hcat (IsPath.mono hZ1 hQ) hRpG hQs hRs (fun v hv hvR => ?_)
    have hvZ := IsPath.mem_verts hQ hv
    rcases exp_mem_R_Z hE he hvR h1.1 hvZ with ⟨-, h⟩ | ⟨h, -⟩
    · exact StartsAt.unique h hRs
    · exact absurd h hne
  have hP1e : EndsAt (concat Q (R e)) t :=
    EndsAt.concat hcat (IsPath.mono hZ1 hQ).1 hRpG.1 hQs hRs hRt
  refine IsPath.concat hcat hP1 (IsPath.mono hZ2 hQ') hP1e hQ't (fun v hv hvQ' => ?_)
  have hvZ := IsPath.mem_verts hQ' hvQ'
  rcases (mem_concat hQs hRs).1 hv with hvQ | hvR
  · exact absurd (exp_eq_of_mem_Z hE h1.1 h1.2 (IsPath.mem_verts hQ hvQ) hvZ) hne
  · rcases exp_mem_R_Z hE he hvR h1.2 hvZ with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h.symm hne
    · exact EndsAt.unique h hRt

theorem lem_read_path.step_routes_disjoint : Paper.Statements.lem_read_path.step_routes_disjoint := by
  intro V W _ _ H D Z R hE e he f hf h11 h22 h12 h21 Q Q' Q₁ Q₁' hQ hQ' hQ₁ hQ₁'
  have he' := H.arcs_sub e he
  have hf' := H.arcs_sub f hf
  have hef : e ≠ f := fun h => h11 (by rw [h])
  -- the vertices of a route lie in `Z_{e.1}`, `R_e` or `Z_{e.2}`
  have hsplit : ∀ (Q Q' : List V) (g : W × W), ∀ x ∈ concat (concat Q (R g)) Q', x ∈ Q ∨ x ∈ R g ∨ x ∈ Q' := by
    intro Q Q' g x hx
    rcases mem_of_mem_concat hx with h | h
    · rcases mem_of_mem_concat h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [List.mem_toFinset] at hx hx'
  rcases hsplit Q Q' e x hx with h | h | h <;> rcases hsplit Q₁ Q₁' f x hx' with h' | h' | h'
  · exact h11 (exp_eq_of_mem_Z hE he'.1 hf'.1 (IsPath.mem_verts hQ h) (IsPath.mem_verts hQ₁ h'))
  · rcases exp_mem_R_Z hE hf h' he'.1 (IsPath.mem_verts hQ h) with ⟨h0, -⟩ | ⟨h0, -⟩
    · exact h11 h0
    · exact h12 h0
  · exact h12 (exp_eq_of_mem_Z hE he'.1 hf'.2 (IsPath.mem_verts hQ h) (IsPath.mem_verts hQ₁' h'))
  · rcases exp_mem_R_Z hE he h hf'.1 (IsPath.mem_verts hQ₁ h') with ⟨h0, -⟩ | ⟨h0, -⟩
    · exact h11 h0.symm
    · exact h21 h0.symm
  · exact hef (exp_eq_of_mem_R hE he hf h h')
  · rcases exp_mem_R_Z hE he h hf'.2 (IsPath.mem_verts hQ₁' h') with ⟨h0, -⟩ | ⟨h0, -⟩
    · exact h12 h0.symm
    · exact h22 h0.symm
  · exact h21 (exp_eq_of_mem_Z hE he'.2 hf'.1 (IsPath.mem_verts hQ' h) (IsPath.mem_verts hQ₁ h'))
  · rcases exp_mem_R_Z hE hf h' he'.2 (IsPath.mem_verts hQ' h) with ⟨h0, -⟩ | ⟨h0, -⟩
    · exact h21 h0
    · exact h22 h0
  · exact h22 (exp_eq_of_mem_Z hE he'.2 hf'.2 (IsPath.mem_verts hQ' h) (IsPath.mem_verts hQ₁' h'))

theorem lem_read_path.step_clusters : Paper.Statements.lem_read_path.step_clusters := by
  intro V _ D w ℓ σ Z R _ _ hE
  refine ⟨fun j hj => ?_, fun j j' hj hj' hjj' => ?_⟩
  · refine union_isSubgraph (IsSubgraph.trans (biUnion_mono Z ?_) (isSubgraph_union_left _ _))
      (IsSubgraph.trans (biUnion_mono _ ?_) (isSubgraph_union_right _ _))
    · exact Finset.union_subset (HwlI_sub hj) (HwlO_sub hj)
    · intro e he
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 he
      exact arc_in hj h1 h2
  · rw [VDisjoint, Finset.disjoint_left]
    intro x hx hx'
    simp only [readCluster, Digraph.union, Digraph.biUnion, Finset.mem_union, Finset.mem_biUnion,
      listGraph, List.mem_toFinset] at hx hx'
    -- first coordinates of the indices
    have hfst : ∀ (k : ℕ) (v : ℕ × Bool × ℕ), v ∈ HwlI w k ∨ v ∈ HwlO w k → v.1 = k := by
      intro k v hv
      rcases hv with h | h
      · exact (mem_HwlI.1 h).1
      · exact (mem_HwlO.1 h).1
    have hvH : ∀ (k : ℕ), k ≤ ℓ → ∀ v, v ∈ HwlI w k ∨ v ∈ HwlO w k → v ∈ (Hwl w ℓ σ).verts := by
      intro k hk v hv
      rcases hv with h | h
      · exact HwlI_sub hk h
      · exact HwlO_sub hk h
    have heH : ∀ (k : ℕ), k ≤ ℓ → ∀ e ∈ HwlI w k ×ˢ HwlO w k, e ∈ (Hwl w ℓ σ).arcs := by
      intro k hk e he
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 he
      exact arc_in hk h1 h2
    have hefst : ∀ (k : ℕ) (e : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ)), e ∈ HwlI w k ×ˢ HwlO w k →
        e.1.1 = k ∧ e.2.1 = k := by
      intro k e he
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 he
      exact ⟨(mem_HwlI.1 h1).1, (mem_HwlO.1 h2).1⟩
    rcases hx with ⟨v, hv, hxv⟩ | ⟨e, he, hxe⟩ <;> rcases hx' with ⟨v', hv', hxv'⟩ | ⟨e', he', hxe'⟩
    · have := exp_eq_of_mem_Z hE (hvH j hj v hv) (hvH j' hj' v' hv') hxv hxv'
      exact hjj' ((hfst j v hv).symm.trans (this ▸ hfst j' v' hv'))
    · rcases exp_mem_R_Z hE (heH j' hj' e' he') hxe' (hvH j hj v hv) hxv with ⟨h0, -⟩ | ⟨h0, -⟩
      · exact hjj' ((hfst j v hv).symm.trans (h0 ▸ (hefst j' e' he').1))
      · exact hjj' ((hfst j v hv).symm.trans (h0 ▸ (hefst j' e' he').2))
    · rcases exp_mem_R_Z hE (heH j hj e he) hxe (hvH j' hj' v' hv') hxv' with ⟨h0, -⟩ | ⟨h0, -⟩
      · exact hjj' ((h0 ▸ (hefst j e he).1).symm.trans (hfst j' v' hv'))
      · exact hjj' ((h0 ▸ (hefst j e he).2).symm.trans (hfst j' v' hv'))
    · have := exp_eq_of_mem_R hE (heH j hj e he) (heH j' hj' e' he') hxe hxe'
      exact hjj' ((hefst j e he).1.symm.trans (this ▸ (hefst j' e' he').1))

theorem lem_read_path.step_choose : Paper.Statements.lem_read_path.step_choose := by
  classical
  intro V _ D w ℓ σ Z R _ _ hE
  have hpick : ∀ (T : Finset (ℕ × Bool × ℕ)), T ⊆ (Hwl w ℓ σ).verts → ∃ X : Finset V, HasOneIn X Z T := by
    intro T hT
    have hne : ∀ v ∈ T, ∃ x, x ∈ (Z v).verts := fun v hv => (hE.1 v (hT hv)).2.1
    let X := T.attach.image (fun v => Classical.choose (hne v.1 v.2))
    have hX : ∀ v (hv : v ∈ T), Classical.choose (hne v hv) ∈ (Z v).verts :=
      fun v hv => Classical.choose_spec (hne v hv)
    refine ⟨X, fun x hx => ?_, fun v hv => ?_⟩
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_biUnion.2 ⟨u.1, u.2, hX u.1 u.2⟩
    · rw [Finset.card_eq_one]
      refine ⟨Classical.choose (hne v hv), ?_⟩
      ext x
      rw [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hxv⟩
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
        have := exp_eq_of_mem_Z hE (hT u.2) (hT hv) (hX u.1 u.2) hxv
        obtain ⟨u, hu⟩ := u
        simp only at this
        subst this
        rfl
      · rintro rfl
        exact ⟨Finset.mem_image.2 ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩, hX v hv⟩
  obtain ⟨A₀, hA₀⟩ := hpick (HwlI w 0) (HwlI_sub (Nat.zero_le _))
  obtain ⟨Bℓ, hBℓ⟩ := hpick (HwlO w ℓ) (HwlO_sub le_rfl)
  exact ⟨A₀, Bℓ, hA₀, hBℓ⟩

theorem lem_read_path.step_linkages : Paper.Statements.lem_read_path.step_linkages := by
  intro V _ D w ℓ σ Z R A₀ Bℓ hw hℓ hE hA₀ hBℓ p hp
  subst hp
  set H := Hwl w ℓ σ with hH
  let c : ℕ → Fin w → (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) :=
    fun j i => ((j, true, (i : ℕ)), (j + 1, false, ((σ j i : Fin w) : ℕ)))
  have hc : ∀ j, j < ℓ → ∀ i, c j i ∈ H.arcs := fun j hj i => arc_chi hj i
  have hP : ∀ j, (readPath Z R w ℓ σ A₀ Bℓ).P j = Finset.univ.image (fun i => R (c j i)) := fun j => rfl
  have hZT : ∀ (T : Finset (ℕ × Bool × ℕ)), T ⊆ H.verts →
      ∀ u ∈ T, ∀ v ∈ T, ∀ x, x ∈ (Z u).verts → x ∈ (Z v).verts → u = v :=
    fun T hT u hu v hv x hxu hxv => exp_eq_of_mem_Z hE (hT hu) (hT hv) hxu hxv
  have hRne : ∀ j, j < ℓ → ∀ i, R (c j i) ≠ [] := fun j hj i => (hE.2.2.1 _ (hc j hj i)).1.1
  -- interfaces of the linkages
  have hstarts : ∀ j, j < ℓ → HasOneIn (starts (Finset.univ.image (fun i => R (c j i)))) Z (HwlO w j) := by
    intro j hj
    refine hasOneIn_of_rel (fun i x => StartsAt (R (c j i)) x) (fun i => (j, true, (i : ℕ)))
      (fun x => ?_) (fun i => exists_startsAt (hRne j hj i)) (fun i x y hx hy => StartsAt.unique hx hy)
      (fun i x hx => ?_) (fun i => mem_HwlO.2 ⟨rfl, rfl, i.2⟩) (fun v hv => ?_) (fun i i' h => ?_)
      (hZT _ (HwlO_sub hj.le))
    · rw [mem_starts]
      constructor
      · rintro ⟨Q, hQ, hx⟩
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
        exact ⟨i, hx⟩
      · rintro ⟨i, hi⟩
        exact ⟨_, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, hi⟩
    · obtain ⟨⟨s, hs, hst⟩, -, -⟩ := hE.2.2.2.2 _ (hc j hj i)
      rw [StartsAt.unique hx hst]; exact hs
    · obtain ⟨h1, h2, h3⟩ := mem_HwlO.1 hv
      refine ⟨⟨v.2.2, h3⟩, ?_⟩
      obtain ⟨v1, v2, v3⟩ := v
      simp only at h1 h2 ⊢
      rw [h1, h2]
    · simp only [Prod.mk.injEq] at h
      exact Fin.ext h.2.2
  have hends : ∀ j, j < ℓ → HasOneIn (ends (Finset.univ.image (fun i => R (c j i)))) Z (HwlI w (j + 1)) := by
    intro j hj
    refine hasOneIn_of_rel (fun i x => EndsAt (R (c j i)) x) (fun i => (j + 1, false, ((σ j i : Fin w) : ℕ)))
      (fun x => ?_) (fun i => exists_endsAt (hRne j hj i)) (fun i x y hx hy => EndsAt.unique hx hy)
      (fun i x hx => ?_) (fun i => mem_HwlI.2 ⟨rfl, rfl, (σ j i).2⟩) (fun v hv => ?_) (fun i i' h => ?_)
      (hZT _ (HwlI_sub (by omega)))
    · rw [mem_ends]
      constructor
      · rintro ⟨Q, hQ, hx⟩
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
        exact ⟨i, hx⟩
      · rintro ⟨i, hi⟩
        exact ⟨_, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, hi⟩
    · obtain ⟨-, ⟨t, ht, hen⟩, -⟩ := hE.2.2.2.2 _ (hc j hj i)
      rw [EndsAt.unique hx hen]; exact ht
    · obtain ⟨h1, h2, h3⟩ := mem_HwlI.1 hv
      refine ⟨(σ j).symm ⟨v.2.2, h3⟩, ?_⟩
      obtain ⟨v1, v2, v3⟩ := v
      simp only [Equiv.apply_symm_apply] at h1 h2 ⊢
      rw [h1, h2]
    · simp only [Prod.mk.injEq] at h
      exact (σ j).injective (Fin.ext h.2.2)
  refine ⟨fun j hj => ⟨?_, ?_⟩, fun j hj => ⟨?_, ?_⟩, fun j j' hj hj' hjj' => ?_, fun j hj Q hQ => ?_⟩
  · -- `A(S_j)`
    show HasOneIn (if j = 0 then A₀ else ends (readLinkage R w σ (j - 1))) Z (HwlI w j)
    split_ifs with h0
    · subst h0; exact hA₀
    · have := hends (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at this
      exact this
  · -- `B(S_j)`
    show HasOneIn (if j = ℓ then Bℓ else starts (readLinkage R w σ j)) Z (HwlO w j)
    split_ifs with h0
    · subst h0; exact hBℓ
    · exact hstarts j (by omega)
  · -- the linkage `𝓟_j`
    show IsXYLinkage (expansionUnion H Z R) (if j = ℓ then Bℓ else starts (readLinkage R w σ j))
      (if j + 1 = 0 then A₀ else ends (readLinkage R w σ (j + 1 - 1))) (readLinkage R w σ j)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show j + 1 - 1 = j by omega]
    refine IsLinkage.isXYLinkage_starts_ends ⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
      exact exp_isPath_union hE (hc j hj i)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hQ'
      exact hE.2.2.2.1 _ (hc j hj i) _ (hc j hj i') (fun h => hne (congrArg R h))
  · rw [hP, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i i' h
    simp only at h
    by_contra hne
    have hcc : c j i ≠ c j i' := by
      intro h'
      simp only [c, Prod.mk.injEq] at h'
      exact hne (Fin.ext h'.1.2.2)
    obtain ⟨x, hx⟩ := exists_startsAt (hRne j hj i)
    have hx' := StartsAt.mem hx
    exact Finset.disjoint_left.1 (hE.2.2.2.1 _ (hc j hj i) _ (hc j hj i') hcc)
      (List.mem_toFinset.2 hx') (List.mem_toFinset.2 (h ▸ hx'))
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_linkVerts] at hx hx'
    obtain ⟨Q, hQ, hxQ⟩ := hx
    obtain ⟨Q', hQ', hxQ'⟩ := hx'
    rw [hP] at hQ hQ'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hQ'
    have := exp_eq_of_mem_R hE (hc j hj i) (hc j' hj' i') hxQ hxQ'
    simp only [c, Prod.mk.injEq] at this
    exact hjj' this.1.1
  · rw [hP] at hQ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
    intro x hx hxc
    simp only [clusterVerts, Finset.mem_biUnion, Finset.mem_Icc] at hxc
    obtain ⟨h, ⟨-, hh⟩, hxh⟩ := hxc
    change x ∈ (readCluster Z R w h).verts at hxh
    simp only [readCluster, Digraph.union, Digraph.biUnion, Finset.mem_union, Finset.mem_biUnion,
      listGraph, List.mem_toFinset] at hxh
    rcases hxh with ⟨v, hv, hxv⟩ | ⟨e, he, hxe⟩
    · have hvH : v ∈ H.verts := by
        rcases hv with hv | hv
        · exact HwlI_sub hh hv
        · exact HwlO_sub hh hv
      rcases exp_mem_R_Z hE (hc j hj i) hx hvH hxv with ⟨-, h1⟩ | ⟨-, h1⟩
      · exact Or.inl h1
      · exact Or.inr h1
    · obtain ⟨he1, he2⟩ := Finset.mem_product.1 he
      have := exp_eq_of_mem_R hE (hc j hj i) (arc_in hh he1 he2) hx hxe
      have hb : (c j i).1.2.1 = false := by rw [this]; exact (mem_HwlI.1 he1).2.1
      simp [c] at hb

/-- Well-linkedness of the interfaces of a cluster `S_j`, by routing the pairs. Tacit use of
`sec_prelim_digraphs.concat_wd`: the route `Q · R_{ab} · Q'` runs from `x` to `y` ("we route `x` to `y`
along the walk `Q · R_{ab} · Q'`"). -/
theorem lem_read_path.step_cluster_wl (hlk : Paper.Statements.lem_read_path.step_linkages)
    (hre : Paper.Statements.lem_read_path.step_route_exists)
    (hro : Paper.Statements.lem_read_path.step_route)
    (hrd : Paper.Statements.lem_read_path.step_routes_disjoint)
    (hcat : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_read_path.step_cluster_wl := by
  classical
  intro V _ D w ℓ σ Z R A₀ Bℓ hw hℓ hE hA₀ hBℓ p hp j hj
  obtain ⟨hA, hB⟩ := (hlk V D w ℓ σ Z R A₀ Bℓ hw hℓ hE hA₀ hBℓ p hp).1 j hj
  have hS : p.S j = readCluster Z R w j := by subst hp; rfl
  rw [hS]
  set H := Hwl w ℓ σ with hH
  have hI : HwlI w j ⊆ H.verts := HwlI_sub hj
  have hO : HwlO w j ⊆ H.verts := HwlO_sub hj
  have hZin : ∀ v ∈ HwlI w j ∪ HwlO w j, (Z v).IsSubgraph (readCluster Z R w j) := fun v hv =>
    IsSubgraph.trans (isSubgraph_biUnion hv) (isSubgraph_union_left _ _)
  have hRin : ∀ e ∈ HwlI w j ×ˢ HwlO w j, (listGraph (R e)).IsSubgraph (readCluster Z R w j) :=
    fun e he => IsSubgraph.trans (isSubgraph_biUnion (f := fun e => listGraph (R e)) he)
      (isSubgraph_union_right _ _)
  -- the cluster index of a vertex
  have hzone : ∀ (X : Finset V) (T : Finset (ℕ × Bool × ℕ)), HasOneIn X Z T → ∀ x ∈ X,
      ∃ a ∈ T, x ∈ (Z a).verts := by
    intro X T h x hx
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 (h.1 hx)
    exact ⟨a, ha, hxa⟩
  let zI : V → ℕ × Bool × ℕ := fun x =>
    if h : ∃ a ∈ HwlI w j, x ∈ (Z a).verts then Classical.choose h else (0, false, 0)
  let zO : V → ℕ × Bool × ℕ := fun x =>
    if h : ∃ a ∈ HwlO w j, x ∈ (Z a).verts then Classical.choose h else (0, false, 0)
  have hzI : ∀ x ∈ p.A j, zI x ∈ HwlI w j ∧ x ∈ (Z (zI x)).verts := by
    intro x hx
    have h := hzone _ _ hA x hx
    simp only [zI, dite_eq_left h]
    exact Classical.choose_spec h
  have hzO : ∀ y ∈ p.B j, zO y ∈ HwlO w j ∧ y ∈ (Z (zO y)).verts := by
    intro y hy
    have h := hzone _ _ hB y hy
    simp only [zO, dite_eq_left h]
    exact Classical.choose_spec h
  refine ⟨fun x hx => ?_, fun y hy => ?_, ?_, ?_, ?_, ?_⟩
  · exact (hZin _ (Finset.mem_union_left _ (hzI x hx).1)).1 (hzI x hx).2
  · exact (hZin _ (Finset.mem_union_right _ (hzO y hy).1)).1 (hzO y hy).2
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have := exp_eq_of_mem_Z hE (hI (hzI x hx).1) (hO (hzO x hx').1) (hzI x hx).2 (hzO x hx').2
    have h1 := (mem_HwlI.1 (hzI x hx).1).2.1
    have h2 := (mem_HwlO.1 (hzO x hx').1).2.1
    rw [this] at h1
    rw [h1] at h2
    exact Bool.false_ne_true h2
  · rw [HasOneIn.card hA (fun u hu v hv huv =>
      hE.2.1 u (hI hu) v (hI hv) huv), card_HwlI]
  · rw [HasOneIn.card hB (fun u hu v hv huv =>
      hE.2.1 u (hO hu) v (hO hv) huv), card_HwlO]
  · intro X' hX' Y' hY' hc
    -- the routes
    let QA : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → V → List V := fun e x =>
      chooseOr (fun Q => IsPath (Z e.1) Q ∧ StartsAt Q x ∧ ∃ s, EndsAt Q s ∧ StartsAt (R e) s) [x]
    let QB : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → V → List V := fun e y =>
      chooseOr (fun Q' => IsPath (Z e.2) Q' ∧ EndsAt Q' y ∧ ∃ t, EndsAt (R e) t ∧ StartsAt Q' t) [y]
    let rt : V → V → List V := fun x y =>
      concat (concat (QA (zI x, zO y) x) (R (zI x, zO y))) (QB (zI x, zO y) y)
    have harc : ∀ x ∈ X', ∀ y ∈ Y', (zI x, zO y) ∈ H.arcs := fun x hx y hy =>
      arc_in hj (hzI x (hX' hx)).1 (hzO y (hY' hy)).1
    have hQA : ∀ x ∈ X', ∀ y ∈ Y', IsPath (Z (zI x)) (QA (zI x, zO y) x) ∧
        StartsAt (QA (zI x, zO y) x) x ∧
        ∃ s, EndsAt (QA (zI x, zO y) x) s ∧ StartsAt (R (zI x, zO y)) s := fun x hx y hy =>
      chooseOr_spec ((hre V _ H D Z R hE _ (harc x hx y hy)).1 x (hzI x (hX' hx)).2)
    have hQB : ∀ x ∈ X', ∀ y ∈ Y', IsPath (Z (zO y)) (QB (zI x, zO y) y) ∧
        EndsAt (QB (zI x, zO y) y) y ∧
        ∃ t, EndsAt (R (zI x, zO y)) t ∧ StartsAt (QB (zI x, zO y) y) t := fun x hx y hy =>
      chooseOr_spec ((hre V _ H D Z R hE _ (harc x hx y hy)).2 y (hzO y (hY' hy)).2)
    refine exists_linkage_of_routes hc rt (fun x hx y hy => ?_) (fun x hx x' hx' y hy y' hy' hxx hyy => ?_)
    · obtain ⟨hQ, hQs, s, hQe, hRs⟩ := hQA x hx y hy
      obtain ⟨hQ', hQ'e, t, hRt, hQ't⟩ := hQB x hx y hy
      have hpath := hro V _ H D Z R hE _ (harc x hx y hy) _ _ hQ hQ' ⟨s, hQe, hRs⟩ ⟨t, hRt, hQ't⟩
      have hse := concat3_startsAt_endsAt hcat (IsWalk.mono (hE.1 _ (hI (hzI x (hX' hx)).1)).1 hQ.1)
        (hE.2.2.1 _ (harc x hx y hy)).1 (IsWalk.mono (hE.1 _ (hO (hzO y (hY' hy)).1)).1 hQ'.1)
        hQs hQe hRs hRt hQ't hQ'e
      refine ⟨IsPath.mono ?_ hpath, hse.1, hse.2⟩
      refine union_isSubgraph (union_isSubgraph ?_ ?_) ?_
      · exact hZin _ (Finset.mem_union_left _ (hzI x (hX' hx)).1)
      · exact hRin _ (Finset.mem_product.2 ⟨(hzI x (hX' hx)).1, (hzO y (hY' hy)).1⟩)
      · exact hZin _ (Finset.mem_union_right _ (hzO y (hY' hy)).1)
    · have h1 : zI x ≠ zI x' := fun h => hxx (HasOneIn.eq hA (hzI x (hX' hx)).1 (hX' hx) (hX' hx')
        (hzI x (hX' hx)).2 (h ▸ (hzI x' (hX' hx')).2))
      have h2 : zO y ≠ zO y' := fun h => hyy (HasOneIn.eq hB (hzO y (hY' hy)).1 (hY' hy) (hY' hy')
        (hzO y (hY' hy)).2 (h ▸ (hzO y' (hY' hy')).2))
      have hIO : ∀ a b, a ∈ HwlI w j → b ∈ HwlO w j → a ≠ b := by
        intro a b ha hb hab
        have := (mem_HwlI.1 ha).2.1
        rw [hab, (mem_HwlO.1 hb).2.1] at this
        exact Bool.noConfusion this
      exact hrd V _ H D Z R hE _ (harc x hx y hy) _ (harc x' hx' y' hy') h1 h2
        (hIO _ _ (hzI x (hX' hx)).1 (hzO y' (hY' hy')).1)
        (fun h => hIO _ _ (hzI x' (hX' hx')).1 (hzO y (hY' hy)).1 h.symm) _ _ _ _
        (hQA x hx y hy).1 (hQB x hx y hy).1 (hQA x' hx' y' hy').1 (hQB x' hx' y' hy').1

/-- Goodness, by the same routing for the arcs from `O_ℓ` to `I_0`. Tacit use of
`sec_prelim_digraphs.concat_wd`: the route `Q · R_{vu} · Q'` runs from `x` to `y`. -/
theorem lem_read_path.step_good (hre : Paper.Statements.lem_read_path.step_route_exists)
    (hro : Paper.Statements.lem_read_path.step_route)
    (hrd : Paper.Statements.lem_read_path.step_routes_disjoint)
    (hcat : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_read_path.step_good := by
  classical
  intro V _ D w ℓ σ Z R A₀ Bℓ hw hℓ hE hA hB p hp
  have hpB : p.B ℓ = Bℓ := by subst hp; simp [readPath]
  have hpA : p.A 0 = A₀ := by subst hp; simp [readPath]
  rw [hpB, hpA]
  set H := Hwl w ℓ σ with hH
  set U := expansionUnion H Z R with hU
  have hO : HwlO w ℓ ⊆ H.verts := HwlO_sub le_rfl
  have hI : HwlI w 0 ⊆ H.verts := HwlI_sub (Nat.zero_le _)
  have hZin : ∀ v ∈ H.verts, (Z v).IsSubgraph U := fun v hv =>
    IsSubgraph.trans (isSubgraph_biUnion hv) (isSubgraph_union_left _ _)
  have hRin : ∀ e ∈ H.arcs, (listGraph (R e)).IsSubgraph U :=
    fun e he => IsSubgraph.trans (isSubgraph_biUnion (f := fun e => listGraph (R e)) he)
      (isSubgraph_union_right _ _)
  have hzone : ∀ (X : Finset V) (T : Finset (ℕ × Bool × ℕ)), HasOneIn X Z T → ∀ x ∈ X,
      ∃ a ∈ T, x ∈ (Z a).verts := by
    intro X T h x hx
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 (h.1 hx)
    exact ⟨a, ha, hxa⟩
  let zO : V → ℕ × Bool × ℕ := fun x =>
    if h : ∃ a ∈ HwlO w ℓ, x ∈ (Z a).verts then Classical.choose h else (0, false, 0)
  let zI : V → ℕ × Bool × ℕ := fun x =>
    if h : ∃ a ∈ HwlI w 0, x ∈ (Z a).verts then Classical.choose h else (0, false, 0)
  have hzO : ∀ x ∈ Bℓ, zO x ∈ HwlO w ℓ ∧ x ∈ (Z (zO x)).verts := by
    intro x hx
    have h := hzone _ _ hB x hx
    simp only [zO, dite_eq_left h]
    exact Classical.choose_spec h
  have hzI : ∀ y ∈ A₀, zI y ∈ HwlI w 0 ∧ y ∈ (Z (zI y)).verts := by
    intro y hy
    have h := hzone _ _ hA y hy
    simp only [zI, dite_eq_left h]
    exact Classical.choose_spec h
  intro X' hX' Y' hY' hc
  let QA : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → V → List V := fun e x =>
    chooseOr (fun Q => IsPath (Z e.1) Q ∧ StartsAt Q x ∧ ∃ s, EndsAt Q s ∧ StartsAt (R e) s) [x]
  let QB : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → V → List V := fun e y =>
    chooseOr (fun Q' => IsPath (Z e.2) Q' ∧ EndsAt Q' y ∧ ∃ t, EndsAt (R e) t ∧ StartsAt Q' t) [y]
  let rt : V → V → List V := fun x y =>
    concat (concat (QA (zO x, zI y) x) (R (zO x, zI y))) (QB (zO x, zI y) y)
  have harc : ∀ x ∈ X', ∀ y ∈ Y', (zO x, zI y) ∈ H.arcs := fun x hx y hy =>
    arc_ret (hzO x (hX' hx)).1 (hzI y (hY' hy)).1
  have hQA : ∀ x ∈ X', ∀ y ∈ Y', IsPath (Z (zO x)) (QA (zO x, zI y) x) ∧
      StartsAt (QA (zO x, zI y) x) x ∧
      ∃ s, EndsAt (QA (zO x, zI y) x) s ∧ StartsAt (R (zO x, zI y)) s := fun x hx y hy =>
    chooseOr_spec ((hre V _ H D Z R hE _ (harc x hx y hy)).1 x (hzO x (hX' hx)).2)
  have hQB : ∀ x ∈ X', ∀ y ∈ Y', IsPath (Z (zI y)) (QB (zO x, zI y) y) ∧
      EndsAt (QB (zO x, zI y) y) y ∧
      ∃ t, EndsAt (R (zO x, zI y)) t ∧ StartsAt (QB (zO x, zI y) y) t := fun x hx y hy =>
    chooseOr_spec ((hre V _ H D Z R hE _ (harc x hx y hy)).2 y (hzI y (hY' hy)).2)
  refine exists_linkage_of_routes hc rt (fun x hx y hy => ?_) (fun x hx x' hx' y hy y' hy' hxx hyy => ?_)
  · obtain ⟨hQ, hQs, s, hQe, hRs⟩ := hQA x hx y hy
    obtain ⟨hQ', hQ'e, t, hRt, hQ't⟩ := hQB x hx y hy
    have hpath := hro V _ H D Z R hE _ (harc x hx y hy) _ _ hQ hQ' ⟨s, hQe, hRs⟩ ⟨t, hRt, hQ't⟩
    have hse := concat3_startsAt_endsAt hcat (IsWalk.mono (hE.1 _ (hO (hzO x (hX' hx)).1)).1 hQ.1)
      (hE.2.2.1 _ (harc x hx y hy)).1 (IsWalk.mono (hE.1 _ (hI (hzI y (hY' hy)).1)).1 hQ'.1)
      hQs hQe hRs hRt hQ't hQ'e
    refine ⟨IsPath.mono ?_ hpath, hse.1, hse.2⟩
    refine union_isSubgraph (union_isSubgraph ?_ ?_) ?_
    · exact hZin _ (hO (hzO x (hX' hx)).1)
    · exact hRin _ (harc x hx y hy)
    · exact hZin _ (hI (hzI y (hY' hy)).1)
  · have h1 : zO x ≠ zO x' := fun h => hxx (HasOneIn.eq hB (hzO x (hX' hx)).1 (hX' hx) (hX' hx')
      (hzO x (hX' hx)).2 (h ▸ (hzO x' (hX' hx')).2))
    have h2 : zI y ≠ zI y' := fun h => hyy (HasOneIn.eq hA (hzI y (hY' hy)).1 (hY' hy) (hY' hy')
      (hzI y (hY' hy)).2 (h ▸ (hzI y' (hY' hy')).2))
    have hOI : ∀ a b, a ∈ HwlO w ℓ → b ∈ HwlI w 0 → a ≠ b := by
      intro a b ha hb hab
      have := (mem_HwlO.1 ha).2.1
      rw [hab, (mem_HwlI.1 hb).2.1] at this
      exact Bool.noConfusion this
    exact hrd V _ H D Z R hE _ (harc x hx y hy) _ (harc x' hx' y' hy') h1 h2
      (hOI _ _ (hzO x (hX' hx)).1 (hzI y' (hY' hy')).1)
      (fun h => hOI _ _ (hzO x' (hX' hx')).1 (hzI y (hY' hy)).1 h.symm) _ _ _ _
      (hQA x hx y hy).1 (hQB x hx y hy).1 (hQA x' hx' y' hy').1 (hQB x' hx' y' hy').1

/-- `lem:read-path` from its steps. `obs_wl_basic.i` (tacit) turns "meet the clusters only in their
end vertices" into the conditions of `def:wl-path`; `obs_wl_basic.iii` is "hence a good path in `D`".
Tacit use of `sec_prelim_digraphs.path_subgraph`: the union `U` of the subgraphs and paths of the
expansion is a subgraph of `D`, since each path `R_{uv}`, regarded as a subgraph, lies in `D`. -/
theorem lem_read_path (hch : Paper.Statements.lem_read_path.step_choose)
    (hcl : Paper.Statements.lem_read_path.step_clusters)
    (hlk : Paper.Statements.lem_read_path.step_linkages)
    (hwl : Paper.Statements.lem_read_path.step_cluster_wl)
    (hgd : Paper.Statements.lem_read_path.step_good)
    (hob1 : Paper.Statements.obs_wl_basic.i) (hob3 : Paper.Statements.obs_wl_basic.iii)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.lem_read_path := by
  intro V _ D w ℓ σ Z R hw hℓ hE
  obtain ⟨A₀, Bℓ, hA, hB⟩ := hch V D w ℓ σ Z R hw hℓ hE
  set p := readPath Z R w ℓ σ A₀ Bℓ with hp
  set U := expansionUnion (Hwl w ℓ σ) Z R with hU
  obtain ⟨hsub, hdisj⟩ := hcl V D w ℓ σ Z R hw hℓ hE
  obtain ⟨-, hlink, hldisj, hmeet⟩ := hlk V D w ℓ σ Z R A₀ Bℓ hw hℓ hE hA hB p hp
  have hint := hwl V D w ℓ σ Z R A₀ Bℓ hw hℓ hE hA hB p hp
  have hcls : IsWLClusters U p w 0 ℓ :=
    ⟨hw, Nat.zero_le _, fun i _ hi => hsub i hi, fun i j _ hi _ hj hij => hdisj i j hi hj hij,
      fun i _ hi => hint i hi⟩
  have hpath : IsWLPath U p w 0 ℓ := by
    refine ⟨hw, Nat.zero_le _, fun i _ hi => hsub i hi, fun i j _ hi _ hj hij => hdisj i j hi hj hij,
      fun i _ hi => hint i hi, fun i j _ hi _ hj hij => hldisj i j hi hj hij, fun i _ hi => ?_⟩
    refine ⟨(hlink i hi).1, (hlink i hi).2, fun Q hQ => ?_⟩
    have hQp : IsPath U Q := (hlink i hi).1.1.1 Q hQ
    have hQxy : IsXYPath (p.B i) (p.A (i + 1)) Q := (hlink i hi).1.2 Q hQ
    exact ((hob1 V U p w 0 ℓ hcls i (Nat.zero_le _) hi Q hQp hQxy).1).2 (hmeet i hi Q hQ)
  have hgoodU : IsGoodWLPath U p w 0 ℓ := ⟨hpath, hgd V D w ℓ σ Z R A₀ Bℓ hw hℓ hE hA hB p hp⟩
  exact ⟨p, hpath, (hob3 V D U p w 0 ℓ (exp_union_sub hps hE)).2.2 hgoodU⟩

end Paper.Proofs
