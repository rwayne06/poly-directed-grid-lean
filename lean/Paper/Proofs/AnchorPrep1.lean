import Paper.Statements.Anchor
import Paper.Statements.PrelimDigraphs
import Paper.Statements.PrelimWL
import Paper.Statements.Density
import Paper.Lib.AnchorPrep1

/-!
# Proofs of Section 7 (`sec:anchor`): anchored linkages

Proofs of the claims of `Paper.Statements.Anchor` after `def:anchored` (lines 5335-5345).
-/

namespace Paper.Proofs

open Paper.Defs Paper.Statements

/-- Line 5336: the heads start at distinct vertices of `A` and the tails end at distinct vertices of
`A`, since heads (tails) at distinct starts (ends) are disjoint (`def:anchored`). -/
theorem sec_anchor.heads_tails_distinct : Paper.Statements.sec_anchor.heads_tails_distinct := by
  intro V _ D A _ _ R head tail _ hH hT
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv a b ha hb hab
    subst hab
    exact Finset.disjoint_left.1 (hH.2 u hu v hv huv) (List.mem_toFinset.2 (Paper.Lib.StartsAt.mem ha))
      (List.mem_toFinset.2 (Paper.Lib.StartsAt.mem hb))
  · intro u hu v hv huv a b ha hb hab
    subst hab
    exact Finset.disjoint_left.1 (hT.2 u hu v hv huv) (List.mem_toFinset.2 (Paper.Lib.EndsAt.mem ha))
      (List.mem_toFinset.2 (Paper.Lib.EndsAt.mem hb))

/-- Property (H1) (line 5341): heads and tails of `𝓡` restricted to the starts and ends of `𝓡'`. -/
theorem item_H1 : Paper.Statements.item_H1 := by
  intro V _ D A _ _ R R' hR' hst hen
  have hHead : ∀ head, IsHeadFamily D A R head → IsHeadFamily D A R' head := fun head h =>
    ⟨fun v hv => h.1 v (hst hv), fun u hu v hv huv => h.2 u (hst hu) v (hst hv) huv⟩
  have hTail : ∀ tail, IsTailFamily D A R tail → IsTailFamily D A R' tail := fun tail h =>
    ⟨fun v hv => h.1 v (hen hv), fun u hu v hv huv => h.2 u (hen hu) v (hen hv) huv⟩
  refine ⟨?_, hHead, hTail⟩
  rintro ⟨-, ⟨head, hh⟩, ⟨tail, ht⟩⟩
  exact ⟨hR', ⟨head, hHead head hh⟩, ⟨tail, hTail tail ht⟩⟩

/-- Property (H2) (line 5342): trivial paths as heads and tails. -/
theorem item_H2 (h_triv : Paper.Statements.sec_prelim_digraphs.trivial_path) :
    Paper.Statements.item_H2 := by
  intro V _ D A _ _ R hR hst hen
  have hsv : ∀ v ∈ starts R, v ∈ D.verts := by
    intro v hv
    obtain ⟨Q, hQ, hQv⟩ := Paper.Lib.mem_starts.1 hv
    exact Paper.Lib.IsPath.mem_verts (hR.1 Q hQ) (Paper.Lib.StartsAt.mem hQv)
  have hev : ∀ v ∈ ends R, v ∈ D.verts := by
    intro v hv
    obtain ⟨Q, hQ, hQv⟩ := Paper.Lib.mem_ends.1 hv
    exact Paper.Lib.IsPath.mem_verts (hR.1 Q hQ) (Paper.Lib.EndsAt.mem hQv)
  have hH : IsHeadFamily D A R (fun v => [v]) := by
    refine ⟨fun v hv => ⟨h_triv V D v (hsv v hv), ⟨v, hst hv, rfl⟩, rfl⟩, ?_⟩
    intro u _ v _ huv
    simpa using huv
  have hT : IsTailFamily D A R (fun v => [v]) := by
    refine ⟨fun v hv => ⟨h_triv V D v (hev v hv), rfl, ⟨v, hen hv, rfl⟩⟩, ?_⟩
    intro u _ v _ huv
    simpa using huv
  exact ⟨⟨hR, ⟨_, hH⟩, ⟨_, hT⟩⟩, hH, hT⟩

/-- Property (H3) (lines 5343-5345): prefixes `Q[st(Q),v]` of the paths of `𝓠₁` as heads and suffixes
`Q[v,en(Q)]` of the paths of `𝓠₂` as tails. The subpaths are paths by `sec_prelim_digraphs.subpath_wd`
(`densPrefixTo Q v = Q[st(Q), v]`, `densSuffixFrom Q v = Q[v, en(Q)]`), and they lie on their paths, so
subpaths of distinct paths of a linkage are disjoint. -/
theorem item_H3 (h_sub : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.item_H3 := by
  intro V _ D A _ _ Q₁ Q₂ R hQ₁ hQ₁A hQ₂ hQ₂A hR hst1 hst2 hen1 hen2
  -- heads
  have hHead : ∀ q : V → List V, (∀ v ∈ starts R, q v ∈ Q₁ ∧ v ∈ q v) →
      IsHeadFamily D A R (fun v => densPrefixTo (q v) v) := by
    intro q hq
    have key : ∀ v ∈ starts R, ∃ a ∈ A, StartsAt (q v) a ∧
        densPrefixTo (q v) v = subpath (q v) a v ∧ IsPath D (subpath (q v) a v) ∧
        StartsAt (subpath (q v) a v) a ∧ EndsAt (subpath (q v) a v) v ∧
        (subpath (q v) a v).toFinset ⊆ (q v).toFinset := by
      intro v hv
      obtain ⟨hqv, hvq⟩ := hq v hv
      obtain ⟨a, ha, hqa⟩ := hQ₁A _ hqv
      have hP := hQ₁.1 _ hqv
      have hpre : a = v ∨ Precedes (q v) a v := by
        by_cases hav : a = v
        · exact Or.inl hav
        · exact Or.inr (Paper.Lib.StartsAt.precedes hqa hvq hav)
      obtain ⟨h1, h2, h3, h4⟩ := h_sub V D (q v) a v hP (Paper.Lib.StartsAt.mem hqa) hpre
      refine ⟨a, ha, hqa, ?_, h1, h2, h3, h4.1⟩
      rw [Paper.Lib.subpath_eq_take hqa]; rfl
    refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩
    · obtain ⟨a, ha, -, heq, h1, h2, h3, -⟩ := key v hv
      simp only [heq]
      exact ⟨h1, ⟨a, ha, h2⟩, h3⟩
    · obtain ⟨a, -, -, heq, -, -, -, hsub⟩ := key u hu
      obtain ⟨b, -, -, heq', -, -, -, hsub'⟩ := key v hv
      simp only [heq, heq']
      have hne : q u ≠ q v := by
        intro h
        exact huv (hst2 (q u) (hq u hu).1 u hu v hv (hq u hu).2 (h ▸ (hq v hv).2))
      exact Finset.disjoint_of_subset_left hsub (Finset.disjoint_of_subset_right hsub'
        (hQ₁.2 (hq u hu).1 (hq v hv).1 hne))
  -- tails
  have hTail : ∀ q : V → List V, (∀ v ∈ ends R, q v ∈ Q₂ ∧ v ∈ q v) →
      IsTailFamily D A R (fun v => densSuffixFrom (q v) v) := by
    intro q hq
    have key : ∀ v ∈ ends R, ∃ b ∈ A, EndsAt (q v) b ∧
        densSuffixFrom (q v) v = subpath (q v) v b ∧ IsPath D (subpath (q v) v b) ∧
        StartsAt (subpath (q v) v b) v ∧ EndsAt (subpath (q v) v b) b ∧
        (subpath (q v) v b).toFinset ⊆ (q v).toFinset := by
      intro v hv
      obtain ⟨hqv, hvq⟩ := hq v hv
      obtain ⟨b, hb, hqb⟩ := hQ₂A _ hqv
      have hP := hQ₂.1 _ hqv
      have hpre : v = b ∨ Precedes (q v) v b := by
        by_cases hvb : v = b
        · exact Or.inl hvb
        · exact Or.inr (Paper.Lib.EndsAt.precedes hqb hvq hvb)
      obtain ⟨h1, h2, h3, h4⟩ := h_sub V D (q v) v b hP hvq hpre
      refine ⟨b, hb, hqb, ?_, h1, h2, h3, h4.1⟩
      rw [Paper.Lib.subpath_eq_drop hP.2 hqb hvq]; rfl
    refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩
    · obtain ⟨b, hb, -, heq, h1, h2, h3, -⟩ := key v hv
      simp only [heq]
      exact ⟨h1, h2, ⟨b, hb, h3⟩⟩
    · obtain ⟨a, -, -, heq, -, -, -, hsub⟩ := key u hu
      obtain ⟨b, -, -, heq', -, -, -, hsub'⟩ := key v hv
      simp only [heq, heq']
      have hne : q u ≠ q v := by
        intro h
        exact huv (hen2 (q u) (hq u hu).1 u hu v hv (hq u hu).2 (h ▸ (hq v hv).2))
      exact Finset.disjoint_of_subset_left hsub (Finset.disjoint_of_subset_right hsub'
        (hQ₂.2 (hq u hu).1 (hq v hv).1 hne))
  refine ⟨⟨hR, ?_, ?_⟩, hHead, hTail⟩
  · classical
    have hc : ∀ v ∈ starts R, ∃ Q ∈ Q₁, v ∈ Q := hst1
    choose! q hq using hc
    exact ⟨_, hHead q (fun v hv => hq v hv)⟩
  · classical
    have hc : ∀ v ∈ ends R, ∃ Q ∈ Q₂, v ∈ Q := hen1
    choose! q hq using hc
    exact ⟨_, hTail q (fun v hv => hq v hv)⟩

/-- Line 5335: `𝓡` is anchored iff `D` has an `A`-`st(𝓡)`-linkage and an `en(𝓡)`-`A`-linkage of order
`|𝓡|`, and the paths of every such linkage can serve as the heads (tails). Counting: such a linkage has
`|𝓡|` distinct ends in `st(𝓡)`, which has `|𝓡|` elements (`sec_prelim_digraphs.linkage_card`). -/
theorem sec_anchor.anchored_iff_linkages (h_card : Paper.Statements.sec_prelim_digraphs.linkage_card) :
    Paper.Statements.sec_anchor.anchored_iff_linkages := by
  intro V _ D A _ _ R hR
  classical
  -- (2): heads from an `A`-`st(𝓡)`-linkage of order `|𝓡|`
  have h2 : ∀ H, IsXYLinkage D A (starts R) H → H.card = R.card →
      ∃ head, IsHeadFamily D A R head ∧ ∀ v ∈ starts R, head v ∈ H := by
    intro H hH hc
    have heq : ends H = starts R := by
      apply Finset.eq_of_subset_of_card_le (Paper.Lib.IsXYLinkage.ends_subset hH)
      rw [(h_card V D H hH.1).2, (h_card V D R hR).1, hc]
    have hex : ∀ v ∈ starts R, ∃ Q ∈ H, EndsAt Q v := by
      intro v hv
      rw [← heq] at hv
      exact Paper.Lib.mem_ends.1 hv
    choose! head hhead using hex
    refine ⟨head, ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩, fun v hv => (hhead v hv).1⟩
    · obtain ⟨hmem, hend⟩ := hhead v hv
      obtain ⟨⟨a, ha, hsa⟩, -⟩ := hH.2 _ hmem
      exact ⟨hH.1.1 _ hmem, ⟨a, ha, hsa⟩, hend⟩
    · have hne : head u ≠ head v := by
        intro h
        exact huv (Paper.Lib.EndsAt.unique (hhead u hu).2 (h ▸ (hhead v hv).2))
      exact hH.1.2 (hhead u hu).1 (hhead v hv).1 hne
  -- (3): tails from an `en(𝓡)`-`A`-linkage of order `|𝓡|`
  have h3 : ∀ T, IsXYLinkage D (ends R) A T → T.card = R.card →
      ∃ tail, IsTailFamily D A R tail ∧ ∀ v ∈ ends R, tail v ∈ T := by
    intro T hT hc
    have heq : starts T = ends R := by
      apply Finset.eq_of_subset_of_card_le (Paper.Lib.IsXYLinkage.starts_subset hT)
      rw [(h_card V D T hT.1).1, (h_card V D R hR).2, hc]
    have hex : ∀ v ∈ ends R, ∃ Q ∈ T, StartsAt Q v := by
      intro v hv
      rw [← heq] at hv
      exact Paper.Lib.mem_starts.1 hv
    choose! tail htail using hex
    refine ⟨tail, ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩, fun v hv => (htail v hv).1⟩
    · obtain ⟨hmem, hst⟩ := htail v hv
      obtain ⟨-, ⟨a, ha, hea⟩⟩ := hT.2 _ hmem
      exact ⟨hT.1.1 _ hmem, hst, ⟨a, ha, hea⟩⟩
    · have hne : tail u ≠ tail v := by
        intro h
        exact huv (Paper.Lib.StartsAt.unique (htail u hu).2 (h ▸ (htail v hv).2))
      exact hT.1.2 (htail u hu).1 (htail v hv).1 hne
  refine ⟨⟨?_, ?_⟩, h2, h3⟩
  · rintro ⟨-, ⟨head, hh⟩, ⟨tail, ht⟩⟩
    refine ⟨⟨(starts R).image head, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ⟨(ends R).image tail, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · intro Q hQ
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hQ
      exact (hh.1 v hv).1
    · intro Q hQ Q' hQ' hne
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
      exact hh.2 u hu v hv (fun h => hne (h ▸ rfl))
    · intro Q hQ
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hQ
      obtain ⟨-, ⟨a, ha, hsa⟩, hev⟩ := hh.1 v hv
      exact ⟨⟨a, ha, hsa⟩, ⟨v, hv, hev⟩⟩
    · rw [Finset.card_image_of_injOn, (h_card V D R hR).1]
      intro u hu v hv h
      exact Paper.Lib.EndsAt.unique (hh.1 u hu).2.2 (by simpa [h] using (hh.1 v hv).2.2)
    · intro Q hQ
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hQ
      exact (ht.1 v hv).1
    · intro Q hQ Q' hQ' hne
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
      exact ht.2 u hu v hv (fun h => hne (h ▸ rfl))
    · intro Q hQ
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hQ
      obtain ⟨-, hsv, ⟨a, ha, hea⟩⟩ := ht.1 v hv
      exact ⟨⟨v, hv, hsv⟩, ⟨a, ha, hea⟩⟩
    · rw [Finset.card_image_of_injOn, (h_card V D R hR).2]
      intro u hu v hv h
      exact Paper.Lib.StartsAt.unique (ht.1 u hu).2.1 (by simpa [h] using (ht.1 v hv).2.1)
  · rintro ⟨⟨H, hH, hHc⟩, ⟨T, hT, hTc⟩⟩
    obtain ⟨head, hh, -⟩ := h2 H hH hHc
    obtain ⟨tail, ht, -⟩ := h3 T hT hTc
    exact ⟨hR, ⟨head, hh⟩, ⟨tail, ht⟩⟩

/-! ### The return lemma: assembly -/

/-- `lem:return`, line 5356: (D1) gives `W` paths of `𝓨` with exactly one vertex in `A(S₁)`, and `W`
paths with exactly one vertex in `B(S_m)`; in particular these paths meet the two interfaces. -/
theorem lem_return.D1_suffices : Paper.Statements.lem_return.D1_suffices := by
  intro V _ D A w m p Y _ _ _ _ _ _ hD1
  obtain ⟨⟨X₁, hX₁, hc₁, h₁⟩, ⟨X₂, hX₂, hc₂, h₂⟩⟩ := hD1
  refine ⟨?_, ?_⟩
  · rw [← hc₁]
    apply Finset.card_le_card
    intro P hP
    refine Finset.mem_filter.2 ⟨hX₁ hP, ?_⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [h₁ P hP]; exact Nat.one_pos)
    rw [Finset.mem_inter, List.mem_toFinset] at hv
    exact ⟨v, hv.1, hv.2⟩
  · rw [← hc₂]
    apply Finset.card_le_card
    intro P hP
    refine Finset.mem_filter.2 ⟨hX₂ hP, ?_⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [h₂ P hP]; exact Nat.one_pos)
    rw [Finset.mem_inter, List.mem_toFinset] at hv
    exact ⟨v, hv.1, hv.2⟩

/-- Proof of `lem:return`, line 5363: consistent restrictions of `S₂, …, S_{m-1}` exist by
`rem:restrict` (`rem_restrict.exists`), applied to the subpath `S₂, …, S_{m-1}`, which is a path of
well-linked sets by `obs:wl-basic`(ii). -/
theorem lem_return.step_1 (h_ex : Paper.Statements.rem_restrict.exists)
    (h_sub : Paper.Statements.obs_wl_basic.ii) : Paper.Statements.lem_return.step_1 := by
  intro V _ D A w m p Y hS
  obtain ⟨-, -, hw, hm, hp, -, -, -⟩ := hS
  have hp' : IsWLPath D p (4 * w) 2 (m - 1) := h_sub V D p (4 * w) 1 m hp 2 (m - 1) (by omega)
    (by omega) (by omega)
  exact (h_ex V D p (4 * w) w 2 (m - 1) hp' hw (by omega)).2.1

/-- `lem:return` (lines 5352-5360), assembled from the steps of its proof: for `U`, `V` and `Z` as in
step 2, steps 4 and 5 give `|A₁|, |A₂| > |Z|`, and step 6 gives the `U`-`V`-path in `D - Z`; step 2 (Menger)
then makes every consistent restriction good. "In particular": a consistent restriction exists (step 1),
and renumbering its clusters `S₂, …, S_{m-1}` as `S₀, …, S_{m-3}` (`sec_prelim_wl.index_shift`) gives a good
path of length `m - 3`. -/
theorem lem_return (h1 : Paper.Statements.lem_return.step_1) (h2 : Paper.Statements.lem_return.step_2)
    (h4 : Paper.Statements.lem_return.step_4) (h5 : Paper.Statements.lem_return.step_5)
    (h6 : Paper.Statements.lem_return.step_6) (h_shift : Paper.Statements.sec_prelim_wl.index_shift) :
    Paper.Statements.lem_return := by
  intro V _ D A w m p Y hS
  have hgood : ∀ q : WLData V, IsConsistentRestriction p q (4 * w) w 2 (m - 1) →
      IsGoodWLPath D q w 2 (m - 1) := by
    apply h2 V D A w m p Y hS
    intro U hU X hX hUX hUw Z hZ
    have hA1 := (h4 V D A w m p Y hS U hU hUw Z hZ).2
    have hA2 := h5 V D A w m p Y hS X hX (hUX ▸ hUw) Z (hUX ▸ hZ)
    exact h6 V D A w m p Y hS U hU X hX hUX hUw Z hZ hA1 hA2
  refine ⟨hgood, ?_⟩
  obtain ⟨q, hq⟩ := h1 V D A w m p Y hS
  have hm : 3 ≤ m := hS.2.2.2.1
  obtain ⟨-, hq'⟩ := ((h_shift V D q w 2 (m - 1)).2.1).1 (hgood q hq)
  refine ⟨q.shift 2, ?_⟩
  rwa [show m - 3 = m - 1 - 2 by omega]

/-! ### The dense step -/

/-- Proof of `lem:dense-anchored`, lines 5423-5424: `𝓡` is anchored by (H2) and `𝓗` by (H1). -/
theorem lem_dense_anchored.step_5 (hH1 : Paper.Statements.item_H1) (hH2 : Paper.Statements.item_H2) :
    Paper.Statements.lem_dense_anchored.step_5 := by
  intro V _ D A hA hlink w ℓ δ _ _ _ Qs R c hQs hR _ _ _ hst hen H hH
  refine ⟨(hH2 V D A hA hlink R hR hst hen).1, ?_⟩
  have hsub : H ⊆ Qs := by rw [hH]; exact Finset.filter_subset _ _
  exact (hH1 V D A hA hlink Qs H (Paper.Lib.IsLinkage.subset hQs.1 hsub)
    (Paper.Lib.starts_mono hsub) (Paper.Lib.ends_mono hsub)).1 hQs

/-- Proof of `lem:dense-anchored`, line 5419 (the third hypothesis of `cor:timed-dense`): every path of `𝓗`
meets at least `δc` paths of `𝓡` (the choice of `𝓗`), so summing over `𝓗` (double counting of the meeting
pairs by their second coordinate, a general helper) gives at least `δc|𝓗|` meeting pairs. No hypothesis. -/
theorem lem_dense_anchored.step_pairs : Paper.Statements.lem_dense_anchored.step_pairs := by
  intro V _ D A _ _ w ℓ δ _ _ _ Qs R c _ _ _ _ _ _ _ H hH
  rw [Paper.Lib.AnchorPrep1.card_meetPairs, Nat.cast_sum, mul_comm (δ * c), ← nsmul_eq_mul,
    ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro Q hQ
  rw [hH] at hQ
  exact (Finset.mem_filter.1 hQ).2

/-- Proof of `lem:dense-anchored`, lines 5416-5420: `cor:timed-dense` with `w₀ = 4w`, `L = ℓ + 4`, `𝓣 = 𝓡`
and `𝓥 = 𝓗`; its hypothesis on the meeting pairs ("by the choice of `𝓗`, at least `δc|𝓗|` pairs of
`𝓡 × 𝓗` meet") is `lem_dense_anchored.step_pairs`. -/
theorem lem_dense_anchored.step_2 (h_cor : Paper.Statements.cor_timed_dense)
    (h_pairs : Paper.Statements.lem_dense_anchored.step_pairs) :
    Paper.Statements.lem_dense_anchored.step_2 := by
  intro V _ D A hA hlink w ℓ δ hw hℓ hδ Qs R c hQs hR hmin hc hn hst hen H hH hγ
  have hsub : H ⊆ Qs := by rw [hH]; exact Finset.filter_subset _ _
  have hmeet : δ * (R.card : ℝ) * H.card ≤ ((meetPairs R H).card : ℝ) := by
    rw [hc]
    exact h_pairs V D A hA hlink w ℓ δ hw hℓ hδ Qs R c hQs hR hmin hc hn hst hen H hH
  have hT : SubpathsOfDistinct R R :=
    ⟨id, fun P hP => ⟨hP, Paper.Lib.AnchorPrep1.isSubpath_self (hR.1 P hP).2
      (Paper.Lib.IsPath.ne_nil (hR.1 P hP))⟩, Set.injOn_id _⟩
  have hC : SubpathsOfDistinct H Qs :=
    ⟨id, fun P hP => ⟨hsub hP, Paper.Lib.AnchorPrep1.isSubpath_self (hQs.1.1 P (hsub hP)).2
      (Paper.Lib.IsPath.ne_nil (hQs.1.1 P (hsub hP)))⟩, Set.injOn_id _⟩
  obtain ⟨p, hp, hE⟩ := h_cor (4 * w) (ℓ + 4) δ (by omega) (by omega) hδ V D Qs R R H c
    ⟨hR, hQs.1, hmin⟩ hc hT hC (by rw [hc]; exact hn) hγ hmeet
  refine ⟨p, by simpa using hp, ?_⟩
  rcases hE with h | h
  · exact Or.inl (by simpa using h.1)
  · exact Or.inr (by simpa using h.1)

/-- `lem:dense-anchored` (lines 5408-5413), assembled from the steps of its proof: step 2 gives a path of
well-linked sets in `D(𝓡 ∪ 𝓗)` with (D1) for `𝓨 ∈ {𝓡, 𝓗}`; it is a path in `D` (`obs:wl-basic`(iii));
`𝓨` is anchored (step 5); (D1) gives the counting hypotheses of the return lemma
(`lem_return.D1_suffices`); the return lemma with `m = ℓ + 3` gives a good path of length `ℓ`. Tacit use of
a Section 3.1 claim (hypothesis): `sec_prelim_digraphs.path_subgraph` ("By obs:wl-basic(wl-super), this
path of well-linked sets is also one in `D`" needs `D(𝓡 ∪ 𝓗) ⊆ D`: each path, regarded as a subgraph, is a
subgraph of `D`). -/
theorem lem_dense_anchored (h2 : Paper.Statements.lem_dense_anchored.step_2)
    (h5 : Paper.Statements.lem_dense_anchored.step_5) (hD1 : Paper.Statements.lem_return.D1_suffices)
    (h_iii : Paper.Statements.obs_wl_basic.iii) (h_ret : Paper.Statements.lem_return)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.lem_dense_anchored := by
  intro V _ D A hA hlink w ℓ δ hw hℓ hδ Qs R c hQs hR hmin hc hn hst hen hγ
  set H := Qs.filter (fun Q => δ * c ≤ meetCount Q R) with hH
  obtain ⟨p, hp, hE⟩ := h2 V D A hA hlink w ℓ δ hw hℓ hδ Qs R c hQs hR hmin hc hn hst hen H rfl hγ
  obtain ⟨hRa, hHa⟩ := h5 V D A hA hlink w ℓ δ hw hℓ hδ Qs R c hQs hR hmin hc hn hst hen H rfl
  have hsubD : (linkGraph (R ∪ H)).IsSubgraph D := by
    apply Paper.Lib.linkGraph_isSubgraph hps
    intro Q hQ
    rcases Finset.mem_union.1 hQ with hQ | hQ
    · exact hR.1 Q hQ
    · exact hQs.1.1 Q (Finset.filter_subset _ _ hQ)
  have hpD : IsWLPath D p (4 * w) 1 (ℓ + 3) := (h_iii V D _ p (4 * w) 1 (ℓ + 3) hsubD).1 hp
  have key : ∀ Y, IsAnchored D A Y → EnteredD1 p (4 * w) 1 (ℓ + 3) Y → HasGoodWLPath D w ℓ := by
    intro Y hY hY1
    obtain ⟨h1, h2'⟩ := hD1 V D A w (ℓ + 3) p Y hA hlink hw (by omega) hpD hY hY1
    have := (h_ret V D A w (ℓ + 3) p Y ⟨hA, hlink, hw, by omega, hpD, hY, h1, h2'⟩).2
    simpa using this
  rcases hE with h | h
  · exact key R hRa h
  · exact key H hHa h

/-! ### The return lemma: the steps of the proof -/

/-- Proof of `lem:return`, lines 5364-5366: every consistent restriction of `S₂, …, S_{m-1}` is a path of
well-linked sets of width `w` (`rem:restrict`, applied to the subpath `S₂, …, S_{m-1}`, a path of well-linked
sets by `obs:wl-basic`(ii)); for `U ⊆ B'(S_{m-1}) ⊆ B(S_{m-1})`, `V ⊆ A'(S₂) ⊆ A(S₂)` with `|U| = |V| ≤ w`, no
set of fewer than `|U|` vertices separates `U` from `V` (by the hypothesis), so Menger's Theorem gives a
`U`-`V`-linkage of order `|U|`. -/
theorem lem_return.step_2 (h_rr : Paper.Statements.rem_restrict) (h_sub : Paper.Statements.obs_wl_basic.ii)
    (h_men : Paper.Statements.prop_menger) : Paper.Statements.lem_return.step_2 := by
  intro V _ D A w m p Y hS hH q hq
  obtain ⟨-, -, hw, hm, hp, -, -, -⟩ := hS
  have hp' : IsWLPath D p (4 * w) 2 (m - 1) :=
    h_sub V D p (4 * w) 1 m hp 2 (m - 1) (by omega) (by omega) (by omega)
  obtain ⟨hq', -, -⟩ := h_rr V D p q (4 * w) w 2 (m - 1) hp' hq
  refine ⟨hq', ?_⟩
  intro U hU X hX hUX
  obtain ⟨-, -, -, hqA, -, hqB, hqBc, -⟩ := hq
  have hUB : U ⊆ p.B (m - 1) := hU.trans hqB
  have hXA : X ⊆ p.A 2 := hX.trans hqA
  have hUw : U.card ≤ w := (Finset.card_le_card hU).trans hqBc.le
  have hUD : U ⊆ D.verts := hUB.trans ((hp.2.2.2.2.1 (m - 1) (by omega) (by omega)).2.1.trans
    (hp.2.2.1 (m - 1) (by omega) (by omega)).1)
  have hXD : X ⊆ D.verts := hXA.trans ((hp.2.2.2.2.1 2 (by omega) (by omega)).1.trans
    (hp.2.2.1 2 (by omega) (by omega)).1)
  obtain ⟨R, hR, hRc⟩ := (h_men V D U X U.card hUD hXD).2 (fun Z _ hsep => by
    by_contra hlt
    obtain ⟨Q, hQ, hQxy⟩ := hH U hUB X hXA hUX hUw Z (not_le.1 hlt)
    exact hsep Q hQ hQxy)
  exact ⟨R, hR, hRc⟩

/-- Proof of `lem:return`, lines 5386-5389: if `A₁ ∩ A₂ ≠ ∅`, a path from `U` to a common vertex followed by a
path from it to `V` is a walk in `D - Z`; otherwise the linked set `A` gives `z + 1` disjoint paths from
vertices of `A₁` to vertices of `A₂`, one of which avoids `Z`, and it is concatenated with paths in `D - Z`
from `U` to its start and from its end to `V`. In both cases a walk from `U` to `V` in `D - Z` gives a path
(`obs:walk-path`). Concatenations of walks are walks (`sec_prelim_digraphs.concat_wd`). -/
theorem lem_return.step_6 (h_wp : Paper.Statements.obs_walk_path)
    (h_cat : Paper.Statements.sec_prelim_digraphs.concat_wd) : Paper.Statements.lem_return.step_6 := by
  intro V _ D A w m p Y hS U hU X hX hUX hUw Z hZ hA1 hA2
  obtain ⟨-, hlink, -⟩ := hS
  classical
  have finish : ∀ (W : List V) (u x : V), IsWalk (D.deleteVerts Z) W → u ∈ U → x ∈ X →
      StartsAt W u → EndsAt W x → ∃ Q, IsPath (D.deleteVerts Z) Q ∧ IsXYPath U X Q := by
    intro W u x hW hu hx hWu hWx
    obtain ⟨Q, hQ, hQu, hQx, -⟩ := h_wp V _ W u x hW hWu hWx
    exact ⟨Q, hQ, ⟨u, hu, hQu⟩, ⟨x, hx, hQx⟩⟩
  have memA1 : ∀ a ∈ reachableFromIn D Z U A, a ∈ A ∧ ∃ u ∈ U, Reachable (D.deleteVerts Z) u a :=
    fun a ha => Finset.mem_filter.1 ha
  have memA2 : ∀ a ∈ reachingIn D Z X A, a ∈ A ∧ ∃ x ∈ X, Reachable (D.deleteVerts Z) a x :=
    fun a ha => Finset.mem_filter.1 ha
  by_cases hint : (reachableFromIn D Z U A ∩ reachingIn D Z X A).Nonempty
  · obtain ⟨a, ha⟩ := hint
    rw [Finset.mem_inter] at ha
    obtain ⟨-, u, hu, Q1, hQ1, hQ1u, hQ1a⟩ := memA1 a ha.1
    obtain ⟨-, x, hx, Q2, hQ2, hQ2a, hQ2x⟩ := memA2 a ha.2
    obtain ⟨hW, hWs, hWe⟩ := h_cat V (D.deleteVerts Z) Q1 Q2 a hQ1.1 hQ2.1 hQ1a hQ2a
    exact finish _ u x hW hu hx (hWs u hQ1u) (hWe x hQ2x)
  · have hdis : Disjoint (reachableFromIn D Z U A) (reachingIn D Z X A) :=
      Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 hint)
    obtain ⟨A1', hA1', hA1'c⟩ := Finset.exists_subset_card_eq
      (show Z.card + 1 ≤ (reachableFromIn D Z U A).card by omega)
    obtain ⟨A2', hA2', hA2'c⟩ := Finset.exists_subset_card_eq
      (show Z.card + 1 ≤ (reachingIn D Z X A).card by omega)
    obtain ⟨R, hR, hRc⟩ := hlink A1' (fun a ha => (memA1 a (hA1' ha)).1) A2'
      (fun a ha => (memA2 a (hA2' ha)).1)
      (Finset.disjoint_of_subset_left hA1' (Finset.disjoint_of_subset_right hA2' hdis))
      (by rw [hA1'c, hA2'c])
    obtain ⟨P, hP, hPZ⟩ := Paper.Lib.AnchorPrep1.exists_avoid_of_card_lt hR.1
      (show Z.card < R.card by rw [hRc, hA1'c]; omega)
    obtain ⟨⟨s, hs, hPs⟩, ⟨t, ht, hPt⟩⟩ := hR.2 P hP
    obtain ⟨-, u, hu, Q1, hQ1, hQ1u, hQ1s⟩ := memA1 s (hA1' hs)
    obtain ⟨-, x, hx, Q2, hQ2, hQ2t, hQ2x⟩ := memA2 t (hA2' ht)
    have hPD : IsPath (D.deleteVerts Z) P := Paper.Lib.isPath_deleteVerts_iff.2
      ⟨hR.1.1 P hP, fun v hv hvZ => Finset.disjoint_left.1 hPZ (List.mem_toFinset.2 hv) hvZ⟩
    obtain ⟨hW1, hW1s, hW1e⟩ := h_cat V (D.deleteVerts Z) Q1 P s hQ1.1 hPD.1 hQ1s hPs
    obtain ⟨hW, hWs, hWe⟩ := h_cat V (D.deleteVerts Z) (concat Q1 P) Q2 t hW1 hQ2.1 (hW1e t hPt) hQ2t
    exact finish _ u x hW hu hx (hWs u (hW1s u hQ1u)) (hWe x hQ2x)

/-- Proof of `lem:return`, lines 5369-5374: if more than `z = |Z|` vertices of `B(S_m)` were unreachable from
`U` in `D - Z`, choose `z + 1` of them and `z + 1` vertices of `U`. Every vertex of `U ⊆ B(S_{m-1})` starts a
path of `𝓟_{m-1}` (`obs:full-linkage`), and the `z + 1` paths starting at the chosen vertices have `z + 1`
distinct ends (`sec_prelim_digraphs.linkage_card`) in `A(S_m)`; as `A(S_m)` is well-linked to `B(S_m)` in `S_m`,
a linkage of order `z + 1` in `S_m` joins these ends to the chosen vertices of `B(S_m)`. The paths of `𝓟_{m-1}`
meet `S_m` only in their ends (`obs:wl-basic`(i)), so the two linkages can be concatenated (`obs:concat`), and
one of the `z + 1` disjoint concatenated paths avoids `Z`: its end is reachable from `U` in `D - Z`. -/
theorem lem_return.step_3 (h_full : Paper.Statements.obs_full_linkage)
    (h_wl : Paper.Statements.obs_wl_basic.i) (h_cat : Paper.Statements.obs_concat)
    (h_card : Paper.Statements.sec_prelim_digraphs.linkage_card) : Paper.Statements.lem_return.step_3 := by
  intro V _ D A w m p Y hS U hU hUw Z hZ B' hB' hunr
  classical
  obtain ⟨-, -, hw, hm, hp, -, -, -⟩ := hS
  by_contra hlt
  have hlt := not_le.1 hlt
  obtain ⟨U2, hU2, hU2c⟩ := Finset.exists_subset_card_eq (show Z.card + 1 ≤ U.card by omega)
  obtain ⟨B2, hB2, hB2c⟩ := Finset.exists_subset_card_eq (show Z.card + 1 ≤ B'.card by omega)
  have hi : m - 1 + 1 = m := by omega
  obtain ⟨hPxy, hPc, hPint⟩ := hp.2.2.2.2.2.2 (m - 1) (by omega) (by omega)
  rw [hi] at hPxy hPint
  have hcl := hp.2.2.2.2.1
  obtain ⟨-, hBm1, -, -, hBm1c, -⟩ := hcl (m - 1) (by omega) (by omega)
  obtain ⟨hAm, hBm, -, hAmc, hBmc, hWm⟩ := hcl m (by omega) le_rfl
  obtain ⟨hst, hen⟩ := h_full V D (p.B (m - 1)) (p.A m) (4 * w) (p.P (m - 1)) hBm1c hAmc hPxy hPc
  -- the paths of `𝓟_{m-1}` starting in `U₂`
  set P2 := (p.P (m - 1)).filter (fun Q => ∃ u ∈ U2, StartsAt Q u)
  have hP2l : IsLinkage D P2 := Paper.Lib.IsLinkage.subset hPxy.1 (Finset.filter_subset _ _)
  have hP2s : starts P2 = U2 := by
    ext u
    rw [Paper.Lib.mem_starts]
    constructor
    · rintro ⟨Q, hQ, hQu⟩
      obtain ⟨u', hu', hQu'⟩ := (Finset.mem_filter.1 hQ).2
      rwa [Paper.Lib.StartsAt.unique hQu hQu']
    · intro hu
      have : u ∈ starts (p.P (m - 1)) := by rw [hst]; exact hU (hU2 hu)
      obtain ⟨Q, hQ, hQu⟩ := Paper.Lib.mem_starts.1 this
      exact ⟨Q, Finset.mem_filter.2 ⟨hQ, u, hu, hQu⟩, hQu⟩
  have hP2c : P2.card = Z.card + 1 := by rw [← (h_card V D P2 hP2l).1, hP2s, hU2c]
  have hE2c : (ends P2).card = Z.card + 1 := by rw [(h_card V D P2 hP2l).2, hP2c]
  have hE2A : ends P2 ⊆ p.A m := by
    rw [← hen]; exact Paper.Lib.ends_mono (Finset.filter_subset _ _)
  -- the linkage in `S_m`
  obtain ⟨T, hT, hTc⟩ := hWm (ends P2) hE2A B2 (hB2.trans hB') (by rw [hE2c, hB2c])
  obtain ⟨hTs, hTe⟩ := h_full V (p.S m) (ends P2) B2 (Z.card + 1) T hE2c hB2c hT (by rw [hTc, hE2c])
  have hTl : IsLinkage D T := Paper.Lib.IsLinkage.mono (hp.2.2.1 m (by omega) le_rfl) hT.1
  -- concatenation
  set L : ℕ → Finset (List V) := fun c => if c = 1 then P2 else T with hL
  have hL1 : L 1 = P2 := by simp [hL]
  have hL2 : L 2 = T := by simp [hL]
  have hconc : IsConcatenable D L 2 := by
    refine ⟨by norm_num, fun c hc1 hc2 => ?_, fun c hc1 hc2 => ?_, fun c c' hc1 hc2 hc1' hc2' hcc => ?_⟩
    · rcases (show c = 1 ∨ c = 2 by omega) with rfl | rfl
      · exact ⟨hL1 ▸ hP2l, rfl⟩
      · rw [hL2, hL1]; exact ⟨hTl, by rw [hTc, hE2c, hP2c]⟩
    · obtain rfl : c = 1 := by omega
      rw [hL1, show (1 : ℕ) + 1 = 2 from rfl, hL2]
      refine ⟨hTs.symm, ?_⟩
      ext v
      rw [Finset.mem_inter]
      constructor
      · rintro ⟨hv1, hv2⟩
        obtain ⟨Q, hQ, hvQ⟩ := Paper.Lib.mem_linkVerts.1 hv1
        obtain ⟨R, hR, hvR⟩ := Paper.Lib.mem_linkVerts.1 hv2
        have hvS : v ∈ (p.S m).verts := Paper.Lib.IsPath.mem_verts (hT.1.1 R hR) hvR
        have hQP : Q ∈ p.P (m - 1) := (Finset.mem_filter.1 hQ).1
        obtain ⟨hQ1, hQ2, hQ3⟩ := hPint Q hQP
        have hiff := (h_wl V D p (4 * w) 1 m ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩ (m - 1)
          (by omega) (by omega) Q (hPxy.1.1 Q hQP) (by rw [hi]; exact hPxy.2 Q hQP)).1
        rw [hi] at hiff
        have hmo := hiff.1 ⟨hQ1, hQ2, hQ3⟩
        obtain ⟨y, hy⟩ := Paper.Lib.exists_endsAt (Paper.Lib.IsLinkage.ne_nil hP2l hQ)
        have h2 := ((h_wl V D p (4 * w) 1 m ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩ (m - 1)
          (by omega) (by omega) Q (hPxy.1.1 Q hQP) (by rw [hi]; exact hPxy.2 Q hQP)).2 hmo).2 y hy
        rw [hi] at h2
        have : v ∈ Q.toFinset ∩ (p.S m).verts := Finset.mem_inter.2 ⟨List.mem_toFinset.2 hvQ, hvS⟩
        rw [h2, Finset.mem_singleton] at this
        subst this
        exact Paper.Lib.mem_ends_of_endsAt hQ hy
      · intro hv
        exact ⟨Paper.Lib.ends_subset_linkVerts hv, by rw [hTs.symm] at hv; exact Paper.Lib.starts_subset_linkVerts hv⟩
    · omega
  set K := P2.biUnion (fun Q => (T.filter (fun R => ∃ v, EndsAt Q v ∧ StartsAt R v)).image (concat Q))
  have hK : ∀ P0, P0 ∈ K ↔ ∃ q, IsPieceSeq L 2 q ∧ P0 = concatPieces q 2 := by
    intro P0
    constructor
    · intro h
      obtain ⟨Q, hQ, hP0⟩ := Finset.mem_biUnion.1 h
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hP0
      obtain ⟨hRT, hQR⟩ := Finset.mem_filter.1 hR
      refine ⟨fun c => if c = 1 then Q else R, ⟨by simp [hL1, hQ], fun c hc1 hc2 => ?_⟩, by simp [concatPieces]⟩
      obtain rfl : c = 1 := by omega
      simp only [show (1 : ℕ) + 1 = 2 from rfl, show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
      exact ⟨hL2 ▸ hRT, hQR⟩
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      obtain ⟨hq2T, hlink⟩ := hq2 1 le_rfl (by norm_num)
      rw [hL1] at hq1
      rw [show (1 : ℕ) + 1 = 2 from rfl, hL2] at hq2T
      exact Finset.mem_biUnion.2 ⟨q 1, hq1, Finset.mem_image.2 ⟨q 2, Finset.mem_filter.2 ⟨hq2T, hlink⟩,
        by simp [concatPieces]⟩⟩
  obtain ⟨hKl, hKc, hKs, hKe, -⟩ := h_cat V D L 2 K hconc hK
  rw [hL1] at hKc hKs
  rw [hL2] at hKe
  obtain ⟨P0, hP0, hP0Z⟩ := Paper.Lib.AnchorPrep1.exists_avoid_of_card_lt hKl
    (show Z.card < K.card by rw [hKc, hP2c]; omega)
  obtain ⟨s, hs⟩ := Paper.Lib.exists_startsAt (Paper.Lib.IsLinkage.ne_nil hKl hP0)
  obtain ⟨e, he⟩ := Paper.Lib.exists_endsAt (Paper.Lib.IsLinkage.ne_nil hKl hP0)
  have hsU : s ∈ U2 := by rw [← hP2s, ← hKs]; exact Paper.Lib.mem_starts_of_startsAt hP0 hs
  have heB : e ∈ B2 := by rw [← hTe, ← hKe]; exact Paper.Lib.mem_ends_of_endsAt hP0 he
  have hP0D : IsPath (D.deleteVerts Z) P0 := Paper.Lib.isPath_deleteVerts_iff.2
    ⟨hKl.1 P0 hP0, fun v hv hvZ => Finset.disjoint_left.1 hP0Z (List.mem_toFinset.2 hv) hvZ⟩
  exact hunr e (hB2 heB) ⟨s, hU2 hsU, P0, hP0D, hs, he⟩

/-- Proof of `lem:return`, lines 5376-5382: choose `W = 4w` paths of `𝓨` meeting `B(S_m)` and on each a vertex
of `B(S_m)`; discard the paths whose chosen vertex is unreachable from `U` in `D - Z` (at most `z`, by step 3;
the chosen vertices are distinct as the paths are disjoint), those that meet `Z` (at most `z`, the paths are
disjoint), and those whose tail meets `Z` (at most `z`, distinct paths have distinct ends,
`sec_prelim_digraphs.linkage_distinct_ends`, and the tails at distinct ends are disjoint). For each remaining
path, a path in `D - Z` from `U` to its chosen vertex, the rest of the path (`sec_prelim_digraphs.subpath_wd`)
and its tail form a walk in `D - Z` (`sec_prelim_digraphs.concat_wd`) to a vertex of `A`, so this vertex is
reachable (`obs:walk-path`); these vertices are distinct, so `|A₁| ≥ W - 3z > z`. -/
theorem lem_return.step_4 (h3 : Paper.Statements.lem_return.step_3) (h_wp : Paper.Statements.obs_walk_path)
    (h_de : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends)
    (h_sub : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (h_cat : Paper.Statements.sec_prelim_digraphs.concat_wd) : Paper.Statements.lem_return.step_4 := by
  intro V _ D A w m p Y hS U hU hUw Z hZ
  classical
  have hS' := hS
  obtain ⟨-, -, hw, hm, hp, ⟨hYl, -, tail, htail⟩, -, hmeet⟩ := hS'
  set Ym := Y.filter (fun Q => ∃ v ∈ Q, v ∈ p.B m) with hYm
  have hYmc : 4 * w ≤ Ym.card := hmeet
  have hYmY : Ym ⊆ Y := Finset.filter_subset _ _
  obtain ⟨Q0, hQ0⟩ : Ym.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨v0, -⟩ := (Finset.mem_filter.1 hQ0).2
  have : Nonempty V := ⟨v0⟩
  -- chosen vertices of `B(S_m)`, ends of the paths, ends of the tails
  have hc : ∀ Q ∈ Ym, ∃ v, v ∈ Q ∧ v ∈ p.B m := fun Q hQ => (Finset.mem_filter.1 hQ).2
  choose! c hcQ using hc
  have he : ∀ Q ∈ Y, ∃ v, EndsAt Q v := fun Q hQ => Paper.Lib.exists_endsAt (Paper.Lib.IsLinkage.ne_nil hYl hQ)
  choose! en hen using he
  have ha : ∀ Q ∈ Y, ∃ a, a ∈ A ∧ EndsAt (tail (en Q)) a := fun Q hQ => by
    obtain ⟨-, -, a, haA, hae⟩ := htail.1 (en Q) (Paper.Lib.mem_ends_of_endsAt hQ (hen Q hQ))
    exact ⟨a, haA, hae⟩
  choose! a haQ using ha
  have hen_inj : ∀ Q ∈ Y, ∀ Q' ∈ Y, Q ≠ Q' → en Q ≠ en Q' := fun Q hQ Q' hQ' hne h =>
    (h_de V D Y hYl Q hQ Q' hQ' hne).2 (en Q) (hen Q hQ) (h ▸ hen Q' hQ')
  have htail_dis : ∀ Q ∈ Y, ∀ Q' ∈ Y, Q ≠ Q' → Disjoint (tail (en Q)).toFinset (tail (en Q')).toFinset :=
    fun Q hQ Q' hQ' hne => htail.2 _ (Paper.Lib.mem_ends_of_endsAt hQ (hen Q hQ)) _
      (Paper.Lib.mem_ends_of_endsAt hQ' (hen Q' hQ')) (hen_inj Q hQ Q' hQ' hne)
  -- the three kinds of discarded paths
  set D1 := Ym.filter (fun Q => ¬ ∃ u ∈ U, Reachable (D.deleteVerts Z) u (c Q))
  set D2 := Ym.filter (fun Q => ¬ Disjoint Q.toFinset Z)
  set D3 := Ym.filter (fun Q => ¬ Disjoint (tail (en Q)).toFinset Z)
  have hD1 : D1.card ≤ Z.card := by
    have hinj : Set.InjOn c (D1 : Set (List V)) := by
      intro Q hQ Q' hQ' h
      have hQ1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hQ)).1
      have hQ1' := (Finset.mem_filter.1 (Finset.mem_coe.1 hQ')).1
      by_contra hne
      exact Finset.disjoint_left.1 (hYl.2 (hYmY hQ1) (hYmY hQ1') hne)
        (List.mem_toFinset.2 (hcQ Q hQ1).1) (List.mem_toFinset.2 (h ▸ (hcQ Q' hQ1').1))
    rw [← Finset.card_image_of_injOn hinj]
    refine h3 V D A w m p Y hS U hU hUw Z hZ _ (fun b hb => ?_) (fun b hb => ?_)
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hb
      exact (hcQ Q (Finset.mem_filter.1 hQ).1).2
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hb
      exact (Finset.mem_filter.1 hQ).2
  have hD2 : D2.card ≤ Z.card :=
    Paper.Lib.AnchorPrep1.card_filter_meets_le Ym id
      (fun Q hQ Q' hQ' hne => hYl.2 (hYmY hQ) (hYmY hQ') hne) Z
  have hD3 : D3.card ≤ Z.card :=
    Paper.Lib.AnchorPrep1.card_filter_meets_le Ym (fun Q => tail (en Q))
      (fun Q hQ Q' hQ' hne => htail_dis Q (hYmY hQ) Q' (hYmY hQ') hne) Z
  -- the remaining paths
  set Rem := Ym.filter (fun Q => (∃ u ∈ U, Reachable (D.deleteVerts Z) u (c Q)) ∧
    Disjoint Q.toFinset Z ∧ Disjoint (tail (en Q)).toFinset Z)
  have hsplit := Finset.card_filter_add_card_filter_not (s := Ym) (fun Q =>
    (∃ u ∈ U, Reachable (D.deleteVerts Z) u (c Q)) ∧ Disjoint Q.toFinset Z ∧
      Disjoint (tail (en Q)).toFinset Z)
  have hbad : (Ym.filter (fun Q => ¬ ((∃ u ∈ U, Reachable (D.deleteVerts Z) u (c Q)) ∧
      Disjoint Q.toFinset Z ∧ Disjoint (tail (en Q)).toFinset Z))).card ≤ D1.card + D2.card + D3.card := by
    refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    intro Q hQ
    obtain ⟨hQY, hQn⟩ := Finset.mem_filter.1 hQ
    simp only [Finset.mem_union, Finset.mem_filter, D1, D2, D3]
    by_cases h1 : ∃ u ∈ U, Reachable (D.deleteVerts Z) u (c Q)
    · by_cases h2 : Disjoint Q.toFinset Z
      · exact Or.inr ⟨hQY, fun h3' => hQn ⟨h1, h2, h3'⟩⟩
      · exact Or.inl (Or.inr ⟨hQY, h2⟩)
    · exact Or.inl (Or.inl ⟨hQY, h1⟩)
  -- the remaining paths give distinct reachable vertices of `A`
  have hainj : Set.InjOn a (Rem : Set (List V)) := by
    intro Q hQ Q' hQ' h
    have hQY := hYmY (Finset.mem_filter.1 (Finset.mem_coe.1 hQ)).1
    have hQY' := hYmY (Finset.mem_filter.1 (Finset.mem_coe.1 hQ')).1
    by_contra hne
    exact Finset.disjoint_left.1 (htail_dis Q hQY Q' hQY' hne)
      (List.mem_toFinset.2 (Paper.Lib.EndsAt.mem (haQ Q hQY).2))
      (List.mem_toFinset.2 (h ▸ Paper.Lib.EndsAt.mem (haQ Q' hQY').2))
  have hasub : Rem.image a ⊆ reachableFromIn D Z U A := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hQm, ⟨u, hu, W1, hW1, hW1u, hW1c⟩, hQZ, htZ⟩ := Finset.mem_filter.1 hQ
    have hQY := hYmY hQm
    have hQp := hYl.1 Q hQY
    have hcQ' := (hcQ Q hQm).1
    have hpre : c Q = en Q ∨ Precedes Q (c Q) (en Q) := by
      by_cases h : c Q = en Q
      · exact Or.inl h
      · exact Or.inr (Paper.Lib.EndsAt.precedes (hen Q hQY) hcQ' h)
    obtain ⟨hsp, hsps, hspe, hspg⟩ := h_sub V D Q (c Q) (en Q) hQp hcQ' hpre
    have hspZ : IsPath (D.deleteVerts Z) (subpath Q (c Q) (en Q)) := Paper.Lib.isPath_deleteVerts_iff.2
      ⟨hsp, fun v hv hvZ => Finset.disjoint_left.1 hQZ (hspg.1 (List.mem_toFinset.2 hv)) hvZ⟩
    obtain ⟨htp, hts, -⟩ := htail.1 (en Q) (Paper.Lib.mem_ends_of_endsAt hQY (hen Q hQY))
    have htZ' : IsPath (D.deleteVerts Z) (tail (en Q)) := Paper.Lib.isPath_deleteVerts_iff.2
      ⟨htp, fun v hv hvZ => Finset.disjoint_left.1 htZ (List.mem_toFinset.2 hv) hvZ⟩
    obtain ⟨hW2, hW2s, hW2e⟩ := h_cat V (D.deleteVerts Z) W1 _ (c Q) hW1.1 hspZ.1 hW1c hsps
    obtain ⟨hW3, hW3s, hW3e⟩ := h_cat V (D.deleteVerts Z) _ _ (en Q) hW2 htZ'.1 (hW2e _ hspe) hts
    obtain ⟨P, hP, hPs, hPe, -⟩ := h_wp V _ _ u (a Q) hW3 (hW3s u (hW2s u hW1u)) (hW3e _ (haQ Q hQY).2)
    exact Finset.mem_filter.2 ⟨(haQ Q hQY).1, u, hu, P, hP, hPs, hPe⟩
  have hA1 : Rem.card ≤ (reachableFromIn D Z U A).card := by
    rw [← Finset.card_image_of_injOn hainj]; exact Finset.card_le_card hasub
  have hRem : Rem.card = (Ym.filter (fun Q => (∃ u ∈ U, Reachable (D.deleteVerts Z) u (c Q)) ∧
      Disjoint Q.toFinset Z ∧ Disjoint (tail (en Q)).toFinset Z)).card := rfl
  refine ⟨by omega, by omega⟩

/-- Proof of `lem:return`, lines 5383-5384: the same argument (step 4) in `D^rev`, for the reversed path of
well-linked sets (`lem:reverse`) and the reversed linkage `𝓨^rev`, which is anchored in `D^rev` with the
reversed tails as heads and the reversed heads as tails (`sec_prelim_digraphs.rev_path`,
`sec_prelim_digraphs.linkage_rev`; `A` is linked in `D^rev` by `sec_prelim_digraphs.linkage_rev`), with `V`
and `S₁` in place of `U` and `S_m`. A vertex of `A` reachable from `V` in `D^rev - Z` reaches `V` in `D - Z`
(reverse the path, `sec_prelim_digraphs.rev_path`). -/
theorem lem_return.step_5 (h_rev : Paper.Statements.lem_reverse) (h4 : Paper.Statements.lem_return.step_4)
    (h_lr : Paper.Statements.sec_prelim_digraphs.linkage_rev)
    (h_rp : Paper.Statements.sec_prelim_digraphs.rev_path) : Paper.Statements.lem_return.step_5 := by
  intro V _ D A w m p Y hS X hX hXw Z hZ
  classical
  obtain ⟨hA, hlink, hw, hm, hp, ⟨hYl, ⟨head, hhead⟩, ⟨tail, htail⟩⟩, hm1, hm2⟩ := hS
  -- the reversed setting
  have hlink' : IsLinkedSet D.rev A := by
    intro X₁ hX₁ X₂ hX₂ hdis hc
    obtain ⟨R, hR, hRc⟩ := hlink X₂ hX₂ X₁ hX₁ hdis.symm hc.symm
    obtain ⟨hR', hR'c, -⟩ := h_lr V D X₂ X₁ R hR
    exact ⟨linkRev R, hR', by rw [hR'c, hRc, hc]⟩
  have hYl' : IsLinkage D.rev (linkRev Y) :=
    (h_lr V D (starts Y) (ends Y) Y (Paper.Lib.IsLinkage.isXYLinkage_starts_ends hYl)).1.1
  have hhead' : IsHeadFamily D.rev A (linkRev Y) (fun v => walkRev (tail v)) := by
    rw [IsHeadFamily, Paper.Lib.starts_linkRev]
    refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩
    · obtain ⟨htp, hts, a, haA, hae⟩ := htail.1 v hv
      obtain ⟨h1, h2, h3, -, -⟩ := h_rp V D (tail v) htp
      exact ⟨h1, ⟨a, haA, (h2 a).2 hae⟩, (h3 v).2 hts⟩
    · obtain ⟨-, -, -, h4, -⟩ := h_rp V D (tail u) (htail.1 u hu).1
      obtain ⟨-, -, -, h4', -⟩ := h_rp V D (tail v) (htail.1 v hv).1
      rw [h4, h4']
      exact htail.2 u hu v hv huv
  have htail' : IsTailFamily D.rev A (linkRev Y) (fun v => walkRev (head v)) := by
    rw [IsTailFamily, Paper.Lib.ends_linkRev]
    refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩
    · obtain ⟨hhp, ⟨a, haA, has⟩, hhe⟩ := hhead.1 v hv
      obtain ⟨h1, h2, h3, -, -⟩ := h_rp V D (head v) hhp
      exact ⟨h1, (h2 v).2 hhe, ⟨a, haA, (h3 a).2 has⟩⟩
    · obtain ⟨-, -, -, h4, -⟩ := h_rp V D (head u) (hhead.1 u hu).1
      obtain ⟨-, -, -, h4', -⟩ := h_rp V D (head v) (hhead.1 v hv).1
      rw [h4, h4']
      exact hhead.2 u hu v hv huv
  have hA1 : (p.reverse 1 m).A 1 = p.B m := by
    simp only [WLData.reverse]; congr 1; omega
  have hBm : (p.reverse 1 m).B m = p.A 1 := by
    simp only [WLData.reverse]; congr 1; omega
  have hBm1 : (p.reverse 1 m).B (m - 1) = p.A 2 := by
    simp only [WLData.reverse]; congr 1; omega
  have hS' : IsReturnSetting D.rev A w m (p.reverse 1 m) (linkRev Y) :=
    ⟨hA, hlink', hw, hm, (h_rev V D p (4 * w) 1 m hp).1, ⟨hYl', ⟨_, hhead'⟩, ⟨_, htail'⟩⟩,
      by rw [hA1, Paper.Lib.AnchorPrep1.meetSetCount_linkRev]; exact hm2,
      by rw [hBm, Paper.Lib.AnchorPrep1.meetSetCount_linkRev]; exact hm1⟩
  have key := (h4 V D.rev A w m (p.reverse 1 m) (linkRev Y) hS' X (hBm1 ▸ hX) hXw Z hZ).2
  refine lt_of_lt_of_le key (Finset.card_le_card fun a ha => ?_)
  obtain ⟨haA, x, hx, Q, hQ, hQx, hQa⟩ := Finset.mem_filter.1 ha
  rw [← Paper.Lib.Digraph.deleteVerts_rev] at hQ
  obtain ⟨h1, h2, h3, -, -⟩ := h_rp V _ Q hQ
  rw [Paper.Lib.Digraph.rev_rev] at h1
  exact Finset.mem_filter.2 ⟨haA, x, hx, walkRev Q, h1, (h2 a).2 hQa, (h3 x).2 hQx⟩

end Paper.Proofs
