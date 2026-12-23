import Paper.Statements.Density
import Paper.Statements.PrelimDigraphs
import Paper.Statements.PrelimWL
import Paper.Lib.Density1
import Paper.Lib.PrelimDigraphs

/-!
# Proofs of Section 6 (`sec:density`), part 1: the parameters and `rem:dense-D`

The parameter facts after `eq:dense-params` (lines 4843-4860), worked symbolically, and the items of
`rem:dense-D` (lines 4879-4899).
-/

namespace Paper.Proofs

open Paper.Defs Paper.Statements

/-- `eq:dense-params`, `eq:gamma`, line 4843: the closed forms, from `1/ν = K/ε = 2^9L^2a^2`
(field arithmetic, with `a > 0`). -/
theorem eq_dense_params.closed_forms : Paper.Statements.eq_dense_params.closed_forms := by
  intro w0 L δ hw hL hδ
  have hw' : (1 : ℝ) ≤ w0 := by exact_mod_cast hw
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hB : (0 : ℝ) < 2 ^ 11 * (w0 : ℝ) * L := by positivity
  have hA : 0 < densA w0 L δ := lt_of_lt_of_le hB (le_max_right _ _)
  have hA0 := hA.ne'
  have hL0 : (L : ℝ) ≠ 0 := by linarith
  simp only [densNu, densEps, densK, densH1, densNStar, densHM, densGamma]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Lines 4844-4845: `4/δ` and `2^{11}w₀L` are integers, hence so is their maximum `a`. -/
theorem sec_density.a_integer : Paper.Statements.sec_density.a_integer := by
  intro w0 L δ hw hL hδ
  obtain ⟨hδ0, N, hN⟩ := hδ
  refine ⟨⟨max (4 * N) (2 ^ 11 * w0 * L), ?_⟩, le_max_right _ _⟩
  have h4 : 4 / δ = ((4 * N : ℤ) : ℝ) := by
    push_cast; rw [← hN]; ring
  unfold densA
  rw [h4]
  push_cast
  norm_num


/-- Line 4846: by the closed forms and since `a` is a positive integer, `K, 1/ν, h₁, n_*, h_M, γ` are
positive integers, and `0 < ν ≤ 1`. -/
theorem sec_density.params_pos_int (h_cf : Paper.Statements.eq_dense_params.closed_forms)
    (h_ai : Paper.Statements.sec_density.a_integer) : Paper.Statements.sec_density.params_pos_int := by
  intro w0 L δ hw hL hδ
  obtain ⟨⟨n, hn⟩, hge⟩ := h_ai w0 L δ hw hL hδ
  have hw' : (1 : ℝ) ≤ w0 := by exact_mod_cast hw
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hB : (1 : ℝ) ≤ 2 ^ 11 * (w0 : ℝ) * L := by nlinarith
  have hn1 : (1 : ℝ) ≤ n := by rw [← hn]; linarith
  have hn0 : 0 ≤ n := by exact_mod_cast (show (0 : ℝ) ≤ n by linarith)
  lift n to ℕ using hn0
  have hm1 : 1 ≤ n := by exact_mod_cast hn1
  have hL1 : 1 ≤ L := by omega
  push_cast at hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h_cf w0 L δ hw hL hδ
  refine ⟨⟨2 ^ 9 * L ^ 2 * n, by positivity, by rw [densK, hn]; push_cast; ring⟩,
    ⟨2 ^ 9 * L ^ 2 * n ^ 2, by positivity, by rw [h1, h2, hn]; push_cast; ring⟩,
    ⟨2 ^ 29 * w0 * L ^ 6 * n ^ 4, by positivity, by rw [h4, hn]; push_cast; ring⟩,
    ⟨2 ^ 42 * w0 ^ 2 * L ^ 8 * n ^ 6, by positivity, by rw [h5, hn]; push_cast; ring⟩,
    ⟨2 ^ 54 * w0 ^ 3 * L ^ 10 * n ^ 8, by positivity, by rw [h6, hn]; push_cast; ring⟩,
    ⟨2 ^ 23 * L ^ 4 * n ^ 3, by positivity, by rw [h7, hn]; push_cast; ring⟩, ?_, ?_⟩
  · have : (0 : ℝ) < n := by exact_mod_cast hm1
    rw [h3, hn]; exact div_pos one_pos (by positivity)
  · rw [h3, hn, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm1)
    have : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith

/-- Line 4847: `a ≤ 4/δ + 2^{11}w₀L`, and each closed form is monotone in `a`. -/
theorem sec_density.params_poly (h_cf : Paper.Statements.eq_dense_params.closed_forms) :
    Paper.Statements.sec_density.params_poly := by
  intro w0 L δ hw hL hδ
  have hw' : (1 : ℝ) ≤ w0 := by exact_mod_cast hw
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hB : (0 : ℝ) ≤ 2 ^ 11 * (w0 : ℝ) * L := by positivity
  have hd : 0 ≤ 4 / δ := div_nonneg (by norm_num) hδ.1.le
  have hA0 : 0 ≤ densA w0 L δ := le_trans hB (le_max_right _ _)
  have hle : densA w0 L δ ≤ 4 / δ + 2 ^ 11 * (w0 : ℝ) * L :=
    max_le (le_add_of_nonneg_right hB) (le_add_of_nonneg_left hd)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h_cf w0 L δ hw hL hδ
  refine ⟨hle, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [densK]; gcongr
  · rw [h1, h2]; gcongr
  · rw [h4]; gcongr
  · rw [h5]; gcongr
  · rw [h6]; gcongr
  · rw [h7]; gcongr

/-- Line 4848: `a ≥ 4/δ` gives `ε = 1/a ≤ δ/4`. -/
theorem sec_density.eps_le_delta : Paper.Statements.sec_density.eps_le_delta := by
  intro w0 L δ hw hL hδ
  have hd : 0 < 4 / δ := div_pos (by norm_num) hδ.1
  rw [densEps]
  calc 1 / densA w0 L δ ≤ 1 / (4 / δ) := one_div_le_one_div_of_le hd (le_max_left _ _)
    _ = δ / 4 := by field_simp

/-- Line 4849: `160ε ≤ 160/(2^{11}w₀L) ≤ 1/(8w₀L) = ρ`, using `a ≥ 2^{11}w₀L`. -/
theorem sec_density.eps_le_rho (h_ai : Paper.Statements.sec_density.a_integer) :
    Paper.Statements.sec_density.eps_le_rho := by
  intro w0 L δ hw hL hδ
  obtain ⟨-, hge⟩ := h_ai w0 L δ hw hL hδ
  have hw' : (1 : ℝ) ≤ w0 := by exact_mod_cast hw
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hB : (0 : ℝ) < 2 ^ 11 * (w0 : ℝ) * L := by positivity
  refine ⟨?_, ?_, by rw [densRho]⟩
  · rw [densEps, mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) hB hge
  · rw [div_le_div_iff₀ hB (by positivity)]
    nlinarith

/-- Line 4850: `Kε = 2^9L^2` and `Kν = ε` (definitions). -/
theorem sec_density.K_eps_nu : Paper.Statements.sec_density.K_eps_nu := by
  intro w0 L δ hw hL hδ
  have hw' : (1 : ℝ) ≤ w0 := by exact_mod_cast hw
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hB : (0 : ℝ) < 2 ^ 11 * (w0 : ℝ) * L := by positivity
  have hA : 0 < densA w0 L δ := lt_of_lt_of_le hB (le_max_right _ _)
  have hK : densK w0 L δ ≠ 0 := by rw [densK]; positivity
  refine ⟨?_, ?_⟩
  · rw [densK, densEps]; field_simp
  · rw [densNu]; field_simp

/-- `eq:nstar` (lines 4851-4854): by comparing monomials of the closed forms (`a ≥ 2^{11}w₀L`), and
since `n_* = (16w₀/ν)h₁` with `ν ≤ 1`. -/
theorem eq_nstar (h_cf : Paper.Statements.eq_dense_params.closed_forms)
    (h_pp : Paper.Statements.sec_density.params_pos_int)
    (h_ai : Paper.Statements.sec_density.a_integer) : Paper.Statements.eq_nstar := by
  intro w0 L δ hw hL hδ
  obtain ⟨-, hge⟩ := h_ai w0 L δ hw hL hδ
  obtain ⟨-, -, -, h4, -, -, -⟩ := h_cf w0 L δ hw hL hδ
  obtain ⟨-, -, ⟨m, hm, hm'⟩, -, -, -, hν0, hν1⟩ := h_pp w0 L δ hw hL hδ
  have hw' : (1 : ℝ) ≤ w0 := by exact_mod_cast hw
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hA1 : (1 : ℝ) ≤ densA w0 L δ := by nlinarith
  have hh0 : 0 < densH1 w0 L δ := by rw [hm']; exact_mod_cast hm
  have h4h : 4 * densH1 w0 L δ ≤ densNStar w0 L δ := by
    rw [densNStar, le_div_iff₀ hν0]
    nlinarith
  refine ⟨?_, h4h, ?_⟩
  · rw [densK]
    have : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  · have h6 : (1 : ℝ) ≤ (L : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    have hA4 : (1 : ℝ) ≤ densA w0 L δ ^ 4 := one_le_pow₀ hA1
    have : (w0 : ℝ) ≤ densH1 w0 L δ := by
      rw [h4]
      have : (1 : ℝ) ≤ 2 ^ 29 * (L : ℝ) ^ 6 * densA w0 L δ ^ 4 := by nlinarith
      nlinarith
    linarith

/-- Line 4860: the facts above at `(w', L, δ')`. -/
theorem sec_density.params_at_facts (h_ai : Paper.Statements.sec_density.a_integer)
    (h_pp : Paper.Statements.sec_density.params_pos_int)
    (h_poly : Paper.Statements.sec_density.params_poly) :
    Paper.Statements.sec_density.params_at_facts := by
  intro w L δ hw hL hδ
  obtain ⟨⟨n, hn⟩, hge⟩ := h_ai w L δ hw hL hδ
  obtain ⟨-, hν, -, hns, hhm, hγ, -, -⟩ := h_pp w L δ hw hL hδ
  obtain ⟨hA, -, hν', -, hns', hhm', hγ'⟩ := h_poly w L δ hw hL hδ
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hn1 : (1 : ℝ) ≤ n := by rw [← hn]; nlinarith
  have hn0 : 0 ≤ n := by exact_mod_cast (show (0 : ℝ) ≤ n by linarith)
  lift n to ℕ using hn0
  push_cast at hn hn1
  have hm1 : 0 < n := by exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
  exact ⟨⟨n, hm1, hn⟩, hν, hns, hhm, hγ, hA, hν', hns', hhm', hγ'⟩

/-! ## `rem:dense-D` -/


/-- `rem:dense-D`(a), lines 4881-4884. -/
theorem item_dense_superset.named_paths : Paper.Statements.item_dense_superset.named_paths := by
  intro V _ F G p w a b X X' hp hX hX' hXX'
  -- the argument of lines 4882-4884, for an interface `I` of size `w`
  have key : ∀ I : Finset V, I.card = w → ∀ X₁ ⊆ X, X₁.card = w →
      (∀ P ∈ X₁, (P.toFinset ∩ I).card = 1) →
      X₁ = X'.filter (fun P => ¬ Disjoint P.toFinset I) := by
    intro I hI X₁ hX₁ hc hone
    have hX₁' : X₁ ⊆ X' := hX₁.trans hXX'
    apply Finset.Subset.antisymm
    · intro P hP
      refine Finset.mem_filter.2 ⟨hX₁' hP, fun hd => ?_⟩
      have := hone P hP
      rw [Finset.disjoint_iff_inter_eq_empty.1 hd] at this
      simp at this
    · intro P hP
      obtain ⟨hP', hmeet⟩ := Finset.mem_filter.1 hP
      obtain ⟨v, hvP, hvI⟩ := Finset.not_disjoint_iff.1 hmeet
      -- the vertices of the named paths in `I` form all of `I`
      have hU : X₁.biUnion (fun P => P.toFinset ∩ I) = I := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨Q, -, hx⟩ := Finset.mem_biUnion.1 hx
          exact (Finset.mem_inter.1 hx).2
        · rw [Finset.card_biUnion]
          · rw [Finset.sum_congr rfl hone, hI]; simp [hc]
          · intro Q hQ Q' hQ' hne
            exact Finset.disjoint_of_subset_left Finset.inter_subset_left
              (Finset.disjoint_of_subset_right Finset.inter_subset_left
                (Paper.Lib.IsLinkage.disjoint hX' (hX₁' hQ) (hX₁' hQ') hne))
      rw [← hU] at hvI
      obtain ⟨Q, hQ, hvQ⟩ := Finset.mem_biUnion.1 hvI
      have := Paper.Lib.IsLinkage.eq_of_mem hX' hP' (hX₁' hQ) (List.mem_toFinset.1 hvP)
        (List.mem_toFinset.1 (Finset.mem_inter.1 hvQ).1)
      rw [this]; exact hQ
  have hint := hp.2.2.2.2.1
  exact ⟨key (p.A a) (hint a le_rfl hp.2.1).2.2.2.1,
    key (p.B b) (hint b hp.2.1 le_rfl).2.2.2.2.1⟩

/-- `rem:dense-D`(a), line 4885. -/
theorem item_dense_superset.D1_D2 (h_np : Paper.Statements.item_dense_superset.named_paths) :
    Paper.Statements.item_dense_superset.D1_D2 := by
  intro V _ F G p w a b X X' hp hX hX' hXX' hD1
  obtain ⟨⟨X₁, hX₁, hc₁, h₁⟩, ⟨X₂, hX₂, hc₂, h₂⟩⟩ := hD1
  refine ⟨⟨⟨X₁, hX₁.trans hXX', hc₁, h₁⟩, ⟨X₂, hX₂.trans hXX', hc₂, h₂⟩⟩, ?_⟩
  rintro ⟨hA, hB⟩
  obtain ⟨hnA, hnB⟩ := h_np V F G p w a b X X' hp hX hX' hXX'
  have e₁ := hnA X₁ hX₁ hc₁ h₁
  have e₂ := hnB X₂ hX₂ hc₂ h₂
  refine ⟨fun P hP c hc u hu => ?_, fun P hP c hc u hu => ?_⟩
  · have hmem : P ∈ X₁ := by
      rw [e₁]
      exact Finset.mem_filter.2 ⟨hP, Finset.not_disjoint_iff.2
        ⟨c, List.mem_toFinset.2 (Paper.Lib.Precedes.mem_right hu), hc⟩⟩
    exact hA P (hX₁ hmem) c hc u hu
  · have hmem : P ∈ X₂ := by
      rw [e₂]
      exact Finset.mem_filter.2 ⟨hP, Finset.not_disjoint_iff.2
        ⟨c, List.mem_toFinset.2 (Paper.Lib.Precedes.mem_left hu), hc⟩⟩
    exact hB P (hX₂ hmem) c hc u hu

/-- `rem:dense-D`(a), line 4886. -/
theorem item_dense_superset.D3 : Paper.Statements.item_dense_superset.D3 := by
  intro V _ F G p w a b Y Y' hp hY hY' hYY' h
  exact h.trans (Finset.card_le_card (Finset.filter_subset_filter _ hYY'))

/-- `rem:dense-D`(a), line 4887. -/
theorem item_dense_superset (h12 : Paper.Statements.item_dense_superset.D1_D2)
    (h3 : Paper.Statements.item_dense_superset.D3) : Paper.Statements.item_dense_superset := by
  intro V _ F G p w a b X X' Y Y' hp hX hX' hXX' hY hY' hYY' ⟨hD1, hD2, hD3⟩
  obtain ⟨hD1', hD2'⟩ := h12 V F G p w a b X X' hp hX hX' hXX' hD1
  exact ⟨hD1', hD2' hD2, h3 V F G p w a b Y Y' hp hY hY' hYY' hD3⟩

/-- `rem:dense-D`(a), lines 4888-4889. -/
theorem item_dense_superset.sub (h_sup : Paper.Statements.item_dense_superset)
    (h_wl : Paper.Statements.obs_wl_basic.iii) : Paper.Statements.item_dense_superset.sub := by
  intro V _ D T T' C p w a b hT hC hTT' hp hem
  have hsubg : (linkGraph (T' ∪ C)).IsSubgraph (linkGraph (T ∪ C)) :=
    Paper.Lib.linkGraph_mono (Finset.union_subset_union hTT' subset_rfl)
  refine ⟨(h_wl V (linkGraph (T ∪ C)) (linkGraph (T' ∪ C)) p w a b hsubg).1 hp, ?_⟩
  have hT' := Paper.Lib.IsLinkage.subset hT hTT'
  rcases hem with h | h
  · exact Or.inl (h_sup V _ D p w a b T' T C C hp hT' hT hTT' hC hC subset_rfl h)
  · exact Or.inr (h_sup V _ D p w a b C C T' T hp hC hC subset_rfl hT' hT hTT' h)

/-- `rem:dense-D`(b), line 4892: a vertex of an extension in `V(D(𝓢,𝓟))` is not an added vertex, so it
lies on the old path; conversely the old path is contained in its extension. -/
theorem item_dense_extension.inter : Paper.Statements.item_dense_extension.inter := by
  intro V _ F p w a b Z χ _ hi ho P hP
  ext v
  simp only [Finset.mem_inter, List.mem_toFinset]
  constructor
  · rintro ⟨hv, hvI⟩
    by_contra hvP
    exact ho P hP v hv (fun h => hvP ⟨h, hvI⟩) hvI
  · rintro ⟨hv, hvI⟩
    exact ⟨(hi P hP).subset hv, hvI⟩

/-- `rem:dense-D`(b), lines 4890-4892: the intersections with the union of the path of well-linked sets are
unchanged (`item_dense_extension.inter`, the justification given by the paper), and the old vertices keep
their order on the extensions (`obs_subpath.i_order`, tacit, for (D2)). Tacit use of
`sec_prelim_digraphs.subpath_wd`: an old path, a subpath of its extension, is a path of the digraph of the
extensions (as `obs:subpath` (i) requires). -/
theorem item_dense_extension (h_inter : Paper.Statements.item_dense_extension.inter)
    (h_ord : Paper.Statements.obs_subpath.i_order)
    (h_sw : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.item_dense_extension := by
  intro V _ F G G' p w a b X Y φ ψ hp hX hY hφP hψP hφd hψd hφi hψi hφo hψo
  -- extensions of distinct paths are distinct (they are disjoint and non-empty)
  have inj : ∀ (Z : Finset (List V)) (χ : List V → List V), (∀ P ∈ Z, IsPath G' (χ P)) →
      (∀ P ∈ Z, ∀ P' ∈ Z, P ≠ P' → Disjoint (χ P).toFinset (χ P').toFinset) →
      Set.InjOn χ (Z : Set (List V)) := by
    intro Z χ hP hd P hPZ P' hP'Z he
    by_contra hne
    have h := hd P hPZ P' hP'Z hne
    rw [he, disjoint_self, Finset.bot_eq_empty, List.toFinset_eq_empty_iff] at h
    exact Paper.Lib.IsPath.ne_nil (hP P' hP'Z) h
  -- the intersections with the union of the path of well-linked sets are unchanged
  have inter : ∀ (Z : Finset (List V)) (χ : List V → List V), (∀ P ∈ Z, P <:+: χ P) →
      (∀ P ∈ Z, ∀ v ∈ χ P, v ∉ P → v ∉ (p.part a b).verts) →
      ∀ P ∈ Z, ∀ I ⊆ (p.part a b).verts, (χ P).toFinset ∩ I = P.toFinset ∩ I := by
    intro Z χ hi ho P hP I hI
    have h := h_inter V F p w a b Z χ hp hi ho P hP
    rw [← Finset.inter_eq_right.2 hI, ← Finset.inter_assoc, h, Finset.inter_assoc]
  have hA := Paper.Lib.Density1.A_subset_part hp
  have hB := Paper.Lib.Density1.B_subset_part hp
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨X₁, hX₁, hc₁, h₁⟩, ⟨X₂, hX₂, hc₂, h₂⟩⟩
    have hinj := inj X φ hφP hφd
    refine ⟨⟨X₁.image φ, Finset.image_subset_image hX₁, ?_, ?_⟩,
      ⟨X₂.image φ, Finset.image_subset_image hX₂, ?_, ?_⟩⟩
    · rw [Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hX₁))]; exact hc₁
    · intro Q hQ
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
      rw [inter X φ hφi hφo P (hX₁ hP) _ hA]; exact h₁ P hP
    · rw [Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hX₂))]; exact hc₂
    · intro Q hQ
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
      rw [inter X φ hφi hφo P (hX₂ hP) _ hB]; exact h₂ P hP
  · rintro ⟨hDA, hDB⟩
    -- the order of the old vertices on the extension is their order on the old path
    have order : ∀ P ∈ X, ∀ x ∈ P, ∀ y ∈ P, (Precedes (φ P) x y → Precedes P x y) := by
      intro P hP x hx y hy h
      have hPφ := hφP P hP
      have hPP : IsPath G' P :=
        Paper.Lib.PrelimDigraphs.isPath_of_infix h_sw hPφ (hφi P hP) (Paper.Lib.IsLinkage.ne_nil hX hP)
      exact (h_ord V G' (φ P) P hPφ hPP (Paper.Lib.listGraph_isSubgraph_of_infix (hφi P hP))
        x hx y hy).2 h
    refine ⟨fun Q hQ c hc u hu => ?_, fun Q hQ c hc u hu => ?_⟩
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
      have hcP : c ∈ P := by
        by_contra h
        exact hφo P hP c (Paper.Lib.Precedes.mem_right hu) h (hA hc)
      by_cases huP : u ∈ P
      · exact hDA P hP c hc u (order P hP u huP c hcP hu)
      · exact hφo P hP u (Paper.Lib.Precedes.mem_left hu) huP
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
      have hcP : c ∈ P := by
        by_contra h
        exact hφo P hP c (Paper.Lib.Precedes.mem_left hu) h (hB hc)
      by_cases huP : u ∈ P
      · exact hDB P hP c hc u (order P hP c hcP u huP hu)
      · exact hφo P hP u (Paper.Lib.Precedes.mem_right hu) huP
  · intro hD3
    unfold MissedD3 at hD3 ⊢
    refine hD3.trans ?_
    rw [← Finset.card_image_of_injOn ((inj Y ψ hψP hψd).mono
      (by exact_mod_cast (Finset.filter_subset _ Y)))]
    apply Finset.card_le_card
    intro Q hQ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨hPY, hPd⟩ := Finset.mem_filter.1 hP
    refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hPY, ?_⟩
    rw [Finset.disjoint_iff_inter_eq_empty, inter Y ψ hψi hψo P hPY _ subset_rfl,
      ← Finset.disjoint_iff_inter_eq_empty]
    exact hPd

/-- `rem:dense-D`(c), line 4896. -/
theorem item_dense_ends.ne : Paper.Statements.item_dense_ends.ne := by
  intro V _ F p w a b c c' hp hc hc' he
  subst he
  obtain ⟨-, hab, -, hdisj, hint, -, -⟩ := hp
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact Finset.disjoint_left.1 (hint a le_rfl le_rfl).2.2.1 hc hc'
  · exact Finset.disjoint_left.1 (hdisj a b le_rfl hab hab le_rfl hlt.ne)
      ((hint a le_rfl hab).1 hc) ((hint b hab le_rfl).2.1 hc')

/-- `rem:dense-D`(c), line 4897. -/
theorem item_dense_ends.precedes (h_ne : Paper.Statements.item_dense_ends.ne) :
    Paper.Statements.item_dense_ends.precedes := by
  intro V _ F G p w a b X P c c' hp hX hD1 hD2 hP hcP hc hc'P hc'
  have hne := h_ne V F p w a b c c' hp hc hc'
  rcases Paper.Lib.precedes_or_precedes hcP hc'P hne with h | h
  · exact h
  · exact absurd (Paper.Lib.Density1.A_subset_part hp hc) (hD2.2 P hP c' hc' c h)

/-- `rem:dense-D`(c), line 4898. -/
theorem item_dense_ends.disjoint : Paper.Statements.item_dense_ends.disjoint := by
  intro V _ G P c c' hP h
  have hnd := Paper.Lib.IsPath.nodup hP
  have hlt := Paper.Lib.Precedes.idxOf_lt hnd h
  unfold densPrefixTo densSuffixFrom
  rw [List.disjoint_toFinset_iff_disjoint]
  exact List.disjoint_take_drop hnd (by omega)


/-- `rem:dense-D`(c), lines 4893-4898. A path of `𝓧` has at most one vertex in `A(S₁)` (and in `B(S_p)`)
by the argument of `rem:dense-D`(a) (`item_dense_superset.named_paths`, tacit: the definite article in
"the prefixes ending at `A(S₁)`" presupposes one input per path). The step `item_dense_ends.ne`
("`c ≠ b`, since the interfaces are disjoint", line 4896) is stated by the paper's proof and kept as a
hypothesis, but the Lean proof does not use it directly: `c ≠ b` is part of the conclusion `Precedes` of
`item_dense_ends.precedes`, whose proof uses `item_dense_ends.ne`. Tacit use of
`sec_prelim_digraphs.subpath_wd`: the prefixes `P[st(P), c]` and the suffixes `P[b, en(P)]` (lines
3256-3257) are subpaths of the paths of `𝓧`, hence paths. -/
theorem item_dense_ends (h_np : Paper.Statements.item_dense_superset.named_paths)
    (_h_ne : Paper.Statements.item_dense_ends.ne)
    (h_prec : Paper.Statements.item_dense_ends.precedes)
    (h_disj : Paper.Statements.item_dense_ends.disjoint)
    (h_sw : Paper.Statements.sec_prelim_digraphs.subpath_wd) : Paper.Statements.item_dense_ends := by
  intro V _ F G p w a b X hp hX hD1 hD2
  obtain ⟨hnA, hnB⟩ := h_np V F G p w a b X X hp hX hX subset_rfl
  have hD1' := hD1
  obtain ⟨⟨X₁, hX₁, hc₁, h₁⟩, ⟨X₂, hX₂, hc₂, h₂⟩⟩ := hD1'
  -- each path of `X` has at most one vertex in `A(S_a)` and at most one in `B(S_b)`
  have uA : ∀ P ∈ X, ∀ c ∈ P.toFinset ∩ p.A a, ∀ c' ∈ P.toFinset ∩ p.A a, c = c' := by
    intro P hP c hc c' hc'
    have hPX₁ : P ∈ X₁ := by
      rw [hnA X₁ hX₁ hc₁ h₁]
      exact Finset.mem_filter.2 ⟨hP, Finset.not_disjoint_iff.2
        ⟨c, (Finset.mem_inter.1 hc).1, (Finset.mem_inter.1 hc).2⟩⟩
    exact Finset.card_le_one.1 (h₁ P hPX₁).le c hc c' hc'
  have uB : ∀ P ∈ X, ∀ c ∈ P.toFinset ∩ p.B b, ∀ c' ∈ P.toFinset ∩ p.B b, c = c' := by
    intro P hP c hc c' hc'
    have hPX₂ : P ∈ X₂ := by
      rw [hnB X₂ hX₂ hc₂ h₂]
      exact Finset.mem_filter.2 ⟨hP, Finset.not_disjoint_iff.2
        ⟨c, (Finset.mem_inter.1 hc).1, (Finset.mem_inter.1 hc).2⟩⟩
    exact Finset.card_le_one.1 (h₂ P hPX₂).le c hc c' hc'
  have subPre : ∀ (P : List V) c, (densPrefixTo P c).toFinset ⊆ P.toFinset := fun P c =>
    fun _ hx => List.mem_toFinset.2 (List.take_subset _ _ (List.mem_toFinset.1 hx))
  have subSuf : ∀ (P : List V) c, (densSuffixFrom P c).toFinset ⊆ P.toFinset := fun P c =>
    fun _ hx => List.mem_toFinset.2 (List.drop_subset _ _ (List.mem_toFinset.1 hx))
  -- description of the members of the union
  have desc : ∀ Q ∈ X.biUnion (fun P => (P.toFinset ∩ p.A a).image (densPrefixTo P)) ∪
      X.biUnion (fun P => (P.toFinset ∩ p.B b).image (densSuffixFrom P)),
      ∃ P ∈ X, ∃ c, (c ∈ P.toFinset ∩ p.A a ∧ Q = densPrefixTo P c) ∨
        (c ∈ P.toFinset ∩ p.B b ∧ Q = densSuffixFrom P c) := by
    intro Q hQ
    rcases Finset.mem_union.1 hQ with h | h
    · obtain ⟨P, hP, hQ'⟩ := Finset.mem_biUnion.1 h
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hQ'
      exact ⟨P, hP, c, Or.inl ⟨hc, rfl⟩⟩
    · obtain ⟨P, hP, hQ'⟩ := Finset.mem_biUnion.1 h
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hQ'
      exact ⟨P, hP, c, Or.inr ⟨hc, rfl⟩⟩
  refine ⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, ?_, ?_⟩
  · obtain ⟨P, hP, c, ⟨hc, rfl⟩ | ⟨hc, rfl⟩⟩ := desc Q hQ
    · exact Paper.Lib.PrelimDigraphs.isPath_take h_sw (Paper.Lib.IsLinkage.isPath hX hP) (by omega)
    · exact Paper.Lib.PrelimDigraphs.isPath_drop h_sw (Paper.Lib.IsLinkage.isPath hX hP)
        (List.idxOf_lt_length_iff.2 (List.mem_toFinset.1 (Finset.mem_inter.1 hc).1))
  · obtain ⟨P, hP, c, hQc⟩ := desc Q hQ
    obtain ⟨P', hP', c', hQc'⟩ := desc Q' hQ'
    have hsQ : Q.toFinset ⊆ P.toFinset := by
      rcases hQc with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact subPre P c
      · exact subSuf P c
    have hsQ' : Q'.toFinset ⊆ P'.toFinset := by
      rcases hQc' with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact subPre P' c'
      · exact subSuf P' c'
    by_cases hPP : P = P'
    · subst hPP
      have hpath := Paper.Lib.IsLinkage.isPath hX hP
      rcases hQc with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;> rcases hQc' with ⟨hc', rfl⟩ | ⟨hc', rfl⟩
      · exact absurd (by rw [uA P hP c hc c' hc']) hne
      · exact h_disj V G P c c' hpath (h_prec V F G p w a b X P c c' hp hX hD1 hD2 hP
          (List.mem_toFinset.1 (Finset.mem_inter.1 hc).1) (Finset.mem_inter.1 hc).2
          (List.mem_toFinset.1 (Finset.mem_inter.1 hc').1) (Finset.mem_inter.1 hc').2)
      · exact (h_disj V G P c' c hpath (h_prec V F G p w a b X P c' c hp hX hD1 hD2 hP
          (List.mem_toFinset.1 (Finset.mem_inter.1 hc').1) (Finset.mem_inter.1 hc').2
          (List.mem_toFinset.1 (Finset.mem_inter.1 hc).1) (Finset.mem_inter.1 hc).2)).symm
      · exact absurd (by rw [uB P hP c hc c' hc']) hne
    · exact Finset.disjoint_of_subset_left hsQ (Finset.disjoint_of_subset_right hsQ'
        (Paper.Lib.IsLinkage.disjoint hX hP hP' hPP))
  · intro P hP c hc v hv hvpart
    by_contra hne
    have hnd := Paper.Lib.IsPath.nodup (Paper.Lib.IsLinkage.isPath hX hP)
    have hcP := List.mem_toFinset.1 (Finset.mem_inter.1 hc).1
    unfold densPrefixTo at hv
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hv
    have hidx := List.Nodup.idxOf_getElem hnd j (by omega)
    have hne' : P.idxOf P[j] ≠ P.idxOf c := fun h => hne ((List.idxOf_inj (List.getElem_mem _)).1 h)
    have hprec : Precedes P P[j] c :=
      (Paper.Lib.precedes_iff_idxOf hnd).2 ⟨List.getElem_mem _, hcP, by omega⟩
    exact hD2.1 P hP c (Finset.mem_inter.1 hc).2 _ hprec hvpart
  · intro P hP c hc v hv hvpart
    by_contra hne
    have hnd := Paper.Lib.IsPath.nodup (Paper.Lib.IsLinkage.isPath hX hP)
    have hcP := List.mem_toFinset.1 (Finset.mem_inter.1 hc).1
    unfold densSuffixFrom at hv
    obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hv
    have hidx := List.Nodup.idxOf_getElem hnd (P.idxOf c + j) (by omega)
    have hne' : P.idxOf P[P.idxOf c + j] ≠ P.idxOf c := fun h =>
      hne ((List.idxOf_inj (List.getElem_mem _)).1 h)
    have hprec : Precedes P c P[P.idxOf c + j] :=
      (Paper.Lib.precedes_iff_idxOf hnd).2 ⟨hcP, List.getElem_mem _, by omega⟩
    exact hD2.2 P hP c (Finset.mem_inter.1 hc).2 _ hprec hvpart

end Paper.Proofs
