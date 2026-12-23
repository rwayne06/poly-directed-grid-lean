import Paper.Statements.Stage3a
import Paper.Lib.Stage3a2

/-!
# Proofs of Section 13, first part: parameters, `lem:s3-clean-columns` routing,
# and steps of `lem:s3-assembly`

One theorem `Paper.Proofs.X` for each claim `Paper.Statements.X`, whose hypotheses are the claims
that the paper's proof of `X` uses. Parameter facts are proved symbolically.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib Paper.Lib.Stage3a2


theorem lem_s3_column.param_b : Paper.Statements.lem_s3_column.param_b := by
  intro h
  rw [Nat.add_sub_cancel]; ring

theorem lem_s3_column.param_rrst : Paper.Statements.lem_s3_column.param_rrst := by
  intro h hh
  refine ⟨by ring, ?_, ?_⟩
  · have : (4 : ℤ) ≤ h := by exact_mod_cast hh
    nlinarith
  · obtain ⟨k, rfl⟩ : ∃ k, h = k + 4 := ⟨h - 4, by omega⟩
    apply Nat.div_le_of_le_mul
    have : k + 4 - 1 = k + 3 := by omega
    rw [this]; nlinarith

theorem lem_s3_assembly.param_bounds : Paper.Statements.lem_s3_assembly.param_bounds := by
  intro K hK
  refine ⟨?_, by nlinarith⟩
  unfold assemblyW
  have h1 : 4 ≤ K ^ 2 := by nlinarith
  obtain ⟨n, hn⟩ : ∃ n, K ^ 2 = n + 1 := ⟨K ^ 2 - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel]; nlinarith

theorem lem_s3_assembly.param_es : Paper.Statements.lem_s3_assembly.param_es := by
  intro K hK
  refine ⟨by unfold assemblyW; omega, ?_⟩
  have : K - 1 < K := by omega
  exact Nat.pow_lt_pow_left this (by norm_num)

theorem lem_s3_assembly.param_degrees : Paper.Statements.lem_s3_assembly.param_degrees := by
  refine ⟨(Polynomial.X ^ 2 - 1) ^ 2 + 1, 2 * Polynomial.X * (Polynomial.X - 1), ?_, ?_, ?_⟩
  · compute_degree!
  · compute_degree!
  · intro K hK
    have h1 : 1 ≤ K ^ 2 := by nlinarith
    have h2 : 1 ≤ K := by omega
    constructor
    · simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, assemblyW]
      push_cast [Nat.cast_sub h1]; ring
    · simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat, assemblyQ]
      push_cast [Nat.cast_sub h2]; ring

theorem lem_s3_assembly.step_direction : Paper.Statements.lem_s3_assembly.step_direction := by
  intro K hK dir
  have hq : assemblyQ K / 2 = K * (K - 1) := by
    unfold assemblyQ
    rw [show 2 * K * (K - 1) = 2 * (K * (K - 1)) by ring]
    omega
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (assemblyQ K))
    (fun i => dir i = true)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  by_cases h : K * (K - 1) ≤ ((Finset.Icc 1 (assemblyQ K)).filter (fun i => dir i = true)).card
  · exact ⟨true, hq, h⟩
  · refine ⟨false, hq, ?_⟩
    have : ((Finset.Icc 1 (assemblyQ K)).filter (fun i => dir i = false)) =
        ((Finset.Icc 1 (assemblyQ K)).filter (fun i => ¬ dir i = true)) := by
      ext i; simp
    rw [this]
    have h2 : assemblyQ K = 2 * (K * (K - 1)) := by unfold assemblyQ; ring
    omega

theorem fig_s3_marks : Paper.Statements.fig_s3_marks := by
  unfold Paper.Statements.fig_s3_marks
  decide

theorem sec_s3_prep.rrst_meets : Paper.Statements.sec_s3_prep.rrst_meets := by
  intro V _ Z U ⟨Y, hY, _, hYe⟩
  obtain ⟨y, Y', rfl⟩ := List.exists_cons_of_ne_nil hY
  have : y ∈ ((listGraph Z).inter (listGraph U)).verts := by
    rw [← hYe]; simp [listGraph]
  simp only [Digraph.inter, listGraph, Finset.mem_inter, List.mem_toFinset] at this
  exact ⟨y, this.1, this.2⟩


theorem lem_s3_clean_columns.step_intervals : Paper.Statements.lem_s3_clean_columns.step_intervals := by
  intro h m ℓ hh hm hℓ
  have hb : 1 ≤ (h - 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  generalize (h - 1) ^ 4 = b at hb hℓ ⊢
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · intro ν hν
    rw [Finset.mem_Icc] at hν
    unfold cleanAlpha cleanBeta
    split_ifs with h1
    · omega
    · have hν' : ν = m := by omega
      subst hν'
      obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      have : (k + 1) * (b + 1) = k * (b + 1) + (b + 1) := by ring
      omega
  · simp [cleanAlpha]
  · simp [cleanBeta]
  · intro ν h1 h2
    unfold cleanAlpha cleanBeta
    rw [if_pos h2]
    obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
    have : (k + 1) * (b + 1) = k * (b + 1) + (b + 1) := by ring
    omega

theorem lem_s3_clean_columns.param_block_size :
    Paper.Statements.lem_s3_clean_columns.param_block_size := by
  intro h m ℓ hh hm hℓ ν hν
  rw [Finset.mem_Icc] at hν
  have hb : 1 ≤ (h - 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  generalize (h - 1) ^ 4 = b at hb hℓ ⊢
  unfold cleanAlpha cleanBeta
  split_ifs with h1
  · omega
  · have hν' : ν = m := by omega
    subst hν'
    obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have : (k + 1) * (b + 1) = k * (b + 1) + (b + 1) := by ring
    omega

theorem lem_s3_assembly.step_reverse : Paper.Statements.lem_s3_assembly.step_reverse := by
  intro V _ a b Fs f g ha hb hmem hiff
  have hla : ∀ ρ ∈ Fs, a.idxOf (f ρ) < a.length := fun ρ hρ => List.idxOf_lt_length_iff.2 (hmem ρ hρ).1
  have hlb : ∀ ρ ∈ Fs, b.idxOf (g ρ) < b.length := fun ρ hρ => List.idxOf_lt_length_iff.2 (hmem ρ hρ).2
  refine ⟨fun ρ hρ ρ' hρ' => ?_, fun ρ hρ ρ' hρ' => ?_⟩
  · rw [idxOf_reverse_of_nodup ha (hmem ρ hρ).1, idxOf_reverse_of_nodup ha (hmem ρ' hρ').1,
      idxOf_reverse_of_nodup hb (hmem ρ hρ).2, idxOf_reverse_of_nodup hb (hmem ρ' hρ').2]
    have h1 := hiff ρ' hρ' ρ hρ
    have := hla ρ hρ; have := hla ρ' hρ'; have := hlb ρ hρ; have := hlb ρ' hρ'
    constructor
    · intro h; have := h1.1 (by omega); omega
    · intro h; have := h1.2 (by omega); omega
  · rw [idxOf_reverse_of_nodup ha (hmem ρ hρ).1, idxOf_reverse_of_nodup ha (hmem ρ' hρ').1]
    have := hla ρ hρ; have := hla ρ' hρ'
    omega

theorem lem_s3_assembly.step_select : Paper.Statements.lem_s3_assembly.step_select := by
  intro K hK I hI hcard
  classical
  let idx : ℕ → ℕ → ℕ := fun y x => (y - 1) * (K - 1) + (x - 1)
  let sel : ℕ → ℕ → ℕ := fun y x =>
    if h : idx y x < I.card then I.orderEmbOfFin rfl ⟨idx y x, h⟩ else 0
  have hidx : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), idx y x < I.card := by
    intro y hy x hx
    rw [Finset.mem_Icc] at hy hx
    have : (y - 1) * (K - 1) + (x - 1) < K * (K - 1) := by
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at *
      have : y' * K' ≤ K' * K' := by
        have : y' ≤ K' := by omega
        nlinarith
      have : x - 1 < K' := by omega
      nlinarith
    show (y - 1) * (K - 1) + (x - 1) < I.card
    omega
  have hsel : ∀ y (hy : y ∈ Finset.Icc 1 K) x (hx : x ∈ Finset.Icc 1 (K - 1)),
      sel y x = I.orderEmbOfFin rfl ⟨idx y x, hidx y hy x hx⟩ := by
    intro y hy x hx
    simp only [sel, dif_pos (hidx y hy x hx)]
  refine ⟨sel, ⟨fun y hy x hx => ?_, fun y hy x hx y' hy' x' hx' hlt => ?_⟩, fun y hy x hx => ?_⟩
  · rw [hsel y hy x hx]; exact hI (Finset.orderEmbOfFin_mem I rfl _)
  · rw [hsel y hy x hx, hsel y' hy' x' hx']
    apply (I.orderEmbOfFin rfl).strictMono
    show idx y x < idx y' x'
    rw [Finset.mem_Icc] at hy hx hy' hx'
    simp only [idx]
    rcases hlt with h | ⟨rfl, h⟩
    · obtain ⟨d, hd⟩ : ∃ d, y' - 1 = (y - 1) + 1 + d := ⟨y' - 1 - (y - 1) - 1, by omega⟩
      rw [hd]
      have : ((y - 1) + 1 + d) * (K - 1) = (y - 1) * (K - 1) + (K - 1) + d * (K - 1) := by ring
      omega
    · omega
  · rw [hsel y hy x hx]; exact Finset.orderEmbOfFin_mem I rfl _

theorem lem_s3_assembly.step_buffer_matching :
    Paper.Statements.lem_s3_assembly.step_buffer_matching := by
  intro V _ F a b K xs ys hF hmem hxs hys
  set M := (Finset.Icc 1 K).image (fun z => (xs z, ys z)) with hM
  have hinjx : ∀ z ∈ Finset.Icc 1 K, ∀ z' ∈ Finset.Icc 1 K, xs z = xs z' → z = z' := by
    intro z hz z' hz' he
    rw [Finset.mem_Icc] at hz hz'
    rcases lt_trichotomy z z' with h | h | h
    · have := hxs z z' hz.1 h hz'.2; rw [he] at this; omega
    · exact h
    · have := hxs z' z hz'.1 h hz.2; rw [he] at this; omega
  have hinjy : ∀ z ∈ Finset.Icc 1 K, ∀ z' ∈ Finset.Icc 1 K, ys z = ys z' → z = z' := by
    intro z hz z' hz' he
    rw [Finset.mem_Icc] at hz hz'
    rcases lt_trichotomy z z' with h | h | h
    · have := hys z z' hz.1 h hz'.2; rw [he] at this; omega
    · exact h
    · have := hys z' z hz'.1 h hz.2; rw [he] at this; omega
  have hpm : IsPartialMatching a b M := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      exact hmem z hz
    · intro e he e' he' h1
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 he'
      rw [hinjx z hz z' hz' h1]
    · intro e he e' he' h1
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 he'
      rw [hinjy z hz z' hz' h1]
  have hinc : IsIncreasingMatching a b M := by
    intro e he e' he' hlt
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 he'
    rw [Finset.mem_Icc] at hz hz'
    rcases lt_trichotomy z z' with h | h | h
    · exact hys z z' hz.1 h hz'.2
    · subst h; exact absurd hlt (lt_irrefl _)
    · have := hxs z' z hz'.1 h hz.2; simp only at hlt; omega
  have hc : M.card = K := by
    rw [hM, Finset.card_image_of_injOn]
    · simp
    · intro z hz z' hz' he
      exact hinjx z hz z' hz' (congrArg Prod.fst he)
  exact ⟨hpm, hinc, hc, hF.2 M hpm hinc hc.le⟩

theorem lem_s3_assembly.step_connections (hbetw : Paper.Statements.par_s3_between) :
    Paper.Statements.lem_s3_assembly.step_connections := by
  intro V _ D Q X r c u v hQ hord hc hcr hu hv
  obtain ⟨hpre, hcu, hdv, hother⟩ := hbetw V D Q X r c (c + 1) u v hQ hord hc (by omega) hcr hu hv
  refine ⟨hpre, fun y hy e he hye => ?_⟩
  rw [Finset.mem_Icc] at he
  rcases lt_trichotomy e c with h | h | h
  · exact absurd hye (Finset.disjoint_left.1 (hother e he.1 he.2 (Or.inl h)) (List.mem_toFinset.2 hy))
  · subst h
    have : y ∈ (subpath Q u v).toFinset ∩ (X e).verts := Finset.mem_inter.2 ⟨List.mem_toFinset.2 hy, hye⟩
    rw [hcu] at this; exact Or.inl (Finset.mem_singleton.1 this)
  · rcases Nat.lt_or_ge (c + 1) e with h' | h'
    · exact absurd hye (Finset.disjoint_left.1 (hother e he.1 he.2 (Or.inr h')) (List.mem_toFinset.2 hy))
    · have : e = c + 1 := by omega
      subst this
      have : y ∈ (subpath Q u v).toFinset ∩ (X (c + 1)).verts :=
        Finset.mem_inter.2 ⟨List.mem_toFinset.2 hy, hye⟩
      rw [hdv] at this; exact Or.inr (Finset.mem_singleton.1 this)


/-- Tacit uses: `sec_prelim_digraphs.subpath_wd` (`Y_c[a_c,u]`, `Z[u,v]` and `Y_d[v,b_d]` are paths with
these ends) and `sec_prelim_digraphs.concat_wd` (their concatenation is a walk from `a_c` to `b_d`). -/
theorem lem_s3_clean_columns.step_shift_path (hbetw : Paper.Statements.par_s3_between)
    (hsub : Paper.Statements.sec_prelim_digraphs.subpath_wd) (hcat : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_s3_clean_columns.step_shift_path := by
  intro V _ F h Y Z c d u v hY hdisj hZ hYZ hord hc hcd hdh hu hv
  obtain ⟨hpre, hcu, hdv, -⟩ :=
    hbetw V F Z (fun x => listGraph (Y x)) h c d u v hZ hord hc hcd hdh hu hv
  have hcI : c ∈ Finset.Icc 1 h := Finset.mem_Icc.2 ⟨hc, by omega⟩
  have hdI : d ∈ Finset.Icc 1 h := Finset.mem_Icc.2 ⟨by omega, hdh⟩
  have huY : u ∈ Y c := List.mem_toFinset.1 hu.1
  have hvY : v ∈ Y d := List.mem_toFinset.1 hv.1
  obtain ⟨hP1, hP1s, hP1e, hP1m⟩ := listPrefixTo_spec hsub (hY c hcI) huY
  obtain ⟨hP3, hP3s, hP3e, hP3m⟩ := listSuffixFrom_spec hsub (hY d hdI) hvY
  have hP2 := IsPath.subpath hsub hZ (Precedes.mem_left hpre) (Or.inr hpre)
  have hP2s := startsAt_subpath' hsub hZ.2 (Precedes.mem_left hpre) (Or.inr hpre)
  have hP2e := endsAt_subpath' hsub hZ.2 (Precedes.mem_left hpre) (Or.inr hpre)
  have hcdd : Disjoint (Y c).toFinset (Y d).toFinset := hdisj c hcI d hdI (by omega)
  have h12 : IsPath F (concat (listPrefixTo (Y c) u) (subpath Z u v)) := by
    refine IsPath.concat hcat hP1 hP2 hP1e hP2s (fun x hx1 hx2 => ?_)
    have : x ∈ (subpath Z u v).toFinset ∩ (listGraph (Y c)).verts :=
      Finset.mem_inter.2 ⟨List.mem_toFinset.2 hx2, List.mem_toFinset.2 (hP1m x hx1)⟩
    rw [hcu] at this; exact Finset.mem_singleton.1 this
  have h12e : EndsAt (concat (listPrefixTo (Y c) u) (subpath Z u v)) v :=
    EndsAt.concat hcat hP1.1 hP2.1 hP1e hP2s hP2e
  refine ⟨?_, ?_, ?_⟩
  · refine IsPath.concat hcat h12 hP3 h12e hP3s (fun x hx1 hx3 => ?_)
    rcases (mem_concat hP1e hP2s).1 hx1 with hx | hx
    · exact absurd (List.mem_toFinset.2 (hP3m x hx3))
        (Finset.disjoint_left.1 hcdd (List.mem_toFinset.2 (hP1m x hx)))
    · have : x ∈ (subpath Z u v).toFinset ∩ (listGraph (Y d)).verts :=
        Finset.mem_inter.2 ⟨List.mem_toFinset.2 hx, List.mem_toFinset.2 (hP3m x hx3)⟩
      rw [hdv] at this; exact Finset.mem_singleton.1 this
  · obtain ⟨s, hs⟩ := exists_startsAt (IsPath.ne_nil (hY c hcI))
    exact ⟨s, hs, StartsAt.concat hcat h12.1 hP3.1 h12e hP3s
      (StartsAt.concat hcat hP1.1 hP2.1 hP1e hP2s (hP1s s hs))⟩
  · obtain ⟨t, ht⟩ := exists_endsAt (IsPath.ne_nil (hY d hdI))
    exact ⟨t, ht, EndsAt.concat hcat h12.1 hP3.1 h12e hP3s (hP3e t ht)⟩

/-- Tacit uses: `sec_prelim_digraphs.subpath_wd` and `sec_prelim_digraphs.concat_wd` (the vertices of the
walk `Y_c[a_c,u] · Z[u,v] · Y_d[v,b_d]` are those of its three pieces). -/
theorem lem_s3_clean_columns.step_disjoint (hbetw : Paper.Statements.par_s3_between)
    (hsub : Paper.Statements.sec_prelim_digraphs.subpath_wd) (hcat : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_s3_clean_columns.step_disjoint := by
  intro V _ F h Y Z c d u v hY hdisj hZ hYZ hord hc hcd hdh hu hv e he hed
  obtain ⟨hpre, -, -, hother⟩ :=
    hbetw V F Z (fun x => listGraph (Y x)) h c d u v hZ hord hc hcd hdh hu hv
  have hcI : c ∈ Finset.Icc 1 h := Finset.mem_Icc.2 ⟨hc, by omega⟩
  have hdI : d ∈ Finset.Icc 1 h := Finset.mem_Icc.2 ⟨by omega, hdh⟩
  have huY : u ∈ Y c := List.mem_toFinset.1 hu.1
  have hvY : v ∈ Y d := List.mem_toFinset.1 hv.1
  rw [Finset.disjoint_left]
  intro x hx hxe
  rw [List.mem_toFinset] at hx
  rcases mem_shiftWalk hsub hcat (hY c hcI) (hY d hdI) hZ huY hvY hpre hx with hx | hx | hx
  · exact Finset.disjoint_left.1 (hdisj c hcI e he (by omega)) (List.mem_toFinset.2 hx) hxe
  · rw [Finset.mem_Icc] at he
    exact Finset.disjoint_left.1 (hother e he.1 he.2 hed) (List.mem_toFinset.2 hx) hxe
  · exact Finset.disjoint_left.1 (hdisj d hdI e he (by omega)) (List.mem_toFinset.2 hx) hxe

theorem fig_s3_shift_route (hshift : Paper.Statements.lem_s3_clean_columns.step_shift_path)
    (hdisjs : Paper.Statements.lem_s3_clean_columns.step_disjoint)
    (hbetw : Paper.Statements.par_s3_between) : Paper.Statements.fig_s3_shift_route := by
  intro V _ F Y Z u v hY hdisj hZ hYZ hord hu hv
  obtain ⟨hp, hs, ht⟩ := hshift V F 6 Y Z 2 5 u v hY hdisj hZ hYZ hord (by norm_num) (by norm_num)
    (by norm_num) hu hv
  obtain ⟨hpre, hcu, hdv, hother⟩ :=
    hbetw V F Z (fun x => listGraph (Y x)) 6 2 5 u v hZ hord (by norm_num) (by norm_num)
      (by norm_num) hu hv
  refine ⟨hp, hs, ht, ?_, ?_, hcu, hdv, hother 1 (by norm_num) (by norm_num) (Or.inl (by norm_num)),
    hother 6 (by norm_num) (by norm_num) (Or.inr (by norm_num)), ?_⟩
  · exact hdisjs V F 6 Y Z 2 5 u v hY hdisj hZ hYZ hord (by norm_num) (by norm_num) (by norm_num)
      hu hv 1 (by simp) (Or.inl (by norm_num))
  · exact hdisjs V F 6 Y Z 2 5 u v hY hdisj hZ hYZ hord (by norm_num) (by norm_num) (by norm_num)
      hu hv 6 (by simp) (Or.inr (by norm_num))
  · intro x hx y hy hyZ
    have hx' : 2 < x ∧ x < 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega
    have h1 := (hord 2 x (by norm_num) hx'.1 (by omega)).2.2.2 u hu.1 hu.2.1 y
      (List.mem_toFinset.2 hy) hyZ
    have h2 := (hord x 5 (by omega) hx'.2 (by norm_num)).2.2.2 y (List.mem_toFinset.2 hy) hyZ v
      hv.1 hv.2.1
    exact (mem_subpath_iff_precedes hZ.2 (Precedes.mem_left hpre) (Or.inr hpre)).2
      (Or.inr (Or.inr ⟨h1, h2⟩))


theorem lem_s3_clean_columns.step_oneshift
    (hshift : Paper.Statements.lem_s3_clean_columns.step_shift_path)
    (hdisjs : Paper.Statements.lem_s3_clean_columns.step_disjoint)
    (hout : Paper.Statements.def_s3_ordered.identity_outside_shift) :
    Paper.Statements.lem_s3_clean_columns.step_oneshift := by
  intro V _ F h Y Z hh hY hdisj hse hZ hYZ hord
  classical
  have hI : ∀ i < h, i + 1 ∈ Finset.Icc 1 h := fun i hi => Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hne : ∀ i < h, Y (i + 1) ≠ [] := fun i hi => IsPath.ne_nil (hY _ (hI i hi))
  obtain ⟨v0, -⟩ := exists_startsAt (hne 0 (by omega))
  haveI : Inhabited V := ⟨v0⟩
  -- the orders as maps of `List.range h`
  set g : ℕ → V := fun i => (Y (i + 1)).headD default with hg
  set g' : ℕ → V := fun i => (Y (i + 1)).getLastD default with hg'
  have hgs : ∀ i < h, StartsAt (Y (i + 1)) (g i) := by
    intro i hi
    obtain ⟨y, Y', hY'⟩ := List.exists_cons_of_ne_nil (hne i hi)
    simp [hg, hY', StartsAt]
  have hge : ∀ i < h, EndsAt (Y (i + 1)) (g' i) := by
    intro i hi
    simp only [hg', EndsAt]
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast (hne i hi)]; rfl
  have ha : pathStartsList Y h = (List.range h).map g := by
    unfold pathStartsList
    exact filterMap_range_eq_map (fun i hi => hgs i hi)
  have hb : pathEndsList Y h = (List.range h).map g' := by
    unfold pathEndsList
    exact filterMap_range_eq_map (fun i hi => hge i hi)
  have ginj : ∀ i < h, ∀ j < h, g i = g j → i = j := by
    intro i hi j hj he
    by_contra hij
    have := hdisj (i + 1) (hI i hi) (j + 1) (hI j hj) (by omega)
    exact Finset.disjoint_left.1 this (List.mem_toFinset.2 (StartsAt.mem (hgs i hi)))
      (List.mem_toFinset.2 (he ▸ StartsAt.mem (hgs j hj)))
  have g'inj : ∀ i < h, ∀ j < h, g' i = g' j → i = j := by
    intro i hi j hj he
    by_contra hij
    have := hdisj (i + 1) (hI i hi) (j + 1) (hI j hj) (by omega)
    exact Finset.disjoint_left.1 this (List.mem_toFinset.2 (EndsAt.mem (hge i hi)))
      (List.mem_toFinset.2 (he ▸ EndsAt.mem (hge j hj)))
  have hanod : (pathStartsList Y h).Nodup := by
    rw [ha]
    exact List.Nodup.map_on (fun i hi j hj he => ginj i (List.mem_range.1 hi) j
      (List.mem_range.1 hj) he) List.nodup_range
  have hbnod : (pathEndsList Y h).Nodup := by
    rw [hb]
    exact List.Nodup.map_on (fun i hi j hj he => g'inj i (List.mem_range.1 hi) j
      (List.mem_range.1 hj) he) List.nodup_range
  have hidxa : ∀ i < h, (pathStartsList Y h).idxOf (g i) = i := by
    intro i hi
    have hlen : i < (pathStartsList Y h).length := by rw [ha]; simpa using hi
    have : (pathStartsList Y h)[i]'hlen = g i := by simp [ha]
    rw [← this, List.Nodup.idxOf_getElem hanod]
  have hidxb : ∀ i < h, (pathEndsList Y h).idxOf (g' i) = i := by
    intro i hi
    have hlen : i < (pathEndsList Y h).length := by rw [hb]; simpa using hi
    have : (pathEndsList Y h)[i]'hlen = g' i := by simp [hb]
    rw [← this, List.Nodup.idxOf_getElem hbnod]
  have hmema : ∀ x ∈ pathStartsList Y h, ∃ i < h, x = g i := by
    intro x hx; rw [ha, List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx; exact ⟨i, List.mem_range.1 hi, rfl⟩
  have hmemb : ∀ x ∈ pathEndsList Y h, ∃ i < h, x = g' i := by
    intro x hx; rw [hb, List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx; exact ⟨i, List.mem_range.1 hi, rfl⟩
  have hordp : IsOrderedPair F (pathStartsList Y h) (pathEndsList Y h) := by
    refine ⟨hanod, hbnod, hse, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := hmema x (List.mem_toFinset.1 hx)
      exact IsPath.mem_verts (hY _ (hI i hi)) (StartsAt.mem (hgs i hi))
    · obtain ⟨i, hi, rfl⟩ := hmemb x (List.mem_toFinset.1 hx)
      exact IsPath.mem_verts (hY _ (hI i hi)) (EndsAt.mem (hge i hi))
  refine ⟨hordp, by rw [ha, hb]; simp, ?_⟩
  intro M hpm hinc hkind hone
  set a := pathStartsList Y h with ha'
  set b := pathEndsList Y h with hb'
  -- last and first vertices along `Z`
  let uOf : ℕ → V := fun c => Classical.epsilon (fun u => IsLastAlong Z (Y c).toFinset u)
  let vOf : ℕ → V := fun d => Classical.epsilon (fun v => IsFirstAlong Z (Y d).toFinset v)
  have huOf : ∀ c ∈ Finset.Icc 1 h, IsLastAlong Z (Y c).toFinset (uOf c) := by
    intro c hc
    obtain ⟨x, hx, hxZ⟩ := IsPathDigraph.exists_mem_inter (hYZ c hc)
    exact Classical.epsilon_spec (exists_isLastAlong ⟨x, hx, hxZ⟩)
  have hvOf : ∀ d ∈ Finset.Icc 1 h, IsFirstAlong Z (Y d).toFinset (vOf d) := by
    intro d hd
    obtain ⟨x, hx, hxZ⟩ := IsPathDigraph.exists_mem_inter (hYZ d hd)
    exact Classical.epsilon_spec (exists_isFirstAlong ⟨x, hx, hxZ⟩)
  let P : V × V → List V := fun e =>
    if a.idxOf e.1 = b.idxOf e.2 then Y (a.idxOf e.1 + 1)
    else shiftWalk (Y (a.idxOf e.1 + 1)) Z (Y (b.idxOf e.2 + 1)) (uOf (a.idxOf e.1 + 1))
      (vOf (b.idxOf e.2 + 1))
  -- each pair of the matching
  have hpair : ∀ e ∈ M, ∃ i < h, ∃ j < h, e.1 = g i ∧ e.2 = g' j ∧ a.idxOf e.1 = i ∧
      b.idxOf e.2 = j := by
    intro e he
    obtain ⟨i, hi, hei⟩ := hmema e.1 (hpm.1 e he).1
    obtain ⟨j, hj, hej⟩ := hmemb e.2 (hpm.1 e he).2
    exact ⟨i, hi, j, hj, hei, hej, by rw [hei, hidxa i hi], by rw [hej, hidxb j hj]⟩
  have hfwd : ∀ e ∈ M, a.idxOf e.1 ≠ b.idxOf e.2 →
      P e = shiftWalk (Y (a.idxOf e.1 + 1)) Z (Y (b.idxOf e.2 + 1)) (uOf (a.idxOf e.1 + 1))
        (vOf (b.idxOf e.2 + 1)) ∧ a.idxOf e.1 < b.idxOf e.2 := by
    intro e he hne'
    refine ⟨by simp only [P, if_neg hne'], ?_⟩
    rcases hkind e he with h1 | h1
    · exact absurd h1 hne'
    · exact h1
  refine ⟨P, fun e he => ?_, fun e he e' he' hee' => ?_⟩
  · obtain ⟨i, hi, j, hj, he1, he2, hai, hbj⟩ := hpair e he
    by_cases hid : a.idxOf e.1 = b.idxOf e.2
    · have hij : i = j := by rw [← hai, ← hbj]; exact hid
      subst hij
      have hPe : P e = Y (i + 1) := by simp only [P, if_pos hid, hai]
      rw [hPe, he1, he2]
      exact ⟨hY _ (hI i hi), hgs i hi, hge i hj⟩
    · obtain ⟨hPe, hlt⟩ := hfwd e he hid
      rw [hai, hbj] at hPe hlt
      have := hshift V F h Y Z (i + 1) (j + 1) (uOf (i + 1)) (vOf (j + 1)) hY hdisj hZ hYZ hord
        (by omega) (by omega) (by omega) (huOf _ (hI i hi)) (hvOf _ (hI j hj))
      obtain ⟨hp, ⟨s, hs1, hs2⟩, ⟨t, ht1, ht2⟩⟩ := this
      rw [hPe, he1, he2, StartsAt.unique (hgs i hi) hs1, EndsAt.unique (hge j hj) ht1]
      exact ⟨hp, hs2, ht2⟩
  · -- disjointness of the paths of two distinct pairs
    obtain ⟨i, hi, j, hj, he1, he2, hai, hbj⟩ := hpair e he
    obtain ⟨i', hi', j', hj', he1', he2', hai', hbj'⟩ := hpair e' he'
    -- identity pairs and the forward shift
    have hidpath : ∀ f ∈ M, a.idxOf f.1 = b.idxOf f.2 → P f = Y (a.idxOf f.1 + 1) := by
      intro f hf hid; simp only [P, if_pos hid]
    -- the disjointness of an identity pair and a forward shift
    have hmixed : ∀ f ∈ M, ∀ f₀ ∈ M, f ≠ f₀ → a.idxOf f.1 = b.idxOf f.2 →
        a.idxOf f₀.1 ≠ b.idxOf f₀.2 → Disjoint (P f).toFinset (P f₀).toFinset := by
      intro f hf f₀ hf₀ hff hid hnid
      obtain ⟨k, hk, k', hk', hf1, hf2, hak, hbk⟩ := hpair f hf
      obtain ⟨c, hc, d, hd, hc1, hc2, hac, hbd⟩ := hpair f₀ hf₀
      obtain ⟨hP0, hlt⟩ := hfwd f₀ hf₀ hnid
      have hfs : IsForwardShift a b f₀ := hlt
      have hothers : ∀ f' ∈ M, f' ≠ f₀ → IsIdentityPair a b f' := by
        intro f' hf' hne'
        rcases hkind f' hf' with h1 | h1
        · exact h1
        · exact absurd (hone f' hf' f₀ hf₀ h1 hfs) hne'
      have hcase := hout V F a b M f₀ hordp hpm hinc hf₀ hfs hothers f hf hff
      rw [hidpath f hf hid, hP0]
      rw [hac, hbd] at hP0 hlt hcase ⊢
      rw [hak] at hcase ⊢
      have := hdisjs V F h Y Z (c + 1) (d + 1) (uOf (c + 1)) (vOf (d + 1)) hY hdisj hZ hYZ hord
        (by omega) (by omega) (by omega) (huOf _ (hI c hc)) (hvOf _ (hI d hd)) (k + 1) (hI k hk)
        (by omega)
      exact this.symm
    by_cases hid : a.idxOf e.1 = b.idxOf e.2 <;> by_cases hid' : a.idxOf e'.1 = b.idxOf e'.2
    · rw [hidpath e he hid, hidpath e' he' hid', hai, hai']
      have hii : i ≠ i' := by
        intro hii; subst hii
        exact hee' (hpm.2.1 e he e' he' (by rw [he1, he1']))
      exact hdisj (i + 1) (hI i hi) (i' + 1) (hI i' hi') (by omega)
    · exact hmixed e he e' he' hee' hid hid'
    · exact (hmixed e' he' e he (Ne.symm hee') hid' hid).symm
    · exact absurd (hone e he e' he' (hfwd e he hid).2 (hfwd e' he' hid').2) hee'


theorem lem_s3_clean_columns (hcols : Paper.Statements.lem_s3_clean_columns.step_columns)
    (hone : Paper.Statements.lem_s3_clean_columns.step_oneshift) :
    Paper.Statements.lem_s3_clean_columns := by
  intro V _ D p h m ℓ hh hm hp hℓ
  obtain ⟨q, Y, Z, hq, hsub, hA, hB, hν⟩ := hcols V D p h m ℓ hh hm hp hℓ
  refine ⟨q, hq, fun ν hνI => ?_, hsub, hA, hB⟩
  obtain ⟨-, hYp, hYd, hAo, hBo, hZ, hYZ, hord⟩ := hν ν hνI
  have hdisjAB : Disjoint (q.A ν) (q.B ν) := by
    rw [Finset.mem_Icc] at hνI
    exact (hq.2.2.2.2.1 ν hνI.1 hνI.2).2.2.1
  refine ⟨pathStartsList (Y ν) h, pathEndsList (Y ν) h, hAo, hBo, ?_⟩
  refine hone V (q.S ν) h (Y ν) (Z ν) (by omega) hYp hYd ?_ hZ hYZ hord
  rw [hAo.2, hBo.2]; exact hdisjAB

/-- Last step of the proof of `lem:s3-column`: numbering `h` of the references in the order of `Z`.
The paper's proof (lines 8439-8440) cites `obs:subpath`(i) and (ii): the paths `Y ∩ Z` are subpaths of
`Z`, and disjoint ones are ordered on `Z`. This is the argument of `sec:s3-grids` (lines 8100-8101), which
the Lean proof uses in the form `sec_s3_grids.meets_dichotomy` (tacit); the cited `obs_subpath.i` and
`obs_subpath.ii` are therefore kept as hypotheses but not used directly. -/
theorem lem_s3_column.step_order (hdich : Paper.Statements.sec_s3_grids.meets_dichotomy)
    (_hsub_i : Paper.Statements.obs_subpath.i) (_hsub_ii : Paper.Statements.obs_subpath.ii) :
    Paper.Statements.lem_s3_column.step_order := by
  intro V _ D Z Ys h hZ hdisj hYZ hcard
  classical
  -- key of a path: the first position on `Z` of one of its vertices
  have hex : ∀ Y ∈ Ys, ∃ v ∈ Y, v ∈ Z := by
    intro Y hY
    obtain ⟨v, hv, hvZ⟩ := IsPathDigraph.exists_mem_inter (hYZ Y hY)
    exact ⟨v, List.mem_toFinset.1 hv, hvZ⟩
  let key : List V → ℕ := fun Y => if hY : ∃ v ∈ Y, v ∈ Z then
    Z.idxOf (Classical.choose (exists_isFirstAlong (X := Y.toFinset) (Q := Z)
      (by obtain ⟨v, hv, hvZ⟩ := hY; exact ⟨v, List.mem_toFinset.2 hv, hvZ⟩))) else 0
  have hkey : ∀ Y ∈ Ys, ∃ v, IsFirstAlong Z Y.toFinset v ∧ key Y = Z.idxOf v := by
    intro Y hY
    refine ⟨_, Classical.choose_spec (exists_isFirstAlong (X := Y.toFinset) (Q := Z)
      (by obtain ⟨v, hv, hvZ⟩ := hex Y hY; exact ⟨v, List.mem_toFinset.2 hv, hvZ⟩)), ?_⟩
    simp only [key, dif_pos (hex Y hY)]
  -- the relation `MeetsBefore` and the keys
  have hmb : ∀ Y ∈ Ys, ∀ Y' ∈ Ys, Y ≠ Y' →
      (MeetsBefore Z (listGraph Y) (listGraph Y') ↔ key Y < key Y') := by
    intro Y hY Y' hY' hne
    obtain ⟨v, hv, hkv⟩ := hkey Y hY
    obtain ⟨v', hv', hkv'⟩ := hkey Y' hY'
    have hdj : Disjoint ((listGraph Y).verts ∩ Z.toFinset) ((listGraph Y').verts ∩ Z.toFinset) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left (hdisj Y hY Y' hY' hne))
    constructor
    · intro h
      have := h.2.2.2 v hv.1 hv.2.1 v' hv'.1 hv'.2.1
      rw [hkv, hkv']; exact Precedes.idxOf_lt hZ.2 this
    · intro hlt
      rcases hdich V D Z (listGraph Y) (listGraph Y') hZ (hYZ Y hY) (hYZ Y' hY') hdj with h | h
      · exact h
      · have := h.2.2.2 v' hv'.1 hv'.2.1 v hv.1 hv.2.1
        have := Precedes.idxOf_lt hZ.2 this
        rw [hkv, hkv'] at hlt; omega
  have hkinj : Set.InjOn key (Ys : Set (List V)) := by
    intro Y hY Y' hY' he
    by_contra hne
    obtain ⟨v, hv, hkv⟩ := hkey Y hY
    obtain ⟨v', hv', hkv'⟩ := hkey Y' hY'
    have : v = v' := eq_of_idxOf_eq hv.2.1 hv'.2.1 (by rw [← hkv, ← hkv']; exact he)
    subst this
    exact Finset.disjoint_left.1 (hdisj Y hY Y' hY' hne) hv.1 hv'.1
  -- the keys in increasing order
  set K := Ys.image key with hK
  have hKc : K.card = Ys.card := Finset.card_image_of_injOn hkinj
  have hKmem : ∀ k ∈ K, ∃ Y ∈ Ys, key Y = k := fun k hk => by
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hk; exact ⟨Y, hY, rfl⟩
  let pick : ℕ → List V := fun k => if hk : k ∈ K then Classical.choose (hKmem k hk) else []
  have hpick : ∀ k ∈ K, pick k ∈ Ys ∧ key (pick k) = k := by
    intro k hk
    simp only [pick, dif_pos hk]
    exact Classical.choose_spec (hKmem k hk)
  let Yf : ℕ → List V := fun x => if hx : x - 1 < K.card then pick (K.orderEmbOfFin rfl ⟨x - 1, hx⟩)
    else []
  have hYf : ∀ x ∈ Finset.Icc 1 h, ∃ hx : x - 1 < K.card,
      Yf x ∈ Ys ∧ key (Yf x) = K.orderEmbOfFin rfl ⟨x - 1, hx⟩ := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    have hx' : x - 1 < K.card := by omega
    refine ⟨hx', ?_⟩
    simp only [Yf, dif_pos hx']
    exact hpick _ (Finset.orderEmbOfFin_mem K rfl _)
  refine ⟨Yf, fun x hx => (hYf x hx).2.1, ?_, ?_⟩
  · intro x hx x' hx' he
    obtain ⟨h1, -, hk1⟩ := hYf x hx
    obtain ⟨h2, -, hk2⟩ := hYf x' hx'
    have : K.orderEmbOfFin rfl ⟨x - 1, h1⟩ = K.orderEmbOfFin rfl ⟨x' - 1, h2⟩ := by
      rw [← hk1, ← hk2, he]
    have := congrArg Fin.val ((K.orderEmbOfFin rfl).injective this)
    simp only at this
    simp only [Finset.coe_Icc, Set.mem_Icc] at hx hx'
    omega
  · intro x x' hx hxx' hx'
    have hxI : x ∈ Finset.Icc 1 h := Finset.mem_Icc.2 ⟨hx, by omega⟩
    have hx'I : x' ∈ Finset.Icc 1 h := Finset.mem_Icc.2 ⟨by omega, hx'⟩
    obtain ⟨h1, hm1, hk1⟩ := hYf x hxI
    obtain ⟨h2, hm2, hk2⟩ := hYf x' hx'I
    have hlt : key (Yf x) < key (Yf x') := by
      rw [hk1, hk2]
      apply (K.orderEmbOfFin rfl).strictMono
      show x - 1 < x' - 1
      omega
    have hne : Yf x ≠ Yf x' := fun he => by rw [he] at hlt; exact lt_irrefl _ hlt
    exact (hmb _ hm1 _ hm2 hne).2 hlt


/-- Tacit use of `sec_prelim_digraphs.path_subgraph`: the references and `T` are subgraphs of
`D(𝓢,𝓟)`, so their union `F` is (and a path of `F` is a path of `D(𝓢,𝓟)`). -/
theorem lem_s3_column.step_rrst (hrrst : Paper.Statements.prop_rrst_column)
    (hpar : Paper.Statements.lem_s3_column.param_rrst)
    (hrefs : Paper.Statements.def_s3_temporal.refs_linkage)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.lem_s3_column.step_rrst := by
  intro V _ D p h m L hh hm hp hL T hT hmeet hacyc
  have hm1 : 1 ≤ m := le_trans (Nat.one_le_pow _ _ (by omega)) hm
  obtain ⟨hRs, hRc⟩ := hrefs V D p _ m L ⟨hm1, hp, hL⟩
  set Rs := references p L 1 m with hRsdef
  set F := (linkGraph Rs).union (listGraph T) with hF
  obtain ⟨-, -, hpp⟩ := hpar h hh
  set pp := h * (h + 1) / 2 with hppdef
  have hen := enum_spec Rs ([] : List V)
  set U : ℕ → List V := fun k => Rs.toList.getD (k - 1) [] with hU
  have hUmem : ∀ c ∈ Finset.Icc 1 pp, U c ∈ Rs := by
    intro c hc
    have : c ∈ (Finset.Icc 1 Rs.card : Set ℕ) := by
      simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc] at hc ⊢; rw [hRc]; omega
    exact hen.mapsTo this
  have hUinj : ∀ c ∈ Finset.Icc 1 pp, ∀ c' ∈ Finset.Icc 1 pp, U c = U c' → c = c' := by
    intro c hc c' hc' he
    have h1 : c ∈ (Finset.Icc 1 Rs.card : Set ℕ) := by
      simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc] at hc ⊢; rw [hRc]; omega
    have h2 : c' ∈ (Finset.Icc 1 Rs.card : Set ℕ) := by
      simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc] at hc' ⊢; rw [hRc]; omega
    exact hen.injOn h1 h2 he
  have hFsub : F.IsSubgraph (p.part 1 m) :=
    union_isSubgraph (IsLinkage.linkGraph_isSubgraph hps hRs.1) (IsPath.listGraph_isSubgraph hps hT)
  have hUpath : ∀ c ∈ Finset.Icc 1 pp, IsPath F (U c) := by
    intro c hc
    exact IsPath.mono (isSubgraph_union_left _ _)
      (isPath_linkGraph (hUmem c hc) (IsXYLinkage.isPath hRs (hUmem c hc)))
  have hUdisj : ∀ c ∈ Finset.Icc 1 pp, ∀ c' ∈ Finset.Icc 1 pp, c ≠ c' →
      Disjoint (U c).toFinset (U c').toFinset := by
    intro c hc c' hc' hne
    exact IsLinkage.disjoint hRs.1 (hUmem c hc) (hUmem c' hc') (fun he => hne (hUinj c hc c' hc' he))
  have hTF : IsPath F T :=
    IsPath.mono (isSubgraph_union_right _ _) ⟨IsWalk.isWalk_listGraph hT.1, hT.2⟩
  obtain ⟨Z, hZ, I, hI, hIc, hIZ⟩ := hrrst V h (by omega) F U hacyc hUpath hUdisj
    ⟨T, hTF, fun c hc => hmeet (U c) (hUmem c hc)⟩
  refine ⟨Z, hZ, IsPath.mono hFsub hZ, I.image U, ?_, ?_, ?_⟩
  · intro Y hY
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hY
    exact hUmem c (hI hc)
  · rw [Finset.card_image_of_injOn (fun c hc c' hc' he => hUinj c (hI hc) c' (hI hc') he)]
    exact hIc
  · intro Y hY
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hY
    rw [inter_comm]; exact hIZ c hc

theorem lem_s3_column.step_walks (hwalks : Paper.Statements.lem_s3_walks)
    (hb : Paper.Statements.lem_s3_column.param_b) :
    Paper.Statements.lem_s3_column.step_walks := by
  intro V _ D p h m L hh hm hp hL ord hord c hc
  have hbb : (h - 1) ^ 2 * (h - 1) ^ 2 = (h - 1) ^ 4 := by
    have := hb h; rw [Nat.add_sub_cancel] at this; rw [← this]; ring
  have hP1 : 1 ≤ (h - 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  generalize (h - 1) ^ 2 = P' at hbb hP1 hp hL hord hc ⊢
  rw [← hbb] at hm
  rw [Finset.mem_Icc] at hc
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have hm1 : 1 ≤ m := le_trans (Nat.one_le_iff_ne_zero.2 (by positivity)) hm
  have hcm : (c' + 1) * P' ≤ m := le_trans (Nat.mul_le_mul_right _ hc.2) hm
  have hexp : (c' + 1) * P' = c' * P' + P' := by ring
  obtain ⟨X, hX, h1, h2⟩ := hwalks V D p (P' + 1) m L ⟨hm1, hp, hL⟩ (c' * P' + 1) ((c' + 1) * P')
    (by omega) (by omega) hcm (by push_cast; ring_nf; rfl)
    (ord (c' + 1)) (hord.mapsTo (by simp only [Finset.coe_Icc, Set.mem_Icc]; omega))
    (ord (c' + 1 + 1)) (hord.mapsTo (by simp only [Finset.coe_Icc, Set.mem_Icc]; omega))
  exact ⟨X, hX, h1, h2⟩


theorem lem_s3_column.step_walk_all (hwalks : Paper.Statements.lem_s3_column.step_walks)
    (hb : Paper.Statements.lem_s3_column.param_b)
    (hrefs : Paper.Statements.def_s3_temporal.refs_linkage) :
    Paper.Statements.lem_s3_column.step_walk_all := by
  intro V _ D p h m L hh hm hp hL
  classical
  have hm1 : 1 ≤ m := le_trans (Nat.one_le_pow _ _ (by omega)) hm
  obtain ⟨-, hRc⟩ := hrefs V D p _ m L ⟨hm1, hp, hL⟩
  set Rs := references p L 1 m with hRsdef
  have hen := enum_spec Rs ([] : List V)
  rw [hRc] at hen
  set ord : ℕ → List V := fun k => Rs.toList.getD (k - 1) [] with hord
  have hW := hwalks V D p h m L hh hm hp hL ord hen
  have hbb : (h - 1) ^ 2 * (h - 1) ^ 2 = (h - 1) ^ 4 := by
    have := hb h; rw [Nat.add_sub_cancel] at this; rw [← this]; ring
  have hP1 : 1 ≤ (h - 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  rw [← hbb] at hm
  generalize hPdef : (h - 1) ^ 2 = P' at hP1 hm hW hen
  -- the walks between consecutive references
  have hW' : ∀ c, ∃ X : ℕ → List V, c ∈ Finset.Icc 1 P' →
      IsTemporalWalk p Rs ((c - 1) * P' + 1) (c * P') X ∧
        X ((c - 1) * P' + 1) = ord c ∧ X (c * P' + 1) = ord (c + 1) := by
    intro c
    by_cases hc : c ∈ Finset.Icc 1 P'
    · obtain ⟨X, hX⟩ := hW c hc; exact ⟨X, fun _ => hX⟩
    · exact ⟨fun _ => [], fun h' => absurd h' hc⟩
  choose Xc hXc using hW'
  have hordm : ∀ k ∈ Finset.Icc 1 (P' + 1), ord k ∈ Rs := fun k hk => hen.mapsTo (by simpa using hk)
  -- the block of an index
  let blk : ℕ → ℕ := fun g => (g - 1) / P' + 1
  have hblk : ∀ g, 1 ≤ g → g ≤ P' * P' →
      blk g ∈ Finset.Icc 1 P' ∧ (blk g - 1) * P' + 1 ≤ g ∧ g ≤ blk g * P' := by
    intro g hg1 hg2
    have h1 := Nat.div_add_mod (g - 1) P'
    have h2 := Nat.mod_lt (g - 1) (show 0 < P' by omega)
    have h3 : (g - 1) / P' < P' := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    refine ⟨Finset.mem_Icc.2 ⟨Nat.le_add_left 1 _, Nat.succ_le_of_lt h3⟩, ?_, ?_⟩
    · simp only [blk, Nat.add_sub_cancel]
      have : (g - 1) / P' * P' = P' * ((g - 1) / P') := by ring
      omega
    · simp only [blk]
      have : ((g - 1) / P' + 1) * P' = P' * ((g - 1) / P') + P' := by ring
      omega
  have hblk_eq : ∀ g c, c ∈ Finset.Icc 1 P' → (c - 1) * P' + 1 ≤ g → g ≤ c * P' → blk g = c := by
    intro g c hc hlo hhi
    rw [Finset.mem_Icc] at hc
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hlo
    simp only [blk]
    congr 1
    apply Nat.div_eq_of_lt_le
    · omega
    · have : (c' + 1) * P' = c' * P' + P' := by ring
      omega
  let X : ℕ → List V := fun g => if g ≤ P' * P' then Xc (blk g) g else ord (P' + 1)
  have hXin : ∀ g, 1 ≤ g → g ≤ P' * P' → X g = Xc (blk g) g := by
    intro g _ hg; simp only [X, if_pos hg]
  have hXnext : ∀ g, 1 ≤ g → g ≤ P' * P' → X (g + 1) = Xc (blk g) (g + 1) := by
    intro g hg1 hg2
    obtain ⟨hc, hlo, hhi⟩ := hblk g hg1 hg2
    rcases Nat.lt_or_ge g (blk g * P') with hlt | hge
    · have hle : g + 1 ≤ P' * P' := by
        rw [Finset.mem_Icc] at hc
        have : blk g * P' ≤ P' * P' := Nat.mul_le_mul_right _ hc.2
        omega
      rw [hXin (g + 1) (by omega) hle, hblk_eq (g + 1) (blk g) hc (by omega) (by omega)]
    · have hgeq : g = blk g * P' := le_antisymm hhi hge
      have hend : Xc (blk g) (g + 1) = ord (blk g + 1) := by
        have := (hXc (blk g) hc).2.2; rw [← hgeq] at this; exact this
      rw [hend]
      by_cases hlast : blk g = P'
      · have : ¬ (g + 1 ≤ P' * P') := by rw [hgeq, hlast]; omega
        simp only [X, if_neg this]
        rw [hlast]
      · have hc' : blk g + 1 ∈ Finset.Icc 1 P' := by
          rw [Finset.mem_Icc] at hc ⊢; omega
        have hle : g + 1 ≤ P' * P' := by
          rw [Finset.mem_Icc] at hc'
          have : (blk g + 1) * P' ≤ P' * P' := Nat.mul_le_mul_right _ hc'.2
          have : (blk g + 1) * P' = blk g * P' + P' := by ring
          omega
        rw [hXin (g + 1) (by omega) hle]
        have hb1 : blk (g + 1) = blk g + 1 := by
          apply hblk_eq (g + 1) (blk g + 1) hc'
          · simp only [Nat.add_sub_cancel]; omega
          · have : (blk g + 1) * P' = blk g * P' + P' := by ring
            omega
        rw [hb1]
        have := (hXc (blk g + 1) hc').2.1
        simp only [Nat.add_sub_cancel] at this
        rw [← hgeq] at this
        exact this
  refine ⟨X, ⟨fun g hg => ?_, fun g hg => ?_⟩, fun R hR => ?_⟩
  · rw [Finset.mem_Icc] at hg
    by_cases hgb : g ≤ P' * P'
    · obtain ⟨hc, hlo, hhi⟩ := hblk g hg.1 hgb
      rw [hXin g hg.1 hgb]
      exact (hXc (blk g) hc).1.1 g (Finset.mem_Icc.2 ⟨hlo, by omega⟩)
    · simp only [X, if_neg hgb]
      exact hordm (P' + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
  · rw [Finset.mem_Icc] at hg
    by_cases hgb : g ≤ P' * P'
    · obtain ⟨hc, hlo, hhi⟩ := hblk g hg.1 hgb
      rw [hXin g hg.1 hgb, hXnext g hg.1 hgb]
      exact (hXc (blk g) hc).1.2 g (Finset.mem_Icc.2 ⟨hlo, hhi⟩)
    · left
      have : ¬ (g + 1 ≤ P' * P') := by omega
      simp only [X, if_neg hgb, if_neg this]
  · obtain ⟨k, hk, rfl⟩ := hen.surjOn hR
    simp only [Finset.coe_Icc, Set.mem_Icc] at hk
    by_cases hkP : k ≤ P'
    · have hc : k ∈ Finset.Icc 1 P' := Finset.mem_Icc.2 ⟨hk.1, hkP⟩
      have hle : (k - 1) * P' + 1 ≤ P' * P' := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        have : k' * P' + P' ≤ P' * P' := by
          have : (k' + 1) * P' ≤ P' * P' := Nat.mul_le_mul_right _ hkP
          have e : (k' + 1) * P' = k' * P' + P' := by ring
          omega
        omega
      refine ⟨(k - 1) * P' + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      rw [hXin _ (by omega) hle, hblk_eq _ k hc le_rfl (by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        have e : (k' + 1) * P' = k' * P' + P' := by ring
        omega)]
      exact (hXc k hc).2.1
    · have hk' : k = P' + 1 := by omega
      subst hk'
      refine ⟨P' * P' + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      have : ¬ (P' * P' + 1 ≤ P' * P') := by omega
      simp only [X, if_neg this]

theorem lem_s3_column.step_lift (hlift : Paper.Statements.def_s3_temporal.lift_exists)
    (hpath : Paper.Statements.lem_s3_lift.item_s3_lift_path)
    (hacyc : Paper.Statements.lem_s3_lift.item_s3_lift_acyclic) :
    Paper.Statements.lem_s3_column.step_lift := by
  intro V _ D p h m L hh hm hp hL X hX hvis
  have hm1 : 1 ≤ m := le_trans (Nat.one_le_pow _ _ (by omega)) hm
  have hTS : TemporalSetting D p ((h - 1) ^ 2 + 1) m L := ⟨hm1, hp, hL⟩
  obtain ⟨J, hJ⟩ := hlift V D p _ m L hTS 1 m X le_rfl hm1 le_rfl hX
  have hT : IsLift p (references p L 1 m) 1 m X (liftOf p X J 1 m) := ⟨J, hJ, rfl⟩
  obtain ⟨hTp, -, -, hTm⟩ := hpath V D p _ m L hTS 1 m X _ le_rfl hm1 le_rfl hX hT
  exact ⟨_, hT, hTp, fun R hR => hTm R (hvis R hR),
    hacyc V D p _ m L hTS 1 m X _ le_rfl hm1 le_rfl hX hT⟩

theorem lem_s3_column (hwalk : Paper.Statements.lem_s3_column.step_walk_all)
    (hlift : Paper.Statements.lem_s3_column.step_lift)
    (hrrst : Paper.Statements.lem_s3_column.step_rrst)
    (hord : Paper.Statements.lem_s3_column.step_order)
    (hrefs : Paper.Statements.def_s3_temporal.refs_linkage) :
    Paper.Statements.lem_s3_column := by
  intro V _ D p h m L hh hm hp hL
  have hm1 : 1 ≤ m := le_trans (Nat.one_le_pow _ _ (by omega)) hm
  obtain ⟨hRs, -⟩ := hrefs V D p _ m L ⟨hm1, hp, hL⟩
  obtain ⟨X, hX, hvis⟩ := hwalk V D p h m L hh hm hp hL
  obtain ⟨T, -, hT, hTm, hTa⟩ := hlift V D p h m L hh hm hp hL X hX hvis
  obtain ⟨Z, -, hZ, Ys, hYs, hYc, hYZ⟩ := hrrst V D p h m L hh hm hp hL T hT hTm hTa
  obtain ⟨Y, hYm, hYi, hYo⟩ := hord V (p.part 1 m) Z Ys h hZ
    (fun Y hY Y' hY' hne => IsLinkage.disjoint hRs.1 (hYs hY) (hYs hY') hne) hYZ hYc
  exact ⟨Y, fun x hx => hYs (hYm x hx), hYi, Z, hZ, fun x hx => hYZ _ (hYm x hx), hYo⟩


/-- Tacit use of `sec_prelim_digraphs.path_subgraph`: a path of `D`, regarded as a subgraph, lies in `D`. -/
theorem sec_s3_prep.rrst_paths (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) : Paper.Statements.sec_s3_prep.rrst_paths := by
  intro V _ D
  -- the arcs of a list without repetition
  have harcs : ∀ Q : List V, Q.Nodup → (listGraph Q).arcs = (listArcs Q).toFinset := by
    intro Q hQ
    ext e
    rw [mem_listGraph_arcs, List.mem_toFinset]
    constructor
    · exact fun h => h.1
    · intro he
      refine ⟨he, fun h => ?_⟩
      have hinf := (mem_listArcs (e := e)).1 he
      have := hinf.nodup hQ
      rw [h] at this
      simp at this
  -- the shape of a path
  have hshape : ∀ Q : List V, Q ≠ [] → Q.Nodup → ∀ G : RRSTDigraph V (V × V),
      G.tail = Prod.fst → G.head = Prod.snd → G.IsPathShape (listGraph Q).toRRSTSub := by
    intro Q hne hQ G ht hh
    refine ⟨Q, listArcs Q, hne, hQ, ?_, fun i e he => ?_, rfl, ?_⟩
    · unfold listArcs
      rw [List.length_zip, List.length_tail]
      have : 0 < Q.length := List.length_pos_of_ne_nil hne
      omega
    · unfold listArcs at he
      rw [List.getElem?_zip_eq_some] at he
      rw [ht, hh]
      exact ⟨he.1, by rw [← List.getElem?_tail]; exact he.2⟩
    · exact harcs Q hQ
  -- a path shape is the digraph of its list of vertices
  have hshape' : ∀ (G : RRSTDigraph V (V × V)) (H : RRSTSub V (V × V)), G.tail = Prod.fst →
      G.head = Prod.snd → G.IsPathShape H → ∃ vs : List V, vs ≠ [] ∧ vs.Nodup ∧
        H.verts = vs.toFinset ∧ H.edges = (listArcs vs).toFinset := by
    intro G H ht hh ⟨vs, es, hne, hnd, hlen, hes, hv, he⟩
    refine ⟨vs, hne, hnd, hv, ?_⟩
    rw [he, listArcs_eq_of_consecutive hlen (fun i e h => by have := hes i e h; rw [ht, hh] at this; exact this)]
  refine ⟨fun Q hQ => ⟨⟨fun v hv => (IsPath.listGraph_isSubgraph hps hQ).1 hv,
    fun e he => (IsPath.listGraph_isSubgraph hps hQ).2 he, fun e he => (listGraph Q).arcs_sub e he⟩,
    hshape Q (IsPath.ne_nil hQ) hQ.2 _ rfl rfl⟩, fun H ⟨hsub, hps⟩ => ?_, fun H => ⟨fun hps => ?_, ?_⟩⟩
  · obtain ⟨vs, hne, hnd, hv, he⟩ := hshape' _ H rfl rfl hps
    have hvD : ∀ v ∈ vs, v ∈ D.verts := by
      intro v hv'
      have : v ∈ H.verts := by rw [hv]; exact List.mem_toFinset.2 hv'
      exact hsub.1 this
    have heD : ∀ e ∈ listArcs vs, e ∈ D.arcs := by
      intro e he'
      have : e ∈ H.edges := by rw [he]; exact List.mem_toFinset.2 he'
      exact hsub.2.1 this
    have hpath : IsPath D vs := ⟨isWalk_iff_listArcs.2 ⟨hne, hvD, heD⟩, hnd⟩
    refine ⟨vs, hpath, ?_⟩
    cases H with
    | mk hverts hedges =>
      simp only at hv he
      simp only [Digraph.toRRSTSub, hv, he, harcs vs hnd]
      rfl
  · obtain ⟨vs, hne, hnd, hv, he⟩ := hshape' _ _ rfl rfl hps
    refine ⟨vs, hne, hnd, Digraph.ext' ?_ ?_⟩
    · exact hv.symm
    · rw [harcs vs hnd]; exact he.symm
  · rintro ⟨Y, hne, hnd, rfl⟩
    exact hshape Y hne hnd _ rfl rfl

end Paper.Proofs
