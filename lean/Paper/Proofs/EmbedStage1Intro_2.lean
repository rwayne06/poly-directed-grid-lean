import Paper.Statements.Stage1
import Paper.Statements.Embed
import Paper.Statements.Prep
import Paper.Statements.Geo
import Paper.Statements.Density
import Paper.Statements.PrelimGrid
import Paper.Statements.Anchor
import Paper.Statements.PrelimWL
import Paper.Lib.EmbedStage1Intro

/-!
# Proofs of the claims of Section 11 (`sec:stage1`, Stage 1: an expansion or a good path)

`thm:main`, `thm:stage1`, the parameter facts of `tab:params`, `thm:core` and the steps of its proof
(parts 1 to 5), the proof of `thm:main` and the bound of `thm:stage1`.
-/

namespace Paper.Proofs

open Paper.Defs

theorem eq_stage1_bound : Paper.Statements.eq_stage1_bound := by
  intro k w ℓ _ _ _
  refine ⟨rfl, ?_⟩
  show 3 * ((stage1NN k w ℓ : ℤ) + 1) * (((stage1NN k w ℓ / 2 : ℕ) : ℤ) + 1) - 4 ≤ _
  generalize stage1NN k w ℓ = N
  have hq : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
  have hq' : (2 : ℤ) * ((N / 2 : ℕ) : ℤ) ≤ N := by exact_mod_cast hq
  have hN : (0 : ℤ) ≤ N := by positivity
  have hq0 : (0 : ℤ) ≤ ((N / 2 : ℕ) : ℤ) := by positivity
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · norm_num
  · have h1 : (1 : ℤ) ≤ N := by exact_mod_cast hpos
    nlinarith

theorem thm_core.part_core_3.ceil_bound : Paper.Statements.thm_core.part_core_3.ceil_bound := by
  intro n d' q hn hq hqn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hqn' : (q : ℝ) ≤ n := by exact_mod_cast hqn
  have h1 : ((n * d' : ℕ) : ℝ) / n = d' := by
    push_cast; field_simp
  refine ⟨h1, ?_⟩
  refine le_trans ?_ (Nat.le_ceil _)
  exact div_le_div_of_nonneg_left (by positivity) hq' hqn'

theorem thm_stage1.kH_count (h₁ : Paper.Statements.eq_Hwl_count) :
    Paper.Statements.thm_stage1.kH_count := by
  intro w ℓ hw hℓ σ
  obtain ⟨h1, h2, h3⟩ := h₁ w ℓ σ hw hℓ
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h1]; nlinarith [Nat.zero_le ((ℓ + 2) * w ^ 2)]
  · rw [mul_comm w]; exact Nat.mul_le_mul_right _ (by omega)
  · rw [h1]; exact h2.trans (le_of_eq h3)

theorem thm_stage1.tP_wd (h₁ : Paper.Statements.thm_stage1.kH_count) :
    Paper.Statements.thm_stage1.tP_wd := by
  intro w ℓ hw hℓ σ
  unfold tPwl
  rw [(h₁ w ℓ hw hℓ σ).1, (h₁ w ℓ hw hℓ (fun _ => 1)).1]

theorem sec_stage1_params.positivity (h₁ : Paper.Statements.sec_gdl.nA_hA_pos)
    (h₂ : Paper.Statements.lem_prep_size) : Paper.Statements.sec_stage1_params.positivity := by
  intro k w ℓ hk hw hℓ
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hθ : IsDensDelta (stage1Theta k) := by
    refine ⟨by unfold stage1Theta; positivity, ⟨4096 * k, ?_⟩⟩
    unfold stage1Theta; push_cast; field_simp
  have hθ1 : stage1Theta k ≤ 1 := by
    unfold stage1Theta
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨⟨m₁, hm₁, hNA⟩, ⟨m₂, hm₂, hHA⟩, hle⟩ :=
    h₁ (stage1W0 w) (stage1L ℓ) (stage1Theta k) (by unfold stage1W0; omega)
      (by unfold stage1L; omega) hθ hθ1
  have hd : stage1DPrime k w ℓ = m₂ := by
    unfold stage1DPrime stage1HA; rw [hHA, Nat.floor_natCast]
  have hg : 0 < stage1G k w ℓ := by
    unfold stage1G; rw [hd]; unfold stage1N; positivity
  have hN := (h₂.1 (stage1N k) (stage1G k w ℓ) w ℓ (by unfold stage1N; omega) hg hw hℓ)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h4, -⟩ := hN
  refine ⟨by unfold stage1N; omega, by unfold stage1W0; omega, by unfold stage1L; omega,
    ⟨m₁, hm₁, hNA⟩, ⟨m₂, hm₂, hHA⟩, ?_, by rw [hd]; exact hm₂, ?_, hg, h4⟩
  · rw [hd]; unfold stage1HA; rw [hHA]
  · rw [hd, ← hHA]; exact hle


theorem thm_main.linked (h₁ : Paper.Statements.prop_linked_path)
    (h₂ : Paper.Statements.lem_prep_size) (h₃ : Paper.Statements.sec_stage1_params.positivity) :
    Paper.Statements.thm_main.linked := by
  intro k w ℓ hk hw hℓ V _ D hD
  have hg := (h₃ k w ℓ hk hw hℓ).2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h4, -⟩ :=
    h₂.1 (stage1N k) (stage1G k w ℓ) w ℓ (by unfold stage1N; omega) hg hw hℓ
  obtain ⟨P, A, hP, hA, hAP, hc⟩ := h₁ V D (stage1NN k w ℓ) (le_trans (by norm_num) h4) hD
  exact ⟨P, A, hP, hAP, hA, hc⟩

theorem thm_main (h₁ : Paper.Statements.thm_main.linked) (h₂ : Paper.Statements.thm_core)
    (h₃ : Paper.Statements.thm_main.poly) : Paper.Statements.thm_main := by
  refine ⟨?_, ?_⟩
  · intro W _ H hH w ℓ hw hℓ V _ D hD
    have hk : 1 ≤ kH H := Paper.Lib.EmbedStage1Intro.one_le_kH H hH
    obtain ⟨P, A, hP, hAP, hA, hc⟩ := h₁ (kH H) w ℓ hk hw hℓ V D hD
    exact h₂ W H hH w ℓ hw hℓ V D P A hP hAP hA hc.ge
  · obtain ⟨C, e, h⟩ := h₃
    refine ⟨C, e, fun k w ℓ hk hw hℓ => ?_⟩
    have := (h k w ℓ hk hw hℓ).2.2.2.2.2.2.2.2.2
    exact_mod_cast this

theorem thm_stage1 (h₁ : Paper.Statements.thm_stage1.good_path)
    (h₂ : Paper.Statements.thm_stage1.final) : Paper.Statements.thm_stage1 := fun w ℓ hw hℓ =>
  ⟨fun V _ D hD => h₁ w ℓ hw hℓ V D hD, le_trans (h₂ w ℓ hw hℓ).1 (h₂ w ℓ hw hℓ).2⟩

theorem thm_stage1.good_path (h₁ : Paper.Statements.thm_main)
    (h₂ : Paper.Statements.lem_read_path) : Paper.Statements.thm_stage1.good_path := by
  intro w ℓ hw hℓ V _ D hD
  have hne : (Hwl w ℓ (fun _ => 1)).verts.Nonempty :=
    ⟨(0, false, 0), by simp [Hwl, HwlVerts]; omega⟩
  rcases h₁.1 _ (Hwl w ℓ (fun _ => 1)) hne w ℓ hw hℓ V D hD with ⟨Z, R, hZR⟩ | h
  · obtain ⟨p, -, hp⟩ := h₂ V D w ℓ (fun _ => 1) Z R hw hℓ hZR
    exact ⟨p, hp⟩
  · exact h

/-- Proof of `thm:core`, part 1, line 6397: `n = 16384 k_H ≥ 2`, as `k_H ≥ 1`. -/
theorem thm_core.part_core_1.n_ge_two : Paper.Statements.thm_core.part_core_1.n_ge_two := by
  intro k hk; unfold stage1N; omega

/-- Proof of `thm:core`, part 1, lines 6397-6400: `thm:pair-preparation` applies to `𝒥, n, g, w, ℓ`, as
`𝒥` satisfies its hypothesis (`thm_core.part_core_1.J_props`), `n ≥ 2`
(`thm_core.part_core_1.n_ge_two`) and `g ≥ 1` (`sec_stage1_params.positivity`). -/
theorem thm_core.part_core_1.prep (h₁ : Paper.Statements.thm_pair_preparation)
    (h₂ : Paper.Statements.thm_core.part_core_1.J_props)
    (h₃ : Paper.Statements.sec_stage1_params.positivity)
    (h₄ : Paper.Statements.thm_core.part_core_1.n_ge_two) :
    Paper.Statements.thm_core.part_core_1.prep := by
  intro W _ H hH w ℓ hw hℓ V _ D P A hP hAP hA hN α x hx
  have hk : 1 ≤ kH H := Paper.Lib.EmbedStage1Intro.one_le_kH H hH
  have hg := (h₃ (kH H) w ℓ hk hw hℓ).2.2.2.2.2.2.2.2.1
  rcases h₁ V D (stage1N (kH H)) (stage1G (kH H) w ℓ) w ℓ (coreJ H α x)
    (h₄ _ hk) hg hw hℓ (h₂ W H α _ x hx) P A hP hAP hA hN with h | ⟨N, hN, C, hC⟩
  · exact Or.inl h
  · exact Or.inr ⟨N, C, hN, hC⟩

theorem thm_core.part_core_5.weight (h₁ : Paper.Statements.cor_weight)
    (h₂ : Paper.Statements.sec_stage1_params.positivity) :
    Paper.Statements.thm_core.part_core_5.weight := by
  intro W _ H hH α w ℓ hw hℓ V _ D N hN x hx G hG hmeet
  have hk : 1 ≤ kH H := Paper.Lib.EmbedStage1Intro.one_le_kH H hH
  have hpos := h₂ (kH H) w ℓ hk hw hℓ
  exact h₁ W H hH α (stage1N (kH H)) (stage1DPrime (kH H) w ℓ) hpos.1 hpos.2.2.2.2.2.2.1 V D N hN
    x hx _ hG (fun a ha b hb hab =>
      le_of_lt (lt_of_lt_of_le (hmeet a ha b hb hab).1 (hmeet a ha b hb hab).2))

theorem thm_core.part_core_5.sparse : Paper.Statements.thm_core.part_core_5.sparse := by
  intro W _ H hH α w ℓ hw hℓ V _ x hx G hnd a ha b hb hab
  have hk : 1 ≤ kH H := Paper.Lib.EmbedStage1Intro.one_le_kH H hH
  have ha' := (H3 H α).arcs_sub a ha
  have hb' := (H3 H α).arcs_sub b hb
  have hla := (H3 H α).loopless a ha
  have hlb := (H3 H α).loopless b hb
  obtain ⟨h11, h12, h21, h22⟩ := (Paper.Lib.EmbedStage1Intro.nonIncident_iff a b).1 hab
  have hnodup : [x a.1, x a.2, x b.1, x b.2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨hx.ne ha'.1 ha'.2 hla, hx.ne ha'.1 hb'.1 h11, hx.ne ha'.1 hb'.2 h12⟩,
      ⟨hx.ne ha'.2 hb'.1 h21, hx.ne ha'.2 hb'.2 h22⟩, hx.ne hb'.1 hb'.2 hlb⟩
  refine ⟨hnodup, ?_, ?_⟩
  · by_contra hcon
    exact hnd ⟨(x a.1, x a.2), (x b.1, x b.2), Finset.mem_image_of_mem _ ha,
      Finset.mem_image_of_mem _ hb, hnodup, not_lt.1 hcon⟩
  · unfold stage1Theta
    have : (1 : ℝ) ≤ kH H := by exact_mod_cast hk
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)


theorem thm_stage1.gamma0_a (h₁ : Paper.Statements.eq_dense_params.closed_forms) :
    Paper.Statements.thm_stage1.gamma0_a := by
  intro k w ℓ hk hw hℓ hkw
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkw' : (w : ℝ) * ((ℓ : ℝ) + 4) ≤ k := by exact_mod_cast hkw
  have hw' : (0 : ℝ) ≤ w := by positivity
  have hℓ' : (0 : ℝ) ≤ ℓ := by positivity
  have hA : densA (4 * w) (ℓ + 4) (prepDelta0 (stage1N k)) = 2 ^ 17 * (k : ℝ) := by
    unfold densA prepDelta0 stage1N
    push_cast
    rw [max_eq_left]
    · field_simp; ring
    · field_simp; nlinarith
  have hδ : IsDensDelta (prepDelta0 (stage1N k)) := by
    refine ⟨by unfold prepDelta0 stage1N; positivity, ⟨2 * (16384 * k : ℕ), ?_⟩⟩
    unfold prepDelta0 stage1N; push_cast; field_simp
  have hG : densGamma (4 * w) (ℓ + 4) (prepDelta0 (stage1N k)) =
      2 ^ 74 * (k : ℝ) ^ 3 * ((ℓ : ℝ) + 4) ^ 4 := by
    rw [(h₁ (4 * w) (ℓ + 4) _ (by omega) (by omega) hδ).2.2.2.2.2.2, hA]
    push_cast; ring
  refine ⟨hA, hG, ?_, ?_⟩
  · unfold prepGamma0
    rw [hG]
    have : (2 : ℝ) ^ 74 * (k : ℝ) ^ 3 * ((ℓ : ℝ) + 4) ^ 4 = ((2 ^ 74 * k ^ 3 * (ℓ + 4) ^ 4 : ℕ) : ℝ) := by
      push_cast; ring
    rw [this, Nat.floor_natCast]
  · unfold densA stage1Theta stage1W0 stage1L
    push_cast
    rw [max_eq_left]
    · field_simp; ring
    · field_simp; nlinarith


set_option exponentiation.threshold 1000 in
theorem thm_stage1.dprime_g (h₁ : Paper.Statements.thm_stage1.gamma0_a) :
    Paper.Statements.thm_stage1.dprime_g := by
  intro k w ℓ hk hw hℓ hkw
  have hA := (h₁ k w ℓ hk hw hℓ hkw).2.2.2
  have hH : stage1HA k w ℓ = 2 ^ 409 * (k : ℝ) ^ 18 * (w : ℝ) ^ 3 * ((ℓ : ℝ) + 4) ^ 28 := by
    unfold stage1HA gdlHA
    rw [hA]
    unfold stage1W0 stage1L
    push_cast; ring
  have hd : stage1DPrime k w ℓ = 2 ^ 409 * k ^ 18 * w ^ 3 * (ℓ + 4) ^ 28 := by
    unfold stage1DPrime
    rw [hH]
    have : (2 : ℝ) ^ 409 * (k : ℝ) ^ 18 * (w : ℝ) ^ 3 * ((ℓ : ℝ) + 4) ^ 28 =
        ((2 ^ 409 * k ^ 18 * w ^ 3 * (ℓ + 4) ^ 28 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.floor_natCast]
  refine ⟨hH, hd, ?_⟩
  unfold stage1G stage1N
  rw [hd]; ring

set_option exponentiation.threshold 1000 in
theorem thm_stage1.m_r (h₁ : Paper.Statements.thm_stage1.gamma0_a)
    (h₂ : Paper.Statements.thm_stage1.dprime_g) : Paper.Statements.thm_stage1.m_r := by
  intro k w ℓ hk hw hℓ hkw
  have hγ := (h₁ k w ℓ hk hw hℓ hkw).2.2.1
  have hd := (h₂ k w ℓ hk hw hℓ hkw).2.1
  have hg := (h₂ k w ℓ hk hw hℓ hkw).2.2
  have hL : 1 ≤ ℓ + 4 := by omega
  -- w² γ₀² ≤ d'
  have h1 : w ^ 2 * prepGamma0 (stage1N k) w ℓ ^ 2 ≤ stage1DPrime k w ℓ := by
    rw [hγ, hd]
    have e1 : w ^ 2 * (2 ^ 74 * k ^ 3 * (ℓ + 4) ^ 4) ^ 2 = 2 ^ 148 * k ^ 6 * w ^ 2 * (ℓ + 4) ^ 8 := by ring
    rw [e1]
    have a1 : 2 ^ 148 ≤ 2 ^ 409 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have a2 : k ^ 6 ≤ k ^ 18 := Nat.pow_le_pow_right hk (by norm_num)
    have a3 : w ^ 2 ≤ w ^ 3 := Nat.pow_le_pow_right hw (by norm_num)
    have a4 : (ℓ + 4) ^ 8 ≤ (ℓ + 4) ^ 28 := Nat.pow_le_pow_right hL (by norm_num)
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3) a4
  have hd1 : 1 ≤ stage1DPrime k w ℓ := by
    rw [hd]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hn1 : 1 ≤ stage1N k := by unfold stage1N; omega
  have h2 : stage1DPrime k w ℓ ≤ stage1G k w ℓ := by
    unfold stage1G; exact Nat.le_mul_of_pos_left _ hn1
  have h3 : stage1N k ≤ stage1G k w ℓ := by
    unfold stage1G; exact Nat.le_mul_of_pos_right _ hd1
  have hM : prepM (stage1N k) (stage1G k w ℓ) w ℓ = 2 * stage1G k w ℓ := by
    unfold prepM; exact max_eq_left (by omega)
  have hR : prepR (stage1N k) (stage1G k w ℓ) w ℓ =
      8 * (stage1N k + stage1G k w ℓ) * prepNI (stage1N k) (stage1G k w ℓ) w ℓ := by
    unfold prepR prepQ0; rfl
  refine ⟨h1, h2, h3, hM, hR, ?_, ?_⟩
  · rw [hR]; unfold prepNI; rw [hM]
    generalize stage1N k = n at h3 ⊢
    generalize stage1G k w ℓ = g at h3 ⊢
    generalize prepGamma0 n w ℓ = γ
    have : n + g ≤ 2 * g := by omega
    calc 8 * (n + g) * (128 * n * γ * (2 * g)) ≤ 8 * (2 * g) * (128 * n * γ * (2 * g)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
      _ = 2 ^ 12 * n * γ * g ^ 2 := by ring
  · rw [hγ, hg]; unfold stage1N
    apply le_of_eq
    ring


theorem thm_stage1.N_bound (h₁ : Paper.Statements.eq_prep_size)
    (h₂ : Paper.Statements.thm_stage1.m_r) : Paper.Statements.thm_stage1.N_bound := by
  intro k w ℓ hk hw hℓ hkw hk8
  obtain ⟨-, -, h3, -, -, hr1, hr2⟩ := h₂ k w ℓ hk hw hℓ hkw
  have hn2 : 2 ≤ stage1N k := by unfold stage1N; omega
  have hg1 : 1 ≤ stage1G k w ℓ := le_trans (by omega) h3
  have hN := h₁ (stage1N k) (stage1G k w ℓ) w ℓ hn2 hg1 hw hℓ
  have hr := le_trans hr1 hr2
  have key1 : ∀ t k w L : ℕ, t ^ 263 * w ^ 6 * L ^ 32 * (t ^ 946 * k ^ 42 * w ^ 6 * L ^ 60) ^ 25 =
      t ^ 23913 * k ^ 1050 * w ^ 156 * L ^ 1532 := fun t k w L => by ring
  have key2 : ∀ t w ℓ L : ℕ, t ^ 23913 * (t ^ 3 * w ^ 2 * ℓ) ^ 1050 * w ^ 156 * L ^ 1532 =
      t ^ 27063 * w ^ 2256 * ℓ ^ 1050 * L ^ 1532 := fun t w ℓ L => by ring
  refine ⟨?_, ?_⟩
  · refine le_trans hN (le_trans ?_ (le_of_eq (key1 2 k w (ℓ + 4))))
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)
  · rw [← key2 2 w ℓ (ℓ + 4)]
    have h8 : k ≤ 2 ^ 3 * w ^ 2 * ℓ := by norm_num; exact hk8
    have := Nat.pow_le_pow_left h8 1050
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this))

theorem thm_stage1.final (h₁ : Paper.Statements.eq_stage1_bound)
    (h₂ : Paper.Statements.thm_stage1.N_bound) (h₃ : Paper.Statements.thm_stage1.kH_count) :
    Paper.Statements.thm_stage1.final := by
  intro w ℓ hw hℓ
  obtain ⟨-, hk1, hk2, hk3⟩ := h₃ w ℓ hw hℓ (fun _ => 1)
  generalize hK : kH (Hwl w ℓ (fun _ => 1)) = K at hk1 hk3
  have hK1 : 1 ≤ K := le_trans (by nlinarith) hk1
  refine ⟨?_, ?_⟩
  · unfold tPwl; rw [hK]; exact (h₁ K w ℓ hK1 hw hℓ).2
  · obtain ⟨hb1, hb2⟩ := h₂ K w ℓ hK1 hw hℓ (le_trans hk2 hk1) hk3
    have hb := le_trans hb1 hb2
    have hbz : ((stage1NN K w ℓ : ℕ) : ℤ) ≤
        ((2 ^ 27063 * w ^ 2256 * ℓ ^ 1050 * (ℓ + 4) ^ 1532 : ℕ) : ℤ) := by exact_mod_cast hb
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] at hbz
    have key : ∀ t a b c : ℤ, 6 * (t ^ 27063 * a ^ 2256 * b ^ 1050 * c ^ 1532) ^ 2 =
        6 * t ^ 54126 * a ^ 4512 * b ^ 2100 * c ^ 3064 := fun t a b c => by ring
    rw [← key]
    have h0 : (0 : ℤ) ≤ (stage1NN K w ℓ : ℤ) := by positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hbz 2) (by norm_num)


theorem thm_core.part_core_1.injection (h₁ : Paper.Statements.lem_subcubic) :
    Paper.Statements.thm_core.part_core_1.injection := by
  intro W _ H hH α
  have hk := Paper.Lib.EmbedStage1Intro.one_le_kH H hH
  obtain ⟨-, hV, hE, -, -⟩ := h₁ W H α
  have hn : 3 * kH H ≤ stage1N (kH H) := by unfold stage1N; omega
  refine ⟨hV, hn, ?_, ?_⟩
  · have hle : (H3 H α).verts.card ≤ stage1N (kH H) := hV.trans hn
    classical
    have hpos : 0 < stage1N (kH H) := by unfold stage1N; omega
    refine ⟨fun p => if h : p ∈ (H3 H α).verts then Fin.castLE hle ((H3 H α).verts.equivFin ⟨p, h⟩)
      else ⟨0, hpos⟩, ?_⟩
    intro p hp q hq hpq
    simp only [Finset.mem_coe] at hp hq
    simp only [hp, hq, dite_true] at hpq
    have := (H3 H α).verts.equivFin.injective (Fin.castLE_injective hle hpq)
    exact congrArg Subtype.val this
  · intro x _
    refine ⟨?_, le_trans Finset.card_image_le hE⟩
    obtain ⟨v, hv⟩ := hH
    have h3 := subcubicLen_ge_three H v
    have : subcubicCycleArc H v 0 ∈ (H3 H α).arcs := Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩⟩)
    exact Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ this⟩

theorem thm_core.part_core_1.J_props (h₁ : Paper.Statements.lem_subcubic) :
    Paper.Statements.thm_core.part_core_1.J_props := by
  intro W _ H α n x hx
  have hdeg := (h₁ W H α).2.2.2.2
  refine ⟨?_, ?_⟩
  · intro ij hij
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hij
    have ha' := (H3 H α).arcs_sub a ha
    exact hx.ne ha'.1 ha'.2 ((H3 H α).loopless a ha)
  · intro h
    unfold coreJ
    rw [Finset.filter_image]
    refine le_trans Finset.card_image_le ?_
    by_cases hp : ∃ p ∈ (H3 H α).verts, x p = h
    · obtain ⟨p, hp, rfl⟩ := hp
      refine le_trans (Finset.card_le_card ?_) (hdeg p hp)
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      have ha' := (H3 H α).arcs_sub a ha.1
      refine ⟨ha.1, ?_⟩
      rcases ha.2 with h1 | h1
      · exact Or.inl (hx ha'.1 hp h1)
      · exact Or.inr (hx ha'.2 hp h1)
    · have : ((H3 H α).arcs.filter (fun a => x a.1 = h ∨ x a.2 = h)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro a ha h'
        have ha' := (H3 H α).arcs_sub a ha
        rcases h' with h' | h'
        · exact hp ⟨a.1, ha'.1, h'⟩
        · exact hp ⟨a.2, ha'.2, h'⟩
      rw [this]; simp


theorem thm_core (hα : Paper.Statements.lem_subcubic.assignment_exists)
    (h1 : Paper.Statements.thm_core.part_core_1.injection)
    (h2 : Paper.Statements.thm_core.part_core_1.prep)
    (h3 : Paper.Statements.thm_core.part_core_3.geosystem)
    (h4 : Paper.Statements.thm_core.part_core_3.image)
    (h5 : Paper.Statements.thm_core.part_core_4.transfer)
    (h6 : Paper.Statements.thm_core.part_core_4.gdl)
    (h7 : Paper.Statements.thm_core.part_core_4.image_path)
    (h8 : Paper.Statements.thm_core.part_core_4.return_lemma)
    (h9 : Paper.Statements.thm_core.part_core_5.avoid)
    (h10 : Paper.Statements.thm_core.part_core_5.sparse)
    (h11 : Paper.Statements.thm_core.part_core_5.weight) : Paper.Statements.thm_core := by
  intro W _ H hH w ℓ hw hℓ V _ D P A hP hAP hA hN
  have hk := Paper.Lib.EmbedStage1Intro.one_le_kH H hH
  obtain ⟨α⟩ := hα W H
  obtain ⟨-, hkn, ⟨x, hx⟩, hJ⟩ := h1 W H hH α
  obtain ⟨hJ1, hJ2⟩ := hJ x hx
  have hJn : (coreJ H α x).card ≤ stage1N (kH H) := hJ2.trans hkn
  rcases h2 W H hH w ℓ hw hℓ V D P A hP hAP hA hN α x hx with hgood | ⟨N, C, hNS, hC⟩
  · exact Or.inr hgood
  have hAD : A ⊆ D.verts := fun v hv =>
    Paper.Lib.IsPath.mem_verts hP (List.mem_toFinset.1 (hAP hv))
  obtain ⟨ω, hω, hG'⟩ := h3 V D A (stage1N (kH H)) (stage1DPrime (kH H) w ℓ) N (coreJ H α x) C
    hNS hC hJ1 hJn
  choose! G' hG'1 hG'2 hG'3 using hG'
  have hG'l : ∀ p ∈ coreJ H α x, IsXYLinkage (coreRouting D N (coreJ H α x) C)
      (startCopies (C p)) (endCopies (C p)) (G' p) ∧ (G' p).card = stage1DPrime (kH H) w ℓ :=
    fun p hp => ⟨hG'1 p hp, hG'2 p hp⟩
  have himg := h4 V D A _ _ N (coreJ H α x) C hAD hA hNS hC _ G' hG'l
  by_cases hdense : ∃ p p', IsDensePair (coreJ H α x) (fun q => mapPaths RVert.base (G' q))
      (stage1Theta (kH H)) (stage1DPrime (kH H) w ℓ) p p'
  · obtain ⟨p, p', hpp⟩ := hdense
    obtain ⟨hmeet, hT, hV⟩ := h5 V D A _ _ N (coreJ H α x) C hNS hC ω _ G' hω
      (fun q hq => ⟨hG'1 q hq, hG'2 q hq, hG'3 q hq⟩) _ p p' hpp
    have hSsub : startCopies (C p) ⊆ (coreRouting D N (coreJ H α x) C).verts := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      show RVert.plus v ∈ routingVerts D N.XX (pairStarts (coreJ H α x) C) (pairEnds (coreJ H α x) C)
      unfold routingVerts
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨p, hpp.1, hv⟩)))
    have hTsub : endCopies (C p') ⊆ (coreRouting D N (coreJ H α x) C).verts := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      show RVert.minus v ∈ routingVerts D N.XX (pairStarts (coreJ H α x) C) (pairEnds (coreJ H α x) C)
      unfold routingVerts
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨p', hpp.2.1, hv⟩))
    obtain ⟨-, q, 𝒴, h𝒴, hq, hD1⟩ := h6 (kH H) w ℓ hk hw hℓ (RVert V) _ ω _ _ (G' p) (G' p') hω
      hSsub hTsub (hG'1 p hpp.1).1 hT (hG'1 p' hpp.2.1).1 hV (hG'2 p hpp.1) (hG'2 p' hpp.2.1) hmeet
    obtain ⟨himgq, hD1', -, hanch⟩ := h7 V D A _ _ N (coreJ H α x) C hAD hA hNS hC _ G' hG'l p p'
      hpp.1 hpp.2.1 hpp.2.2.1 w ℓ q 𝒴 h𝒴 hq hD1
    exact Or.inr (h8 V D A hAD hA w ℓ hw hℓ (q.map RVert.base) (mapPaths RVert.base 𝒴) himgq
      hanch hD1').2
  · left
    have hsp := h10 W H hH α w ℓ hw hℓ V x hx (fun q => mapPaths RVert.base (G' q)) hdense
    refine h11 W H hH α w ℓ hw hℓ V D N hNS x hx (fun q => mapPaths RVert.base (G' q)) ?_
      (fun a ha b hb hab => (hsp a ha b hb hab).2)
    intro a ha
    have hpJ : (x a.1, x a.2) ∈ coreJ H α x := Finset.mem_image_of_mem _ ha
    obtain ⟨hlink, hcard, -, -, -, -⟩ := himg _ hpJ
    have hav := h9 V D A _ _ N (coreJ H α x) C hAD hA hNS hC _ G' hG'l _ hpJ
    exact ⟨hcard, fun Q hQ => ⟨hlink.1.1 Q hQ, (hav Q hQ).1, (hav Q hQ).2⟩⟩


theorem thm_core.part_core_4.gdl (h₁ : Paper.Statements.thm_gdl)
    (h₂ : Paper.Statements.sec_stage1_params.positivity) :
    Paper.Statements.thm_core.part_core_4.gdl := by
  intro k w ℓ hk hw hℓ U _ G ω S T 𝒯 𝒱 hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hc𝒯 hc𝒱 hmeet
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hθ : IsDensDelta (stage1Theta k) := by
    refine ⟨by unfold stage1Theta; positivity, ⟨4096 * k, ?_⟩⟩
    unfold stage1Theta; push_cast; field_simp
  have hθ1 : stage1Theta k ≤ 1 := by
    unfold stage1Theta
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨-, -, -, -, -, hdH, -, hNAd, -, -⟩ := h₂ k w ℓ hk hw hℓ
  have hE := h₁ (stage1W0 w) (stage1L ℓ) (stage1Theta k) (by unfold stage1W0; omega)
    (by unfold stage1L; omega) hθ hθ1 U G ω S T 𝒯 𝒱 hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t
    (by rw [hc𝒯]; exact hNAd) (by rw [hc𝒱, hdH]; exact le_rfl) hmeet
  refine ⟨hE, ?_⟩
  obtain ⟨q, hq, hEM⟩ := hE
  have hL : stage1L ℓ - 2 + 1 = ℓ + 3 := by unfold stage1L; omega
  rw [hL] at hq hEM
  rcases hEM with hEM | hEM
  · exact ⟨q, 𝒯, Or.inl rfl, hq, hEM.1⟩
  · exact ⟨q, 𝒱, Or.inr rfl, hq, hEM.1⟩

theorem thm_core.part_core_4.return_lemma (h₁ : Paper.Statements.lem_return)
    (h₂ : Paper.Statements.lem_return.D1_suffices) (h₃ : Paper.Statements.rem_restrict.exists)
    (h₄ : Paper.Statements.obs_wl_basic.ii) :
    Paper.Statements.thm_core.part_core_4.return_lemma := by
  intro V _ D A hAD hA w ℓ hw hℓ q 𝒴 hq hanch hD1
  obtain ⟨hA1, hBm⟩ := h₂ V D A w (ℓ + 3) q 𝒴 hAD hA hw (by omega) hq hanch hD1
  have hset : IsReturnSetting D A w (ℓ + 3) q 𝒴 := ⟨hAD, hA, hw, by omega, hq, hanch, hA1, hBm⟩
  obtain ⟨hgood, hhas⟩ := h₁ V D A w (ℓ + 3) q 𝒴 hset
  have hsub : IsWLPath D q (4 * w) 2 (ℓ + 2) := h₄ V D q (4 * w) 1 (ℓ + 3) hq 2 (ℓ + 2)
    (by omega) (by omega) (by omega)
  obtain ⟨-, ⟨q', hq'⟩, -⟩ := h₃ V D q (4 * w) w 2 (ℓ + 2) hsub hw (by omega)
  have e1 : ℓ + 3 - 1 = ℓ + 2 := by omega
  have e3 : ℓ + 3 - 3 = ℓ := by omega
  rw [e1] at hgood
  rw [e3] at hhas
  exact ⟨⟨q', hq', hgood q' hq'⟩, hhas⟩


set_option exponentiation.threshold 1000 in
theorem thm_main.poly (h₁ : Paper.Statements.lem_prep_size)
    (h₂ : Paper.Statements.eq_stage1_bound) (h₃ : Paper.Statements.sec_density.params_poly)
    (h₄ : Paper.Statements.sec_stage1_params.positivity) : Paper.Statements.thm_main.poly := by
  obtain ⟨p, hp⟩ := h₁.2
  obtain ⟨Sp, hSp⟩ : ∃ S : ℕ, S = ∑ m ∈ p.support, p.coeff m := ⟨_, rfl⟩
  obtain ⟨Dg, hDg⟩ : ∃ D : ℕ, D = p.totalDegree := ⟨_, rfl⟩
  obtain ⟨cA, hcAd⟩ : ∃ c : ℝ, c = 2 ^ 117 * 4 ^ 2 * 5 ^ 22 * (2 ^ 16) ^ 14 := ⟨_, rfl⟩
  obtain ⟨cH, hcHd⟩ : ∃ c : ℝ, c = 2 ^ 151 * 4 ^ 3 * 5 ^ 28 * (2 ^ 16) ^ 18 := ⟨_, rfl⟩
  have hcA : 0 ≤ cA := by rw [hcAd]; positivity
  have hcH : 0 ≤ cH := by rw [hcHd]; positivity
  have keyA : ∀ X : ℝ, 2 ^ 117 * (4 * X) ^ 2 * (5 * X) ^ 22 * (2 ^ 16 * X) ^ 14 = cA * X ^ 38 := by
    intro X; rw [hcAd]; ring
  have keyH : ∀ X : ℝ, 2 ^ 151 * (4 * X) ^ 3 * (5 * X) ^ 28 * (2 ^ 16 * X) ^ 18 = cH * X ^ 49 := by
    intro X; rw [hcHd]; ring
  clear hcAd hcHd
  obtain ⟨cg, hcgd⟩ : ∃ c : ℝ, c = 16384 * cH := ⟨_, rfl⟩
  have hcg : 0 ≤ cg := by rw [hcgd]; positivity
  obtain ⟨cM, hcMd⟩ : ∃ c : ℝ, c = 16384 + cg + 2 := ⟨_, rfl⟩
  have hcM : 0 ≤ cM := by rw [hcMd]; positivity
  obtain ⟨cN, hcNd⟩ : ∃ c : ℝ, c = Sp * cM ^ Dg := ⟨_, rfl⟩
  have hcN : 0 ≤ cN := by rw [hcNd]; positivity
  obtain ⟨ct, hctd⟩ : ∃ c : ℝ, c = 6 * cN ^ 2 := ⟨_, rfl⟩
  have hct : 0 ≤ ct := by rw [hctd]; positivity
  obtain ⟨e, hed⟩ : ∃ e : ℕ, e = 100 * Dg + 50 := ⟨_, rfl⟩
  obtain ⟨Ctot, hCtotd⟩ : ∃ c : ℝ, c = 16384 + 1 + 4 + 5 + cA + cH + cg + cN + ct := ⟨_, rfl⟩
  refine ⟨⌈Ctot⌉₊, e, fun k w ℓ hk hw hℓ => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hwl : (1 : ℝ) ≤ (w : ℝ) * ℓ := by nlinarith
  have hX1 : 1 ≤ (k : ℝ) * w * ℓ := by nlinarith
  have hkX : (k : ℝ) ≤ (k : ℝ) * w * ℓ := by rw [mul_assoc]; nlinarith
  have hwX : (w : ℝ) ≤ (k : ℝ) * w * ℓ := by nlinarith
  have hℓX : (ℓ : ℝ) ≤ (k : ℝ) * w * ℓ := by nlinarith
  have hwlX : (w : ℝ) * ℓ ≤ (k : ℝ) * w * ℓ := by rw [mul_assoc]; nlinarith
  generalize hXdef : (k : ℝ) * w * ℓ = X at hX1 hkX hwX hℓX hwlX ⊢
  have hLX : (ℓ : ℝ) + 4 ≤ 5 * X := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hCtot : ∀ c : ℝ, c ≤ Ctot → c ≤ (⌈Ctot⌉₊ : ℝ) := fun c hc => le_trans hc (Nat.le_ceil _)
  have up : ∀ (f c : ℝ) (i : ℕ), 0 ≤ c → i ≤ e → c ≤ Ctot → f ≤ c * X ^ i →
      f ≤ (⌈Ctot⌉₊ : ℝ) * X ^ e := by
    intro f c i hc hi hcC hf
    refine le_trans hf ?_
    have hXi : X ^ i ≤ X ^ e := pow_le_pow_right₀ hX1 hi
    calc c * X ^ i ≤ c * X ^ e := mul_le_mul_of_nonneg_left hXi hc
      _ ≤ (⌈Ctot⌉₊ : ℝ) * X ^ e := mul_le_mul_of_nonneg_right (hCtot c hcC) (by positivity)
  -- θ
  have hk' : (0 : ℝ) < k := by linarith
  have hθ : IsDensDelta (stage1Theta k) := by
    refine ⟨by unfold stage1Theta; positivity, ⟨4096 * k, ?_⟩⟩
    unfold stage1Theta; push_cast; field_simp
  have hθ1 : stage1Theta k ≤ 1 := by
    unfold stage1Theta
    rw [div_le_one (by positivity)]
    linarith
  have hθ0 : 0 < stage1Theta k := hθ.1
  have h4θ : 4 / stage1Theta k = 16384 * (k : ℝ) := by unfold stage1Theta; field_simp; ring
  -- the parameter `a`
  have ha := (h₃ (4 * w) (ℓ + 4) (stage1Theta k) (by omega) (by omega) hθ).1
  have ha0 : 0 ≤ densA (4 * w) (ℓ + 4) (stage1Theta k) := by
    unfold densA; exact le_trans (by positivity) (le_max_left _ _)
  have haX : densA (4 * w) (ℓ + 4) (stage1Theta k) ≤ 2 ^ 16 * X := by
    refine le_trans ha ?_
    rw [h4θ]; push_cast
    nlinarith
  obtain ⟨-, -, -, -, -, hdH, -, -, hg1, -⟩ := h₄ k w ℓ hk hw hℓ
  -- n_A and h_A
  have hNA : stage1NA k w ℓ ≤ cA * X ^ 38 := by
    unfold stage1NA gdlNA stage1W0 stage1L
    calc 2 ^ 117 * ((4 * w : ℕ) : ℝ) ^ 2 * ((ℓ + 4 : ℕ) : ℝ) ^ 22 *
          densA (4 * w) (ℓ + 4) (stage1Theta k) ^ 14
        ≤ 2 ^ 117 * (4 * X) ^ 2 * (5 * X) ^ 22 * (2 ^ 16 * X) ^ 14 := by
          push_cast
          gcongr
      _ = cA * X ^ 38 := keyA X
  have hHA : stage1HA k w ℓ ≤ cH * X ^ 49 := by
    unfold stage1HA gdlHA stage1W0 stage1L
    calc 2 ^ 151 * ((4 * w : ℕ) : ℝ) ^ 3 * ((ℓ + 4 : ℕ) : ℝ) ^ 28 *
          densA (4 * w) (ℓ + 4) (stage1Theta k) ^ 18
        ≤ 2 ^ 151 * (4 * X) ^ 3 * (5 * X) ^ 28 * (2 ^ 16 * X) ^ 18 := by
          push_cast
          gcongr
      _ = cH * X ^ 49 := keyH X
  have hd : (stage1DPrime k w ℓ : ℝ) ≤ cH * X ^ 49 := by rw [hdH]; exact hHA
  have hn : (stage1N k : ℝ) ≤ 16384 * X := by unfold stage1N; push_cast; linarith
  have hg : (stage1G k w ℓ : ℝ) ≤ cg * X ^ 50 := by
    unfold stage1G; push_cast
    calc (stage1N k : ℝ) * stage1DPrime k w ℓ ≤ (16384 * X) * (cH * X ^ 49) :=
          mul_le_mul hn hd (by positivity) (by positivity)
      _ = cg * X ^ 50 := by rw [hcgd]; ring
  -- N
  set M : ℕ := stage1N k + stage1G k w ℓ + w + ℓ
  have hM1 : 1 ≤ M := by omega
  have hNp : stage1NN k w ℓ ≤ Sp * M ^ Dg := by
    refine le_trans (hp (stage1N k) (stage1G k w ℓ) w ℓ (by unfold stage1N; omega)
      hg1 hw hℓ) ?_
    rw [hSp, hDg]
    refine Paper.Lib.EmbedStage1Intro.mvpoly_eval_le p _ M hM1 fun i => ?_
    fin_cases i <;> simp [M] <;> omega
  have hMX : (M : ℝ) ≤ cM * X ^ 50 := by
    have hX50 : X ≤ X ^ 50 := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ 50 := pow_le_pow_right₀ hX1 (by norm_num)
    simp only [M]; push_cast
    calc (stage1N k : ℝ) + stage1G k w ℓ + w + ℓ ≤ 16384 * X + cg * X ^ 50 + X + X := by linarith
      _ ≤ 16384 * X ^ 50 + cg * X ^ 50 + X ^ 50 + X ^ 50 := by linarith [hX50]
      _ = cM * X ^ 50 := by rw [hcMd]; ring
  have hN : (stage1NN k w ℓ : ℝ) ≤ cN * X ^ (50 * Dg) := by
    calc (stage1NN k w ℓ : ℝ) ≤ (Sp : ℝ) * (M : ℝ) ^ Dg := by exact_mod_cast hNp
      _ ≤ Sp * (cM * X ^ 50) ^ Dg := by gcongr
      _ = cN * X ^ (50 * Dg) := by rw [mul_pow, ← pow_mul, hcNd]; ring
  have ht : (tP k w ℓ : ℝ) ≤ ct * X ^ (100 * Dg) := by
    have h6 := (h₂ k w ℓ hk hw hℓ).2
    have h6' : (tP k w ℓ : ℝ) ≤ 6 * (stage1NN k w ℓ : ℝ) ^ 2 := by exact_mod_cast h6
    refine le_trans h6' ?_
    calc 6 * (stage1NN k w ℓ : ℝ) ^ 2 ≤ 6 * (cN * X ^ (50 * Dg)) ^ 2 := by gcongr
      _ = ct * X ^ (100 * Dg) := by rw [mul_pow, ← pow_mul, hctd]; ring
  refine ⟨up _ 16384 1 (by norm_num) (by rw [hed]; omega) (by rw [hCtotd]; linarith)
      (by rw [pow_one]; exact hn), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact up _ 1 0 (by norm_num) (by rw [hed]; omega) (by rw [hCtotd]; linarith)
      (by rw [pow_zero, mul_one]; exact hθ1)
  · exact up _ 4 1 (by norm_num) (by rw [hed]; omega) (by rw [hCtotd]; linarith)
      (by unfold stage1W0; push_cast; rw [pow_one]; linarith)
  · exact up _ 5 1 (by norm_num) (by rw [hed]; omega) (by rw [hCtotd]; linarith)
      (by unfold stage1L; push_cast; rw [pow_one]; linarith)
  · exact up _ cA 38 hcA (by rw [hed]; omega) (by rw [hCtotd]; linarith) hNA
  · exact up _ cH 49 hcH (by rw [hed]; omega) (by rw [hCtotd]; linarith) hHA
  · exact up _ cH 49 hcH (by rw [hed]; omega) (by rw [hCtotd]; linarith) hd
  · exact up _ cg 50 hcg (by rw [hed]; omega) (by rw [hCtotd]; linarith) hg
  · exact up _ cN (50 * Dg) hcN (by rw [hed]; omega) (by rw [hCtotd]; linarith) hN
  · exact up _ ct (100 * Dg) hct (by rw [hed]; omega) (by rw [hCtotd]; linarith) ht


/-- Proof of `thm:core`, part 2, line 6419: `R ∈ 𝓒_{xy}` starts in `st(𝓒_{xy}) ⊆ S⁺` and ends in
`en(𝓒_{xy}) ⊆ S⁻` (definition of `S⁺`, `S⁻`), and its inner vertices avoid `𝕏`, since the paths of the pair
linkages meet `𝕏` only at their ends and `R` has no repeated vertex.

The paper's sentence names two results: "the start and the end of `R` lie in `S⁺` and `S⁻`, respectively,
by `part:core-1`, and ... its internal vertices avoid `𝕏` by `thm:pair-preparation`". Both citations are
absorbed into definitions, so the proof takes no claim as a hypothesis: what `part:core-1` provides here
is the definition of `S⁺` and `S⁻` as the sets of all starts and all ends of the pair linkages (line 6400,
`pairStarts`, `pairEnds`), and what `thm:pair-preparation` provides is that its output consists of pair
linkages, whose paths meet `𝕏` only at their ends by the definition of pair linkages (lines 5455-5457,
`IsPairLinkages`, a hypothesis of the statement). -/
theorem thm_core.part_core_2.fact_b.ends : Paper.Statements.thm_core.part_core_2.fact_b.ends := by
  intro V _ D A n g N J C hN hC p hp R hR
  obtain ⟨-, hlink, -, hXX⟩ := hC.2.2 p hp
  have hRp : IsPath D R := hlink.1.1 R hR
  obtain ⟨⟨s, -, hRs⟩, ⟨t, -, hRt⟩⟩ := hlink.2 R hR
  refine ⟨⟨s, Finset.mem_biUnion.2 ⟨p, hp, Paper.Lib.mem_starts_of_startsAt hR hRs⟩, hRs⟩,
    ⟨t, Finset.mem_biUnion.2 ⟨p, hp, Paper.Lib.mem_ends_of_endsAt hR hRt⟩, hRt⟩, fun v hv hvX => ?_⟩
  obtain ⟨hvR, h1, h2⟩ := (Paper.Lib.mem_innerVerts_iff hRp.2).1 hv
  rcases hXX R hR v hvR hvX with h | h
  · exact h1 h
  · exact h2 h

/-- Proof of `thm:core`, part 2, fact (b), lines 6419-6420: the start and the end of `R` lie in `S⁺` and
`S⁻`, and its inner vertices avoid `𝕏` (`thm_core.part_core_2.fact_b.ends`); hence the lift `R'` is a path
of `D'`, by the definition of the arcs of `D'`. That `R` is not trivial (its ends lie in the disjoint
carriers `D_x`, `D_y`, `x ≠ y`) is tacit in the paper and proved in the body. -/
theorem thm_core.part_core_2.fact_b (hends : Paper.Statements.thm_core.part_core_2.fact_b.ends) :
    Paper.Statements.thm_core.part_core_2.fact_b := by
  intro V _ D A n g N J C hN hC p hp R hR
  obtain ⟨⟨s₀, hs₀P, hRs₀⟩, ⟨t₀, ht₀P, hRt₀⟩, hinner⟩ := hends V D A n g N J C hN hC p hp R hR
  obtain ⟨-, hlink, -, -⟩ := hC.2.2 p hp
  have hRp : IsPath D R := hlink.1.1 R hR
  obtain ⟨⟨s, hs, hRs⟩, ⟨t, ht, hRt⟩⟩ := hlink.2 R hR
  have hst : s ≠ t := by
    intro h
    have hs' := (hN.2.2.2.1 p.1).2.2 hs
    have ht' := (hN.2.2.2.1 p.2).2.1 ht
    rw [h] at hs'
    exact Finset.disjoint_left.1 (hN.2.2.1 p.1 p.2 (hC.2.1 p hp)) hs' ht'
  have hlen : 2 ≤ R.length := by
    rcases R with _ | ⟨a, _ | ⟨b, R'⟩⟩
    · exact absurd hRs (by simp [StartsAt])
    · simp [StartsAt, EndsAt] at hRs hRt; exact absurd (hRs.symm.trans hRt) hst
    · simp
  obtain ⟨a, M, c, rfl⟩ := Paper.Lib.exists_cons_append_singleton hlen
  have ha : a = s := by simpa [StartsAt] using hRs
  have hc : c = t := by
    have : (a :: (M ++ [c])).getLast? = some c := by
      rw [← List.cons_append, List.getLast?_append]; simp
    rw [EndsAt, this] at hRt; exact Option.some_injective _ hRt
  subst ha hc
  have hM : ∀ m ∈ M, m ∉ N.XX := fun m hm =>
    hinner m (by rw [Paper.Lib.innerVerts_cons_append_singleton]; exact List.mem_toFinset.2 hm)
  have hsS : a ∈ starts (C p) := Paper.Lib.mem_starts_of_startsAt hR hRs
  have htS : c ∈ ends (C p) := Paper.Lib.mem_ends_of_endsAt hR hRt
  have hsP : a ∈ pairStarts J C := by rw [Paper.Lib.StartsAt.unique hRs hRs₀]; exact hs₀P
  have htP : c ∈ pairEnds J C := by rw [Paper.Lib.EndsAt.unique hRt hRt₀]; exact ht₀P
  have hmap := Paper.Lib.EmbedStage1Intro.map_base_liftPath_cons_append a c M
  refine ⟨?_, ?_, hmap⟩
  · -- the lift is a path of `D'`, by the definition of the arcs of `D'`
    have hverts : ∀ u ∈ liftPath (a :: (M ++ [c])),
        u ∈ routingVerts D N.XX (pairStarts J C) (pairEnds J C) := by
      intro u hu
      rw [Paper.Lib.EmbedStage1Intro.liftPath_cons_append] at hu
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | ⟨m, hm, rfl⟩ | rfl
      · exact Paper.Lib.EmbedStage1Intro.plus_mem_routingVerts.2 hsP
      · exact Paper.Lib.EmbedStage1Intro.orig_mem_routingVerts.2
          ⟨Paper.Lib.IsPath.mem_verts hRp (by simp [hm]), hM m hm⟩
      · exact Paper.Lib.EmbedStage1Intro.minus_mem_routingVerts.2 htP
    refine ⟨?_, ?_⟩
    · rw [Paper.Lib.isWalk_iff_listArcs]
      have hchain := Paper.Lib.EmbedStage1Intro.isChain_lift_aux c M (RVert.plus a) (fun h => h)
      rw [← Paper.Lib.EmbedStage1Intro.liftPath_cons_append, Paper.Lib.isChain_iff_listArcs]
        at hchain
      refine ⟨by rw [Paper.Lib.EmbedStage1Intro.liftPath_cons_append]; simp, hverts, fun e he => ?_⟩
      refine Paper.Lib.EmbedStage1Intro.mem_routingDigraph_arcs.2
        ⟨hverts _ (Paper.Lib.fst_mem_of_mem_listArcs he),
        hverts _ (Paper.Lib.snd_mem_of_mem_listArcs he), ?_, (hchain e he).1, (hchain e he).2⟩
      have := Paper.Lib.EmbedStage1Intro.mem_listArcs_map (f := RVert.base) he
      rw [hmap] at this
      exact Paper.Lib.IsPath.mem_arcs hRp this
    · have := hRp.2
      rw [← hmap] at this
      exact List.Nodup.of_map _ this
  · rw [Paper.Lib.EmbedStage1Intro.liftPath_cons_append]
    refine ⟨⟨RVert.plus a, Finset.mem_image_of_mem _ hsS, by simp [StartsAt]⟩,
      ⟨RVert.minus c, Finset.mem_image_of_mem _ htS, ?_⟩⟩
    rw [EndsAt, ← List.cons_append, List.getLast?_append]; simp

theorem thm_core.part_core_3.lift_linkage (h₁ : Paper.Statements.thm_core.part_core_2.fact_b) :
    Paper.Statements.thm_core.part_core_3.lift_linkage := by
  intro V _ D A n g N J C hN hC p hp
  have hb := h₁ V D A n g N J C hN hC p hp
  obtain ⟨-, hlink, hcard, -⟩ := hC.2.2 p hp
  have hinj : Set.InjOn liftPath (C p : Set (List V)) := by
    intro R hR R' hR' h
    rw [← (hb R hR).2.2, ← (hb R' hR').2.2, h]
  refine ⟨⟨⟨fun L hL => ?_, ?_⟩, fun L hL => ?_⟩, by rw [Finset.card_image_of_injOn hinj, hcard]⟩
  · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hL; exact (hb R hR).1
  · intro L hL L' hL' hne
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hL)
    obtain ⟨R', hR', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hL')
    have hRR : R ≠ R' := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro u hu hu'
    have h1 : u.base ∈ R := by
      rw [← (hb R hR).2.2]; exact List.mem_map_of_mem (List.mem_toFinset.1 hu)
    have h2 : u.base ∈ R' := by
      rw [← (hb R' hR').2.2]; exact List.mem_map_of_mem (List.mem_toFinset.1 hu')
    exact Finset.disjoint_left.1 (hlink.1.2 hR hR' hRR) (List.mem_toFinset.2 h1)
      (List.mem_toFinset.2 h2)
  · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hL; exact (hb R hR).2.1

theorem thm_core.part_core_3.geosystem (h₁ : Paper.Statements.thm_core.part_core_3.lift_linkage)
    (h₂ : Paper.Statements.lem_geosystem) (h₃ : Paper.Statements.thm_core.part_core_3.ceil_bound) :
    Paper.Statements.thm_core.part_core_3.geosystem := by
  intro V _ D A n d' N J C hN hC hJ1 hJn
  have hsub : ∀ p ∈ J, startCopies (C p) ⊆ (coreRouting D N J C).verts ∧
      endCopies (C p) ⊆ (coreRouting D N J C).verts := by
    intro p hp
    constructor
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      exact Paper.Lib.EmbedStage1Intro.plus_mem_routingVerts.2 (Finset.mem_biUnion.2 ⟨p, hp, hv⟩)
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      exact Paper.Lib.EmbedStage1Intro.minus_mem_routingVerts.2 (Finset.mem_biUnion.2 ⟨p, hp, hv⟩)
  obtain ⟨ω, hω, hK⟩ := h₂ (RVert V) (coreRouting D N J C) J (n * d') (fun κ => startCopies (C κ.1))
    (fun κ => endCopies (C κ.1)) (by rw [Fintype.card_coe]; exact hJ1) hC.1
    (fun κ => hsub κ.1 κ.2) (fun κ => ⟨_, (h₁ V D A n _ N J C hN hC κ.1 κ.2)⟩)
  refine ⟨ω, hω, fun p hp => ?_⟩
  obtain ⟨𝓡, h𝓡, hcard, hsh⟩ := hK ⟨p, hp⟩
  rw [Fintype.card_coe] at hcard
  have hn1 : 1 ≤ n := le_trans hJ1 hJn
  obtain ⟨hdiv, hle⟩ := h₃ n d' J.card hn1 hJ1 hJn
  have hd : d' ≤ 𝓡.card := by
    have : (d' : ℝ) ≤ (⌈((n * d' : ℕ) : ℝ) / (J.card : ℝ)⌉₊ : ℝ) := by rw [← hdiv]; exact hle
    have h2 : d' ≤ ⌈((n * d' : ℕ) : ℝ) / (J.card : ℝ)⌉₊ := by exact_mod_cast this
    exact le_trans h2 hcard
  obtain ⟨G', hG'sub, hG'card⟩ := Finset.exists_subset_card_eq hd
  refine ⟨G', ⟨Paper.Lib.IsLinkage.subset h𝓡 hG'sub, fun Q hQ => (hsh Q (hG'sub hQ)).2.1⟩, hG'card,
    fun Q hQ => hsh Q (hG'sub hQ)⟩

section RoutingDigraph

open Paper.Lib.EmbedStage1Intro

theorem thm_core.part_core_2.image_subgraph :
    Paper.Statements.thm_core.part_core_2.image_subgraph := by
  intro V _ D A n g N J C hN hC F hF
  have hbase : ∀ u ∈ (coreRouting D N J C).verts, u.base ∈ D.verts := by
    intro u hu
    change u ∈ routingVerts D N.XX (pairStarts J C) (pairEnds J C) at hu
    cases u with
    | orig v => exact (orig_mem_routingVerts.1 hu).1
    | plus v =>
      obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.1 (plus_mem_routingVerts.1 hu)
      obtain ⟨Q, hQ, hQv⟩ := Paper.Lib.mem_starts.1 hv
      exact Paper.Lib.IsPath.mem_verts ((hC.2.2 p hp).2.1.1.1 Q hQ) (Paper.Lib.StartsAt.mem hQv)
    | minus v =>
      obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.1 (minus_mem_routingVerts.1 hu)
      obtain ⟨Q, hQ, hQv⟩ := Paper.Lib.mem_ends.1 hv
      exact Paper.Lib.IsPath.mem_verts ((hC.2.2 p hp).2.1.1.1 Q hQ) (Paper.Lib.EndsAt.mem hQv)
  have harc : ∀ e ∈ F.arcs, (e.1.base, e.2.base) ∈ D.arcs := fun e he =>
    (mem_routingDigraph_arcs.1 (hF.2 he)).2.2.1
  have heq : (mapGraph RVert.base F).arcs = F.arcs.image (fun e => (e.1.base, e.2.base)) := by
    show (F.arcs.image _).filter _ = _
    apply Finset.filter_true_of_mem
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    exact D.loopless _ (harc e' he')
  refine ⟨⟨?_, ?_⟩, heq⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    exact hbase u (hF.1 hu)
  · rw [heq]; intro e he; obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he; exact harc e' he'

/-- Proof of `thm:core`, part 2, line 6416: by the definition of the arcs of `D'`, no arc leaves an end
copy or enters a start copy. Hence along a path of `D'` a start copy can only be the first vertex and an
end copy only the last one, so the inner vertices of the paths are original vertices, which lie outside
`𝕏` by the definition of the vertices of `D'`. -/
theorem thm_core.part_core_2.fact_a.inner_outside :
    Paper.Statements.thm_core.part_core_2.fact_a.inner_outside := by
  intro V _ D A n g N J C hN hC
  have harcs : ∀ e ∈ (coreRouting D N J C).arcs, ¬ e.1.IsMinus ∧ ¬ e.2.IsPlus := fun e he =>
    ⟨(mem_routingDigraph_arcs.1 he).2.2.2.1, (mem_routingDigraph_arcs.1 he).2.2.2.2⟩
  have routing_plus_head : ∀ Q : List (RVert V),
      Q.IsChain (fun u v => (u, v) ∈ (coreRouting D N J C).arcs) →
      ∀ u ∈ Q, u.IsPlus → StartsAt Q u := by
    intro Q
    induction Q with
    | nil => intro _ u hu; simp at hu
    | cons a Q ih =>
      intro hQ u hu hp
      rcases List.mem_cons.1 hu with rfl | hu'
      · exact (Paper.Lib.startsAt_cons).2 rfl
      · exfalso
        cases Q with
        | nil => simp at hu'
        | cons b Q =>
          rw [List.isChain_cons_cons] at hQ
          have hb := ih hQ.2 u hu' hp
          rw [Paper.Lib.startsAt_cons] at hb
          subst hb
          exact (harcs _ hQ.1).2 hp
  have routing_minus_last : ∀ Q : List (RVert V),
      Q.IsChain (fun u v => (u, v) ∈ (coreRouting D N J C).arcs) →
      ∀ u ∈ Q, u.IsMinus → EndsAt Q u := by
    intro Q
    induction Q with
    | nil => intro _ u hu; simp at hu
    | cons a Q ih =>
      intro hQ u hu hm
      cases Q with
      | nil =>
        rw [List.mem_singleton] at hu; subst hu; exact Paper.Lib.endsAt_singleton.2 rfl
      | cons b Q =>
        rw [List.isChain_cons_cons] at hQ
        rw [Paper.Lib.endsAt_cons_cons]
        rcases List.mem_cons.1 hu with rfl | hu'
        · exact absurd hm (harcs _ hQ.1).1
        · exact ih hQ.2 u hu' hm
  refine ⟨harcs, fun p hp Q hQp hXY => ?_⟩
  have hchain := hQp.1.2.2
  refine ⟨routing_plus_head Q hchain, routing_minus_last Q hchain, fun u hu => ?_⟩
  obtain ⟨huQ, hns, hne⟩ := (Paper.Lib.mem_innerVerts_iff hQp.2).1 hu
  cases u with
  | orig v =>
    exact ⟨v, rfl, (orig_mem_routingVerts.1 (Paper.Lib.IsPath.mem_verts hQp huQ)).2⟩
  | plus v => exact absurd (routing_plus_head Q hchain _ huQ trivial) hns
  | minus v => exact absurd (routing_minus_last Q hchain _ huQ trivial) hne

/-- Proof of `thm:core`, part 2, line 6417 (first half): a vertex of `V(𝓕)` is the first vertex of its
path (a start copy `v⁺`, `v ∈ st(𝓒_{xy}) ⊆ 𝕏`), its last vertex (an end copy `v⁻`, `v ∈ 𝕏`), or an inner
vertex, hence an original vertex outside `𝕏` (`thm_core.part_core_2.fact_a.inner_outside`). So `f`
identifies two distinct vertices of `V(𝓕)` only if they are the two copies of one vertex. -/
theorem thm_core.part_core_2.fact_a.copies
    (hio : Paper.Statements.thm_core.part_core_2.fact_a.inner_outside) :
    Paper.Statements.thm_core.part_core_2.fact_a.copies := by
  intro V _ D A n g N J C hN hC 𝓕 h𝓕 u hu u' hu' hbase hne
  have hio' := hio V D A n g N J C hN hC
  have hXX : ∀ i v, v ∈ (N.carrier i).verts → v ∈ N.XX := fun i v hv =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hv⟩
  have hcl : ∀ x ∈ linkVerts 𝓕, (∃ v, x = RVert.orig v ∧ v ∉ N.XX) ∨
      (∃ v, x = RVert.plus v ∧ v ∈ N.XX) ∨ (∃ v, x = RVert.minus v ∧ v ∈ N.XX) := by
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := Paper.Lib.mem_linkVerts.1 hx
    obtain ⟨hQp, p, hp, ⟨s, hs, hQs⟩, ⟨t, ht, hQt⟩⟩ := h𝓕 Q hQ
    by_cases h1 : StartsAt Q x
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hs
      refine Or.inr (Or.inl ⟨v, Paper.Lib.StartsAt.unique h1 hQs, hXX p.1 _ ?_⟩)
      exact (hN.2.2.2.1 p.1).2.2 (Paper.Lib.IsXYLinkage.starts_subset (hC.2.2 p hp).2.1 hv)
    · by_cases h2 : EndsAt Q x
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
        refine Or.inr (Or.inr ⟨v, Paper.Lib.EndsAt.unique h2 hQt, hXX p.2 _ ?_⟩)
        exact (hN.2.2.2.1 p.2).2.1 (Paper.Lib.IsXYLinkage.ends_subset (hC.2.2 p hp).2.1 hv)
      · exact Or.inl ((hio'.2 p hp Q hQp ⟨⟨s, hs, hQs⟩, ⟨t, ht, hQt⟩⟩).2.2 x
          ((Paper.Lib.mem_innerVerts_iff hQp.2).2 ⟨hxQ, h1, h2⟩))
  rcases hcl u hu with ⟨v, rfl, hv⟩ | ⟨v, rfl, hv⟩ | ⟨v, rfl, hv⟩ <;>
  rcases hcl u' hu' with ⟨v', rfl, hv'⟩ | ⟨v', rfl, hv'⟩ | ⟨v', rfl, hv'⟩ <;>
  simp only [RVert.base] at hbase <;> subst hbase
  · exact absurd rfl hne
  · exact absurd hv' hv
  · exact absurd hv' hv
  · exact absurd hv hv'
  · exact absurd rfl hne
  · exact ⟨v, Or.inl ⟨rfl, rfl⟩⟩
  · exact absurd hv hv'
  · exact ⟨v, Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl hne

/-- Proof of `thm:core`, part 2, fact (a), lines 6410-6418. No arc of `D'` enters a start copy or leaves
an end copy, so the inner vertices of the paths lie outside `𝕏`
(`thm_core.part_core_2.fact_a.inner_outside`); hence `f` identifies only the two copies of one vertex
(`thm_core.part_core_2.fact_a.copies`), which is excluded since the carriers of the nodes in `I₁` and in
`I₂` are disjoint: item (1). `D'(𝓕)` is a subgraph of `D'`, as a union of paths of `D'`
(`sec_prelim_digraphs.path_subgraph`, tacit use), so `f(D'(𝓕))` is a subgraph of `D`
(`thm_core.part_core_2.image_subgraph`), and by the definition of the arcs of `D'` the restriction of
`f` is an isomorphism onto its image: item (2). Items (3)-(5) transport intersections, linkages and
paths of well-linked sets along a map injective on the vertex set (general helpers of
`Paper.Lib.EmbedStage1Intro`); item (6) follows from the first step. -/
theorem thm_core.part_core_2.fact_a (h₁ : Paper.Statements.thm_core.part_core_2.image_subgraph)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (hio : Paper.Statements.thm_core.part_core_2.fact_a.inner_outside)
    (hcp : Paper.Statements.thm_core.part_core_2.fact_a.copies) :
    Paper.Statements.thm_core.part_core_2.fact_a := by
  intro V _ D A n g N J C hN hC I₁ I₂ hI 𝓕 h𝓕
  have hio' : ∀ Q ∈ 𝓕, (∀ u ∈ Q, u.IsPlus → StartsAt Q u) ∧ (∀ u ∈ Q, u.IsMinus → EndsAt Q u) ∧
      ∀ u ∈ innerVerts Q, ∃ v, u = RVert.orig v ∧ v ∉ N.XX := fun Q hQ => by
    obtain ⟨hQp, p, hp, -, -, hXY⟩ := h𝓕 Q hQ
    exact (hio V D A n g N J C hN hC).2 p hp Q hQp hXY
  have hXX : ∀ i v, v ∈ (N.carrier i).verts → v ∈ N.XX := fun i v hv =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hv⟩
  have hchain : ∀ Q ∈ 𝓕, Q.IsChain (fun u v => (u, v) ∈ (coreRouting D N J C).arcs) :=
    fun Q hQ => (h𝓕 Q hQ).1.1.2.2
  have hclass : ∀ u ∈ linkVerts 𝓕, (∃ v, u = RVert.orig v ∧ v ∉ N.XX) ∨
      (∃ v i, u = RVert.plus v ∧ i ∈ I₁ ∧ v ∈ (N.carrier i).verts) ∨
      (∃ v i, u = RVert.minus v ∧ i ∈ I₂ ∧ v ∈ (N.carrier i).verts) := by
    intro u hu
    obtain ⟨Q, hQ, huQ⟩ := Paper.Lib.mem_linkVerts.1 hu
    obtain ⟨hQp, p, hp, hp1, hp2, ⟨s, hs, hQs⟩, ⟨t, ht, hQt⟩⟩ := h𝓕 Q hQ
    cases u with
    | orig v =>
      exact Or.inl ⟨v, rfl, (orig_mem_routingVerts.1 (Paper.Lib.IsPath.mem_verts hQp huQ)).2⟩
    | plus v =>
      right; left
      have h1 := (hio' Q hQ).1 _ huQ trivial
      have hsv : s = RVert.plus v := Paper.Lib.StartsAt.unique hQs h1
      subst hsv
      obtain ⟨v', hv', hvv⟩ := Finset.mem_image.1 hs
      cases hvv
      exact ⟨_, p.1, rfl, hp1,
        (hN.2.2.2.1 p.1).2.2 (Paper.Lib.IsXYLinkage.starts_subset (hC.2.2 p hp).2.1 hv')⟩
    | minus v =>
      right; right
      have h1 := (hio' Q hQ).2.1 _ huQ trivial
      have htv : t = RVert.minus v := Paper.Lib.EndsAt.unique hQt h1
      subst htv
      obtain ⟨v', hv', hvv⟩ := Finset.mem_image.1 ht
      cases hvv
      exact ⟨_, p.2, rfl, hp2,
        (hN.2.2.2.1 p.2).2.1 (Paper.Lib.IsXYLinkage.ends_subset (hC.2.2 p hp).2.1 hv')⟩
  have hinj : Set.InjOn RVert.base (linkVerts 𝓕 : Set (RVert V)) := by
    intro u hu u' hu' h
    by_contra hne
    have hdisjC : ∀ i ∈ I₁, ∀ j ∈ I₂, ∀ v, v ∈ (N.carrier i).verts → v ∉ (N.carrier j).verts := by
      intro i hi j hj v hvi hvj
      have hij : i ≠ j := fun e => Finset.disjoint_left.1 hI hi (e ▸ hj)
      exact Finset.disjoint_left.1 (hN.2.2.1 i j hij) hvi hvj
    have hpl : ∀ v, RVert.plus v ∈ linkVerts 𝓕 → ∃ i ∈ I₁, v ∈ (N.carrier i).verts := by
      intro v hv
      rcases hclass _ hv with ⟨w, hw, -⟩ | ⟨w, i, hw, hi, hwi⟩ | ⟨w, i, hw, -, -⟩
      · cases hw
      · cases hw; exact ⟨i, hi, hwi⟩
      · cases hw
    have hmi : ∀ v, RVert.minus v ∈ linkVerts 𝓕 → ∃ j ∈ I₂, v ∈ (N.carrier j).verts := by
      intro v hv
      rcases hclass _ hv with ⟨w, hw, -⟩ | ⟨w, i, hw, -, -⟩ | ⟨w, j, hw, hj, hwj⟩
      · cases hw
      · cases hw
      · cases hw; exact ⟨j, hj, hwj⟩
    obtain ⟨v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hcp V D A n g N J C hN hC 𝓕
      (fun Q hQ => let ⟨h1, p, hp, _, _, h2⟩ := h𝓕 Q hQ; ⟨h1, p, hp, h2⟩) u hu u' hu' h hne
    · obtain ⟨i, hi, hvi⟩ := hpl v hu
      obtain ⟨j, hj, hvj⟩ := hmi v hu'
      exact hdisjC i hi j hj v hvi hvj
    · obtain ⟨i, hi, hvi⟩ := hpl v hu'
      obtain ⟨j, hj, hvj⟩ := hmi v hu
      exact hdisjC i hi j hj v hvi hvj
  have hinjL : Set.InjOn RVert.base ((linkGraph 𝓕).verts : Set (RVert V)) := hinj
  have hsubL : (linkGraph 𝓕).IsSubgraph (coreRouting D N J C) :=
    Paper.Lib.linkGraph_isSubgraph hps (fun Q hQ => (h𝓕 Q hQ).1)
  have h2 : (mapGraph RVert.base (linkGraph 𝓕)).IsSubgraph D :=
    (h₁ V D A n g N J C hN hC (linkGraph 𝓕) hsubL).1
  have harcs : ∀ u ∈ linkVerts 𝓕, ∀ u' ∈ linkVerts 𝓕, ((u, u') ∈ (linkGraph 𝓕).arcs ↔
      (u.base, u'.base) ∈ (mapGraph RVert.base (linkGraph 𝓕)).arcs) := by
    intro u hu u' hu'
    rw [mem_mapGraph_arcs]
    constructor
    · intro he
      exact ⟨⟨(u, u'), he, rfl⟩, fun h => (linkGraph 𝓕).loopless _ he (hinj hu hu' h)⟩
    · rintro ⟨⟨e, he, heq⟩, -⟩
      have he1 : e.1 ∈ linkVerts 𝓕 := ((linkGraph 𝓕).arcs_sub e he).1
      have he2 : e.2 ∈ linkVerts 𝓕 := ((linkGraph 𝓕).arcs_sub e he).2
      simp only [Prod.mk.injEq] at heq
      have e1 := hinj he1 hu heq.1
      have e2 := hinj he2 hu' heq.2
      have : e = (u, u') := Prod.ext e1 e2
      rw [← this]; exact he
  have hmeet : ∀ Q Q' : List (RVert V), (∀ u ∈ Q, u ∈ linkVerts 𝓕) → (∀ u ∈ Q', u ∈ linkVerts 𝓕) →
      ((∃ v ∈ Q.map RVert.base, v ∈ Q'.map RVert.base) ↔ ∃ u ∈ Q, u ∈ Q') := by
    intro Q Q' hQ hQ'
    constructor
    · rintro ⟨v, hv, hv'⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      obtain ⟨u', hu', huu⟩ := List.mem_map.1 hv'
      have : u' = u := hinj (hQ' u' hu') (hQ u hu) huu
      exact ⟨u, hu, this ▸ hu'⟩
    · rintro ⟨u, hu, hu'⟩; exact ⟨u.base, List.mem_map_of_mem hu, List.mem_map_of_mem hu'⟩
  refine ⟨hinj, h2, harcs, hmeet, ?_, ?_, ?_⟩
  · intro 𝓡 h𝓡
    obtain ⟨hL, hc⟩ := isLinkage_mapGraph hinjL h𝓡
    exact ⟨Paper.Lib.IsLinkage.mono h2 hL, hc⟩
  · intro p w a b hp
    obtain ⟨hw, hab, hS, hSd, hint, hPd, hP⟩ := hp
    have hSv : ∀ i, a ≤ i → i ≤ b → ((p.S i).verts : Set (RVert V)) ⊆ (linkVerts 𝓕 : Set _) :=
      fun i hi hi' v hv => (hS i hi hi').1 hv
    have hPv : ∀ i, a ≤ i → i < b → ((linkVerts (p.P i)) : Set (RVert V)) ⊆ (linkVerts 𝓕 : Set _) :=
      fun i hi hi' => Paper.Lib.IsLinkage.linkVerts_subset (hP i hi hi').1.1
    refine ⟨hw, hab, fun i hi hi' => ?_, fun i j hi hi' hj hj' hij => ?_, fun i hi hi' => ?_,
      fun i j hi hi' hj hj' hij => ?_, fun i hi hi' => ?_⟩
    · exact (h₁ V D A n g N J C hN hC (p.S i)
        (Paper.Lib.IsSubgraph.trans (hS i hi hi') hsubL)).1
    · exact disjoint_image_of_injOn hinj (hSv i hi hi') (hSv j hj hj') (hSd i j hi hi' hj hj' hij)
    · obtain ⟨hA, hB, hAB, hcA, hcB, hWL⟩ := hint i hi hi'
      have hinjS : Set.InjOn RVert.base ((p.S i).verts : Set (RVert V)) := hinj.mono (hSv i hi hi')
      refine ⟨Finset.image_subset_image hA, Finset.image_subset_image hB, ?_, ?_, ?_, ?_⟩
      · exact disjoint_image_of_injOn hinjS (fun v hv => hA hv) (fun v hv => hB hv) hAB
      · show ((p.A i).image RVert.base).card = w
        rw [Finset.card_image_of_injOn (hinjS.mono fun v hv => hA hv), hcA]
      · show ((p.B i).image RVert.base).card = w
        rw [Finset.card_image_of_injOn (hinjS.mono fun v hv => hB hv), hcB]
      · exact wellLinkedTo_mapGraph hinjS hA hB hWL
    · show Disjoint (linkVerts (mapPaths RVert.base (p.P i))) (linkVerts (mapPaths RVert.base (p.P j)))
      rw [linkVerts_mapPaths, linkVerts_mapPaths]
      exact disjoint_image_of_injOn hinj (hPv i hi hi') (hPv j hj hj') (hPd i j hi hi' hj hj' hij)
    · obtain ⟨hXY, hc, hQs⟩ := hP i hi hi'
      obtain ⟨hL, hLc⟩ := isLinkage_mapGraph hinjL hXY.1
      refine ⟨⟨Paper.Lib.IsLinkage.mono h2 hL, fun P hP' => ?_⟩, by
        show (mapPaths RVert.base (p.P i)).card = w; rw [hLc, hc], fun P hP' => ?_⟩
      · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP'
        obtain ⟨⟨x, hx, hQx⟩, ⟨y, hy, hQy⟩⟩ := hXY.2 Q hQ
        exact ⟨⟨x.base, Finset.mem_image_of_mem _ hx, startsAt_map _ hQx⟩,
          ⟨y.base, Finset.mem_image_of_mem _ hy, endsAt_map _ hQy⟩⟩
      · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP'
        obtain ⟨hd1, hd2, hd3⟩ := hQs Q hQ
        have hQv : (Q.toFinset : Set (RVert V)) ⊆ (linkVerts 𝓕 : Set _) := fun v hv =>
          hPv i hi hi' (Paper.Lib.mem_linkVerts.2 ⟨Q, hQ, List.mem_toFinset.1 hv⟩)
        have hIv : ((innerVerts Q) : Set (RVert V)) ⊆ (linkVerts 𝓕 : Set _) := fun v hv =>
          hQv (Paper.Lib.innerVerts_subset Q hv)
        refine ⟨?_, ?_, fun h hh hh' hhi hhi1 => ?_⟩
        · unfold InternallyDisjoint
          rw [innerVerts_map]
          exact disjoint_image_of_injOn hinj hIv (hSv i hi (by omega)) hd1
        · unfold InternallyDisjoint
          rw [innerVerts_map]
          exact disjoint_image_of_injOn hinj hIv (hSv (i + 1) (by omega) (by omega)) hd2
        · show Disjoint (Q.map RVert.base).toFinset ((p.S h).verts.image RVert.base)
          rw [toFinset_map']
          exact disjoint_image_of_injOn hinj hQv (hSv h hh hh') (hd3 h hh hh' hhi hhi1)
  · intro Q hQ v hv
    obtain ⟨hQp, p, hp, hp1, hp2, ⟨s, hs, hQs⟩, ⟨t, ht, hQt⟩⟩ := h𝓕 Q hQ
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 ht
    have hs'X : s' ∈ N.XX :=
      hXX _ _ ((hN.2.2.2.1 p.1).2.2 (Paper.Lib.IsXYLinkage.starts_subset (hC.2.2 p hp).2.1 hs'))
    have ht'X : t' ∈ N.XX :=
      hXX _ _ ((hN.2.2.2.1 p.2).2.1 (Paper.Lib.IsXYLinkage.ends_subset (hC.2.2 p hp).2.1 ht'))
    have hms := startsAt_map RVert.base hQs
    have hme := endsAt_map RVert.base hQt
    constructor
    · intro hvX
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      rcases hclass u (Paper.Lib.mem_linkVerts.2 ⟨Q, hQ, hu⟩) with
        ⟨w, rfl, hw⟩ | ⟨w, i, rfl, -, -⟩ | ⟨w, i, rfl, -, -⟩
      · exact absurd hvX hw
      · exact Or.inl (startsAt_map RVert.base ((hio' Q hQ).1 _ hu trivial))
      · exact Or.inr (endsAt_map RVert.base ((hio' Q hQ).2.1 _ hu trivial))
    · rintro (h | h)
      · rw [Paper.Lib.StartsAt.unique h hms]; exact hs'X
      · rw [Paper.Lib.EndsAt.unique h hme]; exact ht'X


theorem thm_core.part_core_3.image (h₁ : Paper.Statements.thm_core.part_core_2.fact_a)
    (h₂ : Paper.Statements.item_H1) : Paper.Statements.thm_core.part_core_3.image := by
  intro V _ D A n g N J C hAD hA hN hC d' G' hG' p hp
  obtain ⟨hlink, hcard⟩ := hG' p hp
  have hp12 : p.1 ≠ p.2 := hC.2.1 p hp
  obtain ⟨-, -, -, -, hL, -, hXX⟩ := h₁ V D A n g N J C hN hC {p.1} {p.2}
    (Finset.disjoint_singleton.2 hp12) (G' p) (fun Q hQ => ⟨hlink.1.1 Q hQ, p, hp,
      Finset.mem_singleton_self _, Finset.mem_singleton_self _, hlink.2 Q hQ⟩)
  have hLL : IsLinkage (linkGraph (G' p)) (G' p) :=
    ⟨fun Q hQ => Paper.Lib.isPath_linkGraph hQ (hlink.1.1 Q hQ), hlink.1.2⟩
  obtain ⟨hLD, hLc⟩ := hL (G' p) hLL
  have hst : starts (mapPaths RVert.base (G' p)) ⊆ starts (C p) := by
    intro x hx
    obtain ⟨R, hR, hRx⟩ := Paper.Lib.mem_starts.1 hx
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hR
    obtain ⟨⟨s, hs, hQs⟩, -⟩ := hlink.2 Q hQ
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hs
    rw [Paper.Lib.StartsAt.unique hRx (startsAt_map RVert.base hQs)]; exact hs'
  have hen : ends (mapPaths RVert.base (G' p)) ⊆ ends (C p) := by
    intro x hx
    obtain ⟨R, hR, hRx⟩ := Paper.Lib.mem_ends.1 hx
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hR
    obtain ⟨-, ⟨t, ht, hQt⟩⟩ := hlink.2 Q hQ
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 ht
    rw [Paper.Lib.EndsAt.unique hRx (endsAt_map RVert.base hQt)]; exact ht'
  have hCp := (hC.2.2 p hp).2.1
  have hXY : IsXYLinkage D (N.dep p.1) (N.arr p.2) (mapPaths RVert.base (G' p)) :=
    Paper.Lib.isXYLinkage_iff_starts_ends.2 ⟨hLD, hst.trans (Paper.Lib.IsXYLinkage.starts_subset hCp),
      hen.trans (Paper.Lib.IsXYLinkage.ends_subset hCp)⟩
  refine ⟨hXY, hLc ▸ hcard, hst, hen, ?_, (h₂ V D A hAD hA (C p) _ hLD hst hen).1 (hC.2.2 p hp).1⟩
  intro R hR v hv hvX
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hR
  exact (hXX Q hQ v hv).1 hvX

theorem thm_core.part_core_5.avoid (h₁ : Paper.Statements.thm_core.part_core_3.image) :
    Paper.Statements.thm_core.part_core_5.avoid := by
  intro V _ D A n g N J C hAD hA hN hC d' G' hG' p hp R hR
  obtain ⟨hXY, -, -, -, hXX, -⟩ := h₁ V D A n g N J C hAD hA hN hC d' G' hG' p hp
  have hRxy := hXY.2 R hR
  refine ⟨hRxy, fun h h1 h2 => ?_⟩
  rw [Finset.disjoint_left]
  intro v hv hvh
  obtain ⟨⟨s, hs, hRs⟩, ⟨t, ht, hRt⟩⟩ := hRxy
  have hvX : v ∈ N.XX := Finset.mem_biUnion.2 ⟨h, Finset.mem_univ _, hvh⟩
  rcases hXX R hR v (List.mem_toFinset.1 hv) hvX with hst | hen
  · rw [Paper.Lib.StartsAt.unique hst hRs] at hvh
    exact Finset.disjoint_left.1 (hN.2.2.1 p.1 h (Ne.symm h1)) ((hN.2.2.2.1 p.1).2.2 hs) hvh
  · rw [Paper.Lib.EndsAt.unique hen hRt] at hvh
    exact Finset.disjoint_left.1 (hN.2.2.1 p.2 h (Ne.symm h2)) ((hN.2.2.2.1 p.2).2.1 ht) hvh

theorem thm_core.part_core_4.transfer (h₁ : Paper.Statements.thm_core.part_core_2.fact_a)
    (h₂ : Paper.Statements.lem_shortest.i) : Paper.Statements.thm_core.part_core_4.transfer := by
  intro V _ D A n g N J C hN hC ω d' G' hω hG' θ p p' hdense
  obtain ⟨hp, hp', hnd, hθ⟩ := hdense
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    List.nodup_nil, and_true, not_false_eq_true] at hnd'
  obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hnd'
  have hI : Disjoint ({p.1, p'.1} : Finset (Fin n)) {p.2, p'.2} := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'
    rcases hi with rfl | rfl <;> rcases hi' with h | h
    · exact h12 h
    · exact h14 h
    · exact h23 h.symm
    · exact h34 h
  have hsub : ∀ q ∈ J, startCopies (C q) ⊆ (coreRouting D N J C).verts ∧
      endCopies (C q) ⊆ (coreRouting D N J C).verts := by
    intro q hq
    constructor
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      exact plus_mem_routingVerts.2 (Finset.mem_biUnion.2 ⟨q, hq, hv⟩)
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      exact minus_mem_routingVerts.2 (Finset.mem_biUnion.2 ⟨q, hq, hv⟩)
  obtain ⟨hl1, hc1, hsh1⟩ := hG' p hp
  obtain ⟨hl2, hc2, hsh2⟩ := hG' p' hp'
  obtain ⟨-, -, -, hmeet, -, -, -⟩ := h₁ V D A n g N J C hN hC {p.1, p'.1} {p.2, p'.2} hI
    (G' p ∪ G' p') (fun Q hQ => by
      rcases Finset.mem_union.1 hQ with hQ | hQ
      · exact ⟨hl1.1.1 Q hQ, p, hp, by simp, by simp, hl1.2 Q hQ⟩
      · exact ⟨hl2.1.1 Q hQ, p', hp', by simp, by simp, hl2.2 Q hQ⟩)
  have hinV : ∀ Q ∈ G' p ∪ G' p', ∀ u ∈ Q, u ∈ linkVerts (G' p ∪ G' p') :=
    fun Q hQ u hu => Paper.Lib.mem_linkVerts.2 ⟨Q, hQ, hu⟩
  have hsubM : meetPairs (mapPaths RVert.base (G' p)) (mapPaths RVert.base (G' p')) ⊆
      (meetPairs (G' p) (G' p')).image (fun QQ => (QQ.1.map RVert.base, QQ.2.map RVert.base)) := by
    intro RR hRR
    rw [meetPairs, Finset.mem_filter, Finset.mem_product] at hRR
    obtain ⟨⟨hR1, hR2⟩, hm⟩ := hRR
    obtain ⟨Q, hQ, hQe⟩ := Finset.mem_image.1 hR1
    obtain ⟨Q', hQ', hQe'⟩ := Finset.mem_image.1 hR2
    rw [← hQe, ← hQe'] at hm
    have hm' := (hmeet Q Q' (hinV Q (Finset.mem_union_left _ hQ))
      (hinV Q' (Finset.mem_union_right _ hQ'))).1 hm
    refine Finset.mem_image.2 ⟨(Q, Q'), ?_, ?_⟩
    · rw [meetPairs, Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hQ, hQ'⟩, hm'⟩
    · simp only; rw [hQe, hQe']
  have hcardM : (meetPairs (mapPaths RVert.base (G' p)) (mapPaths RVert.base (G' p'))).card ≤
      (meetPairs (G' p) (G' p')).card :=
    le_trans (Finset.card_le_card hsubM) Finset.card_image_le
  refine ⟨?_, fun R hR => ?_, fun R hR => ?_⟩
  · rw [hc1, hc2]
    have : θ * (d' : ℝ) * (d' : ℝ) = θ * (d' : ℝ) ^ 2 := by ring
    rw [this]
    exact le_trans hθ (by exact_mod_cast hcardM)
  · have ht := h₂ (RVert V) (coreRouting D N J C) ω _ _ (G' p) hω (hsub p hp).1 (hsub p hp).2 hsh1
    refine ⟨fun e he => (ht e ?_).1, (hsh1 R hR).2.1.1⟩
    exact (Paper.Lib.listGraph_isSubgraph_linkGraph hR).2
      ((Paper.Lib.IsWalk.mem_listGraph_arcs (hsh1 R hR).1.1).2 he)
  · have ht := h₂ (RVert V) (coreRouting D N J C) ω _ _ (G' p') hω (hsub p' hp').1 (hsub p' hp').2
      hsh2
    refine ⟨fun e he => (ht e ?_).2, (hsh2 R hR).2.1.2⟩
    exact (Paper.Lib.listGraph_isSubgraph_linkGraph hR).2
      ((Paper.Lib.IsWalk.mem_listGraph_arcs (hsh2 R hR).1.1).2 he)

theorem thm_core.part_core_4.image_path (h₁ : Paper.Statements.thm_core.part_core_2.fact_a)
    (h₂ : Paper.Statements.thm_core.part_core_3.image) :
    Paper.Statements.thm_core.part_core_4.image_path := by
  intro V _ D A n g N J C hAD hA hN hC d' G' hG' p p' hp hp' hnd w ℓ q 𝒴 h𝒴 hq hD1
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    List.nodup_nil, and_true, not_false_eq_true] at hnd'
  obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hnd'
  have hI : Disjoint ({p.1, p'.1} : Finset (Fin n)) {p.2, p'.2} := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'
    rcases hi with rfl | rfl <;> rcases hi' with h | h
    · exact h12 h
    · exact h14 h
    · exact h23 h.symm
    · exact h34 h
  obtain ⟨hl1, -⟩ := hG' p hp
  obtain ⟨hl2, -⟩ := hG' p' hp'
  obtain ⟨hinj, -, -, -, hL, hWL, -⟩ := h₁ V D A n g N J C hN hC {p.1, p'.1} {p.2, p'.2} hI
    (G' p ∪ G' p') (fun Q hQ => by
      rcases Finset.mem_union.1 hQ with hQ | hQ
      · exact ⟨hl1.1.1 Q hQ, p, hp, by simp, by simp, hl1.2 Q hQ⟩
      · exact ⟨hl2.1.1 Q hQ, p', hp', by simp, by simp, hl2.2 Q hQ⟩)
  have h𝒴sub : 𝒴 ⊆ G' p ∪ G' p' := by
    rcases h𝒴 with rfl | rfl
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have h𝒴L : IsLinkage (coreRouting D N J C) 𝒴 := by
    rcases h𝒴 with rfl | rfl
    · exact hl1.1
    · exact hl2.1
  have hLL : ∀ X ⊆ 𝒴, IsLinkage (linkGraph (G' p ∪ G' p')) X := fun X hX =>
    ⟨fun Q hQ => Paper.Lib.isPath_linkGraph (h𝒴sub (hX hQ)) (h𝒴L.1 Q (hX hQ)),
      fun Q hQ Q' hQ' hne => h𝒴L.2 (hX hQ) (hX hQ') hne⟩
  have hSv : ∀ i, 1 ≤ i → i ≤ ℓ + 3 →
      ((q.S i).verts : Set (RVert V)) ⊆ (linkVerts (G' p ∪ G' p') : Set _) :=
    fun i hi hi' v hv => (hq.2.2.1 i hi hi').1 hv
  have htrans : ∀ (Z : Finset (RVert V)), (Z : Set (RVert V)) ⊆ (linkVerts (G' p ∪ G' p') : Set _) →
      ∀ X ⊆ 𝒴, X.card = 4 * w → (∀ P ∈ X, (P.toFinset ∩ Z).card = 1) →
      ∃ X' ⊆ mapPaths RVert.base 𝒴, X'.card = 4 * w ∧
        ∀ P ∈ X', (P.toFinset ∩ Z.image RVert.base).card = 1 := by
    intro Z hZ X hX hXc hXP
    refine ⟨mapPaths RVert.base X, Finset.image_subset_image hX, by
      rw [(hL X (hLL X hX)).2, hXc], fun P hP => ?_⟩
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
    have hQv : (Q.toFinset : Set (RVert V)) ⊆ (linkVerts (G' p ∪ G' p') : Set _) := fun u hu =>
      Paper.Lib.mem_linkVerts.2 ⟨Q, h𝒴sub (hX hQ), List.mem_toFinset.1 hu⟩
    have hU : Set.InjOn RVert.base ((Q.toFinset : Set (RVert V)) ∪ (Z : Set (RVert V))) := by
      refine hinj.mono ?_
      intro u hu
      rcases hu with hu | hu
      · exact hQv hu
      · exact hZ hu
    have hU' : Set.InjOn RVert.base ((Q.toFinset ∩ Z : Finset (RVert V)) : Set (RVert V)) :=
      hU.mono fun u hu => Or.inl (Finset.mem_inter.1 hu).1
    rw [toFinset_map', ← Finset.image_inter_of_injOn _ _ hU, Finset.card_image_of_injOn hU',
      hXP Q hQ]
  obtain ⟨⟨X₁, hX₁, hX₁c, hX₁P⟩, ⟨X₂, hX₂, hX₂c, hX₂P⟩⟩ := hD1
  have hA1 := (hq.2.2.2.2.1 1 le_rfl (by omega)).1
  have hBm := (hq.2.2.2.2.1 (ℓ + 3) (by omega) le_rfl).2.1
  refine ⟨hWL q (4 * w) 1 (ℓ + 3) hq, ⟨htrans (q.A 1) (fun v hv => hSv 1 le_rfl (by omega) (hA1 hv))
      X₁ hX₁ hX₁c hX₁P, htrans (q.B (ℓ + 3)) (fun v hv => hSv (ℓ + 3) (by omega) le_rfl (hBm hv))
      X₂ hX₂ hX₂c hX₂P⟩, ?_, ?_⟩
  · rcases h𝒴 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases h𝒴 with rfl | rfl
    · exact (h₂ V D A n g N J C hAD hA hN hC d' G' hG' p hp).2.2.2.2.2
    · exact (h₂ V D A n g N J C hAD hA hN hC d' G' hG' p' hp').2.2.2.2.2

end RoutingDigraph

end Paper.Proofs
