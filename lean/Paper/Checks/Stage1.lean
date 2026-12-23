import Paper.Statements.Stage1
import Paper.Checks.Embed
import Paper.Checks.Instances
import Paper.Checks.LibCopy

/-!
# Checks for Section 11 (`sec:stage1`)

Non-vacuity witnesses (`<name>_hyps`) for the statements of `Paper.Statements.Stage1`, and evaluations
of the definitions of `Paper.Defs.Stage1` on small inputs.

Instances used (see `Paper.Checks.Embed` and `Paper.Checks.Instances`):
* large directed treewidth: the bidirected complete digraph `completeD n` has `dtw = n - 1`
  (`exists_dtw_ge`), for the statements with the hypothesis `dtw(D) ≥ t_P`;
* a large linked set on a path: in the complete digraph `kD {0, …, m-1}`, the path `0, 1, …, m-1` and the
  linked set of all its vertices, with `m = N + 1` (`N = stage1NN` is never evaluated);
* the block node system and the block pair linkages (`blockNS`, `blockC`), on two or four nodes for
  the steps of parts 2-4 of the proof of `thm:core`, and on `n = 16384 k_H` nodes with blocks of size
  `d'` for the routes of part 5 (`d' ≥ 1`, `one_le_stage1DPrime`);
* for `lem:return` in part 4: the path of well-linked sets of width `4` with clusters `S_1, …, S_4` of
  `Paper.Checks.Instances`, inside the complete digraph on its vertices (so that every vertex set is
  linked and every linkage anchored), and the linkage of the trivial paths on `A(S_1) ∪ B(S_4)`.
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib Paper.Statements ES1

namespace ES1

/-! ### Parameters -/

theorem one_le_stage1HA {k w ℓ : ℕ} (hw : 1 ≤ w) : 1 ≤ stage1HA k w ℓ := by
  unfold stage1HA gdlHA
  have h1 : (1 : ℝ) ≤ (stage1W0 w : ℝ) := by
    unfold stage1W0; exact_mod_cast (by omega : 1 ≤ 4 * w)
  have h2 : (1 : ℝ) ≤ (stage1L ℓ : ℝ) := by
    unfold stage1L; exact_mod_cast (by omega : 1 ≤ ℓ + 4)
  have h3 : (1 : ℝ) ≤ densA (stage1W0 w) (stage1L ℓ) (stage1Theta k) := by
    unfold densA
    refine le_trans ?_ (le_max_right _ _)
    have : (1 : ℝ) ≤ (stage1W0 w : ℝ) * (stage1L ℓ : ℝ) := one_le_mul_of_one_le_of_one_le h1 h2
    nlinarith
  have e1 : (1 : ℝ) ≤ 2 ^ 151 := one_le_pow₀ (by norm_num)
  have e2 : (1 : ℝ) ≤ (stage1W0 w : ℝ) ^ 3 := one_le_pow₀ h1
  have e3 : (1 : ℝ) ≤ (stage1L ℓ : ℝ) ^ 28 := one_le_pow₀ h2
  have e4 : (1 : ℝ) ≤ densA (stage1W0 w) (stage1L ℓ) (stage1Theta k) ^ 18 := one_le_pow₀ h3
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le e1 e2) e3) e4

/-- `d' ≥ 1` for `w ≥ 1` (row (P4) of `tab:params`; no claim of the paper is used). -/
theorem one_le_stage1DPrime {k w ℓ : ℕ} (hw : 1 ≤ w) : 1 ≤ stage1DPrime k w ℓ := by
  unfold stage1DPrime
  exact Nat.le_floor (by rw [Nat.cast_one]; exact one_le_stage1HA hw)

theorem stage1Theta_pos {k : ℕ} (hk : 1 ≤ k) : 0 < stage1Theta k := by
  unfold stage1Theta
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  positivity

theorem stage1Theta_mul_le {k : ℕ} (hk : 1 ≤ k) (d : ℝ) :
    stage1Theta k * d ^ 2 ≤ d ^ 2 / (128 * (k : ℝ)) := by
  unfold stage1Theta
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg d]

theorem six_le_stage1N_arcH : 6 ≤ stage1N (kH arcH) := by
  rw [kH_arcH]; unfold stage1N; norm_num

/-! ### A path with a large linked set -/

theorem isPath_kD_range {m : ℕ} (hm : 1 ≤ m) : IsPath (kD (Finset.range m)) (List.range m) := by
  refine ⟨⟨?_, ?_, ?_⟩, List.nodup_range⟩
  · intro h
    rw [List.range_eq_nil] at h
    omega
  · intro v hv
    simpa using hv
  · rw [List.isChain_range]
    intro i hi
    rw [mem_kD_arcs]
    simp only [Finset.mem_range]
    omega

theorem exists_path_linked (N : ℕ) :
    ∃ (D : Digraph ℕ) (P : List ℕ) (A : Finset ℕ),
      IsPath D P ∧ A ⊆ P.toFinset ∧ IsLinkedSet D A ∧ N ≤ A.card :=
  ⟨kD (Finset.range (N + 1)), List.range (N + 1), Finset.range (N + 1), isPath_kD_range (by omega),
    fun _ hv => List.mem_toFinset.2 (List.mem_range.2 (Finset.mem_range.1 hv)),
    kD_isLinkedSet subset_rfl, by simp⟩

/-! ### Paths of well-linked sets: restriction of the index range -/

theorem isWLPath_restrict {V : Type} [DecidableEq V] {D : Digraph V} {p : WLData V} {w a a' b : ℕ}
    (h : IsWLPath D p w a b) (ha : a ≤ a') (hb : a' ≤ b) : IsWLPath D p w a' b := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, hb, fun i hi hi' => h3 i (by omega) hi',
    fun i j hi hi' hj hj' hij => h4 i j (by omega) hi' (by omega) hj' hij,
    fun i hi hi' => h5 i (by omega) hi',
    fun i j hi hi' hj hj' hij => h6 i j (by omega) hi' (by omega) hj' hij, fun i hi hi' => ?_⟩
  obtain ⟨hl, hc, hQ⟩ := h7 i (by omega) hi'
  refine ⟨hl, hc, fun Q hQ' => ?_⟩
  obtain ⟨q1, q2, q3⟩ := hQ Q hQ'
  exact ⟨q1, q2, fun k hk hk' hk1 hk2 => q3 k (by omega) hk' hk1 hk2⟩

/-- Every digraph is a subgraph of the complete digraph on its vertex set. -/
theorem isSubgraph_kD {V : Type} [DecidableEq V] (D : Digraph V) : D.IsSubgraph (kD D.verts) :=
  ⟨subset_rfl, fun e he => mem_kD_arcs.2
    ⟨(D.arcs_sub e he).1, (D.arcs_sub e he).2, D.loopless e he⟩⟩

/-- The complete digraph on the vertices of the path of well-linked sets of width `4` and length `4`
of `Paper.Checks.Instances`. -/
def wlK : Digraph WV := kD (wlPathD 4 4).verts

/-- The trivial paths on `A(S_1) ∪ B(S_4)`. -/
def wlY : Finset (List WV) := (wlA 4 1 ∪ wlB 4 4).image (fun v => [v])

theorem wlY_sub : wlA 4 1 ∪ wlB 4 4 ⊆ wlK.verts := by
  intro v hv
  obtain ⟨a, b, c⟩ := v
  show (a, b, c) ∈ HwlVerts 4 4
  rw [mem_HwlVerts]
  rcases Finset.mem_union.1 hv with h | h
  · rw [mem_wlA] at h; omega
  · rw [mem_wlB] at h; omega

theorem enteredD1_trivial {X : Finset WV} (hX : X.card = 4) (hsub : ∀ v ∈ X, v ∈ wlA 4 1 ∪ wlB 4 4) :
    ∃ X₁ ⊆ wlY, X₁.card = 4 ∧ ∀ P ∈ X₁, (P.toFinset ∩ X).card = 1 := by
  refine ⟨X.image (fun v => [v]), ?_, by rw [card_trivial_linkage, hX], ?_⟩
  · intro P hP
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hP
    exact Finset.mem_image.2 ⟨v, hsub v hv, rfl⟩
  · intro P hP
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hP
    have : ({v} : Finset WV) ∩ X = {v} := by
      ext u; simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, hv⟩
    simp [this]

/-! ### The routing digraph on two and four nodes -/

/-- The routing digraph of the block node system on two nodes of size one, with `𝒥 = {(0,1)}`. -/
abbrev rD2 : Digraph (RVert ℕ) := coreRouting (blockD 2 1) (blockNS 2 1) {(0, 1)} (blockC 2 1)

theorem lift01_path : IsPath rD2 [RVert.plus 0, RVert.minus 1] := isPath_pair.2 (by decide)

/-- The lift `[0⁺, 1⁻]` of the pair linkage `{[0, 1]}` is an `S⁺`-`S⁻`-linkage of `D'`. -/
theorem lift01_linkage :
    IsXYLinkage rD2 (startCopies (blockC 2 1 (0, 1))) (endCopies (blockC 2 1 (0, 1)))
      {[RVert.plus 0, RVert.minus 1]} := by
  refine ⟨isLinkage_singleton lift01_path, fun Q hQ => ?_⟩
  rw [Finset.mem_singleton] at hQ
  subst hQ
  exact ⟨⟨_, by decide, rfl⟩, ⟨_, by decide, rfl⟩⟩

end ES1

/-! ### Evaluations of the definitions of `Paper.Defs.Stage1` -/

/-- The routing digraph of the directed 4-cycle `0 → 1 → 2 → 3 → 0` with `X = {0, 3}`, `S⁺ = {0}`,
`S⁻ = {3}`: the vertices `1, 2` of `D - X`, the start copy `0⁺` and the end copy `3⁻`; the arcs
`0⁺ → 1 → 2 → 3⁻` (the arc `30` of `D` gives no arc `3⁻ → 0⁺`, since `3⁻` is an end copy and `0⁺` a
start copy), and `f` maps it onto the path `0 → 1 → 2 → 3` of `D`. -/
theorem routingDigraph_eval :
    (routingDigraph (cycleD 4) {0, 3} {0} {3}).verts =
      {RVert.orig 1, RVert.orig 2, RVert.plus 0, RVert.minus 3} ∧
    (routingDigraph (cycleD 4) {0, 3} {0} {3}).arcs =
      {(RVert.plus 0, RVert.orig 1), (RVert.orig 1, RVert.orig 2), (RVert.orig 2, RVert.minus 3)} ∧
    (mapGraph RVert.base (routingDigraph (cycleD 4) {0, 3} {0} {3})).verts = {0, 1, 2, 3} ∧
    (mapGraph RVert.base (routingDigraph (cycleD 4) {0, 3} {0} {3})).arcs = {(0, 1), (1, 2), (2, 3)} := by
  decide

/-- The lift of a path replaces its start and its end by their copies (`liftPath`); a trivial path
gets the junk value `[v⁺, v⁻]` (never used: the paths of pair linkages are non-trivial). -/
theorem liftPath_eval :
    liftPath [0, 1, 2, 3] = [RVert.plus 0, RVert.orig 1, RVert.orig 2, RVert.minus 3] ∧
    liftPath [0, 3] = [RVert.plus 0, RVert.minus 3] ∧
    liftPath [5] = [RVert.plus 5, RVert.minus 5] ∧ liftPath ([] : List ℕ) = [] ∧
    (liftPath [0, 1, 2, 3]).map RVert.base = [0, 1, 2, 3] := by
  decide

/-- The pairs `𝒥` of part 1 of the proof of `thm:core` for `H = arcH` and the injection
`(v, i) ↦ 3v + i` into `6` nodes: the two triangles and the added arc; `𝒥` satisfies the hypothesis of
`thm:pair-preparation` (no pair `(i, i)`, every index in at most three pairs; the node `0` is in three
pairs). -/
theorem coreJ_eval :
    coreJ arcH arcα (xmap 6 (by norm_num)) =
      {(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3)} ∧
    IsPrepPairSet 6 (coreJ arcH arcα (xmap 6 (by norm_num))) ∧
    ((coreJ arcH arcα (xmap 6 (by norm_num))).filter (fun ij => ij.1 = 0 ∨ ij.2 = 0)).card = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold coreJ; rw [H3_arcH_arcs]; decide
  · unfold coreJ IsPrepPairSet; rw [H3_arcH_arcs]; decide
  · unfold coreJ; rw [H3_arcH_arcs]; decide

/-- Small values of the parameters of `tab:params` (rows (P1), (P3)), of `k_H` for `arcH` and for
`H(1,1)`, and `d' ≥ 1` (`one_le_stage1DPrime`); `t_P` itself is never evaluated. -/
theorem stage1_params_eval :
    stage1N 1 = 16384 ∧ stage1W0 1 = 4 ∧ stage1L 1 = 5 ∧ stage1N (kH arcH) = 49152 ∧
    kH (Hwl 1 1 (fun _ => 1)) = 8 ∧ stage1Theta 1 = 1 / 4096 ∧ 1 ≤ stage1DPrime 1 1 1 := by
  refine ⟨rfl, rfl, rfl, by rw [kH_arcH]; rfl, by decide, by unfold stage1Theta; norm_num,
    one_le_stage1DPrime le_rfl⟩

/-! ### `thm:main`, `thm:stage1` and the parameters -/

/-- Hypotheses of `thm_main` (first part): `H = arcH`, `w = ℓ = 1`, and a bidirected complete
digraph with `dtw ≥ t_P(k_H, 1, 1)`. (The second part has no hypotheses.) -/
theorem thm_main_hyps :
    ∃ H : Digraph ℕ, H.verts.Nonempty ∧ ∃ w ℓ : ℕ, 1 ≤ w ∧ 1 ≤ ℓ ∧
      ∃ n : ℕ, tP (kH H) w ℓ ≤ dtw (completeD n) := by
  obtain ⟨n, hn⟩ := exists_dtw_ge (tP (kH arcH) 1 1)
  exact ⟨arcH, ⟨0, by decide⟩, 1, 1, le_rfl, le_rfl, n, hn⟩

/-- Hypotheses of `thm_stage1`: `w = ℓ = 1`, and (for the first conjunct of the conclusion) a digraph
with `dtw ≥ t_P(1, 1)`. -/
theorem thm_stage1_hyps :
    ∃ w ℓ : ℕ, 1 ≤ w ∧ 1 ≤ ℓ ∧ ∃ n : ℕ, tPwl w ℓ ≤ dtw (completeD n) := by
  obtain ⟨n, hn⟩ := exists_dtw_ge (tPwl 1 1)
  exact ⟨1, 1, le_rfl, le_rfl, n, hn⟩

/-- Hypotheses of `sec_stage1_params.positivity`. -/
theorem sec_stage1_params_positivity_hyps : ∃ k w ℓ : ℕ, 1 ≤ k ∧ 1 ≤ w ∧ 1 ≤ ℓ :=
  ⟨1, 1, 1, le_rfl, le_rfl, le_rfl⟩

/-! ### `thm:core` and part 1 of its proof -/

/-- Hypotheses of `thm_core`: `H = arcH`, `w = ℓ = 1`, and the path `0, 1, …, N` of the complete
digraph on `{0, …, N}` with the linked set of all its `N + 1 ≥ N` vertices. -/
theorem thm_core_hyps :
    ∃ H : Digraph ℕ, H.verts.Nonempty ∧ ∃ w ℓ : ℕ, 1 ≤ w ∧ 1 ≤ ℓ ∧
    ∃ (D : Digraph ℕ) (P : List ℕ) (A : Finset ℕ),
      IsPath D P ∧ A ⊆ P.toFinset ∧ IsLinkedSet D A ∧ stage1NN (kH H) w ℓ ≤ A.card :=
  ⟨arcH, ⟨0, by decide⟩, 1, 1, le_rfl, le_rfl, exists_path_linked _⟩

/-- Hypotheses of `thm_core.part_core_1.injection`. -/
theorem thm_core_part_core_1_injection_hyps :
    ∃ H : Digraph ℕ, H.verts.Nonempty ∧ Nonempty (SubcubicAssignment H) :=
  ⟨arcH, ⟨0, by decide⟩, ⟨arcα⟩⟩

/-- Hypotheses of `thm_core.part_core_1.J_props`. -/
theorem thm_core_part_core_1_J_props_hyps :
    ∃ (H : Digraph ℕ) (α : SubcubicAssignment H) (n : ℕ) (x : ℕ × ℕ → Fin n),
      Set.InjOn x (H3 H α).verts :=
  ⟨arcH, arcα, 6, xmap 6 (by norm_num), xmap_injOn le_rfl⟩

/-- Hypotheses of `thm_core.part_core_1.prep`: those of `thm_core`, with `α = arcα` and the injection
`(v, i) ↦ 3v + i` into the `n = 16384 k_H` nodes. -/
theorem thm_core_part_core_1_prep_hyps :
    ∃ H : Digraph ℕ, H.verts.Nonempty ∧ ∃ w ℓ : ℕ, 1 ≤ w ∧ 1 ≤ ℓ ∧
    ∃ (D : Digraph ℕ) (P : List ℕ) (A : Finset ℕ),
      (IsPath D P ∧ A ⊆ P.toFinset ∧ IsLinkedSet D A ∧ stage1NN (kH H) w ℓ ≤ A.card) ∧
    ∃ (α : SubcubicAssignment H) (x : ℕ × ℕ → Fin (stage1N (kH H))), Set.InjOn x (H3 H α).verts := by
  obtain ⟨D, P, A, h⟩ := exists_path_linked (stage1NN (kH arcH) 1 1)
  exact ⟨arcH, ⟨0, by decide⟩, 1, 1, le_rfl, le_rfl, D, P, A, h, arcα,
    xmap _ (by have := six_le_stage1N_arcH; omega), xmap_injOn six_le_stage1N_arcH⟩

/-! ### Parts 2 and 3 of the proof of `thm:core` -/

/-- The node system and pair linkages of the instances of parts 2-3: two nodes of size one, the pair
`(0,1)`, and the pair linkage `{[0, 1]}` of order `1`, anchored with respect to `{0, 1}`. -/
theorem pair_instance_2 :
    IsNodeSystem (blockD 2 1) (blockNS 2 1) ∧
      IsPairLinkages (blockD 2 1) (blockD 2 1).verts (blockNS 2 1) {(0, 1)} 1 (blockC 2 1) :=
  ⟨isNodeSystem_blockNS (by norm_num) le_rfl, isPairLinkages_blockC le_rfl (by decide)⟩

/-- Hypotheses of `thm_core.part_core_2.image_subgraph`, with `F = D'` itself. -/
theorem thm_core_part_core_2_image_subgraph_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (n g : ℕ) (N : NodeSystem ℕ n) (J : Finset (Fin n × Fin n))
      (C : Fin n × Fin n → Finset (List ℕ)), IsNodeSystem D N ∧ IsPairLinkages D A N J g C ∧
      ∃ F : Digraph (RVert ℕ), F.IsSubgraph (coreRouting D N J C) :=
  ⟨_, _, 2, 1, _, _, _, pair_instance_2.1, pair_instance_2.2, rD2, isSubgraph_refl _⟩

/-- Hypotheses of `thm_core.part_core_2.fact_a`, with `I₁ = {0}`, `I₂ = {1}` and the family
`𝓕 = {[0⁺, 1⁻]}`. -/
theorem thm_core_part_core_2_fact_a_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (n g : ℕ) (N : NodeSystem ℕ n) (J : Finset (Fin n × Fin n))
      (C : Fin n × Fin n → Finset (List ℕ)), IsNodeSystem D N ∧ IsPairLinkages D A N J g C ∧
    ∃ I₁ I₂ : Finset (Fin n), Disjoint I₁ I₂ ∧
    ∃ 𝓕 : Finset (List (RVert ℕ)),
      ∀ Q ∈ 𝓕, IsPath (coreRouting D N J C) Q ∧
        ∃ p ∈ J, p.1 ∈ I₁ ∧ p.2 ∈ I₂ ∧ IsXYPath (startCopies (C p)) (endCopies (C p)) Q := by
  refine ⟨_, _, 2, 1, _, _, _, pair_instance_2.1, pair_instance_2.2, {0}, {1}, by decide,
    {[RVert.plus 0, RVert.minus 1]}, fun Q hQ => ?_⟩
  rw [Finset.mem_singleton] at hQ
  subst hQ
  exact ⟨lift01_path, (0, 1), by decide, by decide, by decide, lift01_linkage.2 _ (by simp)⟩

/-- Hypotheses of `thm_core.part_core_1.n_ge_two`: `k ≥ 1`. -/
theorem thm_core_part_core_1_n_ge_two_hyps : ∃ k : ℕ, 1 ≤ k := ⟨1, le_rfl⟩

/-- Hypotheses of `thm_core.part_core_2.fact_a.inner_outside`: the node system and pair linkages of
`pair_instance_2`, the pair `(0,1)` and the `S⁺_{01}`-`S⁻_{01}`-path `[0⁺, 1⁻]` of `D'`. -/
theorem thm_core_part_core_2_fact_a_inner_outside_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (n g : ℕ) (N : NodeSystem ℕ n) (J : Finset (Fin n × Fin n))
      (C : Fin n × Fin n → Finset (List ℕ)), IsNodeSystem D N ∧ IsPairLinkages D A N J g C ∧
    ∃ p ∈ J, ∃ Q : List (RVert ℕ), IsPath (coreRouting D N J C) Q ∧
      IsXYPath (startCopies (C p)) (endCopies (C p)) Q :=
  ⟨_, _, 2, 1, _, _, _, pair_instance_2.1, pair_instance_2.2, (0, 1), by decide, _, lift01_path,
    lift01_linkage.2 _ (by simp)⟩

/-- The node system and pair linkages of the instance of `fact_a.copies`: two nodes of size one, the pairs
`(0,1)` and `(1,0)`, and the pair linkages `{[0, 1]}` and `{[1, 0]}` of order `1`. -/
theorem pair_instance_2b :
    IsNodeSystem (blockD 2 1) (blockNS 2 1) ∧
      IsPairLinkages (blockD 2 1) (blockD 2 1).verts (blockNS 2 1) {(0, 1), (1, 0)} 1 (blockC 2 1) :=
  ⟨isNodeSystem_blockNS (by norm_num) le_rfl, isPairLinkages_blockC le_rfl (by decide)⟩

/-- Hypotheses of `thm_core.part_core_2.fact_a.copies`, including the two distinct vertices with the same
image: with `𝒥 = {(0,1), (1,0)}` and the family `𝓕 = {[0⁺, 1⁻], [1⁺, 0⁻]}` of `D'`, the copies `1⁻` and
`1⁺` both lie in `V(𝓕)` and have the image `1`. -/
theorem thm_core_part_core_2_fact_a_copies_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (n g : ℕ) (N : NodeSystem ℕ n) (J : Finset (Fin n × Fin n))
      (C : Fin n × Fin n → Finset (List ℕ)), IsNodeSystem D N ∧ IsPairLinkages D A N J g C ∧
    ∃ 𝓕 : Finset (List (RVert ℕ)),
      (∀ Q ∈ 𝓕, IsPath (coreRouting D N J C) Q ∧
        ∃ p ∈ J, IsXYPath (startCopies (C p)) (endCopies (C p)) Q) ∧
      ∃ u ∈ linkVerts 𝓕, ∃ u' ∈ linkVerts 𝓕, u.base = u'.base ∧ u ≠ u' := by
  refine ⟨_, _, 2, 1, _, _, _, pair_instance_2b.1, pair_instance_2b.2,
    {[RVert.plus 0, RVert.minus 1], [RVert.plus 1, RVert.minus 0]}, fun Q hQ => ?_,
    RVert.minus 1, by decide, RVert.plus 1, by decide, rfl, by decide⟩
  rcases Finset.mem_insert.1 hQ with rfl | hQ
  · exact ⟨isPath_pair.2 (by decide), (0, 1), by decide, ⟨_, by decide, rfl⟩, ⟨_, by decide, rfl⟩⟩
  · rw [Finset.mem_singleton] at hQ
    subst hQ
    exact ⟨isPath_pair.2 (by decide), (1, 0), by decide, ⟨_, by decide, rfl⟩, ⟨_, by decide, rfl⟩⟩

/-- Hypotheses of `thm_core.part_core_2.fact_b.ends`: the instance `pair_instance_2`, the pair `(0,1)` and
its path `[0, 1]`. -/
theorem thm_core_part_core_2_fact_b_ends_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (n g : ℕ) (N : NodeSystem ℕ n) (J : Finset (Fin n × Fin n))
      (C : Fin n × Fin n → Finset (List ℕ)), IsNodeSystem D N ∧ IsPairLinkages D A N J g C ∧
    ∃ p ∈ J, ∃ R, R ∈ C p :=
  ⟨_, _, 2, 1, _, _, _, pair_instance_2.1, pair_instance_2.2, (0, 1), by decide, [0, 1], by decide⟩

/-- Hypotheses of `thm_core.part_core_2.fact_b`: a node system and pair linkages. -/
theorem thm_core_part_core_2_fact_b_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (n g : ℕ) (N : NodeSystem ℕ n) (J : Finset (Fin n × Fin n))
      (C : Fin n × Fin n → Finset (List ℕ)), IsNodeSystem D N ∧ IsPairLinkages D A N J g C :=
  ⟨_, _, 2, 1, _, _, _, pair_instance_2.1, pair_instance_2.2⟩

/-- Hypotheses of `thm_core.part_core_3.lift_linkage`: as for `fact_b`. -/
theorem thm_core_part_core_3_lift_linkage_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (n g : ℕ) (N : NodeSystem ℕ n) (J : Finset (Fin n × Fin n))
      (C : Fin n × Fin n → Finset (List ℕ)), IsNodeSystem D N ∧ IsPairLinkages D A N J g C :=
  thm_core_part_core_2_fact_b_hyps

/-- Hypotheses of `thm_core.part_core_3.ceil_bound`. -/
theorem thm_core_part_core_3_ceil_bound_hyps : ∃ n _d' q : ℕ, 1 ≤ n ∧ 1 ≤ q ∧ q ≤ n :=
  ⟨2, 1, 1, by norm_num, le_rfl, by norm_num⟩

/-- Hypotheses of `thm_core.part_core_3.geosystem`: two nodes with blocks of size `2`, `d' = 1`, pair
linkages of order `g = n d' = 2` for `𝒥 = {(0,1)}`. -/
theorem thm_core_part_core_3_geosystem_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (n d' : ℕ) (N : NodeSystem ℕ n) (J : Finset (Fin n × Fin n))
      (C : Fin n × Fin n → Finset (List ℕ)),
      IsNodeSystem D N ∧ IsPairLinkages D A N J (n * d') C ∧ 1 ≤ J.card ∧ J.card ≤ n :=
  ⟨blockD 2 2, _, 2, 1, blockNS 2 2, {(0, 1)}, blockC 2 2,
    isNodeSystem_blockNS (by norm_num) (by norm_num), isPairLinkages_blockC (by norm_num) (by decide),
    by decide, by decide⟩

/-- The common hypotheses of `thm_core.part_core_3.image` and `thm_core.part_core_5.avoid`: the
instance of `pair_instance_2` (with `A = {0, 1}`, a linked set), and `𝒢'_{01} = {[0⁺, 1⁻]}` (`d' = 1`). -/
theorem thm_core_part_core_3_image_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (n g : ℕ) (N : NodeSystem ℕ n) (J : Finset (Fin n × Fin n))
      (C : Fin n × Fin n → Finset (List ℕ)),
      A ⊆ D.verts ∧ IsLinkedSet D A ∧ IsNodeSystem D N ∧ IsPairLinkages D A N J g C ∧
    ∃ (d' : ℕ) (G' : Fin n × Fin n → Finset (List (RVert ℕ))),
      ∀ p ∈ J, IsXYLinkage (coreRouting D N J C) (startCopies (C p)) (endCopies (C p)) (G' p) ∧
        (G' p).card = d' := by
  refine ⟨_, _, 2, 1, _, _, _, subset_rfl, blockD_linked 2 1, pair_instance_2.1, pair_instance_2.2,
    1, fun _ => {[RVert.plus 0, RVert.minus 1]}, fun p hp => ?_⟩
  rw [Finset.mem_singleton] at hp
  subst hp
  exact ⟨lift01_linkage, rfl⟩

/-- Hypotheses of `thm_core.part_core_5.avoid`: as for `thm_core.part_core_3.image`. -/
theorem thm_core_part_core_5_avoid_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (n g : ℕ) (N : NodeSystem ℕ n) (J : Finset (Fin n × Fin n))
      (C : Fin n × Fin n → Finset (List ℕ)),
      A ⊆ D.verts ∧ IsLinkedSet D A ∧ IsNodeSystem D N ∧ IsPairLinkages D A N J g C ∧
    ∃ (d' : ℕ) (G' : Fin n × Fin n → Finset (List (RVert ℕ))),
      ∀ p ∈ J, IsXYLinkage (coreRouting D N J C) (startCopies (C p)) (endCopies (C p)) (G' p) ∧
        (G' p).card = d' :=
  thm_core_part_core_3_image_hyps

/-! ### Part 4 of the proof of `thm:core` -/

/-- Hypotheses of `thm_core.part_core_4.transfer`: four nodes of size one, `𝒥 = {(0,1), (2,3)}`, the
vertex length `ω = 1`, `d' = 0` (empty linkages `𝒢'_p`), and the dense pair `(0,1)`, `(2,3)` for
`θ = 1` (at least `θ d'^2 = 0` pairs meet). -/
theorem thm_core_part_core_4_transfer_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (n g : ℕ) (N : NodeSystem ℕ n) (J : Finset (Fin n × Fin n))
      (C : Fin n × Fin n → Finset (List ℕ)), IsNodeSystem D N ∧ IsPairLinkages D A N J g C ∧
    ∃ (ω : RVert ℕ → ℝ) (d' : ℕ) (G' : Fin n × Fin n → Finset (List (RVert ℕ))),
      IsVertexLength (coreRouting D N J C) ω ∧
      (∀ p ∈ J, IsXYLinkage (coreRouting D N J C) (startCopies (C p)) (endCopies (C p)) (G' p) ∧
        (G' p).card = d' ∧
        ∀ Q ∈ G' p, IsShortestST (coreRouting D N J C) ω (startCopies (C p)) (endCopies (C p)) Q) ∧
    ∃ (θ : ℝ) (p p' : Fin n × Fin n),
      IsDensePair J (fun q => mapPaths RVert.base (G' q)) θ d' p p' := by
  refine ⟨blockD 4 1, _, 4, 1, blockNS 4 1, {(0, 1), (2, 3)}, blockC 4 1,
    isNodeSystem_blockNS (by norm_num) le_rfl, isPairLinkages_blockC le_rfl (by decide),
    fun _ => 1, 0, fun _ => ∅, fun _ _ => one_pos, fun p _ => ⟨isXYLinkage_empty, rfl, by simp⟩,
    1, (0, 1), (2, 3), by decide, by decide, by decide, by simp⟩

/-- Hypotheses of `thm_core.part_core_4.return_lemma`: `w = ℓ = 1`; the path of well-linked sets of
width `4` with clusters `S_1, …, S_4` (complete bipartite clusters from `A(S_i)` to `B(S_i)`, joined by
single arcs) inside the complete digraph on its vertices; `A` = all vertices (a linked set); and the
linkage `𝓨` of the trivial paths on `A(S_1) ∪ B(S_4)` (anchored, with (D1)). -/
theorem thm_core_part_core_4_return_lemma_hyps :
    ∃ (D : Digraph WV) (A : Finset WV), A ⊆ D.verts ∧ IsLinkedSet D A ∧
    ∃ w ℓ : ℕ, 1 ≤ w ∧ 1 ≤ ℓ ∧
    ∃ (q : WLData WV) (𝒴 : Finset (List WV)),
      IsWLPath D q (4 * w) 1 (ℓ + 3) ∧ IsAnchored D A 𝒴 ∧ EnteredD1 q (4 * w) 1 (ℓ + 3) 𝒴 := by
  have hwl : IsWLPath wlK (wlData 4) 4 1 4 :=
    isWLPath_restrict (isWLPath_mono (isSubgraph_kD _) (isWLPath_wlPathD (by norm_num) 4))
      (by norm_num) (by norm_num)
  have hY : IsLinkage wlK wlY := (Paper.Checks.LibCopy.isXYLinkage_trivial wlY_sub).1
  refine ⟨wlK, wlK.verts, subset_rfl, kD_isLinkedSet subset_rfl, 1, 1, le_rfl, le_rfl, wlData 4, wlY,
    hwl, kD_isAnchored hY, ?_, ?_⟩
  · exact enteredD1_trivial (card_wlA 4 1) (fun v hv => Finset.mem_union_left _ hv)
  · exact enteredD1_trivial (card_wlB 4 4) (fun v hv => Finset.mem_union_right _ hv)

/-! ### Part 5 of the proof of `thm:core` -/

/-- Hypotheses of `thm_core.part_core_5.sparse`: `H = arcH`, `w = ℓ = 1`, the injection
`(v, i) ↦ 3v + i` into the `n = 16384 k_H` nodes, and the block routes `𝒢_p` (blocks of size `d'`),
which have no dense pair since block linkages on four distinct nodes do not meet. -/
theorem thm_core_part_core_5_sparse_hyps :
    ∃ H : Digraph ℕ, H.verts.Nonempty ∧ ∃ (α : SubcubicAssignment H) (w ℓ : ℕ), 1 ≤ w ∧ 1 ≤ ℓ ∧
    ∃ x : ℕ × ℕ → Fin (stage1N (kH H)), Set.InjOn x (H3 H α).verts ∧
    ∃ G : Fin (stage1N (kH H)) × Fin (stage1N (kH H)) → Finset (List ℕ),
      ¬ ∃ p p', IsDensePair (coreJ H α x) G (stage1Theta (kH H)) (stage1DPrime (kH H) w ℓ) p p' := by
  refine ⟨arcH, ⟨0, by decide⟩, arcα, 1, 1, le_rfl, le_rfl,
    xmap _ (by have := six_le_stage1N_arcH; omega), xmap_injOn six_le_stage1N_arcH,
    blockC _ (stage1DPrime (kH arcH) 1 1), ?_⟩
  rintro ⟨p, p', -, -, hnd, hθ⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨-, h1, h2⟩, ⟨h3, h4⟩, -⟩ := hnd
  rw [meetPairs_blockC_eq_empty_of_ne h1 h2 h3 h4] at hθ
  have hd : (1 : ℝ) ≤ stage1DPrime (kH arcH) 1 1 := by
    exact_mod_cast one_le_stage1DPrime (k := kH arcH) (ℓ := 1) le_rfl
  have hθ0 := stage1Theta_pos (k := kH arcH) (by rw [kH_arcH]; norm_num)
  simp only [Finset.card_empty, Nat.cast_zero] at hθ
  have : 0 < stage1Theta (kH arcH) * (stage1DPrime (kH arcH) 1 1 : ℝ) ^ 2 :=
    mul_pos hθ0 (by positivity)
  linarith

/-- Hypotheses of `thm_core.part_core_5.weight`: `H = arcH`, `w = ℓ = 1`, the block node system on
`n = 16384 k_H` nodes with blocks of size `d'` in the complete digraph on `{0, …, n d' - 1}`, the
injection `(v, i) ↦ 3v + i`, and the routes `𝓡_{pq} = 𝒢_{x_p x_q}` = the `d'` arcs from the block of
`x_p` to the block of `x_q` (routes of non-incident arcs do not meet). -/
theorem thm_core_part_core_5_weight_hyps :
    ∃ H : Digraph ℕ, H.verts.Nonempty ∧ ∃ (α : SubcubicAssignment H) (w ℓ : ℕ), 1 ≤ w ∧ 1 ≤ ℓ ∧
    ∃ (D : Digraph ℕ) (N : NodeSystem ℕ (stage1N (kH H))), IsNodeSystem D N ∧
    ∃ x : ℕ × ℕ → Fin (stage1N (kH H)), Set.InjOn x (H3 H α).verts ∧
    ∃ G : Fin (stage1N (kH H)) × Fin (stage1N (kH H)) → Finset (List ℕ),
      IsEmbedRoutes D N (H3 H α).arcs x (fun a => G (x a.1, x a.2)) (stage1DPrime (kH H) w ℓ) ∧
      (∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b →
        ((meetPairs (G (x a.1, x a.2)) (G (x b.1, x b.2))).card : ℝ) <
          stage1Theta (kH H) * (stage1DPrime (kH H) w ℓ : ℝ) ^ 2 ∧
        stage1Theta (kH H) * (stage1DPrime (kH H) w ℓ : ℝ) ^ 2 ≤
          (stage1DPrime (kH H) w ℓ : ℝ) ^ 2 / (128 * (kH H : ℝ))) := by
  have h6 := six_le_stage1N_arcH
  have hx := xmap_injOn h6
  have hd : 1 ≤ stage1DPrime (kH arcH) 1 1 := one_le_stage1DPrime le_rfl
  have hk : 1 ≤ kH arcH := by rw [kH_arcH]; norm_num
  refine ⟨arcH, ⟨0, by decide⟩, arcα, 1, 1, le_rfl, le_rfl,
    blockD _ (stage1DPrime (kH arcH) 1 1), blockNS _ (stage1DPrime (kH arcH) 1 1),
    isNodeSystem_blockNS (by omega) hd, xmap _ (by omega), hx,
    blockC _ (stage1DPrime (kH arcH) 1 1), isEmbedRoutes_blockC hx, ?_⟩
  intro a ha b hb hab
  rw [meetPairs_blockC_eq_empty hx ha hb hab]
  have hd' : (1 : ℝ) ≤ stage1DPrime (kH arcH) 1 1 := by exact_mod_cast hd
  refine ⟨?_, stage1Theta_mul_le hk _⟩
  simp only [Finset.card_empty, Nat.cast_zero]
  have := stage1Theta_pos hk
  positivity

/-! ### The proofs of `thm:main` and `thm:stage1` -/

/-- Hypotheses of `thm_main.linked`: `k = w = ℓ = 1` and a digraph with `dtw ≥ t_P(1, 1, 1)`. -/
theorem thm_main_linked_hyps :
    ∃ k w ℓ : ℕ, 1 ≤ k ∧ 1 ≤ w ∧ 1 ≤ ℓ ∧ ∃ n : ℕ, tP k w ℓ ≤ dtw (completeD n) := by
  obtain ⟨n, hn⟩ := exists_dtw_ge (tP 1 1 1)
  exact ⟨1, 1, 1, le_rfl, le_rfl, le_rfl, n, hn⟩

/-- Hypotheses of `eq_stage1_bound` (and of `thm_main.poly`, which has none). -/
theorem eq_stage1_bound_hyps : ∃ k w ℓ : ℕ, 1 ≤ k ∧ 1 ≤ w ∧ 1 ≤ ℓ :=
  ⟨1, 1, 1, le_rfl, le_rfl, le_rfl⟩

/-- Hypotheses of `thm_stage1.tP_wd` and `thm_stage1.kH_count`. -/
theorem thm_stage1_tP_wd_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 1 ≤ ℓ ∧ Nonempty (ℕ → Equiv.Perm (Fin w)) :=
  ⟨1, 1, le_rfl, le_rfl, ⟨fun _ => 1⟩⟩

/-- Hypotheses of `thm_stage1.kH_count`. -/
theorem thm_stage1_kH_count_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 1 ≤ ℓ ∧ Nonempty (ℕ → Equiv.Perm (Fin w)) :=
  thm_stage1_tP_wd_hyps

/-- Hypotheses of `thm_stage1.good_path`: `w = ℓ = 1` and a digraph with `dtw ≥ t_P(1, 1)`. -/
theorem thm_stage1_good_path_hyps :
    ∃ w ℓ : ℕ, 1 ≤ w ∧ 1 ≤ ℓ ∧ ∃ n : ℕ, tPwl w ℓ ≤ dtw (completeD n) :=
  thm_stage1_hyps

/-- Hypotheses of `thm_stage1.gamma0_a`, `thm_stage1.dprime_g` and `thm_stage1.m_r`:
`k = k_{H(1,1)} = 8`, `w = ℓ = 1` (`w (ℓ+4) = 5 ≤ k`). -/
theorem thm_stage1_gamma0_a_hyps : ∃ k w ℓ : ℕ, 1 ≤ k ∧ 1 ≤ w ∧ 1 ≤ ℓ ∧ w * (ℓ + 4) ≤ k :=
  ⟨kH (Hwl 1 1 (fun _ => 1)), 1, 1, by decide, le_rfl, le_rfl, by decide⟩

/-- Hypotheses of `thm_stage1.dprime_g`: as for `thm_stage1.gamma0_a`. -/
theorem thm_stage1_dprime_g_hyps : ∃ k w ℓ : ℕ, 1 ≤ k ∧ 1 ≤ w ∧ 1 ≤ ℓ ∧ w * (ℓ + 4) ≤ k :=
  thm_stage1_gamma0_a_hyps

/-- Hypotheses of `thm_stage1.m_r`: as for `thm_stage1.gamma0_a`. -/
theorem thm_stage1_m_r_hyps : ∃ k w ℓ : ℕ, 1 ≤ k ∧ 1 ≤ w ∧ 1 ≤ ℓ ∧ w * (ℓ + 4) ≤ k :=
  thm_stage1_gamma0_a_hyps

/-- Hypotheses of `thm_stage1.N_bound`: `k = k_{H(1,1)} = 8`, `w = ℓ = 1` (`5 ≤ k ≤ 8 w² ℓ = 8`), the
value of `k_H` at which the proof of `thm:stage1` applies the step. -/
theorem thm_stage1_N_bound_hyps :
    ∃ k w ℓ : ℕ, 1 ≤ k ∧ 1 ≤ w ∧ 1 ≤ ℓ ∧ w * (ℓ + 4) ≤ k ∧ k ≤ 8 * w ^ 2 * ℓ :=
  ⟨kH (Hwl 1 1 (fun _ => 1)), 1, 1, by decide, le_rfl, le_rfl, by decide, by decide⟩

/-- Hypotheses of `thm_stage1.final`. -/
theorem thm_stage1_final_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 1 ≤ ℓ := ⟨1, 1, le_rfl, le_rfl⟩

end Paper.Checks
