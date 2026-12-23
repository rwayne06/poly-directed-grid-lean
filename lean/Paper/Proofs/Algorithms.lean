import Paper.Statements.Algorithms
import Paper.Statements.Main
import Paper.Statements.PrelimDigraphs
import Paper.Statements.PrelimTextbook
import Paper.Statements.PrelimGrid
import Paper.Cited.Main
import Paper.Lib.Algorithms
import Paper.Lib.Main
import Paper.Lib.CloseGridStair

/-!
# Proofs of the claims of Section 15 (`sec:algorithms`)

Each theorem `Paper.Proofs.X` proves `Paper.Statements.X` from the claims that the paper's proof of
`X` uses (its hypotheses). Running times are not formalized (PROMPT section 7): the claims about the
arithmetic of the exponents and the counts of steps are proved as stated.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib Paper.Lib.Algorithms Polynomial

/-- Lines 10220-10221: the exponents of (4.6), (4.7) and (4.4) of [Johnson2001]. -/
theorem prop_jrst_linkage.step_jrst_bound : Paper.Statements.prop_jrst_linkage.step_jrst_bound := by
  intro k w'; constructor <;> omega

/-- Line 10224: `w' = 3w + 5` gives the exponent `4k + 12w + 23`. -/
theorem prop_jrst_linkage.step_exponent : Paper.Statements.prop_jrst_linkage.step_exponent := by
  intro k w; constructor <;> omega

/-- Line 10258: the exponent with the decomposition of the width test used directly. The remark invokes the
end of the section ("this decomposition is itself produced by the width test, so we could also run the
algorithm of [Johnson2001, (4.8)] on it directly (see the end of this section)"), that is, the required
property of the decompositions built by the width test (`par_jrst_correctness.width_test_property`). It
is kept as a hypothesis (policy for explicitly invoked claims) and is not used: the statement formalizes
only the arithmetic of the exponents, and the property concerns the correctness and the running time of
the algorithm of [Johnson2001] as written, which the output-only model does not formalize; moreover
`width_test_property` is stated for the construction `WidthTestBuilds`, which no statement relates to the
model `IsWidthTestOutcome` of the width test (see `Paper.Defs.IsWidthTestOutcome`). -/
theorem thm_long_cycle_algorithm.step_remark_direct
    (_hwtp : Paper.Statements.par_jrst_correctness.width_test_property) :
    Paper.Statements.thm_long_cycle_algorithm.step_remark_direct := by
  intro k b; constructor <;> omega

/-- Line 10268: `4k + 12(3b+1) + 23 = 4k + 36b + 35`. -/
theorem thm_long_cycle_algorithm.step_cost_per_family :
    Paper.Statements.thm_long_cycle_algorithm.step_cost_per_family := by
  intro k b; omega

/-- Lines 10385-10386: the exponents for width `w` and `3w + 4`, linear in `k + w`. -/
theorem par_jrst_correctness.exponent : Paper.Statements.par_jrst_correctness.exponent := by
  intro k w; refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Line 10277: `n^2 · n^{c₂ m} + n^2 ≤ 2 n^{(c₂+1) m}` for `m = kℓ + b ≥ 2`. -/
theorem thm_long_cycle_algorithm.step_total : Paper.Statements.thm_long_cycle_algorithm.step_total := by
  intro n c₂ m hn hc hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : n ^ (2 : ℝ) * n ^ (c₂ * m) ≤ n ^ ((c₂ + 1) * m) := by
    rw [← Real.rpow_add (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hn
    nlinarith
  have h2 : n ^ (2 : ℝ) ≤ n ^ ((c₂ + 1) * m) := by
    apply Real.rpow_le_rpow_of_exponent_le hn
    nlinarith
  linarith

/-- Line 10269: the exponent of the decision algorithm (here `c₂ = c₁ + 74`). -/
theorem thm_long_cycle_algorithm.step_decision_time :
    Paper.Statements.thm_long_cycle_algorithm.step_decision_time := by
  refine ⟨?_, ?_⟩
  · intro n c₀ c₁ k ℓ b hn hc₁ hc₀
    have hpos : (0 : ℝ) < n := by linarith
    set a : ℝ := ((k * ℓ : ℕ) : ℝ)
    set q : ℝ := ((4 * k + 36 * b + 35 : ℕ) : ℝ)
    have hq : 0 ≤ q := Nat.cast_nonneg _
    have e1 : n ^ a * n ^ c₁ ≤ n ^ (a + c₁ + q) := by
      rw [← Real.rpow_add hpos]; exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    have e2 : n ^ a * n ^ q ≤ n ^ (a + c₁ + q) := by
      rw [← Real.rpow_add hpos]; exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    have e3 : n ^ a * n ^ c₀ ≤ n ^ (a + c₁ + q) := by
      rw [← Real.rpow_add hpos]; exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    nlinarith
  · intro c₁ hc₁
    refine ⟨c₁ + 74, fun k ℓ b hk hℓ hb => ?_⟩
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hℓ' : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hb' hc₁, mul_le_mul hk' hℓ' (by norm_num) (by linarith)]

/-- Line 10276: at most `n(n-1)` arcs, so at most `n^2` calls. -/
theorem thm_long_cycle_algorithm.step_calls : Paper.Statements.thm_long_cycle_algorithm.step_calls := by
  intro V _ D hn
  have hsub : D.arcs ⊆ D.verts.offDiag := by
    intro e he
    rw [Finset.mem_offDiag]
    exact ⟨(D.arcs_sub e he).1, (D.arcs_sub e he).2, D.loopless e he⟩
  have h := Finset.card_le_card hsub
  rw [Finset.offDiag_card] at h
  generalize D.verts.card = n at h hn ⊢
  generalize D.arcs.card = a at h ⊢
  have h2 : n ≤ n * n := Nat.le_mul_of_pos_left n (by omega)
  rw [sq]
  omega

/-- Line 10222: `D` contains `x_1`. -/
theorem prop_jrst_linkage.step_nonempty : Paper.Statements.prop_jrst_linkage.step_nonempty := by
  intro V _ k w D x hk hx
  exact ⟨⟨x ⟨0, hk⟩, hx _⟩, by omega⟩

/-- Line 10223: the width test with `q = w + 2` produces a decomposition of width `≤ 3w + 4`. -/
theorem prop_jrst_linkage.step_width : Paper.Statements.prop_jrst_linkage.step_width := by
  intro V _ rh dc hrh D w hD hno
  have h := hrh D (w + 2) hD (by omega)
  have hnr : ¬ rh D (w + 2) := fun hr => hno (h.1 hr)
  obtain ⟨hdec, hwid⟩ := h.2 hnr
  refine ⟨hnr, hdec, ?_⟩
  push_cast at hwid; linarith

/-- Line 10256: the width test with `q = b + 1` produces a decomposition of width `≤ 3b + 1`. -/
theorem thm_long_cycle_algorithm.step_decomp_width :
    Paper.Statements.thm_long_cycle_algorithm.step_decomp_width := by
  intro V _ rh dc hrh D b hD hnr
  obtain ⟨hdec, hwid⟩ := (hrh D (b + 1) hD (by omega)).2 hnr
  refine ⟨hdec, ?_⟩
  push_cast at hwid; linarith

/-- Lines 10197-10198: a haven of [CLMS22, Definition 2.9] whose values are non-empty is a haven, and
conversely: `|Z| ≤ k - 1` is `|Z| < k`, and a non-empty set is a strong component in the sense of CLMS22
(strongly connected by walks, maximal) exactly when it is one in the sense of Section 3.1 (non-empty,
strongly connected by paths, maximal). Tacit use of `sec_prelim_digraphs.reach_iff_walk` (walks and paths
give the same reachability). -/
theorem sec_algorithms.clms_havens (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk) :
    Paper.Statements.sec_algorithms.clms_havens := by
  intro V _ D k β
  have hsc : ∀ F : Digraph V, F.verts.Nonempty →
      (CLMS22.IsStronglyConnected F ↔ IsStronglyConnected F) := by
    intro F hF
    constructor
    · intro h
      exact ⟨hF, fun u hu v hv => (hrw V F u v).2 (h u hu v hv)⟩
    · intro h u hu v hv
      exact (hrw V F u v).1 (h.2 u hu v hv)
  have hcomp : ∀ (G : Digraph V) (S : Finset V), S.Nonempty →
      (CLMS22.IsStrongComponent G S ↔ IsStrongComponent G S) := by
    intro G S hS
    have hne : ∀ Y, S ⊆ Y → Y ⊆ G.verts → S ⊆ G.verts → (G.induce Y).verts.Nonempty := by
      intro Y hSY _ hSG
      obtain ⟨x, hx⟩ := hS
      exact ⟨x, by rw [Digraph.induce_verts, Finset.mem_inter]; exact ⟨hSG hx, hSY hx⟩⟩
    constructor
    · rintro ⟨hSG, hsS, hmax⟩
      refine ⟨hSG, (hsc _ (hne S subset_rfl hSG hSG)).1 hsS, fun Y hY hYG hYsc => ?_⟩
      exact hmax Y hY hYG ((hsc _ (hne Y hY.1 hYG hSG)).2 hYsc)
    · rintro ⟨hSG, hsS, hmax⟩
      refine ⟨hSG, (hsc _ (hne S subset_rfl hSG hSG)).2 hsS, fun Y hY hYG hYsc => ?_⟩
      exact hmax Y hY hYG ((hsc _ (hne Y hY.1 hYG hSG)).1 hYsc)
  have hlt : ∀ Z : Finset V, (Z.card : ℤ) ≤ (k : ℤ) - 1 ↔ Z.card < k := fun Z => by omega
  constructor
  · rintro ⟨⟨h1, h2⟩, hne⟩
    refine ⟨fun Z hZ hZk => ?_, fun Z Z' hZ hZ' hZk => h2 Z Z' hZ hZ' ((hlt Z).2 hZk)⟩
    exact (hcomp _ _ (hne Z hZ ((hlt Z).2 hZk))).1 (h1 Z hZ ((hlt Z).2 hZk))
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun Z hZ hZk => ?_, fun Z Z' hZ hZ' hZk => h2 Z Z' hZ hZ' ((hlt Z).1 hZk)⟩,
      fun Z hZ hZk => IsStrongComponent.nonempty (h1 Z hZ ((hlt Z).1 hZk))⟩
    have hc := h1 Z hZ ((hlt Z).1 hZk)
    exact (hcomp _ _ (IsStrongComponent.nonempty hc)).2 hc

/-- `prop:clms-width-test` from [CLMS22, Theorem 2.19] (output only), with the translation of line 10197:
the havens of [CLMS22, Definition 2.9] (with non-empty strong components) are the havens of Section 15
(`sec_algorithms.clms_havens`), the arboreal decompositions of [CLMS22] are those of `def:dtw`
(`rem_clms.arboreal_iff`), and their width in the sense of [CLMS22] is `decompWidth`
(`rem_clms.width_eq`; both are the least integer with the defining property). -/
theorem prop_clms_width_test (h : Paper.Cited.CLMS22_thm_2_19)
    (hhav : Paper.Statements.sec_algorithms.clms_havens)
    (harb : Paper.Statements.rem_clms.arboreal_iff) (hwid : Paper.Statements.rem_clms.width_eq) :
    Paper.Statements.prop_clms_width_test := by
  intro V _ D hD q _
  rcases h V D hD q with ⟨β, hβ, hne⟩ | ⟨R, X, W, hRXW, k₀, hk₀, hle⟩
  · exact Or.inl ⟨β, (hhav V D q β).1 ⟨hβ, hne⟩⟩
  · have hd : IsArborealDecomp D R X W := (harb V D R X W).1 hRXW
    have hw := hwid V D R X W hd
    refine Or.inr ⟨R, X, W, hd, ?_⟩
    have : decompWidth R X W ≤ k₀ := hw.2 k₀ hk₀.1
    linarith

/-- `prop:haven-dtw` from [Johnson2001, (3.1)]. For a digraph with a vertex, `sec_main_patterns.decomp_compat` (part 2) gives a decomposition in the sense of [Johnson2001] of width at most `dtw(D)`, to which (3.1) applies; a digraph without vertices has no haven of order `q ≥ 1` (strong components are non-empty), so `q = 0` and `dtw(D) = -1 = q - 1`. -/
theorem prop_haven_dtw (hJ : Paper.Cited.Johnson2001_3_1)
    (hcompat : Paper.Statements.sec_main_patterns.decomp_compat) :
    Paper.Statements.prop_haven_dtw := by
  intro q V _ D ⟨β, hβ⟩
  by_cases hD : D.verts.Nonempty
  · obtain ⟨Y, Θ, Ω, hJd, hw⟩ := hcompat.2.1 V D hD
    exact le_trans (hJ V D q ⟨β, hβ⟩ Y Θ Ω hJd) hw
  · have hD' : D.verts = ∅ := Finset.not_nonempty_iff_eq_empty.1 hD
    have hdtw : dtw D = -1 := by unfold dtw; simp [hD']
    rw [hdtw]
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; norm_num
    · exfalso
      have hc := hβ.1 ∅ (Finset.empty_subset _) (by simpa using hq)
      have hne := hc.2.1.1
      rw [Digraph.induce_verts, Digraph.deleteVerts_verts, hD'] at hne
      simp at hne

/-- Line 10223: `dtw(D) ≤ w`, so `D` has no haven of order `w + 2` by `prop:haven-dtw`. The inequality
`dtw(D) ≤ w` for a digraph with an arboreal decomposition of width at most `w` is the minimality in
`def:dtw` (tacit use of `def_dtw.wd`). -/
theorem prop_jrst_linkage.step_no_haven (hhd : Paper.Statements.prop_haven_dtw)
    (hdtwd : Paper.Statements.def_dtw.wd) :
    Paper.Statements.prop_jrst_linkage.step_no_haven := by
  intro V _ D Y Θ Ω w hdec hw
  have hdtw : dtw D ≤ (w : ℤ) := le_trans (dtw_le_width hdtwd hdec) hw
  refine ⟨hdtw, fun hh => ?_⟩
  have := hhd (w + 2) V D hh
  push_cast at this
  linarith

/-- Lines 10203-10204: by `prop:haven-dtw` and `thm:grid-main` (in the form `sec_main.grid_main_p`). -/
theorem sec_algorithms.haven_gives_grid (hhd : Paper.Statements.prop_haven_dtw)
    (hgrid : Paper.Statements.sec_main.grid_main_p) : Paper.Statements.sec_algorithms.haven_gives_grid := by
  intro r hr V _ D hh
  apply hgrid r hr V D
  have := hhd (pk r + 1) V D hh
  push_cast at this
  linarith

/-- Lines 10245-10246: `r ≥ 2` and `p(r) > 0` by `lem:pk-degree`. -/
theorem thm_long_cycle_algorithm.step_b_pos (hpk : Paper.Statements.lem_pk_degree) :
    Paper.Statements.thm_long_cycle_algorithm.step_b_pos := by
  intro k ℓ _ _
  have hr : 2 ≤ longCycleR k ℓ := le_max_left _ _
  exact ⟨hr, (hpk.2.2.2 _ hr).2.2⟩

/-- Line 10250: a path with `ℓ ≥ 2` vertices has distinct ends. -/
theorem thm_long_cycle_algorithm.step_ends_distinct :
    Paper.Statements.thm_long_cycle_algorithm.step_ends_distinct := by
  intro V _ D ℓ P s t hℓ hP hlen hs ht hst
  subst hst
  obtain ⟨a, B, c, rfl⟩ := exists_cons_append_singleton (Q := P) (by omega)
  have ha : a = s := by simpa [StartsAt] using hs
  have hc' : EndsAt (a :: (B ++ [c])) c := EndsAt.append (W₂ := [c]) rfl (a :: B)
  have hc : c = s := EndsAt.unique hc' ht
  subst ha; subst hc
  have := hP.2
  simp [List.nodup_cons] at this

/-- Lines 10271-10272: containing the cycles is preserved by adding arcs. -/
theorem thm_long_cycle_algorithm.step_monotone :
    Paper.Statements.thm_long_cycle_algorithm.step_monotone := by
  intro V _ k ℓ
  have mono : ∀ F F' : Digraph V, F.IsSubgraph F' → HasLongCyclePacking F k ℓ →
      HasLongCyclePacking F' k ℓ := by
    rintro F F' hFF' ⟨C, ⟨hcyc, hdisj⟩, hcard, hlen⟩
    exact ⟨C, ⟨fun c hc => IsCycle.mono hFF' (hcyc c hc), hdisj⟩, hcard, hlen⟩
  refine ⟨mono, fun F F' e hF'F hno h => hno (mono _ _ ?_ h)⟩
  exact ⟨hF'F.1, Finset.erase_subset_erase e hF'F.2⟩

/-- Line 10251: the ends of the paths `P_i` are not inner vertices of any `P_j` (the paths are disjoint and have no repeated vertex). -/
theorem thm_long_cycle_algorithm.step_Dprime_verts :
    Paper.Statements.thm_long_cycle_algorithm.step_Dprime_verts := by
  intro V _ D k ℓ P s t hℓ hP hst i
  have hnot : ∀ x ∈ P i, (StartsAt (P i) x ∨ EndsAt (P i) x) →
      x ∈ (familyResidual D P).verts := by
    intro x hx hend
    rw [familyResidual, Digraph.deleteVerts_verts, Finset.mem_sdiff]
    refine ⟨IsPath.mem_verts (hP.1 i).1 hx, fun hin => ?_⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hin
    by_cases hij : i = j
    · subst hij
      obtain ⟨-, h1, h2⟩ := (mem_innerVerts_iff (hP.1 i).1.2).1 hj
      rcases hend with h | h
      · exact h1 h
      · exact h2 h
    · exact Finset.disjoint_left.1 (hP.2 i j hij) (List.mem_toFinset.2 hx)
        (innerVerts_subset _ hj)
  exact ⟨hnot _ (StartsAt.mem (hst i).1) (Or.inl (hst i).1),
    hnot _ (EndsAt.mem (hst i).2) (Or.inr (hst i).2)⟩

/-- Lines 10259-10262: the cycles `P_i ∪ Q_i` (the list of `P_i` followed by the inner vertices of `Q_i`). Uses `step_ends_distinct` (`t_i ≠ s_i`, so `Q_i` has an inner part followed by `s_i`). Tacit use of `sec_prelim_digraphs.concat_wd`: `P_i · Q_i` is a closed walk of `D`. -/
theorem thm_long_cycle_algorithm.step_yes_correct
    (hends : Paper.Statements.thm_long_cycle_algorithm.step_ends_distinct) (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.thm_long_cycle_algorithm.step_yes_correct := by
  intro V _ D k ℓ P s t hk hℓ hP hst ⟨Q, hQ, hQd⟩
  have hD'sub : (familyResidual D P).IsSubgraph D := deleteVerts_isSubgraph _ _
  have hdist : ∀ i, t i ≠ s i := fun i h =>
    hends V D ℓ (P i) (s i) (t i) hℓ (hP.1 i).1 (hP.1 i).2 (hst i).1 (hst i).2 h.symm
  have hQform : ∀ i, Q i = t i :: ((Q i).tail.dropLast ++ [s i]) := fun i =>
    eq_cons_tail_dropLast (hQ i).2.1 (hQ i).2.2 (hdist i)
  set B : Fin k → List V := fun i => (Q i).tail.dropLast with hBdef
  have hBQ : ∀ i, ∀ x ∈ B i, x ∈ Q i := by
    intro i x hx; exact List.mem_of_mem_tail (List.dropLast_subset _ hx)
  have hQnd : ∀ i, (t i :: (B i ++ [s i])).Nodup := fun i => by
    have := (hQ i).1.2; rwa [hQform i] at this
  have hBnd : ∀ i, (B i).Nodup := fun i => by
    have := hQnd i; rw [List.nodup_cons, List.nodup_append] at this; exact this.2.1
  have hBends : ∀ i, ∀ x ∈ B i, x ≠ s i ∧ x ≠ t i := by
    intro i x hx
    have h := hQnd i
    rw [List.nodup_cons, List.nodup_append] at h
    refine ⟨fun hxs => h.2.2.2 x hx (s i) (List.mem_singleton_self _) hxs, fun hxt => h.1 ?_⟩
    rw [← hxt]; exact List.mem_append_left _ hx
  have hsQ : ∀ i, s i ∈ Q i := fun i => EndsAt.mem (hQ i).2.2
  have htQ : ∀ i, t i ∈ Q i := fun i => StartsAt.mem (hQ i).2.1
  have hBD' : ∀ i, ∀ x ∈ B i, ∀ j, x ∉ innerVerts (P j) := by
    intro i x hx j hj
    have hv := IsPath.mem_verts (hQ i).1 (hBQ i x hx)
    rw [familyResidual, Digraph.deleteVerts_verts, Finset.mem_sdiff] at hv
    exact hv.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hj⟩)
  have key : ∀ i j, ∀ x ∈ B j, x ∈ P i → False := by
    intro i j x hxB hxP
    have hni := hBD' j x hxB i
    have hend : x = s i ∨ x = t i := by
      by_contra hc
      rw [not_or] at hc
      apply hni
      rw [mem_innerVerts_iff (hP.1 i).1.2]
      exact ⟨hxP, fun h => hc.1 (StartsAt.unique h (hst i).1),
        fun h => hc.2 (EndsAt.unique h (hst i).2)⟩
    have hxQi : x ∈ Q i := by rcases hend with rfl | rfl; exacts [hsQ i, htQ i]
    by_cases hij : i = j
    · subst hij
      rcases hend with rfl | rfl
      · exact (hBends i _ hxB).1 rfl
      · exact (hBends i _ hxB).2 rfl
    · exact Finset.disjoint_left.1 (hQd i j hij) (List.mem_toFinset.2 hxQi)
        (List.mem_toFinset.2 (hBQ j x hxB))
  set c : Fin k → List V := fun i => P i ++ B i with hcdef
  have hcyc : ∀ i, IsCycle D (c i) := by
    intro i
    have hW : IsWalk D (c i ++ [s i]) := by
      have h := IsWalk.concat hcw (hP.1 i).1.1 (IsWalk.mono hD'sub (hQ i).1.1) (hst i).2 (hQ i).2.1
      rw [concat_eq, hQform i] at h
      simpa [hcdef, List.append_assoc] using h
    refine isCycle_of_closed hW (StartsAt.append (hst i).1 _) ?_ ?_
    · exact List.nodup_append.2 ⟨(hP.1 i).1.2, hBnd i,
        fun a ha b hb hab => key i i b hb (hab ▸ ha)⟩
    · have := (hP.1 i).2
      simp only [hcdef, List.length_append]; omega
  have hdisj : ∀ i j, i ≠ j → Disjoint (c i).toFinset (c j).toFinset := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [hcdef, List.mem_toFinset, List.mem_append] at hxi hxj
    rcases hxi with hPi | hBi <;> rcases hxj with hPj | hBj
    · exact Finset.disjoint_left.1 (hP.2 i j hij) (List.mem_toFinset.2 hPi) (List.mem_toFinset.2 hPj)
    · exact key i j x hBj hPi
    · exact key j i x hBi hPj
    · exact Finset.disjoint_left.1 (hQd i j hij) (List.mem_toFinset.2 (hBQ i x hBi))
        (List.mem_toFinset.2 (hBQ j x hBj))
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    have hd := hdisj i j hne
    rw [hij, Finset.disjoint_self_iff_empty, List.toFinset_eq_empty_iff] at hd
    have : (c j) ≠ [] := by
      simp only [hcdef, ne_eq, List.append_eq_nil_iff, not_and]
      intro h; exact absurd h (hP.1 j).1.1.1
    exact this hd
  refine ⟨Finset.univ.image c, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hcyc i
  · intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact hdisj i j (fun h => hxy (h ▸ rfl))
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have := (hP.1 i).2
    simp only [hcdef, List.length_append]; omega

/-- Lines 10263-10266: the first `ℓ` vertices of each cycle form `P_i`, and the rest of the cycle, from `t_i` back to `s_i`, is `Q_i`.
Tacit uses: `sec_prelim_digraphs.cycle_segment` ("the first `ℓ` vertices of the cycle form a path", line
10265: for a cycle `Z = v_1 … v_n` listed from the chosen vertex, they form the segment `Z[v_1, v_ℓ]`, a path
of `Z` from `s_i = v_1` to `t_i = v_ℓ`; "the remaining segments of the cycles are paths `Q_i`", line 10266:
`Z[v_ℓ, v_1]` is a path of `Z` from `t_i` to `s_i`; Lib `cseg_isPath`, `cseg_startsAt`, `cseg_endsAt`) and
`sec_prelim_digraphs.cycle_subgraph` (the cycle is a subgraph of `D`, so these segments are paths of `D`). -/
theorem thm_long_cycle_algorithm.step_no_correct
    (hseg : Paper.Statements.sec_prelim_digraphs.cycle_segment)
    (hcs : Paper.Statements.sec_prelim_digraphs.cycle_subgraph) :
    Paper.Statements.thm_long_cycle_algorithm.step_no_correct := by
  intro V _ D k ℓ hℓ ⟨C, ⟨hcyc, hdisj⟩, hcard, hlen⟩
  set e := Finset.equivFinOfCardEq hcard
  set f : Fin k → List V := fun i => (e.symm i).1 with hfdef
  have hfC : ∀ i, f i ∈ C := fun i => (e.symm i).2
  have hfinj : Function.Injective f := fun i j h => e.symm.injective (Subtype.ext h)
  have hfcyc : ∀ i, IsCycle D (f i) := fun i => hcyc _ (hfC i)
  have hflen : ∀ i, ℓ ≤ (f i).length := fun i => hlen _ (hfC i)
  have hfdisj : ∀ i j, i ≠ j → Disjoint (f i).toFinset (f j).toFinset := fun i j hij =>
    hdisj (hfC i) (hfC j) (fun h => hij (hfinj h))
  have hfne : ∀ i, f i ≠ [] := fun i => (hfcyc i).2.1.1.1
  set P : Fin k → List V := fun i => (f i).take ℓ with hPdef
  have hPne : ∀ i, P i ≠ [] := fun i => by
    simp only [hPdef, ne_eq, List.take_eq_nil_iff, not_or]; exact ⟨by omega, hfne i⟩
  set s : Fin k → V := fun i => (P i).head (hPne i) with hsdef
  set t : Fin k → V := fun i => (P i).getLast (hPne i) with htdef
  have hs : ∀ i, StartsAt (P i) (s i) := fun i => startsAt_head (hPne i)
  have ht : ∀ i, EndsAt (P i) (t i) := fun i => endsAt_getLast (hPne i)
  have hsf : ∀ i, StartsAt (f i) (s i) := fun i => (startsAt_take (by omega)).1 (hs i)
  have htf : ∀ i, (f i)[ℓ - 1]? = some (t i) := fun i => (endsAt_take (by omega) (hflen i)).1 (ht i)
  set Q : Fin k → List V := fun i => (f i).drop (ℓ - 1) ++ [s i] with hQdef
  have hQsub : ∀ i, ∀ x ∈ Q i, x ∈ f i := by
    intro i x hx
    simp only [hQdef, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact List.mem_of_mem_drop hx
    · exact StartsAt.mem (hsf i)
  have hPsub : ∀ i, ∀ x ∈ P i, x ∈ f i := fun i x hx => List.mem_of_mem_take hx
  -- `P i` is the segment `Z[v_1, v_ℓ]` of the cycle `Z = f i`
  have hPseg : ∀ i, Paper.Lib.CloseGridStair.cseg (f i) 0 (ℓ - 1) = P i := fun i => by
    simp only [hPdef]
    rw [Paper.Lib.CloseGridStair.cseg, ite_eq_left (Nat.zero_le _), List.drop_zero,
      show ℓ - 1 + 1 - 0 = ℓ by omega]
  have hPpath : ∀ i, IsPath D (P i) := fun i => by
    have h := Paper.Lib.CloseGridStair.cseg_isPath hseg (hfcyc i) (a := 0) (b := ℓ - 1)
      (by have := hflen i; omega) (by have := hflen i; omega)
    rw [hPseg i] at h
    exact Paper.Lib.IsPath.mono (Paper.Lib.IsCycle.cycleGraph_isSubgraph hcs (hfcyc i)) h
  have hPlen : ∀ i, (P i).length = ℓ := fun i => by
    simp only [hPdef, List.length_take]; exact min_eq_left (hflen i)
  have hfam : IsPathFamily D ℓ P := by
    refine ⟨fun i => ⟨hPpath i, hPlen i⟩, fun i j hij => ?_⟩
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact Finset.disjoint_left.1 (hfdisj i j hij) (List.mem_toFinset.2 (hPsub i x (List.mem_toFinset.1 hxi)))
      (List.mem_toFinset.2 (hPsub j x (List.mem_toFinset.1 hxj)))
  -- `Q i` is the remaining segment `Z[v_ℓ, v_1]` of the cycle `Z = f i`
  have hlt : ∀ i, ℓ - 1 < (f i).length := fun i => by have := hflen i; omega
  have hlt0 : ∀ i, 0 < (f i).length := fun i => by have := hflen i; omega
  have hQseg : ∀ i, Paper.Lib.CloseGridStair.cseg (f i) (ℓ - 1) 0 = Q i := fun i => by
    rw [Paper.Lib.CloseGridStair.cseg, ite_eq_right (by omega)]
    simp only [hQdef]
    congr 1
    rw [StartsAt.eq_cons (hsf i)]
    rfl
  have hv0 : ∀ i, (f i)[0]'(hlt0 i) = s i := fun i => by
    have h := hsf i
    rw [startsAt_iff_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (hlt0 i)] at h
    exact Option.some_injective _ h
  have hvl : ∀ i, (f i)[ℓ - 1]'(hlt i) = t i := fun i => by
    have h := htf i
    rw [List.getElem?_eq_getElem (hlt i)] at h
    exact Option.some_injective _ h
  refine ⟨P, s, t, hfam, fun i => ⟨hs i, ht i⟩, Q, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · -- `Q i` is a path of `D'`
    have hfp := (hfcyc i).2.1
    have hQp : IsPath D (Q i) := by
      have h := Paper.Lib.CloseGridStair.cseg_isPath hseg (hfcyc i) (hlt i) (hlt0 i)
      rw [hQseg i] at h
      exact Paper.Lib.IsPath.mono (Paper.Lib.IsCycle.cycleGraph_isSubgraph hcs (hfcyc i)) h
    rw [familyResidual, isPath_deleteVerts_iff]
    refine ⟨hQp, fun x hx hin => ?_⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hin
    by_cases hij : i = j
    · subst hij
      obtain ⟨hxP, hns, hne⟩ := (mem_innerVerts_iff (hPpath i).2).1 hj
      simp only [hQdef, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · have h1 : x ∈ (f i).take (ℓ - 1 + 1) := by
          rw [show ℓ - 1 + 1 = ℓ by omega]; exact hxP
        have := getElem?_of_mem_take_drop hfp.2 h1 hx
        rw [htf i] at this
        cases this
        exact hne (ht i)
      · exact hns (hs i)
    · exact Finset.disjoint_left.1 (hfdisj i j hij) (List.mem_toFinset.2 (hQsub i x hx))
        (List.mem_toFinset.2 (hPsub j x (List.mem_toFinset.1 (innerVerts_subset _ hj))))
  · have h := Paper.Lib.CloseGridStair.cseg_startsAt hseg (hfcyc i) (hlt i) (hlt0 i)
    rwa [hQseg i, hvl i] at h
  · have h := Paper.Lib.CloseGridStair.cseg_endsAt hseg (hfcyc i) (hlt i) (hlt0 i)
    rwa [hQseg i, hv0 i] at h
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact Finset.disjoint_left.1 (hfdisj i j hij) (List.mem_toFinset.2 (hQsub i x (List.mem_toFinset.1 hxi)))
      (List.mem_toFinset.2 (hQsub j x (List.mem_toFinset.1 hxj)))

/-- Line 10254: the cycles `C_1, …, C_k` of `G_r` (`k ≤ r`), each of length `2r ≥ ℓ`. Tacit uses: `G_r` is a
cylindrical grid of order `r` (`sec_prelim_grid.Gk`), whose cycles `C_i` are pairwise disjoint and have the
`2r` distinct vertices `v_{i,1}, …, v_{i,2r}` (`sec_prelim_grid.vertices_distinct`). -/
theorem thm_long_cycle_algorithm.step_grid_cycles (hGk : Paper.Statements.sec_prelim_grid.Gk)
    (hvd : Paper.Statements.sec_prelim_grid.vertices_distinct) :
    Paper.Statements.thm_long_cycle_algorithm.step_grid_cycles := by
  intro r k ℓ hr hk hℓ
  obtain ⟨-, C, P, v, hdata⟩ := (hGk r hr).1
  have hinj : ∀ i ∈ Finset.Icc 1 r, Set.InjOn (v i) (Finset.Icc 1 (2 * r)) :=
    fun i hi j hj j' hj' h => (hvd _ (cylGrid r) r C P v hr hdata i hi j hj i hi j' hj' h).2
  obtain ⟨Cs, hCs, hcard, hlen⟩ := Paper.Lib.Main.IsCylGridData.hasLongCyclePacking hdata hinj hk
  exact ⟨Cs, hCs, hcard, fun c hc => le_trans hℓ (hlen c hc)⟩

/-- Line 10252: by `prop:haven-dtw` with `q = b + 1`. -/
theorem thm_long_cycle_algorithm.step_dtw_Dprime (hhd : Paper.Statements.prop_haven_dtw) :
    Paper.Statements.thm_long_cycle_algorithm.step_dtw_Dprime := by
  intro k ℓ _ _ V _ D P _ hh
  have := hhd _ V _ hh
  push_cast at this
  linarith

/-- Line 10253: `D'` is obtained from `D` by deleting vertices, and a butterfly minor of a subgraph of `D`
is a butterfly minor of `D` (`def:butterfly`: a subgraph of `D'` is a subgraph of `D`). -/
theorem thm_long_cycle_algorithm.step_minor_of_subgraph :
    Paper.Statements.thm_long_cycle_algorithm.step_minor_of_subgraph := by
  intro k ℓ V _ D P
  have hsub : (familyResidual D P).IsSubgraph D := deleteVerts_isSubgraph _ _
  exact ⟨hsub, fun ⟨F, G, hF, hFG, hiso⟩ => ⟨F, G, IsSubgraph.trans hF hsub, hFG, hiso⟩⟩

/-- Lines 10252-10255: `dtw(D') ≥ b` (`step_dtw_Dprime`, by `prop:haven-dtw`), so `G_r` is a butterfly minor
of `D'` by `thm:grid-main` (as `sec_main.grid_main_p`, with `r ≥ 2` from `step_b_pos`) and hence of `D`
(`step_minor_of_subgraph`); `G_r` has `k` disjoint cycles of length at least `ℓ` (`step_grid_cycles`,
with `k ≤ r` and `ℓ ≤ 2r`), and `lem:butterfly-cycles` lifts them to `D`. -/
theorem thm_long_cycle_algorithm.step_haven_branch
    (hdD : Paper.Statements.thm_long_cycle_algorithm.step_dtw_Dprime)
    (hgrid : Paper.Statements.sec_main.grid_main_p)
    (hmos : Paper.Statements.thm_long_cycle_algorithm.step_minor_of_subgraph)
    (hbc : Paper.Statements.lem_butterfly_cycles)
    (hgc : Paper.Statements.thm_long_cycle_algorithm.step_grid_cycles)
    (hb : Paper.Statements.thm_long_cycle_algorithm.step_b_pos) :
    Paper.Statements.thm_long_cycle_algorithm.step_haven_branch := by
  intro k ℓ hk hℓ V _ D P hP hh
  have hr : 2 ≤ longCycleR k ℓ := (hb k ℓ hk hℓ).1
  have hdtw := hdD k ℓ hk hℓ V D P hP hh
  have hminor' := hgrid (longCycleR k ℓ) hr V (familyResidual D P) hdtw
  have hminor : IsButterflyMinor (cylGrid (longCycleR k ℓ)) D := (hmos k ℓ V D P).2 hminor'
  have hkr : k ≤ longCycleR k ℓ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hℓr : ℓ ≤ 2 * longCycleR k ℓ := by
    have : (ℓ + 1) / 2 ≤ longCycleR k ℓ := le_trans (le_max_right _ _) (le_max_right _ _)
    omega
  exact hbc k ℓ hk hℓ V (ℕ × ℕ) D _ hminor (hgc _ k ℓ hr hkr hℓr)

/-- Lines 10247-10266. A reported haven is a haven of `D'` (the width test is run on `D'`, which has a
vertex by `step_Dprime_verts`) and gives a correct yes answer by `step_haven_branch`. Otherwise the width
test produced an arboreal decomposition of `D'` of width at most `3b + 1` (`step_decomp_width`), and the
ends `t_i`, `s_i` are vertices of `D'` (`step_Dprime_verts`), so the input of the linkage algorithm meets
the hypotheses of `prop:jrst-linkage`, whose answer is then the existence of the paths `Q_i`; a yes answer
is correct by `step_yes_correct`, and `step_no_correct` shows that a yes instance has a family leading to
a yes answer. -/
theorem thm_long_cycle_algorithm.step_decision_correct
    (hhaven : Paper.Statements.thm_long_cycle_algorithm.step_haven_branch)
    (hyes : Paper.Statements.thm_long_cycle_algorithm.step_yes_correct)
    (hno : Paper.Statements.thm_long_cycle_algorithm.step_no_correct)
    (hverts : Paper.Statements.thm_long_cycle_algorithm.step_Dprime_verts)
    (hdw : Paper.Statements.thm_long_cycle_algorithm.step_decomp_width) :
    Paper.Statements.thm_long_cycle_algorithm.step_decision_correct := by
  intro k ℓ hk hℓ V _ rh dc hrh ans hans D
  have hne : ∀ (P : Fin k → List V) (s t : Fin k → V), IsPathFamily D ℓ P →
      (∀ i, StartsAt (P i) (s i) ∧ EndsAt (P i) (t i)) → (familyResidual D P).verts.Nonempty :=
    fun P s t hP hst => ⟨s ⟨0, hk⟩, (hverts V D k ℓ P s t hℓ hP hst ⟨0, hk⟩).1⟩
  -- the input of the linkage algorithm meets its hypotheses
  have hinput : ∀ (P : Fin k → List V) (s t : Fin k → V), IsPathFamily D ℓ P →
      (∀ i, StartsAt (P i) (s i) ∧ EndsAt (P i) (t i)) →
      ¬ rh (familyResidual D P) (pk (longCycleR k ℓ) + 1) →
      (ans (familyResidual D P) (dc (familyResidual D P) (pk (longCycleR k ℓ) + 1)).1
          (dc (familyResidual D P) (pk (longCycleR k ℓ) + 1)).2.1
          (dc (familyResidual D P) (pk (longCycleR k ℓ) + 1)).2.2 t s = true ↔
        HasPrescribedLinkage (familyResidual D P) t s) := by
    intro P s t hP hst hnr
    obtain ⟨hdec, hwid⟩ := hdw V rh dc hrh (familyResidual D P) (pk (longCycleR k ℓ))
      (hne P s t hP hst) hnr
    refine hans _ _ _ _ t s hdec (by push_cast; exact hwid) (fun i => ?_)
    exact ⟨(hverts V D k ℓ P s t hℓ hP hst i).2, (hverts V D k ℓ P s t hℓ hP hst i).1⟩
  constructor
  · rintro ⟨P, s, t, hP, hst, hcase⟩
    by_cases hrep : rh (familyResidual D P) (pk (longCycleR k ℓ) + 1)
    · exact hhaven k ℓ hk hℓ V D P hP ((hrh _ _ (hne P s t hP hst) (by omega)).1 hrep)
    · exact hyes V D k ℓ P s t hk hℓ hP hst ((hinput P s t hP hst hrep).1 (hcase.resolve_left hrep))
  · intro h
    obtain ⟨P, s, t, hP, hst, hlink⟩ := hno V D k ℓ hℓ h
    refine ⟨P, s, t, hP, hst, ?_⟩
    by_cases hrep : rh (familyResidual D P) (pk (longCycleR k ℓ) + 1)
    · exact Or.inl hrep
    · exact Or.inr ((hinput P s t hP hst hrep).2 hlink)

/-- Lines 10273-10274, from `step_monotone` (an arc kept once stays undeletable), by induction along the list of arcs. -/
theorem thm_long_cycle_algorithm.step_minimal
    (hmono : Paper.Statements.thm_long_cycle_algorithm.step_monotone) :
    Paper.Statements.thm_long_cycle_algorithm.step_minimal := by
  intro V _ k ℓ dec D es hdec hD _ hes
  have inv : ∀ (es : List (V × V)) (F : Digraph V), HasLongCyclePacking F k ℓ →
      (selfReduce dec F es).IsSubgraph F ∧ (selfReduce dec F es).verts = F.verts ∧
      HasLongCyclePacking (selfReduce dec F es) k ℓ ∧
      ∀ e ∈ es, e ∈ (selfReduce dec F es).arcs →
        ¬ HasLongCyclePacking ((selfReduce dec F es).deleteArc e) k ℓ := by
    intro es
    induction es with
    | nil =>
      intro F hF
      have h0 : selfReduce dec F [] = F := by simp [selfReduce]
      rw [h0]
      exact ⟨isSubgraph_refl F, rfl, hF, fun e he => absurd he (List.not_mem_nil)⟩
    | cons e es ih =>
      intro F hF
      by_cases hd : dec (F.deleteArc e)
      · have hFe := (hdec _).1 hd
        obtain ⟨h1, h2, h3, h4⟩ := ih (F.deleteArc e) hFe
        have h0 : selfReduce dec F (e :: es) = selfReduce dec (F.deleteArc e) es := by
          simp [selfReduce, hd]
        rw [h0]
        refine ⟨IsSubgraph.trans h1 (deleteArc_isSubgraph F e), h2, h3, fun e' he' hR => ?_⟩
        rcases List.mem_cons.1 he' with rfl | he'
        · have := h1.2 hR
          rw [Digraph.deleteArc_arcs] at this
          exact absurd rfl (Finset.ne_of_mem_erase this)
        · exact h4 e' he' hR
      · have hFe : ¬ HasLongCyclePacking (F.deleteArc e) k ℓ := fun h => hd ((hdec _).2 h)
        obtain ⟨h1, h2, h3, h4⟩ := ih F hF
        have h0 : selfReduce dec F (e :: es) = selfReduce dec F es := by
          simp [selfReduce, hd]
        rw [h0]
        refine ⟨h1, h2, h3, fun e' he' hR => ?_⟩
        rcases List.mem_cons.1 he' with rfl | he'
        · exact (hmono V k ℓ).2 F _ e' h1 hFe
        · exact h4 e' he' hR
  obtain ⟨h1, h2, h3, h4⟩ := inv es D hD
  have hmin : ∀ e ∈ (selfReduce dec D es).arcs,
      ¬ HasLongCyclePacking ((selfReduce dec D es).deleteArc e) k ℓ := by
    intro e he
    have heD := h1.2 he
    rw [← hes, List.mem_toFinset] at heD
    exact h4 e heD he
  refine ⟨h1, h2, h3, hmin, fun C hC hcard hlen e he => ?_⟩
  by_contra hno
  simp only [not_exists, not_and] at hno
  apply hmin e he
  refine ⟨C, ⟨fun c hc => isCycle_deleteArc (hC.1 c hc) (hno c hc), hC.2⟩, hcard, hlen⟩

/-- Line 10275. The strong connectivity of each cycle, used tacitly for "the components ... are the required cycles", is `sec_prelim_digraphs.cycle_segment` (the segment of the cycle between two of its vertices); that the arcs of a cycle of `F` are arcs of `F` is the tacit use of `sec_prelim_digraphs.cycle_subgraph`. -/
theorem thm_long_cycle_algorithm.step_read_cycles
    (hseg : Paper.Statements.sec_prelim_digraphs.cycle_segment)
    (hcs : Paper.Statements.sec_prelim_digraphs.cycle_subgraph) :
    Paper.Statements.thm_long_cycle_algorithm.step_read_cycles := by
  intro V _ k ℓ F C hC hcard hlen huse
  have hcover := huse C hC hcard hlen
  have harcs : F.arcs = C.biUnion (fun c => (cycleGraph c).arcs) := by
    ext e
    constructor
    · intro he
      obtain ⟨c, hc, hec⟩ := hcover e he
      exact Finset.mem_biUnion.2 ⟨c, hc, hec⟩
    · intro he
      obtain ⟨c, hc, hec⟩ := Finset.mem_biUnion.1 he
      exact (IsCycle.cycleGraph_isSubgraph hcs (hC.1 c hc)).2 hec
  -- every arc of `F` lies on a cycle of `C`, with both ends on it
  have hends : ∀ e ∈ F.arcs, ∃ c ∈ C, e.1 ∈ c ∧ e.2 ∈ c := by
    intro e he
    obtain ⟨c, hc, hec⟩ := hcover e he
    have h := (cycleGraph c).arcs_sub e hec
    rw [cycleGraph_verts, List.mem_toFinset, List.mem_toFinset] at h
    exact ⟨c, hc, h⟩
  refine ⟨harcs, fun v _ hv e he => ?_, fun c hc => ?_⟩
  · obtain ⟨c, hc, h1, h2⟩ := hends e he
    exact ⟨fun h => hv c hc (h ▸ h1), fun h => hv c hc (h ▸ h2)⟩
  · have hiff : ∀ e ∈ F.arcs, (e.1 ∈ c ↔ e.2 ∈ c) := by
      intro e he
      obtain ⟨c', hc', h1, h2⟩ := hends e he
      by_cases hcc : c = c'
      · subst hcc; exact ⟨fun _ => h2, fun _ => h1⟩
      · have hd := hC.2 hc hc' hcc
        constructor
        · intro h; exact absurd (List.mem_toFinset.2 h1) (Finset.disjoint_left.1 hd (List.mem_toFinset.2 h))
        · intro h; exact absurd (List.mem_toFinset.2 h2) (Finset.disjoint_left.1 hd (List.mem_toFinset.2 h))
    refine ⟨⟨IsWalk.toFinset_subset (hC.1 c hc).2.1.1, ⟨?_, ?_⟩, ?_⟩, hiff⟩
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c (hC.1 c hc).2.1.1.1
      exact ⟨x, by
        rw [Digraph.induce_verts, Finset.mem_inter]
        exact ⟨IsWalk.mem_verts (hC.1 c hc).2.1.1 hx, List.mem_toFinset.2 hx⟩⟩
    · intro u hu v hv
      rw [Digraph.induce_verts, Finset.mem_inter, List.mem_toFinset] at hu hv
      obtain ⟨hp, hs, he, -, -⟩ := hseg V F c (hC.1 c hc) u hu.2 v hv.2
      have hsub : (cycleGraph c).IsSubgraph (F.induce c.toFinset) := by
        have hcs := IsCycle.cycleGraph_isSubgraph hcs (hC.1 c hc)
        refine ⟨fun x hx => ?_, fun e he => ?_⟩
        · rw [Digraph.induce_verts, Finset.mem_inter]
          exact ⟨hcs.1 hx, by rwa [cycleGraph_verts] at hx⟩
        · rw [Digraph.mem_induce_arcs]
          have h := (cycleGraph c).arcs_sub e he
          rw [cycleGraph_verts] at h
          exact ⟨hcs.2 he, h⟩
      exact Reachable.mono hsub ⟨_, hp, hs, he⟩
    · intro Y hcY hY hsc
      obtain ⟨y, hyY, hyc⟩ := Finset.exists_of_ssubset hcY
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c (hC.1 c hc).2.1.1.1
      have hxY : x ∈ (F.induce Y).verts := by
        rw [Digraph.induce_verts, Finset.mem_inter]
        exact ⟨IsWalk.mem_verts (hC.1 c hc).2.1.1 hx, hcY.1 (List.mem_toFinset.2 hx)⟩
      have hyY' : y ∈ (F.induce Y).verts := by
        rw [Digraph.induce_verts, Finset.mem_inter]; exact ⟨hY hyY, hyY⟩
      have hr := hsc.2 x hxY y hyY'
      have hclosed : ∀ e ∈ (F.induce Y).arcs, e.1 ∈ c.toFinset → e.2 ∈ c.toFinset := by
        intro e he h1
        rw [Digraph.mem_induce_arcs] at he
        rw [List.mem_toFinset] at h1 ⊢
        exact (hiff e he.1).1 h1
      exact hyc (mem_of_reachable_closed hclosed hr (List.mem_toFinset.2 hx))

/-- Lines 10279-10281: `p(r) ≤ C r^d ≤ C (k+ℓ)^d` for every polynomial agreeing with `p` at the integers `≥ 2`. The sentence invokes `lem:pk-degree` ("by `lem:pk-degree`, the polynomial `p` has degree `d = 20 031 568`"); it is kept as a hypothesis, although the statement quantifies over every polynomial `P` agreeing with `p` and does not need the value of the degree. -/
theorem thm_long_cycle_algorithm.step_poly_exponent (_hpk : Paper.Statements.lem_pk_degree) :
    Paper.Statements.thm_long_cycle_algorithm.step_poly_exponent := by
  intro k ℓ hk hℓ
  have hr2 : 2 ≤ longCycleR k ℓ := le_max_left _ _
  have hrkl : longCycleR k ℓ ≤ k + ℓ := max_le (by omega) (max_le (by omega) (by omega))
  refine ⟨hr2, hrkl, by nlinarith, fun P hP => ⟨?_, ?_⟩⟩
  · -- `P(x) ≤ (∑ |aᵢ|) x^{deg P}` for `x ≥ 1`, at `x = r`
    rw [← hP _ hr2]
    have hx : (1 : ℚ) ≤ ((longCycleR k ℓ : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ longCycleR k ℓ by omega)
    rw [eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hx0 : (0 : ℚ) ≤ ((longCycleR k ℓ : ℕ) : ℚ) := by linarith
    calc P.coeff i * ((longCycleR k ℓ : ℕ) : ℚ) ^ i ≤ |P.coeff i| * ((longCycleR k ℓ : ℕ) : ℚ) ^ i :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hx0 i)
      _ ≤ |P.coeff i| * ((longCycleR k ℓ : ℕ) : ℚ) ^ P.natDegree :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hx (le_natDegree_of_ne_zero (mem_support_iff.1 hi))) (abs_nonneg _)
  · apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg (fun i _ => abs_nonneg _))
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hrkl) _

/-- Lines 10247-10249: the families inject into the `k`-tuples of lists of `ℓ` vertices. -/
theorem thm_long_cycle_algorithm.step_enum_count :
    Paper.Statements.thm_long_cycle_algorithm.step_enum_count := by
  intro V _ D k ℓ
  have hsub : {P : Fin k → List V | IsPathFamily D ℓ P} ⊆
      ↑(Fintype.piFinset (fun _ : Fin k => listsOfLen D.verts ℓ)) := by
    intro P hP
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    exact mem_listsOfLen _ _ _ (hP.1 i).2 (fun v hv => IsPath.mem_verts (hP.1 i).1 hv)
  refine ⟨Set.Finite.subset (Finset.finite_toSet _) hsub, ?_⟩
  refine le_trans (Set.ncard_le_ncard hsub (Finset.finite_toSet _)) ?_
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (card_listsOfLen_le _ _) _

/-- Line 10220: the question of [Johnson2001, (4.8)] with `σ = (x_1, y_1, …)` and `M = {1, …, n}`. -/
theorem prop_jrst_linkage.step_problem_inclusion :
    Paper.Statements.prop_jrst_linkage.step_problem_inclusion := by
  intro V _ k D x y hk
  constructor
  · rintro ⟨Q, hQ⟩
    refine ⟨Digraph.biUnion Finset.univ (fun i => listGraph (Q i)), ⟨Q, hQ, rfl⟩, ?_⟩
    rw [Finset.mem_Icc, Digraph.biUnion_verts]
    constructor
    · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (hQ.1 ⟨0, hk⟩).1.1.1
      exact Finset.card_pos.2 ⟨v, Finset.mem_biUnion.2 ⟨⟨0, hk⟩, Finset.mem_univ _,
        by rw [listGraph_verts]; exact List.mem_toFinset.2 hv⟩⟩
    · apply Finset.card_le_card
      intro v hv
      obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.1 hv
      rw [listGraph_verts, List.mem_toFinset] at hvi
      exact IsPath.mem_verts (hQ.1 i).1 hvi
  · rintro ⟨L, ⟨P, hP, -⟩, -⟩
    exact ⟨P, hP⟩

/-- `prop:jrst-linkage` (lines 10214-10224). The answer function follows the derivation: run the width test (`prop:clms-width-test`, as a width test meeting `IsWidthTestOutcome`) with `q = w + 2`, which produces a decomposition of width `≤ 3w + 4` (`step_nonempty`, `step_no_haven`, `step_width`), and answer with [Johnson2001, (4.8)] for `w' = 3w + 5` (`step_exponent`) and `M = {1, …, n}` (`step_problem_inclusion`) on that decomposition. The decomposition produced is one of `def:dtw`; that it is a decomposition in the sense of [Johnson2001], to which (4.8) applies, is `sec_main_patterns.decomp_compat` (part 1, line 10077). The running-time bound of (4.4), (4.6), (4.7) (`step_jrst_bound`, line 10220) is invoked by the paper only for the running time, which is not formalized; it is kept as a hypothesis and is not used.

Line 10221 invokes the end of the section: "As we explain at the end of this section, this analysis needs a property that the decompositions produced by the width test of `prop:clms-width-test` have, and so our algorithm first replaces the given decomposition by such a decomposition." This claim, `par_jrst_correctness.width_test_property` (lines 10376, 10382), is kept as a hypothesis (policy for explicitly invoked claims) and is not used. For the paper, the required property is what makes the algorithm of [Johnson2001, (4.4)] correct and polynomial as written; in the output-only model the answer function of (4.8) (`Paper.Cited.Johnson2001_4_8`, stated for every decomposition, as in its source) is correct on every decomposition, so the property is not needed. Model gap: `width_test_property` is stated for the decompositions built as described in `par:jrst-correctness` (`WidthTestBuilds`), while the width test of this proof is a width test satisfying `IsWidthTestOutcome` (`chosenDecomp`, an arbitrary decomposition of width at most `3q - 2`); no statement relates the two models, so even a proof that needed the property could not obtain it from this hypothesis. -/
theorem prop_jrst_linkage (hJ : Paper.Cited.Johnson2001_4_8)
    (hclms : Paper.Statements.prop_clms_width_test)
    (hincl : Paper.Statements.prop_jrst_linkage.step_problem_inclusion)
    (hne : Paper.Statements.prop_jrst_linkage.step_nonempty)
    (hnoh : Paper.Statements.prop_jrst_linkage.step_no_haven)
    (hwidth : Paper.Statements.prop_jrst_linkage.step_width)
    (hexp : Paper.Statements.prop_jrst_linkage.step_exponent)
    (hcompat : Paper.Statements.sec_main_patterns.decomp_compat)
    (_hbound : Paper.Statements.prop_jrst_linkage.step_jrst_bound)
    (_hwtp : Paper.Statements.par_jrst_correctness.width_test_property) :
    Paper.Statements.prop_jrst_linkage := by
  intro k w hk V _
  classical
  obtain ⟨ansJ, hansJ⟩ := hJ k (3 * w + 5) V
  -- the width test of `prop:clms-width-test`, meeting its specification
  have hwt : IsWidthTestOutcome (fun (D : Digraph V) (q : ℕ) => HasHaven D q) chosenDecomp := by
    intro D q hD hq
    exact ⟨id, fun hno => chosenDecomp_spec ((hclms V D hD q hq).resolve_left hno)⟩
  -- the algorithm: run the width test with `q = w + 2`, then the algorithm of [Johnson2001, (4.8)]
  -- with `w' = 3w + 5` on the decomposition it produces, with `M = {1, …, n}`
  refine ⟨fun D _ _ _ x y => ansJ D (chosenDecomp D (w + 2)).1 (chosenDecomp D (w + 2)).2.1
    (chosenDecomp D (w + 2)).2.2 x y (Finset.Icc 1 D.verts.card), ?_⟩
  intro D Y Θ Ω x y hdec hwid hverts
  have hD := (hne V k w D x hk (fun i => (hverts i).1)).1
  have hno := (hnoh V D Y Θ Ω w hdec hwid).2
  obtain ⟨-, hdec', hwid'⟩ := hwidth V _ _ hwt D w hD hno
  have h35 := (hexp k w).1
  have hwid'' : decompWidth (chosenDecomp D (w + 2)).1 (chosenDecomp D (w + 2)).2.1
      (chosenDecomp D (w + 2)).2.2 ≤ ((3 * w + 5 : ℕ) : ℤ) - 1 := by
    rw [← h35]; push_cast; linarith
  rw [hansJ D _ _ _ x y _ (hcompat.1 V D _ _ _ hdec') hwid'' hverts subset_rfl, hincl V k D x y hk]

/-- `thm:long-cycle-algorithm` (everything but the time bound). A width test exists by `prop:clms-width-test` and a linkage algorithm for `k` pairs and width `3b + 1` by `prop:jrst-linkage`; the decision is correct by `step_decision_correct`; after a yes answer the final digraph of the self-reduction is described by `step_minimal` and `step_read_cycles`; the exponent is bounded by a polynomial in `k + ℓ` by `step_poly_exponent`, with the polynomial agreeing with `p` given by `lem:pk-degree`. The steps of the running-time analysis (`step_enum_count`, `step_cost_per_family`, `step_decision_time`, `step_calls`, `step_total`) are kept as hypotheses: the proof states them, but the running time is not formalized (PROMPT section 7), so they are not needed. The step `step_b_pos` (lines 10245-10246, "Since `r ≥ 2`, the number `b` is a positive integer by `lem:pk-degree`") is used by the correctness argument, not only by the running time: `r ≥ 2` is what `thm:grid-main` needs in the haven branch, and the proof of `step_haven_branch` takes `step_b_pos` for it (and `b ≥ 1` is used by the time bound, line 10269). It is unused here because this proof reaches the correctness through `step_decision_correct`, which already depends on `step_haven_branch`; it is kept as a hypothesis since the paper states it in this proof. -/
theorem thm_long_cycle_algorithm (hclms : Paper.Statements.prop_clms_width_test)
    (hjrst : Paper.Statements.prop_jrst_linkage)
    (hdc : Paper.Statements.thm_long_cycle_algorithm.step_decision_correct)
    (hmin : Paper.Statements.thm_long_cycle_algorithm.step_minimal)
    (hread : Paper.Statements.thm_long_cycle_algorithm.step_read_cycles)
    (hpoly : Paper.Statements.thm_long_cycle_algorithm.step_poly_exponent)
    (hpk : Paper.Statements.lem_pk_degree)
    (_hb : Paper.Statements.thm_long_cycle_algorithm.step_b_pos)
    (_henum : Paper.Statements.thm_long_cycle_algorithm.step_enum_count)
    (_hcost : Paper.Statements.thm_long_cycle_algorithm.step_cost_per_family)
    (_htime : Paper.Statements.thm_long_cycle_algorithm.step_decision_time)
    (_hcalls : Paper.Statements.thm_long_cycle_algorithm.step_calls)
    (_htotal : Paper.Statements.thm_long_cycle_algorithm.step_total) :
    Paper.Statements.thm_long_cycle_algorithm := by
  refine ⟨fun k ℓ hk hℓ V _ => ⟨?_, ?_, fun rh dc hrh ans hans => ?_⟩, fun c hc => ?_⟩
  · -- a width test exists (`prop:clms-width-test`)
    exact ⟨fun D q => HasHaven D q, chosenDecomp, fun D q hD hq =>
      ⟨id, fun hno => chosenDecomp_spec ((hclms V D hD q hq).resolve_left hno)⟩⟩
  · -- a linkage algorithm exists (`prop:jrst-linkage`)
    exact hjrst k (3 * pk (longCycleR k ℓ) + 1) hk V
  · have hcorr := hdc k ℓ hk hℓ V rh dc hrh ans hans
    refine ⟨hcorr, fun D es hnd hes hyes => ?_⟩
    obtain ⟨hsub, -, ⟨C, hC, hcard, hlen⟩, -, huse⟩ :=
      hmin V k ℓ _ D es hcorr ((hcorr D).1 hyes) hnd hes
    have harcs := (hread V k ℓ _ C hC hcard hlen huse).1
    exact ⟨hsub, C, ⟨fun c hc => IsCycle.mono hsub (hC.1 c hc), hC.2⟩, hcard, hlen, harcs⟩
  · -- the exponent is bounded by a polynomial in `k + ℓ`
    obtain ⟨P, -, hP⟩ := hpk.2.2.1
    set S : ℚ := ∑ i ∈ P.support, |P.coeff i| with hS
    refine ⟨Polynomial.C c * (X ^ 2 + Polynomial.C (S : ℝ) * X ^ P.natDegree), fun k ℓ hk hℓ => ?_⟩
    obtain ⟨-, -, hkl, hP'⟩ := hpoly k ℓ hk hℓ
    obtain ⟨h1, h2⟩ := hP' P hP
    have hq : (pk (longCycleR k ℓ) : ℚ) ≤ S * ((k + ℓ : ℕ) : ℚ) ^ P.natDegree := le_trans h1 h2
    have hr : (pk (longCycleR k ℓ) : ℝ) ≤ (S : ℝ) * ((k + ℓ : ℕ) : ℝ) ^ P.natDegree := by
      have := (Rat.cast_le (K := ℝ)).2 hq
      push_cast at this ⊢
      exact this
    have hkl' : ((k * ℓ : ℕ) : ℝ) ≤ ((k + ℓ : ℕ) : ℝ) ^ 2 := by exact_mod_cast hkl
    simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X]
    exact mul_le_mul_of_nonneg_left (add_le_add hkl' hr) hc

/-- Lines 10284-10285: every cycle has length at least `2`, and the exponent of `thm:long-cycle-algorithm` for `ℓ = 2` composed with `k ↦ k + 2`. -/
theorem sec_algorithms.cycle_packing_l2 (hthm : Paper.Statements.thm_long_cycle_algorithm) :
    Paper.Statements.sec_algorithms.cycle_packing_l2 := by
  refine ⟨fun V _ D k => ⟨fun ⟨C, hC, hcard, _⟩ => ⟨C, hC, hcard⟩, fun ⟨C, hC, hcard⟩ =>
    ⟨C, hC, hcard, fun c hc => IsCycle.two_le_length (hC.1 c hc)⟩⟩, fun c hc => ?_⟩
  obtain ⟨Q, hQ⟩ := hthm.2 c hc
  refine ⟨Q.comp (X + Polynomial.C 2), fun k hk => ?_⟩
  have := hQ k 2 hk le_rfl
  rw [eval_comp, eval_add, eval_X, eval_C]
  push_cast at this ⊢
  exact this

/-- Line 10315 ("that is"). Tacit uses (Section 3.1): two paths `x → y → x` concatenate into a closed walk
(`sec_prelim_digraphs.concat_wd`), and reachability is reachability by walks and is transitive
(`sec_prelim_digraphs.reach_iff_walk`, `sec_prelim_digraphs.concat_wd`). -/
theorem par_jrst_correctness.sc_normal_iff_component (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk) (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.par_jrst_correctness.sc_normal_iff_component := by
  intro V _ D Θ S hSD
  have hind := isInducedSub_deleteVerts D Θ
  constructor
  · rintro ⟨hsc, hdisj, hwalk⟩
    have hS' : S ⊆ (D.deleteVerts Θ).verts := by
      intro x hx
      rw [Digraph.deleteVerts_verts, Finset.mem_sdiff]
      exact ⟨hSD hx, Finset.disjoint_left.1 hdisj hx⟩
    refine ⟨hS', by rw [hind.induce_eq hS']; exact hsc, fun Y hY hYG hYsc => ?_⟩
    obtain ⟨y, hyY, hyS⟩ := Finset.exists_of_ssubset hY
    obtain ⟨x, hx⟩ := hsc.1
    have hxS := (mem_induce_verts.1 hx).2
    have hxY : x ∈ ((D.deleteVerts Θ).induce Y).verts := mem_induce_verts.2 ⟨hS' hxS, hY.1 hxS⟩
    have hyY' : y ∈ ((D.deleteVerts Θ).induce Y).verts := mem_induce_verts.2 ⟨hYG hyY, hyY⟩
    obtain ⟨Q₁, hQ₁, hs₁, he₁⟩ := hYsc.2 x hxY y hyY'
    obtain ⟨Q₂, hQ₂, hs₂, he₂⟩ := hYsc.2 y hyY' x hxY
    have hW := IsWalk.concat hcw hQ₁.1 hQ₂.1 he₁ hs₂
    have hW' := IsWalk.mono (induce_isSubgraph _ Y) hW
    have hyW : y ∈ concat Q₁ Q₂ := (mem_concat he₁ hs₂).2 (Or.inl (EndsAt.mem he₁))
    have := hwalk _ hW' ⟨x, hxS, StartsAt.concat hcw hQ₁.1 hQ₂.1 he₁ hs₂ hs₁⟩
      ⟨x, hxS, EndsAt.concat hcw hQ₁.1 hQ₂.1 he₁ hs₂ he₂⟩ y hyW
    rcases Finset.mem_union.1 this with h | h
    · have := hYG hyY
      rw [Digraph.deleteVerts_verts, Finset.mem_sdiff] at this
      exact this.2 h
    · exact hyS h
  · intro hC
    have hsc' : IsStronglyConnected (D.induce S) := by rw [← hind.induce_eq hC.1]; exact hC.2.1
    have hdisj : Disjoint S Θ := by
      rw [Finset.disjoint_left]
      intro x hx hxT
      have := hC.1 hx
      rw [Digraph.deleteVerts_verts, Finset.mem_sdiff] at this
      exact this.2 hxT
    refine ⟨hsc', hdisj, fun W hW ⟨x, hxS, hxW⟩ ⟨y, hyS, hyW⟩ v hv => ?_⟩
    apply Finset.mem_union_right
    set U := S ∪ W.toFinset with hU
    have hUG : U ⊆ (D.deleteVerts Θ).verts := Finset.union_subset hC.1 (IsWalk.toFinset_subset hW)
    have hWU : IsWalk ((D.deleteVerts Θ).induce U) W :=
      isWalk_induce_iff.2 ⟨hW, fun w hw => Finset.mem_union_right _ (List.mem_toFinset.2 hw)⟩
    have hsub : ((D.deleteVerts Θ).induce S).IsSubgraph ((D.deleteVerts Θ).induce U) :=
      induce_mono _ Finset.subset_union_left
    have hSv : ∀ a ∈ S, a ∈ ((D.deleteVerts Θ).induce S).verts := fun a ha =>
      mem_induce_verts.2 ⟨hC.1 ha, ha⟩
    have hscU : IsStronglyConnected ((D.deleteVerts Θ).induce U) := by
      refine ⟨⟨x, mem_induce_verts.2 ⟨hC.1 hxS, Finset.mem_union_left _ hxS⟩⟩, fun a ha b hb => ?_⟩
      have hay : Reachable ((D.deleteVerts Θ).induce U) a y := by
        rcases Finset.mem_union.1 (mem_induce_verts.1 ha).2 with h | h
        · exact Reachable.mono hsub (hC.2.1.2 a (hSv a h) y (hSv y hyS))
        · exact IsWalk.reachable_to_of_mem hrw hWU hyW (List.mem_toFinset.1 h)
      have hyx : Reachable ((D.deleteVerts Θ).induce U) y x :=
        Reachable.mono hsub (hC.2.1.2 y (hSv y hyS) x (hSv x hxS))
      have hxb : Reachable ((D.deleteVerts Θ).induce U) x b := by
        rcases Finset.mem_union.1 (mem_induce_verts.1 hb).2 with h | h
        · exact Reachable.mono hsub (hC.2.1.2 x (hSv x hxS) b (hSv b h))
        · exact IsWalk.reachable_of_mem hrw hWU hxW (List.mem_toFinset.1 h)
      exact Reachable.trans hrw hcw (Reachable.trans hrw hcw hay hyx) hxb
    by_contra hvS
    exact hC.2.2 U (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, fun h => hvS (by
      rw [h]; exact Finset.mem_union_right _ (List.mem_toFinset.2 hv))⟩) hUG hscU

/-- Lines 10377-10378. -/
theorem par_jrst_correctness.step_B_disjoint :
    Paper.Statements.par_jrst_correctness.step_B_disjoint := by
  intro V _ D X T C B _ hB
  rw [Finset.disjoint_left]
  intro b hb hTX
  have := hB.1 hb
  simp only [Digraph.deleteVerts_verts, Digraph.induce_verts, Finset.mem_sdiff,
    Finset.mem_inter] at this
  rcases Finset.mem_union.1 hTX with h | h
  · exact this.2 h
  · exact this.1.1.2 h

/-- Line 10381: a strongly connected subgraph of `D - (T ∪ X)` that meets `B` lies in `C` (maximality of `C` in `D - X`), hence in `C - T`, hence in `B`. Uses `step_B_disjoint` for `V(B) ⊆ V(D - (T ∪ X))`. Tacit use: the union of two strongly connected sets with a common vertex is strongly connected (transitivity of reachability, `sec_prelim_digraphs.reach_iff_walk`, `sec_prelim_digraphs.concat_wd`). -/
theorem par_jrst_correctness.step_B_component
    (hdisj : Paper.Statements.par_jrst_correctness.step_B_disjoint) (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk) (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.par_jrst_correctness.step_B_component := by
  intro V _ D X T C B hC hB
  set G := ((D.deleteVerts X).induce C).deleteVerts T with hG
  have hGind : IsInducedSub G D :=
    (isInducedSub_deleteVerts _ T).trans ((isInducedSub_induce _ C).trans (isInducedSub_deleteVerts D X))
  have hBD : B ⊆ D.verts := hB.1.trans hGind.1.1
  have hBd := hdisj V D X T C B hC hB
  have hB' : B ⊆ (D.deleteVerts (T ∪ X)).verts := by
    intro b hb
    rw [Digraph.deleteVerts_verts, Finset.mem_sdiff]
    exact ⟨hBD hb, Finset.disjoint_left.1 hBd hb⟩
  have hind := isInducedSub_deleteVerts D (T ∪ X)
  refine ⟨hB', ?_, fun Y hY hYG hYsc => ?_⟩
  · rw [hind.induce_eq hB', ← hGind.induce_eq hB.1]; exact hB.2.1
  · -- `Y` lies in `C`
    have hYD : Y ⊆ D.verts := hYG.trans hind.1.1
    have hYX : Y ⊆ (D.deleteVerts X).verts := by
      intro y hy
      have := hYG hy
      rw [Digraph.deleteVerts_verts, Finset.mem_sdiff, Finset.mem_union, not_or] at this
      rw [Digraph.deleteVerts_verts, Finset.mem_sdiff]
      exact ⟨this.1, this.2.2⟩
    have hindX := isInducedSub_deleteVerts D X
    have hYsc' : IsStronglyConnected ((D.deleteVerts X).induce Y) := by
      rw [hindX.induce_eq hYX, ← hind.induce_eq hYG]; exact hYsc
    obtain ⟨b, hb⟩ := IsStrongComponent.nonempty hB
    have hbC : b ∈ C := by
      have := hB.1 hb
      simp only [hG, Digraph.deleteVerts_verts, Digraph.induce_verts, Finset.mem_sdiff,
        Finset.mem_inter] at this
      exact this.1.2
    have hU := isStronglyConnected_union hrw hcw hC.2.1 hYsc'
      (mem_induce_verts.2 ⟨hC.1 hbC, hbC⟩) (mem_induce_verts.2 ⟨hYX (hY.1 hb), hY.1 hb⟩)
    have hYC : Y ⊆ C := by
      by_contra hn
      have hss : C ⊂ C ∪ Y := Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, fun h => hn (by
        rw [h]; exact Finset.subset_union_right)⟩
      exact hC.2.2 _ hss (Finset.union_subset hC.1 hYX) hU
    have hYG' : Y ⊆ G.verts := by
      intro y hy
      have h1 := hYG hy
      rw [Digraph.deleteVerts_verts, Finset.mem_sdiff, Finset.mem_union, not_or] at h1
      simp only [hG, Digraph.deleteVerts_verts, Digraph.induce_verts, Finset.mem_sdiff,
        Finset.mem_inter]
      exact ⟨⟨⟨h1.1, h1.2.2⟩, hYC hy⟩, h1.2.1⟩
    apply hB.2.2 Y hY hYG'
    rw [hGind.induce_eq hYG', ← hind.induce_eq hYG]; exact hYsc

/-- Line 10308: the new bags are pairwise disjoint (two strong components of `D - X` that meet are equal, and
so are two strong components of `C - T`), they lie in `Ω_y ∖ X`, and every vertex `v` of `Ω_y ∖ X` lies in
one: `v ∉ T`, as `Ω_y` is `T`-normal (the decomposition property of the arc entering `y`; if no arc enters
`y`, then `T = ∅`); the strong component `B` of `C - T` through `v`, for the strong component `C` of
`D - X` through `v`, lies in `Ω_y`, since a vertex `b` of `B` lies on a closed walk through `v` that avoids
`T`, and `T`-normality keeps it in `Ω_y` (when no arc enters `y`, `Ω_y = V(D)`). The paper gives no
argument. Tacit uses (Section 3.1): every vertex reaches itself (`sec_prelim_digraphs.reach_self`), two paths
`v → b → v` concatenate into a closed walk (`sec_prelim_digraphs.concat_wd`), and reachability is
transitive (`sec_prelim_digraphs.reach_iff_walk`). Tacit use of `par_jrst_correctness.step_B_disjoint`:
a new bag `V(B)` is disjoint from `T ∪ X` (for `B ∩ X = ∅`, so that the new bags lie in `Ω_y ∖ X`, and for
`B ∩ T = ∅`, so that a vertex of `B` on the closed walk is not a vertex of `T`). The paper states that
fact only later, at line 10377, in the argument for the required property, while the description of the
width test that this step formalizes is at line 10308; the fact is the unfolding of `B ⊆ V(C - T)` and
`C ⊆ V(D - X)`, used here through `refinementBags_sub`, which takes the claim as an argument. -/
theorem par_jrst_correctness.step_cover (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk) (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd)
    (hBd : Paper.Statements.par_jrst_correctness.step_B_disjoint) :
    Paper.Statements.par_jrst_correctness.step_cover := by
  intro V _ D Y Θ Ω y T X z Y' Θ' Ω' hdec href
  have h := IsRefinement.data href
  refine ⟨fun B hB B' hB' hne => ?_, ?_⟩
  · -- two strong components of `D - X` that meet are equal, and so are two strong components of `C - T`
    obtain ⟨-, C, hC, hBC, -⟩ := mem_refinementBags.1 hB
    obtain ⟨-, C', hC', hBC', -⟩ := mem_refinementBags.1 hB'
    rw [Finset.disjoint_left]
    intro b hb hb'
    have hCC : C = C' := IsStrongComponent.eq_of_mem hrw hcw hC hC'
      (refinementBags_sub hBd hC hBC b hb).2.2.1 (refinementBags_sub hBd hC' hBC' b hb').2.2.1
    subst hCC
    exact hne (IsStrongComponent.eq_of_mem hrw hcw hBC hBC' hb hb')
  ext v
  rw [Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨B, hB, hvB⟩
    obtain ⟨-, C, hC, hBC, hBΩ⟩ := mem_refinementBags.1 hB
    exact ⟨hBΩ hvB, (refinementBags_sub hBd hC hBC v hvB).2.1⟩
  · rintro ⟨hv, hvX⟩
    have hvD : v ∈ D.verts := (hdec.2.2.1 y h.hy).2 hv
    have hvT : v ∉ T := by
      rcases h.bag_cases hrs hdec with hN | ⟨-, hT⟩
      · exact Finset.disjoint_left.1 hN.1 hv
      · rw [hT]; exact Finset.notMem_empty v
    obtain ⟨C, hC, hvC⟩ := exists_strongComponent hrs (D := D.deleteVerts X)
      (by rw [Digraph.deleteVerts_verts, Finset.mem_sdiff]; exact ⟨hvD, hvX⟩)
    set G := ((D.deleteVerts X).induce C).deleteVerts T with hG
    have hvG : v ∈ G.verts := by
      simp only [hG, Digraph.deleteVerts_verts, Digraph.induce_verts, Finset.mem_sdiff,
        Finset.mem_inter]
      exact ⟨⟨⟨hvD, hvX⟩, hvC⟩, hvT⟩
    obtain ⟨B, hB, hvB⟩ := exists_strongComponent hrs hvG
    have hGD : G.IsSubgraph (D.deleteVerts T) :=
      IsSubgraph.deleteVerts (IsSubgraph.trans (induce_isSubgraph _ C) (deleteVerts_isSubgraph D X)) T
    refine ⟨B, mem_refinementBags.2 ⟨fun b hb => (refinementBags_sub hBd hC hB b hb).1, C, hC, hB, ?_⟩,
      hvB⟩
    intro b hb
    rcases h.bag_cases hrs hdec with hN | ⟨hΩ, -⟩
    · have hvB' : v ∈ (G.induce B).verts := mem_induce_verts.2 ⟨hB.1 hvB, hvB⟩
      have hbB' : b ∈ (G.induce B).verts := mem_induce_verts.2 ⟨hB.1 hb, hb⟩
      obtain ⟨Q₁, hQ₁, hs₁, he₁⟩ := hB.2.1.2 v hvB' b hbB'
      obtain ⟨Q₂, hQ₂, hs₂, he₂⟩ := hB.2.1.2 b hbB' v hvB'
      have hW := IsWalk.mono (IsSubgraph.trans (induce_isSubgraph G B) hGD)
        (IsWalk.concat hcw hQ₁.1 hQ₂.1 he₁ hs₂)
      have := hN.2 _ hW ⟨v, hv, StartsAt.concat hcw hQ₁.1 hQ₂.1 he₁ hs₂ hs₁⟩
        ⟨v, hv, EndsAt.concat hcw hQ₁.1 hQ₂.1 he₁ hs₂ he₂⟩ b
        ((mem_concat he₁ hs₂).2 (Or.inl (EndsAt.mem he₁)))
      rcases Finset.mem_union.1 this with hbT | hbΩ
      · exact absurd hbT (refinementBags_sub hBd hC hB b hb).2.2.2
      · exact hbΩ
    · rw [hΩ]; exact (refinementBags_sub hBd hC hB b hb).1

/-- Line 10380: since `|X| < |Ω_y|`, a vertex of `Ω_y ∖ X` lies in a new bag (`step_cover`); the arcs incident to `y` after the refinement are the arc entering `y` (at most one, the arborescence being an in-tree), with `Θ = T`, and the new arcs, with `Θ = X ∪ (C ∩ T)`. -/
theorem par_jrst_correctness.step_theta_y
    (hcov : Paper.Statements.par_jrst_correctness.step_cover) :
    Paper.Statements.par_jrst_correctness.step_theta_y := by
  intro V _ D Y Θ Ω y T X z Y' Θ' Ω' hdec href
  have h := IsRefinement.data href
  -- since `|X| < |Ω_y|`, some vertex of `Ω_y` is not in `X`, and it lies in a new bag (`step_cover`)
  have hne : (refinementBags D T X (Ω y)).Nonempty := by
    have : ¬ Ω y ⊆ X := fun hs => absurd (Finset.card_le_card hs) (not_le.2 h.hcard)
    obtain ⟨v, hv, hvX⟩ := Finset.not_subset.1 this
    have hv' : v ∈ (refinementBags D T X (Ω y)).biUnion id := by
      rw [(hcov V D Y Θ Ω y T X z Y' Θ' Ω' hdec href).2]; exact Finset.mem_sdiff.2 ⟨hv, hvX⟩
    obtain ⟨B, hB, -⟩ := Finset.mem_biUnion.1 hv'
    exact ⟨B, hB⟩
  refine ⟨hne, ?_⟩
  obtain ⟨r, hr⟩ := hdec.1
  have hinarb := (isArborescence_iff_inArb Y r).1 hr
  ext v
  unfold incidentGuards
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨e, he, hv⟩
    rw [Finset.mem_filter] at he
    rcases h.mem_arcs.1 he.1 with heY | ⟨B, hB, rfl⟩
    · rw [h.Θold e heY] at hv
      have he2 : e.2 = y := he.2.resolve_left (h.leaf e heY)
      rcases h.hT with ⟨x, hxy, rfl⟩ | ⟨hno, -⟩
      · have : e.1 = x := hinarb.tail_unique (show (e.1, y) ∈ Y.arcs by rw [← he2]; exact heY) hxy
        rw [show e = (x, y) from Prod.ext this he2] at hv
        exact Finset.mem_union_left _ hv
      · exact absurd (by rw [← he2]; exact heY) (hno e.1)
    · obtain ⟨C, -, -, hΘ⟩ := h.Θnew B hB
      rw [hΘ] at hv
      rcases Finset.mem_union.1 hv with hv | hv
      · exact Finset.mem_union_right _ hv
      · exact Finset.mem_union_left _ (Finset.mem_inter.1 hv).2
  · intro hv
    rcases Finset.mem_union.1 hv with hvT | hvX
    · rcases h.hT with ⟨x, hxy, rfl⟩ | ⟨-, rfl⟩
      · refine ⟨(x, y), Finset.mem_filter.2 ⟨h.mem_arcs.2 (Or.inl hxy), Or.inr rfl⟩, ?_⟩
        rw [h.Θold _ hxy]; exact hvT
      · exact absurd hvT (Finset.notMem_empty v)
    · obtain ⟨B, hB⟩ := hne
      obtain ⟨C, -, -, hΘ⟩ := h.Θnew B hB
      refine ⟨(y, z B), Finset.mem_filter.2 ⟨h.mem_arcs.2 (Or.inr ⟨B, hB, rfl⟩), Or.inl rfl⟩, ?_⟩
      rw [hΘ]; exact Finset.mem_union_left _ hvX

/-- Line 10382: the new vertices are leaves below `y`, and the new bags together with `Ω_y ∩ X` make up `Ω_y` (`step_cover`). Tacit uses: reachability in the refined arborescence (every vertex reaches itself, `sec_prelim_digraphs.reach_self`; transitivity, `sec_prelim_digraphs.reach_iff_walk`, `sec_prelim_digraphs.concat_wd`). -/
theorem par_jrst_correctness.step_later_iterations
    (hcov : Paper.Statements.par_jrst_correctness.step_cover) (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk) (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.par_jrst_correctness.step_later_iterations := by
  intro V _ D Y Θ Ω y T X z Y' Θ' Ω' hdec href
  have h := IsRefinement.data href
  refine ⟨fun u hu huy => ?_, fun e he => ?_⟩
  · unfold incidentGuards
    have hfilt : Y'.arcs.filter (fun e => e.1 = u ∨ e.2 = u) = Y.arcs.filter (fun e => e.1 = u ∨ e.2 = u) := by
      ext e
      rw [Finset.mem_filter, Finset.mem_filter, h.mem_arcs]
      constructor
      · rintro ⟨heY | ⟨B, hB, rfl⟩, hinc⟩
        · exact ⟨heY, hinc⟩
        · rcases hinc with h1 | h2
          · exact absurd h1.symm huy
          · exact absurd (show z B ∈ Y.verts by simp only at h2; rw [h2]; exact hu) (h.znew B hB)
      · rintro ⟨heY, hinc⟩; exact ⟨Or.inl heY, hinc⟩
    rw [hfilt]
    refine Finset.biUnion_congr rfl (fun e he => ?_)
    exact h.Θold e (Finset.mem_filter.1 he).1
  · have he2 : e.2 ∈ Y.verts := (Y.arcs_sub e he).2
    classical
    ext v
    simp only [Finset.mem_biUnion]
    unfold subtreeBelow
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨w, ⟨hw, hrw'⟩, hvw⟩
      rcases (h.reach hrs hrw hcw he2).1 hrw' with hr | ⟨B, hB, rfl, hr⟩
      · have hwY := Reachable.mem_verts_right hr
        by_cases hwy : w = y
        · subst hwy
          rw [h.Ωy] at hvw
          exact ⟨w, ⟨hwY, hr⟩, (Finset.mem_inter.1 hvw).1⟩
        · rw [h.Ωold w hwY hwy] at hvw
          exact ⟨w, ⟨hwY, hr⟩, hvw⟩
      · rw [h.Ωz B hB] at hvw
        obtain ⟨-, C, -, -, hBΩ⟩ := mem_refinementBags.1 hB
        exact ⟨y, ⟨h.hy, hr⟩, hBΩ hvw⟩
    · rintro ⟨w, ⟨hw, hrw''⟩, hvw⟩
      have hrw' : Reachable Y' e.2 w := (h.reach hrs hrw hcw he2).2 (Or.inl hrw'')
      by_cases hwy : w = y
      · subst hwy
        by_cases hvX : v ∈ X
        · refine ⟨w, ⟨h.sub.1 hw, hrw'⟩, ?_⟩
          rw [h.Ωy]; exact Finset.mem_inter.2 ⟨hvw, hvX⟩
        · have hv' : v ∈ (refinementBags D T X (Ω w)).biUnion id := by
            rw [(hcov V D Y Θ Ω w T X z Y' Θ' Ω' hdec href).2]; exact Finset.mem_sdiff.2 ⟨hvw, hvX⟩
          obtain ⟨B, hB, hvB⟩ := Finset.mem_biUnion.1 hv'
          refine ⟨z B, ⟨h.mem_verts.2 (Or.inr ⟨B, hB, rfl⟩),
            (h.reach hrs hrw hcw he2).2 (Or.inr ⟨B, hB, rfl, hrw''⟩)⟩, ?_⟩
          rw [h.Ωz B hB]; exact hvB
      · refine ⟨w, ⟨h.sub.1 hw, hrw'⟩, ?_⟩
        rw [h.Ωold w hw hwy]; exact hvw

/-- Lines 10304-10309 (tacit; the paper takes it from the proofs of [Johnson2001, (3.3)] and [CLMS22, Theorem 2.17]). The refined triple: the new vertices are leaves (in-tree characterization); the bags are non-empty and partition `V(D)` (`step_B_disjoint`, and `step_cover`: the new bags are pairwise disjoint and cover `Ω_y ∖ X`); the unions below old arcs are unchanged (`step_later_iterations`); for a new arc `y z_B`, a walk of `D - (X ∪ (C ∩ T))` between vertices of `B` stays in `C` (`C` is `X`-normal by `sc_normal_iff_component`), hence avoids `T ∪ X`, hence stays in `B` (`B` is a strong component of `D - (T ∪ X)` by `step_B_component`, hence `(T ∪ X)`-normal by `sc_normal_iff_component`). The paper gives no argument for this claim; these hypotheses are the formalization's argument, modelled on CLMS22's proof of their Theorem 2.17. Tacit uses: every vertex reaches itself (`sec_prelim_digraphs.reach_self`), and reachability in the refined arborescence is transitive (`sec_prelim_digraphs.reach_iff_walk`, `sec_prelim_digraphs.concat_wd`). -/
theorem par_jrst_correctness.refinement_is_decomp
    (hsc : Paper.Statements.par_jrst_correctness.sc_normal_iff_component)
    (hBd : Paper.Statements.par_jrst_correctness.step_B_disjoint)
    (hBc : Paper.Statements.par_jrst_correctness.step_B_component)
    (hli : Paper.Statements.par_jrst_correctness.step_later_iterations)
    (hcov : Paper.Statements.par_jrst_correctness.step_cover) (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk) (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.par_jrst_correctness.refinement_is_decomp := by
  refine ⟨fun V _ D Y Θ Ω hD ⟨y₀, hYv, hYa, hΩ⟩ => ?_, fun V _ D Y Θ Ω y T X z Y' Θ' Ω' hdec href => ?_⟩
  · -- the trivial decomposition
    have harb : IsArborescence Y y₀ := by
      rw [isArborescence_iff_inArb]
      refine ⟨by rw [hYv]; exact Finset.mem_singleton_self _, fun u hu => ?_, ?_, fun u hu hne => ?_⟩
      · rw [hYv, Finset.mem_singleton] at hu; subst hu
        exact Reachable.refl hrs (by rw [hYv]; exact Finset.mem_singleton_self _)
      · unfold Digraph.inDeg; rw [hYa]; rfl
      · rw [hYv, Finset.mem_singleton] at hu; exact absurd hu hne
    refine ⟨⟨y₀, harb⟩, fun e he => ?_, fun u hu => ?_, fun u hu u' hu' hne => ?_, fun v hv => ?_,
      fun e he => ?_⟩
    · rw [hYa] at he; exact absurd he (Finset.notMem_empty e)
    · rw [hYv, Finset.mem_singleton] at hu; subst hu; rw [hΩ]; exact ⟨hD, subset_rfl⟩
    · rw [hYv, Finset.mem_singleton] at hu hu'; exact absurd (hu.trans hu'.symm) hne
    · exact ⟨y₀, by rw [hYv]; exact Finset.mem_singleton_self _, by rw [hΩ]; exact hv⟩
    · rw [hYa] at he; exact absurd he (Finset.notMem_empty e)
  · have h := IsRefinement.data href
    obtain ⟨r, hr⟩ := hdec.1
    have hinarb := (isArborescence_iff_inArb Y r).1 hr
    have hrY : r ∈ Y.verts := hinarb.1
    -- the arborescence `Y'`
    have harb : IsArborescence Y' r := by
      rw [isArborescence_iff_inArb]
      refine ⟨h.sub.1 hrY, fun u hu => ?_, by rw [h.inDeg_old hrY]; exact hinarb.2.2.1,
        fun u hu hur => ?_⟩
      · rcases h.mem_verts.1 hu with hu | ⟨B, hB, rfl⟩
        · exact Reachable.mono h.sub (hinarb.2.1 u hu)
        · exact (h.reach hrs hrw hcw hrY).2 (Or.inr ⟨B, hB, rfl, hinarb.2.1 y h.hy⟩)
      · rcases h.mem_verts.1 hu with hu | ⟨B, hB, rfl⟩
        · rw [h.inDeg_old hu]; exact hinarb.2.2.2 u hu hur
        · exact h.inDeg_new hB
    have hdisjB : ∀ B ∈ refinementBags D T X (Ω y), ∀ b ∈ B, b ∉ X := by
      intro B hB b hb
      obtain ⟨-, C₀, hC₀, hB₀, -⟩ := mem_refinementBags.1 hB
      exact fun hbX => Finset.disjoint_left.1 (hBd V D X T C₀ B hC₀ hB₀) hb (Finset.mem_union_right _ hbX)
    have hBΩ : ∀ B ∈ refinementBags D T X (Ω y), B ⊆ Ω y := by
      intro B hB
      obtain ⟨-, C₀, -, -, hBΩ⟩ := mem_refinementBags.1 hB
      exact hBΩ
    refine ⟨⟨r, harb⟩, fun e he => ?_, fun u hu => ?_, fun u hu u' hu' hne => ?_, fun v hv => ?_,
      fun e he => ?_⟩
    · -- the sets `Θ'_e` are sets of vertices of `D`
      rcases h.mem_arcs.1 he with heY | ⟨B, hB, rfl⟩
      · rw [h.Θold e heY]; exact hdec.2.1 e heY
      · obtain ⟨C, hC, -, hΘ⟩ := h.Θnew B hB
        rw [hΘ]
        refine Finset.union_subset h.hXD (fun v hv => ?_)
        have := hC.1 (Finset.mem_inter.1 hv).1
        rw [Digraph.deleteVerts_verts, Finset.mem_sdiff] at this
        exact this.1
    · -- the bags are non-empty sets of vertices of `D`
      rcases h.bag_cases' hu with ⟨hu, -, hΩu⟩ | ⟨-, hΩu⟩ | ⟨B, hB, -, hΩu⟩
      · rw [hΩu]; exact hdec.2.2.1 u hu
      · rw [hΩu, Finset.inter_comm]
        exact ⟨h.hXΩ, Finset.inter_subset_right.trans (hdec.2.2.1 y h.hy).2⟩
      · obtain ⟨hBD, C₀, -, hB₀, -⟩ := mem_refinementBags.1 hB
        rw [hΩu]; exact ⟨IsStrongComponent.nonempty hB₀, hBD⟩
    · -- the bags are pairwise disjoint
      have hold : ∀ w ∈ Y.verts, w ≠ y → ∀ B ∈ refinementBags D T X (Ω y), Disjoint (Ω w) B :=
        fun w hw hwy B hB => Disjoint.mono_right (hBΩ B hB) (hdec.2.2.2.1 w hw y h.hy hwy)
      have holdy : ∀ w ∈ Y.verts, w ≠ y → Disjoint (Ω w) (Ω y ∩ X) :=
        fun w hw hwy => Disjoint.mono_right Finset.inter_subset_left (hdec.2.2.2.1 w hw y h.hy hwy)
      have hyB : ∀ B ∈ refinementBags D T X (Ω y), Disjoint (Ω y ∩ X) B := by
        intro B hB
        rw [Finset.disjoint_left]
        intro v hv hvB
        exact hdisjB B hB v hvB (Finset.mem_inter.1 hv).2
      rcases h.bag_cases' hu with ⟨hu, huy, hΩu⟩ | ⟨huy, hΩu⟩ | ⟨B, hB, huB, hΩu⟩ <;>
        rcases h.bag_cases' hu' with ⟨hu', hu'y, hΩu'⟩ | ⟨hu'y, hΩu'⟩ | ⟨B', hB', hu'B, hΩu'⟩ <;>
        rw [hΩu, hΩu']
      · exact hdec.2.2.2.1 u hu u' hu' hne
      · exact holdy u hu huy
      · exact hold u hu huy B' hB'
      · exact (holdy u' hu' hu'y).symm
      · exact absurd (huy.trans hu'y.symm) hne
      · exact hyB B' hB'
      · exact (hold u' hu' hu'y B hB).symm
      · exact (hyB B hB).symm
      · exact (hcov V D Y Θ Ω y T X z Y' Θ' Ω' hdec href).1 B hB B' hB'
          (fun hBB => hne (by rw [huB, hu'B, hBB]))
    · -- the bags cover `V(D)`
      obtain ⟨u, hu, hvu⟩ := hdec.2.2.2.2.1 v hv
      by_cases huy : u = y
      · subst huy
        by_cases hvX : v ∈ X
        · exact ⟨u, h.sub.1 hu, by rw [h.Ωy]; exact Finset.mem_inter.2 ⟨hvu, hvX⟩⟩
        · have hv' : v ∈ (refinementBags D T X (Ω u)).biUnion id := by
            rw [(hcov V D Y Θ Ω u T X z Y' Θ' Ω' hdec href).2]; exact Finset.mem_sdiff.2 ⟨hvu, hvX⟩
          obtain ⟨B, hB, hvB⟩ := Finset.mem_biUnion.1 hv'
          exact ⟨z B, h.mem_verts.2 (Or.inr ⟨B, hB, rfl⟩), by rw [h.Ωz B hB]; exact hvB⟩
      · exact ⟨u, h.sub.1 hu, by rw [h.Ωold u hu huy]; exact hvu⟩
    · -- normality
      rcases h.mem_arcs.1 he with heY | ⟨B, hB, rfl⟩
      · rw [h.Θold e heY, (hli V D Y Θ Ω y T X z Y' Θ' Ω' hdec href).2 e heY]
        exact hdec.2.2.2.2.2 e heY
      · rw [h.subtree_new hrs hB, Finset.singleton_biUnion, h.Ωz B hB]
        obtain ⟨C, hC, hBC, hΘ⟩ := h.Θnew B hB
        rw [hΘ]
        obtain ⟨hBD, C₀, hC₀, hB₀, -⟩ := mem_refinementBags.1 hB
        have hCD : C ⊆ D.verts := fun v hv => by
          have := hC.1 hv
          rw [Digraph.deleteVerts_verts, Finset.mem_sdiff] at this
          exact this.1
        have hCn : IsNormal D X C := ((hsc V D X C hCD).2 hC).2
        have hBn : IsNormal D (T ∪ X) B := ((hsc V D (T ∪ X) B hBD).2 (hBc V D X T C₀ B hC₀ hB₀)).2
        have hBdisj := hBd V D X T C₀ B hC₀ hB₀
        refine ⟨?_, fun W hW hs he v hv => ?_⟩
        · rw [Finset.disjoint_left]
          intro b hb hbΘ
          rcases Finset.mem_union.1 hbΘ with hbX | hbCT
          · exact Finset.disjoint_left.1 hBdisj hb (Finset.mem_union_right _ hbX)
          · exact Finset.disjoint_left.1 hBdisj hb (Finset.mem_union_left _ (Finset.mem_inter.1 hbCT).2)
        · obtain ⟨hWD, hWav⟩ := isWalk_deleteVerts_iff.1 hW
          have hWX : IsWalk (D.deleteVerts X) W :=
            isWalk_deleteVerts_iff.2 ⟨hWD, fun w hw hwX => hWav w hw (Finset.mem_union_left _ hwX)⟩
          obtain ⟨b₁, hb₁, hs₁⟩ := hs
          obtain ⟨b₂, hb₂, he₂⟩ := he
          have hWC : ∀ w ∈ W, w ∈ C := by
            intro w hw
            have := hCn.2 W hWX ⟨b₁, hBC hb₁, hs₁⟩ ⟨b₂, hBC hb₂, he₂⟩ w hw
            rcases Finset.mem_union.1 this with hwX | hwC
            · exact absurd (Finset.mem_union_left _ hwX) (hWav w hw)
            · exact hwC
          have hWTX : IsWalk (D.deleteVerts (T ∪ X)) W := by
            refine isWalk_deleteVerts_iff.2 ⟨hWD, fun w hw hwTX => ?_⟩
            rcases Finset.mem_union.1 hwTX with hwT | hwX
            · exact hWav w hw (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hWC w hw, hwT⟩))
            · exact hWav w hw (Finset.mem_union_left _ hwX)
          have := hBn.2 W hWTX ⟨b₁, hb₁, hs₁⟩ ⟨b₂, hb₂, he₂⟩ v hv
          rcases Finset.mem_union.1 this with hvTX | hvB
          · exfalso
            rcases Finset.mem_union.1 hvTX with hvT | hvX
            · exact hWav v hv (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hWC v hv, hvT⟩))
            · exact hWav v hv (Finset.mem_union_left _ hvX)
          · exact Finset.mem_union_right _ hvB

/-- Lines 10376-10382, by induction along the iterations of the width test: every triple it builds is an arboreal decomposition (`refinement_is_decomp`) with the required property (`step_theta_y`, `step_B_component`, `step_later_iterations`). The stopping condition is not needed. The step `step_B_disjoint` (lines 10377-10378), which the paper states in this argument, is used through `step_B_component` and is kept as a hypothesis. Tacit use: the subtree below a new arc `y z_B` is `{z_B}` (`z_B` reaches itself, `sec_prelim_digraphs.reach_self`). -/
theorem par_jrst_correctness.width_test_property
    (hrd : Paper.Statements.par_jrst_correctness.refinement_is_decomp)
    (hth : Paper.Statements.par_jrst_correctness.step_theta_y)
    (hBc : Paper.Statements.par_jrst_correctness.step_B_component)
    (hli : Paper.Statements.par_jrst_correctness.step_later_iterations)
    (_hBd : Paper.Statements.par_jrst_correctness.step_B_disjoint) (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) :
    Paper.Statements.par_jrst_correctness.width_test_property := by
  intro V _ D m Y Θ Ω hD hbuild hstop
  clear hstop
  suffices IsArborealDecomp D Y Θ Ω ∧ HasComponentProperty D Y Θ Ω from this.2
  induction hbuild with
  | start Y Θ Ω htriv =>
    refine ⟨hrd.1 V D Y Θ Ω hD htriv, fun e he => ?_⟩
    obtain ⟨y₀, -, hYa, -⟩ := htriv
    rw [hYa] at he; exact absurd he (Finset.notMem_empty e)
  | step Y Θ Ω Y' Θ' Ω' _ hstep ih =>
    obtain ⟨y, T, X, z, href, -⟩ := hstep
    have h := IsRefinement.data href
    refine ⟨hrd.2 V D Y Θ Ω y T X z Y' Θ' Ω' ih.1 href, fun e he => ?_⟩
    have hli' := hli V D Y Θ Ω y T X z Y' Θ' Ω' ih.1 href
    rcases h.mem_arcs.1 he with heY | ⟨B, hB, rfl⟩
    · rw [hli'.1 e.1 (Y.arcs_sub e heY).1 (h.leaf e heY), hli'.2 e heY]
      exact ih.2 e heY
    · rw [h.subtree_new hrs hB, Finset.singleton_biUnion, h.Ωz B hB]
      show IsStrongComponent (D.deleteVerts (incidentGuards Y' Θ' y)) B
      rw [(hth V D Y Θ Ω y T X z Y' Θ' Ω' ih.1 href).2]
      obtain ⟨-, C₀, hC₀, hB₀, -⟩ := mem_refinementBags.1 hB
      exact hBc V D X T C₀ B hC₀ hB₀

/-- Line 10315: number the arcs leaving `y` by the position of `S_i` in a topological order of the strong components of `D - Θ^y` (`sec_prelim_textbook.strong_component_order`); the sets `S_i` are pairwise disjoint (subtrees below distinct children are disjoint), so the numbering is injective. -/
theorem par_jrst_correctness.numbering_exists
    (hord : Paper.Statements.sec_prelim_textbook.strong_component_order) :
    Paper.Statements.par_jrst_correctness.numbering_exists := by
  intro V _ D Y Θ Ω y hdec hy hcomp
  classical
  obtain ⟨r, hr⟩ := hdec.1
  have hinarb := (isArborescence_iff_inArb Y r).1 hr
  obtain ⟨Ks, -, hmem, hK⟩ := hord V (D.deleteVerts (incidentGuards Y Θ y))
  set S : ℕ × ℕ → Finset V := fun e => (subtreeBelow Y e).biUnion Ω with hSdef
  have hSK : ∀ e ∈ Y.arcs, e.1 = y → S e ∈ Ks := fun e he hey => (hmem _).2 (hcomp e he hey)
  -- the unions below two distinct arcs leaving `y` are disjoint
  have hdisj : ∀ e ∈ Y.arcs, ∀ e' ∈ Y.arcs, e.1 = y → e'.1 = y → e ≠ e' → Disjoint (S e) (S e') := by
    intro e he e' he' hey he'y hne
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [hSdef, Finset.mem_biUnion] at hv hv'
    obtain ⟨u, hu, hvu⟩ := hv
    obtain ⟨u', hu', hvu'⟩ := hv'
    unfold subtreeBelow at hu hu'
    rw [Finset.mem_filter] at hu hu'
    by_cases huu : u = u'
    · subst huu
      have h1 : (y, e.2) ∈ Y.arcs := by rw [← hey]; exact he
      have h2 : (y, e'.2) ∈ Y.arcs := by rw [← he'y]; exact he'
      have h12 : e.2 ≠ e'.2 := fun h => hne (Prod.ext (hey.trans he'y.symm) h)
      exact hinarb.reach_disjoint h1 h2 h12 hu.2 hu'.2
    · exact Finset.disjoint_left.1 (hdec.2.2.2.1 u hu.1 u' hu'.1 huu) hvu hvu'
  refine ⟨fun e => Ks.idxOf (S e), fun e he e' he' heq => ?_, fun e he e' he' hey he'y hlt a ha hab => ?_⟩
  · obtain ⟨he, hey⟩ := he
    obtain ⟨he', he'y⟩ := he'
    have hSS : S e = S e' := (List.idxOf_inj (hSK e he hey)).1 heq
    by_contra hne
    have hd := hdisj e he e' he' hey he'y hne
    rw [hSS, Finset.disjoint_self_iff_empty] at hd
    exact (IsStrongComponent.nonempty (hcomp e' he' he'y)).ne_empty hd
  · have hi := List.idxOf_lt_length_of_mem (hSK e he hey)
    have hj := List.idxOf_lt_length_of_mem (hSK e' he' he'y)
    have hKi : Ks[Ks.idxOf (S e)] = S e := List.getElem_idxOf hi
    have hKj : Ks[Ks.idxOf (S e')] = S e' := List.getElem_idxOf hj
    have ha2 := (hcomp e he hey).1 hab.1
    have ha1 := (hcomp e' he' he'y).1 hab.2
    rw [Digraph.deleteVerts_verts, Finset.mem_sdiff] at ha1 ha2
    have haG : a ∈ (D.deleteVerts (incidentGuards Y Θ y)).arcs :=
      Digraph.mem_deleteVerts_arcs.2 ⟨ha, ha1.2, ha2.2⟩
    have := hK (Ks.idxOf (S e')) (Ks.idxOf (S e)) hj hi (Nat.ne_of_gt hlt) a haG
      (by rw [hKj]; exact hab.2) (by rw [hKi]; exact hab.1)
    exact absurd hlt (not_lt.2 this.le)

/-- `fig:jrst-example` (b), by computation; each union below an arc is closed under the arcs of `D - Θ_e`. Tacit uses for the reachability in the drawn arborescence: every vertex reaches itself (`sec_prelim_digraphs.reach_self`), and reachability is transitive (`sec_prelim_digraphs.reach_iff_walk`, `sec_prelim_digraphs.concat_wd`). -/
theorem fig_jrst_example.decomp (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk) (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.fig_jrst_example.decomp := by
  have harb : IsArborescence jrstExY 0 := by
    rw [isArborescence_iff_inArb]
    refine ⟨by decide, fun y hy => ?_, by decide, by decide⟩
    have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by simpa [jrstExY] using hy
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact Reachable.refl hrs (by decide)
    · exact Reachable.of_arc (by decide)
    · exact Reachable.arc_trans hrw hcw (v := 1) (by decide) (Reachable.of_arc (by decide))
    · exact Reachable.of_arc (by decide)
    · exact Reachable.arc_trans hrw hcw (v := 3) (by decide) (Reachable.of_arc (by decide))
  refine ⟨⟨⟨0, harb⟩, by decide, by decide, by decide, by decide, fun e he => ?_⟩,
    by decide⟩
  rcases jrstExY_arcs_cases he with rfl | rfl | rfl | rfl
  · rw [jrstEx_subtree_01 hrs]; exact isNormal_of_closed (by decide) (by decide)
  · rw [jrstEx_subtree_12 hrs]; exact isNormal_of_closed (by decide) (by decide)
  · rw [jrstEx_subtree_03 hrs]; exact isNormal_of_closed (by decide) (by decide)
  · rw [jrstEx_subtree_34 hrs]; exact isNormal_of_closed (by decide) (by decide)

/-- `fig:jrst-example` (caption), by computation, with `fig_jrst_example.decomp` for the decomposition itself. Tacit use: every vertex reaches itself (`sec_prelim_digraphs.reach_self`), for the subtrees and the strongly connected sets of the figure. -/
theorem fig_jrst_example.nice (hdec : Paper.Statements.fig_jrst_example.decomp) (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) :
    Paper.Statements.fig_jrst_example.nice := by
  have hcomp : ∀ e ∈ jrstExY.arcs, IsStrongComponent (jrstExD.deleteVerts (jrstExTheta e))
      ((subtreeBelow jrstExY e).biUnion jrstExOmega) := by
    intro e he
    rcases jrstExY_arcs_cases he with rfl | rfl | rfl | rfl
    · rw [jrstEx_subtree_01 hrs]
      refine isStrongComponent_of_closed (by decide) ?_ (by decide)
      exact isStronglyConnected_of_verts_pair hrs (a := 0) (b := 1) (by decide) (by decide) (by decide)
    · rw [jrstEx_subtree_12 hrs]
      refine isStrongComponent_of_closed (by decide) ?_ (by decide)
      exact isStronglyConnected_of_verts_singleton hrs (a := 1) (by decide)
    · rw [jrstEx_subtree_03 hrs]
      refine isStrongComponent_of_closed (by decide) ?_ (by decide)
      exact isStronglyConnected_of_verts_pair hrs (a := 2) (b := 3) (by decide) (by decide) (by decide)
    · rw [jrstEx_subtree_34 hrs]
      refine isStrongComponent_of_closed (by decide) ?_ (by decide)
      exact isStronglyConnected_of_verts_singleton hrs (a := 2) (by decide)
  exact ⟨hcomp, hdec.1, hcomp, by decide⟩

/-- `fig:jrst-example` (caption): either order of the two arcs leaving the root is violated by `ab` or `ba`. Tacit use: every vertex reaches itself (`sec_prelim_digraphs.reach_self`), for the subtrees below the two arcs. -/
theorem fig_jrst_example.no_numbering (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) : Paper.Statements.fig_jrst_example.no_numbering := by
  have h1 : (subtreeBelow jrstExY (0, 1)).biUnion jrstExOmega = {0, 1} := by
    rw [jrstEx_subtree_01 hrs]; decide
  have h3 : (subtreeBelow jrstExY (0, 3)).biUnion jrstExOmega = {2, 3} := by
    rw [jrstEx_subtree_03 hrs]; decide
  refine ⟨h1, h3, by decide, by decide, ?_⟩
  rintro ⟨σ, hinj, hc⟩
  have hne : σ (0, 1) ≠ σ (0, 3) := fun h =>
    absurd (hinj (show (0, 1) ∈ {e | e ∈ jrstExY.arcs ∧ e.1 = 0} from ⟨by decide, rfl⟩)
      (show (0, 3) ∈ {e | e ∈ jrstExY.arcs ∧ e.1 = 0} from ⟨by decide, rfl⟩) h) (by decide)
  rcases lt_or_gt_of_ne hne with h | h
  · exact hc (0, 1) (by decide) (0, 3) (by decide) rfl rfl h (2, 1) (by decide)
      ⟨by rw [h1]; decide, by rw [h3]; decide⟩
  · exact hc (0, 3) (by decide) (0, 1) (by decide) rfl rfl h (1, 2) (by decide)
      ⟨by rw [h3]; decide, by rw [h1]; decide⟩

/-- Line 10317: (1) three isolated vertices with the bags `{0}` and `{1, 2}` below the arc `01`; (2) `fig:jrst-example`, where `S_1 = {a', a}` meets `Θ_{e_2} = {a}`. Tacit use in (1): every vertex reaches itself (`sec_prelim_digraphs.reach_self`). -/
theorem par_jrst_correctness.general_fail (hdec : Paper.Statements.fig_jrst_example.decomp)
    (hnn : Paper.Statements.fig_jrst_example.no_numbering) (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) :
    Paper.Statements.par_jrst_correctness.general_fail := by
  -- (1) three isolated vertices, with the arborescence `0 → 1` and the bags `{0}`, `{1, 2}`
  have hex2 : IsArborealDecomp exD3 exY2 (fun _ => ∅) exΩ2 := by
    have harb : IsArborescence exY2 0 := by
      rw [isArborescence_iff_inArb]
      refine ⟨by decide, fun y hy => ?_, by decide, by decide⟩
      have : y = 0 ∨ y = 1 := by simpa [exY2] using hy
      rcases this with rfl | rfl
      · exact Reachable.refl hrs (by decide)
      · exact Reachable.of_arc (by decide)
    refine ⟨⟨0, harb⟩, by decide, by decide, by decide, by decide, fun e he => ?_⟩
    have : e = (0, 1) := by simpa [exY2] using he
    subst this
    rw [exY2_subtree hrs]
    exact isNormal_of_closed (by decide) (by decide)
  refine ⟨⟨exD3, exY2, fun _ => ∅, exΩ2, hex2, (0, 1), by decide, ?_⟩,
    ⟨jrstExD, jrstExY, jrstExTheta, jrstExOmega, hdec.1, (0, 1), by decide, (0, 3), by decide, rfl,
      by decide, ?_⟩⟩
  · rw [exY2_subtree hrs]
    rintro ⟨-, hr⟩
    have h12 := hr 1 (by decide) 2 (by decide)
    have hcl : ∀ a ∈ (exD3.induce (({1} : Finset ℕ).biUnion exΩ2)).arcs, a.1 ∈ ({1} : Finset ℕ) →
        a.2 ∈ ({1} : Finset ℕ) := by decide
    exact absurd (mem_of_reachable_closed hcl h12 (by decide)) (by decide)
  · rw [hnn.1]; decide

/-- Line 10323, with the example of `fig:jrst-example`. -/
theorem par_jrst_correctness.predecomp_insufficient (hdec : Paper.Statements.fig_jrst_example.decomp)
    (hnice : Paper.Statements.fig_jrst_example.nice)
    (hnn : Paper.Statements.fig_jrst_example.no_numbering) :
    Paper.Statements.par_jrst_correctness.predecomp_insufficient := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, -⟩ := hdec
  refine ⟨jrstExD, jrstExY, jrstExTheta, jrstExOmega,
    ⟨h1, h2, fun y hy => (h3 y hy).2, h4, h5, h6⟩, hnice.1, 0, by decide,
    ⟨(0, 1), by decide, (0, 3), by decide, rfl, rfl, by decide, by rw [hnn.1]; decide⟩, hnn.2.2.2.2⟩

/-- Line 10383: the decomposition of `fig:jrst-example` is nice, and it lacks the required property, since otherwise the numbering of line 10315 (`numbering_exists`) would exist at the root, contradicting `fig_jrst_example.no_numbering`. -/
theorem par_jrst_correctness.not_from_nice (hdec : Paper.Statements.fig_jrst_example.decomp)
    (hnice : Paper.Statements.fig_jrst_example.nice)
    (hnn : Paper.Statements.fig_jrst_example.no_numbering)
    (hnum : Paper.Statements.par_jrst_correctness.numbering_exists) :
    Paper.Statements.par_jrst_correctness.not_from_nice := by
  refine ⟨jrstExD, jrstExY, jrstExTheta, jrstExOmega, hnice.2, hdec.2, fun hprop => hnn.2.2.2.2 ?_⟩
  refine hnum ℕ jrstExD jrstExY jrstExTheta jrstExOmega 0 hdec.1 (by decide) (fun e he he1 => ?_)
  have := hprop e he
  rwa [he1] at this

/-- Line 10198: on the digraph with one vertex, the function with `β(∅) = V(D)` and `β({v}) = ∅` is a "haven" of order `2` when the empty set counts as a strong component of the vertexless digraph, while `dtw(D) = 0 < 2 - 1` (the one-node decomposition has width `0`, and `dtw` is at most the width of every decomposition: tacit use of `def_dtw.wd`). Tacit use: the vertex reaches itself (`sec_prelim_digraphs.reach_self`). -/
theorem sec_algorithms.nonempty_components_required (hdtw : Paper.Statements.def_dtw.wd) (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) :
    Paper.Statements.sec_algorithms.nonempty_components_required := by
  classical
  refine ⟨pt0, fun Z => if 0 ∈ Z then ∅ else {0}, ⟨fun Z hZ _ => ?_, fun Z Z' hZ hZ' _ => ?_⟩, ?_⟩
  · have hZ' : Z = ∅ ∨ Z = {0} := Finset.subset_singleton_iff.1 hZ
    rcases hZ' with rfl | rfl
    · left
      simp only [Finset.notMem_empty, ite_false, Digraph.deleteVerts_empty]
      refine isStrongComponent_of_closed (by decide) ?_ (by decide)
      exact isStronglyConnected_of_verts_singleton hrs (a := 0) (by decide)
    · right
      simp only [Finset.mem_singleton, ite_true]
      exact ⟨by decide, trivial⟩
  · by_cases h0 : 0 ∈ Z
    · simp only [h0, ite_true]; exact Finset.empty_subset _
    · have hZe : Z = ∅ := by
        rcases Finset.subset_singleton_iff.1 hZ with h | h
        · exact h
        · rw [h] at h0; exact absurd (Finset.mem_singleton_self 0) h0
      subst hZe
      have : Z' = ∅ := Finset.subset_empty.1 hZ'
      subst this
      exact subset_rfl
  · have := dtw_le_width hdtw (isArborealDecomp_pt0 hrs)
    have hw : decompWidth pt0 (fun _ => (∅ : Finset ℕ)) (fun _ => {0}) = 0 := by decide
    rw [hw] at this
    linarith

end Paper.Proofs
