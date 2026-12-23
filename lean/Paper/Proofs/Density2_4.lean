import Paper.Statements.Density
import Paper.Lib.Density2

/-!
# Proofs of Section 6 (`sec:density`): second half of the density theorem and corollaries, part 4

The claims of the caption of `fig:residual-clock` about the drawn instance, checked by evaluation
(`decide`) on the explicit digraph, chain of cuts and times of `Paper.Defs.fig_residual_clock`; the
minimality of `𝓡` is shown with a separating vertex for each arc of a row outside the columns.
-/

open Paper.Defs Paper.Statements

namespace Paper.Proofs

theorem fig_residual_clock.shared_arc : Paper.Statements.fig_residual_clock.shared_arc := by
  unfold Paper.Statements.fig_residual_clock.shared_arc
  decide

theorem fig_residual_clock.hits : Paper.Statements.fig_residual_clock.hits := by
  unfold Paper.Statements.fig_residual_clock.hits
  decide

theorem fig_residual_clock.row_arcs_raise : Paper.Statements.fig_residual_clock.row_arcs_raise := by
  unfold Paper.Statements.fig_residual_clock.row_arcs_raise
  decide

theorem fig_residual_clock.column_arcs : Paper.Statements.fig_residual_clock.column_arcs := by
  unfold Paper.Statements.fig_residual_clock.column_arcs
  decide

theorem fig_residual_clock.cycle : Paper.Statements.fig_residual_clock.cycle := by
  unfold Paper.Statements.fig_residual_clock.cycle
  refine ⟨⟨by decide, ⟨⟨by decide, by decide, by decide⟩, by decide⟩, 13, 1, rfl, rfl, by decide⟩, ?_⟩
  rintro ⟨t, -, ht⟩
  have h1 := ht (1, 2) (by decide)
  have h2 := ht (2, 3) (by decide)
  have h3 := ht (3, 4) (by decide)
  have h4 := ht (4, 11) (by decide)
  have h5 := ht (11, 7) (by decide)
  have h6 := ht (7, 8) (by decide)
  have h7 := ht (8, 9) (by decide)
  have h8 := ht (9, 13) (by decide)
  have h9 := ht (13, 1) (by decide)
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
  omega

theorem fig_residual_clock.Q_minimal : Paper.Statements.fig_residual_clock.Q_minimal := by
  unfold Paper.Statements.fig_residual_clock.Q_minimal
  refine ⟨⟨by unfold IsPath IsWalk; decide, ?_⟩, ⟨by unfold IsPath IsWalk; decide, ?_⟩, ?_⟩
  · intro a ha b hb hab
    simp only [Paper.Defs.fig_residual_clock.R, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact absurd rfl hab | decide
  · intro a ha b hb hab
    simp only [Paper.Defs.fig_residual_clock.Q, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | decide
  · intro e he heQ
    have key : ∀ e ∈ (linkGraph Paper.Defs.fig_residual_clock.R).arcs,
        e ∉ (linkGraph Paper.Defs.fig_residual_clock.Q).arcs →
        (∀ x ∈ starts Paper.Defs.fig_residual_clock.R, x ≠ (Paper.Lib.Density2.figSep e).1 →
          x ∈ (Paper.Lib.Density2.figSep e).2) ∧
        (∀ y ∈ ends Paper.Defs.fig_residual_clock.R, y ∉ (Paper.Lib.Density2.figSep e).2) ∧
        (∀ p ∈ ((linkUnion Paper.Defs.fig_residual_clock.R
            (linkGraph Paper.Defs.fig_residual_clock.Q)).deleteArc e).arcs,
          p.1 ∈ (Paper.Lib.Density2.figSep e).2 → p.2 ≠ (Paper.Lib.Density2.figSep e).1 →
            p.2 ∈ (Paper.Lib.Density2.figSep e).2) := by
      decide
    obtain ⟨h1, h2, h3⟩ := key e he heQ
    have hc : Paper.Defs.fig_residual_clock.R.card = 2 := by decide
    rw [hc]
    exact Paper.Lib.Density2.no_linkage_two h1 h2 h3

theorem fig_residual_clock.chain : Paper.Statements.fig_residual_clock.chain := by
  unfold Paper.Statements.fig_residual_clock.chain
  refine ⟨⟨rfl, rfl, by decide, by unfold IsCut Leaves; decide⟩, by unfold SeparatesRowArcs; decide, ?_⟩
  have key : ∀ v ∈ Paper.Defs.fig_residual_clock.D.verts, 0 ≤ Paper.Defs.fig_residual_clock.t v ∧
      auxPos v ∈ cor_timed_dense.extCut 9 Paper.Defs.fig_residual_clock.Ω
        (residual Paper.Defs.fig_residual_clock.R (linkGraph Paper.Defs.fig_residual_clock.Q)).verts
        ((Paper.Defs.fig_residual_clock.t v).toNat : ℤ) ∧
      ∀ m < (Paper.Defs.fig_residual_clock.t v).toNat,
        auxPos v ∉ cor_timed_dense.extCut 9 Paper.Defs.fig_residual_clock.Ω
          (residual Paper.Defs.fig_residual_clock.R (linkGraph Paper.Defs.fig_residual_clock.Q)).verts
          (m : ℤ) := by
    decide
  intro v hv
  obtain ⟨h0, h1, h2⟩ := key v hv
  unfold cor_timed_dense.tm cor_timed_dense.time
  have hS : sInf {i : ℕ | auxPos v ∈ cor_timed_dense.extCut 9 Paper.Defs.fig_residual_clock.Ω
      (residual Paper.Defs.fig_residual_clock.R (linkGraph Paper.Defs.fig_residual_clock.Q)).verts
      (i : ℤ)} = (Paper.Defs.fig_residual_clock.t v).toNat := by
    apply le_antisymm (Nat.sInf_le h1)
    refine le_csInf ⟨_, h1⟩ fun m hm => ?_
    by_contra hlt
    exact h2 m (not_le.1 hlt) hm
  rw [hS, Int.toNat_of_nonneg h0]

/-- Caption of `fig:residual-clock`, line 5243. The caption refers to `lem:order-at-cut` ("as in
`lem:order-at-cut`"); for the drawn instance the claim is checked by evaluation instead, so the proof
takes no hypothesis. -/
theorem fig_residual_clock.bef3 : Paper.Statements.fig_residual_clock.bef3 := by
  unfold Paper.Statements.fig_residual_clock.bef3 IsPrefixSet IsSuffixSet
  decide

/-- Caption of `fig:residual-clock`, line 5244. The caption's justification (the cut `Ω₃` contains
`a₂⁺`, hence `a₃⁻` by the arc `(a₂⁺, a₃⁻)` of type (N4), but not `a₃⁺`) is replaced by evaluation on the
drawn instance, so the proof takes no hypothesis. -/
theorem fig_residual_clock.Q2_not_suffix : Paper.Statements.fig_residual_clock.Q2_not_suffix := by
  unfold Paper.Statements.fig_residual_clock.Q2_not_suffix IsSuffixSet
  decide

/-- Caption of `fig:residual-clock`, lines 5247-5248. The caption argues "as in the proof of
`cor:timed-dense`"; for the drawn instance the claim is checked by evaluation instead (the times lie in
`[1, 9]`, and the thresholds `0, …, 9` are checked by `decide`), so the proof takes no hypothesis. -/
theorem fig_residual_clock.G1_G3 : Paper.Statements.fig_residual_clock.G1_G3 := by
  unfold Paper.Statements.fig_residual_clock.G1_G3
  have hbounds : ∀ P ∈ Paper.Defs.fig_residual_clock.R ∪ Paper.Defs.fig_residual_clock.Q, ∀ v ∈ P,
      1 ≤ Paper.Defs.fig_residual_clock.t v ∧ Paper.Defs.fig_residual_clock.t v ≤ 9 := by
    decide
  have hR : ∀ P ∈ Paper.Defs.fig_residual_clock.R, ∀ v ∈ P,
      1 ≤ Paper.Defs.fig_residual_clock.t v ∧ Paper.Defs.fig_residual_clock.t v ≤ 9 :=
    fun P hP => hbounds P (Finset.mem_union_left _ hP)
  have hQ : ∀ P ∈ Paper.Defs.fig_residual_clock.Q, ∀ v ∈ P,
      1 ≤ Paper.Defs.fig_residual_clock.t v ∧ Paper.Defs.fig_residual_clock.t v ≤ 9 :=
    fun P hP => hbounds P (Finset.mem_union_right _ hP)
  have hmid : ∀ n : ℕ, n ≤ 9 → (∀ P ∈ Paper.Defs.fig_residual_clock.R,
      IsPrefixSet P (P.toFinset.filter (fun v => Paper.Defs.fig_residual_clock.t v ≤ (n : ℤ)))) ∧
      ∀ P ∈ Paper.Defs.fig_residual_clock.Q, Disjoint P.toFinset
        (xSet Paper.Defs.fig_residual_clock.R (linkGraph Paper.Defs.fig_residual_clock.Q)
          (Paper.Defs.fig_residual_clock.Ω n)) →
        IsSuffixSet P (P.toFinset.filter (fun v => Paper.Defs.fig_residual_clock.t v ≤ (n : ℤ))) := by
    unfold IsPrefixSet IsSuffixSet
    decide
  refine ⟨fun i => ?_, ?_⟩
  · rcases lt_or_ge i 0 with hi | hi
    · -- below all times: the sublevel sets are empty
      have hempty : ∀ P ∈ Paper.Defs.fig_residual_clock.R ∪ Paper.Defs.fig_residual_clock.Q,
          P.toFinset.filter (fun v => Paper.Defs.fig_residual_clock.t v ≤ i) = ∅ := by
        intro P hP
        refine Finset.filter_false_of_mem fun v hv => ?_
        have := (hbounds P hP v (List.mem_toFinset.1 hv)).1
        omega
      refine ⟨fun P hP => ⟨0, Nat.zero_le _, ?_⟩, fun P hP _ => ⟨P.length, le_rfl, ?_⟩⟩
      · rw [hempty P (Finset.mem_union_left _ hP)]; simp
      · rw [hempty P (Finset.mem_union_right _ hP)]; simp
    · rcases le_or_gt i 9 with hi' | hi'
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
        have hn : n ≤ 9 := by omega
        have hOm : cor_timed_dense.Om Paper.Defs.fig_residual_clock.R Paper.Defs.fig_residual_clock.Q 9
            Paper.Defs.fig_residual_clock.Ω (n : ℤ) = Paper.Defs.fig_residual_clock.Ω n :=
          Paper.Lib.Density2.extCut_of_le hn
        rw [hOm]
        exact ⟨(hmid n hn).1, fun P hP hd => (hmid n hn).2 P hP hd⟩
      · -- above all times: the sublevel sets are the whole paths
        have hall : ∀ P ∈ Paper.Defs.fig_residual_clock.R ∪ Paper.Defs.fig_residual_clock.Q,
            P.toFinset.filter (fun v => Paper.Defs.fig_residual_clock.t v ≤ i) = P.toFinset := by
          intro P hP
          refine Finset.filter_true_of_mem fun v hv => ?_
          have := (hbounds P hP v (List.mem_toFinset.1 hv)).2
          omega
        refine ⟨fun P hP => ⟨P.length, le_rfl, ?_⟩, fun P hP _ => ⟨0, Nat.zero_le _, ?_⟩⟩
        · rw [hall P (Finset.mem_union_left _ hP), List.take_length]
        · rw [hall P (Finset.mem_union_right _ hP), List.drop_zero]
  · have key : ∀ P ∈ Paper.Defs.fig_residual_clock.R, ∀ x ∈ P, ∀ y ∈ P, Precedes P x y →
        Paper.Defs.fig_residual_clock.t x ≤ Paper.Defs.fig_residual_clock.t y := by
      decide
    intro P hP x y h
    exact key P hP x (Paper.Lib.Precedes.mem_left h) y (Paper.Lib.Precedes.mem_right h) h

end Paper.Proofs
