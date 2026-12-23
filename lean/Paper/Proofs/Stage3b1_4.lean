import Paper.Statements.Stage3b
import Paper.Lib.Stage3b1

/-!
# Proofs of `fig:s3-window` and of the remark of line 8925 (Section 13), by explicit computation

The patterns of the bijections `h_s` of the caption of `fig:s3-window` are computed from the ranks of
the labels in their domain and image (`Paper.Lib.Stage3b1.pat_val`, `Paper.Lib.Stage3b1.rk_listing`).
The remark "the inverse of a realized bijection need not be realized by a directed linkage" is proved on
the explicit setting `Paper.Lib.Stage3b1.invS` (one cluster with `N = 3`).
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib.Stage3b1

theorem fig_s3_window : Paper.Statements.fig_s3_window := by
  unfold Paper.Statements.fig_s3_window
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, by decide⟩
  · -- the bijection `h_2` of part (a)
    intro hs hhs ex ey hex hey
    ext c
    rw [pat_val id ex ey hey hs c, hhs]
    have hc := rk_listing ex hex c
    have hm := (ex c).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    unfold rk at hc
    fin_cases c <;> rcases hm with h | h | h | h <;> rw [h] at hc ⊢ <;> revert hc <;> decide
  · -- `s = 1`
    intro m hm Hi hHi hHic hs hhs ex ey hex hey
    have hm' : m = 7 ∨ m = 8 := by simpa using hm
    have hHi' : ∀ z ∈ Hi, 10 ≤ z ∧ z ≤ 16 := fun z hz => Finset.mem_Icc.1 (hHi hz)
    have h6 : (6 : ℕ) ∉ Hi := fun h => by have := hHi' 6 h; omega
    have h9 : (9 : ℕ) ∉ Hi := fun h => by have := hHi' 9 h; omega
    have hmH : m ∉ Hi := fun h => by have := hHi' m h; omega
    have h6m : (6 : ℕ) ∉ insert m Hi := by
      simp only [Finset.mem_insert, not_or]; exact ⟨by omega, h6⟩
    have h9m : (9 : ℕ) ∉ insert m Hi := by
      simp only [Finset.mem_insert, not_or]; exact ⟨by omega, h9⟩
    -- ranks
    have rD6 : rk (insert 6 (insert m Hi)) id 6 = 0 := by
      unfold rk
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · simp
      · simp only [id]; omega
      · have := hHi' z hz; simp only [id]; omega
    have rDm : rk (insert 6 (insert m Hi)) id m = 1 := by
      unfold rk
      rw [Finset.card_eq_one]
      refine ⟨6, ?_⟩
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, id]
      constructor
      · rintro ⟨rfl | rfl | hz, hk⟩
        · rfl
        · omega
        · have := hHi' z hz; omega
      · rintro rfl; exact ⟨Or.inl rfl, by omega⟩
    have rI9 : rk (insert 9 (insert m Hi)) id 9 = 1 := by
      unfold rk
      rw [Finset.card_eq_one]
      refine ⟨m, ?_⟩
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, id]
      constructor
      · rintro ⟨rfl | rfl | hz, hk⟩
        · omega
        · rfl
        · have := hHi' z hz; omega
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by omega⟩
    have rIm : rk (insert 9 (insert m Hi)) id m = 0 := by
      unfold rk
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · simp only [id]; omega
      · simp
      · have := hHi' z hz; simp only [id]; omega
    have rH : ∀ z ∈ Hi, rk (insert 9 (insert m Hi)) id z = rk (insert 6 (insert m Hi)) id z ∧
        2 ≤ rk (insert 6 (insert m Hi)) id z := by
      intro z hz
      have hz' := hHi' z hz
      unfold rk
      rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_insert]
      simp only [id, show (9 : ℕ) < z by omega, show (6 : ℕ) < z by omega,
        show m < z by omega, ite_true]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem]
      · omega
      · simp [hmH]
      · simp only [Finset.mem_insert, Finset.mem_filter, not_or, not_and]
        exact ⟨by omega, fun h => absurd h h6⟩
      · simp [hmH]
      · simp only [Finset.mem_insert, Finset.mem_filter, not_or, not_and]
        exact ⟨by omega, fun h => absurd h h9⟩
    ext c
    rw [pat_val id ex ey hey hs c, hhs]
    have hc := rk_listing ex hex c
    have hx := (ex c).2
    rw [adjTransp, dite_eq_left_of_eq_true (eq_true (show 1 ≤ 1 ∧ 1 < 4 from ⟨le_rfl, by omega⟩)),
      Equiv.swap_apply_def]
    change rk (insert 9 (insert m Hi)) id (if ((ex c : ↥(insert 6 (insert m Hi))) : ℕ) = 6 then 9
      else ((ex c : ↥(insert 6 (insert m Hi))) : ℕ)) = _
    simp only [Finset.mem_insert] at hx
    rcases hx with hx | hx | hx
    · rw [hx, ite_eq_left rfl, rI9]
      rw [hx, rD6] at hc
      have : c = ⟨0, by omega⟩ := Fin.ext hc.symm
      simp [this]
    · rw [hx, ite_eq_right (by omega), rIm]
      rw [hx, rDm] at hc
      have : c = ⟨1, by omega⟩ := Fin.ext hc.symm
      simp [this]
    · have hne : ((ex c : ↥(insert 6 (insert m Hi))) : ℕ) ≠ 6 := fun e => h6 (e ▸ hx)
      rw [ite_eq_right hne, (rH _ hx).1, hc]
      have := (rH _ hx).2
      rw [hc] at this
      have h1 : c ≠ 0 := fun e => by rw [e] at this; simp at this
      have h2 : c ≠ 1 := fun e => by rw [e] at this; simp at this
      simp [h1, h2]
  · -- `s = 3`
    intro m hm Lo hLo hLoc hs hhs ex ey hex hey
    have hm' : m = 7 ∨ m = 8 := by simpa using hm
    have hLo' : ∀ z ∈ Lo, 1 ≤ z ∧ z ≤ 5 := fun z hz => Finset.mem_Icc.1 (hLo hz)
    have h6 : (6 : ℕ) ∉ Lo := fun h => by have := hLo' 6 h; omega
    have h9 : (9 : ℕ) ∉ Lo := fun h => by have := hLo' 9 h; omega
    have hmL : m ∉ Lo := fun h => by have := hLo' m h; omega
    have rD6 : rk (insert 6 (insert m Lo)) id 6 = 2 := by
      unfold rk
      have : (insert 6 (insert m Lo)).filter (fun z => id z < id 6) = Lo := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert, id]
        constructor
        · rintro ⟨rfl | rfl | hz, hk⟩
          · omega
          · omega
          · exact hz
        · intro hz; exact ⟨Or.inr (Or.inr hz), by have := hLo' z hz; omega⟩
      rw [this, hLoc]
    have rDm : rk (insert 6 (insert m Lo)) id m = 3 := by
      unfold rk
      have : (insert 6 (insert m Lo)).filter (fun z => id z < id m) = insert 6 Lo := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert, id]
        constructor
        · rintro ⟨rfl | rfl | hz, hk⟩
          · exact Or.inl rfl
          · omega
          · exact Or.inr hz
        · rintro (rfl | hz)
          · exact ⟨Or.inl rfl, by omega⟩
          · exact ⟨Or.inr (Or.inr hz), by have := hLo' z hz; omega⟩
      rw [this, Finset.card_insert_of_notMem h6, hLoc]
    have rI9 : rk (insert 9 (insert m Lo)) id 9 = 3 := by
      unfold rk
      have : (insert 9 (insert m Lo)).filter (fun z => id z < id 9) = insert m Lo := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert, id]
        constructor
        · rintro ⟨rfl | rfl | hz, hk⟩
          · omega
          · exact Or.inl rfl
          · exact Or.inr hz
        · rintro (rfl | hz)
          · exact ⟨Or.inr (Or.inl rfl), by omega⟩
          · exact ⟨Or.inr (Or.inr hz), by have := hLo' z hz; omega⟩
      rw [this, Finset.card_insert_of_notMem hmL, hLoc]
    have rIm : rk (insert 9 (insert m Lo)) id m = 2 := by
      unfold rk
      have : (insert 9 (insert m Lo)).filter (fun z => id z < id m) = Lo := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert, id]
        constructor
        · rintro ⟨rfl | rfl | hz, hk⟩
          · omega
          · omega
          · exact hz
        · intro hz; exact ⟨Or.inr (Or.inr hz), by have := hLo' z hz; omega⟩
      rw [this, hLoc]
    have rL : ∀ z ∈ Lo, rk (insert 9 (insert m Lo)) id z = rk (insert 6 (insert m Lo)) id z ∧
        rk (insert 6 (insert m Lo)) id z ≤ 1 := by
      intro z hz
      have hz' := hLo' z hz
      have eD : (insert 6 (insert m Lo)).filter (fun y => id y < id z) = Lo.filter (fun y => id y < id z) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, id]
        constructor
        · rintro ⟨rfl | rfl | hy, hk⟩
          · omega
          · omega
          · exact ⟨hy, hk⟩
        · rintro ⟨hy, hk⟩; exact ⟨Or.inr (Or.inr hy), hk⟩
      have eI : (insert 9 (insert m Lo)).filter (fun y => id y < id z) = Lo.filter (fun y => id y < id z) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, id]
        constructor
        · rintro ⟨rfl | rfl | hy, hk⟩
          · omega
          · omega
          · exact ⟨hy, hk⟩
        · rintro ⟨hy, hk⟩; exact ⟨Or.inr (Or.inr hy), hk⟩
      unfold rk
      rw [eD, eI]
      refine ⟨rfl, ?_⟩
      have : Lo.filter (fun y => id y < id z) ⊂ Lo :=
        Finset.filter_ssubset.2 ⟨z, hz, lt_irrefl _⟩
      have := Finset.card_lt_card this
      omega
    ext c
    rw [pat_val id ex ey hey hs c, hhs]
    have hc := rk_listing ex hex c
    have hx := (ex c).2
    rw [adjTransp, dite_eq_left_of_eq_true (eq_true (show 1 ≤ 3 ∧ 3 < 4 from ⟨by omega, by omega⟩)),
      Equiv.swap_apply_def]
    change rk (insert 9 (insert m Lo)) id (if ((ex c : ↥(insert 6 (insert m Lo))) : ℕ) = 6 then 9
      else ((ex c : ↥(insert 6 (insert m Lo))) : ℕ)) = _
    simp only [Finset.mem_insert] at hx
    rcases hx with hx | hx | hx
    · rw [hx, ite_eq_left rfl, rI9]
      rw [hx, rD6] at hc
      have : c = ⟨2, by omega⟩ := Fin.ext hc.symm
      simp [this]
    · rw [hx, ite_eq_right (by omega), rIm]
      rw [hx, rDm] at hc
      have : c = ⟨3, by omega⟩ := Fin.ext hc.symm
      simp [this]
    · have hne : ((ex c : ↥(insert 6 (insert m Lo))) : ℕ) ≠ 6 := fun e => h6 (e ▸ hx)
      rw [ite_eq_right hne, (rL _ hx).1, hc]
      have := (rL _ hx).2
      rw [hc] at this
      have h1 : c ≠ 2 := fun e => by rw [e] at this; simp at this
      have h2 : c ≠ 3 := fun e => by rw [e] at this; simp at this
      simp [h1, h2]

theorem sec_s3_pairing.inverse_not_realized : Paper.Statements.sec_s3_pairing.inverse_not_realized := by
  have hbij : Set.BijOn (fun x => x + 1) (({1, 2} : Finset ℕ) : Set ℕ) (({2, 3} : Finset ℕ) : Set ℕ) := by
    refine ⟨fun x hx => ?_, fun x hx y hy h => by simpa using h, fun y hy => ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢
      omega
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      refine ⟨y - 1, ?_, by simp only; omega⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
  let φ := equivOfBijOn {1, 2} {2, 3} (fun x => x + 1) hbij
  have hφ : ∀ x : ↥({1, 2} : Finset ℕ), ((φ x : ↥({2, 3} : Finset ℕ)) : ℕ) = x + 1 := fun x => rfl
  have hpart : (invS.P.part 1 1).arcs ⊆ invD.arcs := by
    intro e he
    simp only [WLData.part, Paper.Lib.Digraph.union_arcs, Paper.Lib.Digraph.biUnion_arcs, Finset.mem_union,
      Finset.mem_biUnion] at he
    rcases he with ⟨i, -, hi⟩ | he
    · exact hi
    · obtain ⟨Q, hQ, -⟩ := Paper.Lib.mem_linkGraph_arcs.1 he
      simp at hQ
  refine ⟨ℕ, inferInstance, inferInstance, invS, invS_isSetting, 1, 1, ⟨le_rfl, le_rfl, le_rfl⟩,
    {1, 2}, {2, 3}, φ, by decide, by decide, ?_, ?_⟩
  · -- `φ` is realized by the arcs `a_1 b_2`, `a_2 b_3`
    refine ⟨fun x => [(x : ℕ), (x : ℕ) + 11], fun x => ⟨?_, ?_, ?_⟩, fun x x' hne => ?_⟩
    · have hx := x.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Paper.Lib.IsPath.mono (S_isSubgraph_part (p := invS.P) le_rfl le_rfl) ?_
      show IsPath invD [(x : ℕ), (x : ℕ) + 11]
      rcases hx with h | h <;> rw [h] <;> unfold IsPath IsWalk <;> decide
    · have hx := x.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have hxI : (x : ℕ) ∈ Finset.Icc 1 3 := by simp only [Finset.mem_Icc]; omega
      rw [invS_a x hxI]
      rfl
    · have hx := x.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have hxI : (x : ℕ) + 1 ∈ Finset.Icc 1 3 := by simp only [Finset.mem_Icc]; omega
      rw [hφ, invS_b _ hxI]
      show [(x : ℕ), (x : ℕ) + 11].getLast? = some ((x : ℕ) + 1 + 10)
      simp
    · have hx := x.2
      have hx' := x'.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
      have hne' : (x : ℕ) ≠ x' := fun h => hne (Subtype.ext h)
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton] at hv hv'
      omega
  · -- its inverse is not: both paths would pass through `z = 20`
    rintro ⟨Q, hQ, hdis⟩
    let y₂ : ↥({2, 3} : Finset ℕ) := ⟨2, by decide⟩
    let y₃ : ↥({2, 3} : Finset ℕ) := ⟨3, by decide⟩
    have e₂ : ((φ.symm y₂ : ↥({1, 2} : Finset ℕ)) : ℕ) = 1 := by
      have : φ.symm y₂ = ⟨1, by decide⟩ := by
        rw [Equiv.symm_apply_eq]; exact Subtype.ext rfl
      rw [this]
    have e₃ : ((φ.symm y₃ : ↥({1, 2} : Finset ℕ)) : ℕ) = 2 := by
      have : φ.symm y₃ = ⟨2, by decide⟩ := by
        rw [Equiv.symm_apply_eq]; exact Subtype.ext rfl
      rw [this]
    obtain ⟨hp₂, hs₂, he₂⟩ := hQ y₂
    obtain ⟨hp₃, hs₃, he₃⟩ := hQ y₃
    rw [e₂, invS_b 1 (by decide)] at he₂
    rw [e₃, invS_b 2 (by decide)] at he₃
    rw [show ((y₂ : ℕ)) = 2 from rfl, invS_a 2 (by decide)] at hs₂
    rw [show ((y₃ : ℕ)) = 3 from rfl, invS_a 3 (by decide)] at hs₃
    have z₂ := invD_through_z hpart hp₂.1 hs₂ he₂ (Or.inl ⟨rfl, rfl⟩)
    have z₃ := invD_through_z hpart hp₃.1 hs₃ he₃ (Or.inr ⟨rfl, rfl⟩)
    have hne : y₂ ≠ y₃ := fun h => by simpa [y₂, y₃] using congrArg Subtype.val h
    exact Finset.disjoint_left.1 (hdis y₂ y₃ hne) (List.mem_toFinset.2 z₂) (List.mem_toFinset.2 z₃)

end Paper.Proofs
