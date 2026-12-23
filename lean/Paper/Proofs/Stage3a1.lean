import Paper.Statements.Stage3a
import Paper.Statements.Stage3b
import Paper.Statements.PrelimDigraphs
import Paper.Statements.PrelimWL
import Paper.Cited.Stage3
import Paper.Lib.Stage3a1
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Proofs of Section 13, first part

Parameters of `thm:stage3`, meeting subgraphs in order, acyclic grids, ordered routing,
`lem:erdos-szekeres`, references, hops, temporal walks and lifts (`def:s3-temporal`,
`lem:s3-lift`, `lem:s3-walks`), `prop:rrst-column`.
-/

namespace Paper.Proofs

open Paper.Defs

theorem thm_stage3.degrees (h_deg : Paper.Statements.lem_anchored_grid.degrees)
    (h_par : Paper.Statements.thm_stage3.step_params) : Paper.Statements.thm_stage3.degrees := by
  obtain ⟨⟨PW, hPWd, hPW⟩, ⟨PC, hPCd, hPC⟩⟩ := h_deg
  have hq : (Polynomial.C (11 : ℤ) * Polynomial.X ^ 2).natDegree = 2 :=
    Polynomial.natDegree_C_mul_X_pow 2 (11 : ℤ) (by norm_num)
  refine ⟨PW.comp (Polynomial.C 11 * Polynomial.X ^ 2),
    PC.comp (Polynomial.C 11 * Polynomial.X ^ 2) + Polynomial.C 1, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_comp, hPWd, hq]
  · rw [Polynomial.natDegree_add_C, Polynomial.natDegree_comp, hPCd, hq]
  · intro k hk
    obtain ⟨h2, hℓ, -, -⟩ := h_par k hk
    have e1 := hPW (11 * k ^ 2) h2
    have e2 := hPC (11 * k ^ 2) h2
    have hk' : ((11 * k ^ 2 : ℕ) : ℤ) = 11 * (k : ℤ) ^ 2 := by push_cast; ring
    rw [hk'] at e1 e2
    refine ⟨?_, ?_⟩
    · rw [Polynomial.eval_comp]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [e1]; rfl
    · rw [Polynomial.eval_add, Polynomial.eval_comp, hℓ]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [e2]; push_cast; ring

theorem thm_stage3.values (h_pos : Paper.Statements.lem_anchored_grid.positive)
    (h_CK : Paper.Statements.lem_anchored_grid.C_ge_K)
    (h_par : Paper.Statements.thm_stage3.step_params) : Paper.Statements.thm_stage3.values := by
  intro k hk
  obtain ⟨h2, hℓ, -, -⟩ := h_par k hk
  have hW := (h_pos (11 * k ^ 2) h2).1
  have hC := h_CK (11 * k ^ 2) h2
  refine ⟨hW, ?_, ?_⟩
  · rw [hℓ]; omega
  · rw [hℓ]; omega

theorem thm_stage3 (h_grid : Paper.Statements.thm_stage3.step_path_and_grid)
    (h_ret : Paper.Statements.thm_stage3.step_return_linkage)
    (h_close : Paper.Statements.thm_stage3.step_close) : Paper.Statements.thm_stage3 := by
  intro k hk V _ D p w ℓ hw hℓ hcyc
  obtain ⟨-, -, U, Z, hG, hR⟩ := h_grid k hk V D p w ℓ hcyc hw hℓ
  obtain ⟨R, hRl, hRc, hRi⟩ := h_ret k hk V D p w ℓ U Z hcyc hw hℓ hG hR
  exact h_close k hk V D p w ℓ U Z R hcyc hw hℓ hG hR hRl hRc hRi

theorem lem_erdos_szekeres (h_ES : Paper.Cited.ErdosSzekeres35_eq_8) :
    Paper.Statements.lem_erdos_szekeres := by
  intro r r' hr hr' n x hx hn
  have hN : (r - 1) * (r' - 1) + 1 ≤ n := hn
  let y : Fin ((r - 1) * (r' - 1) + 1) → ℝ := fun c => Real.exp (x (Fin.castLE hN c))
  have hinj : Function.Injective (Fin.castLE hN) := Fin.castLE_injective hN
  have hmono : StrictMono (Fin.castLE hN) := Fin.strictMono_castLE hN
  rcases (h_ES r r' hr hr').1 y (fun c => Real.exp_pos _) with ⟨c, hc, hyc⟩ | ⟨c, hc, hyc⟩
  · left
    refine ⟨Fin.castLE hN ∘ c, hmono.comp hc, ?_⟩
    apply Monotone.strictMono_of_injective
    · intro a b hab
      have := hyc hab
      simpa [y, Function.comp] using this
    · exact hx.comp (hinj.comp hc.injective)
  · right
    refine ⟨Fin.castLE hN ∘ c, hmono.comp hc, ?_⟩
    apply Antitone.strictAnti_of_injective
    · intro a b hab
      have := hyc hab
      simpa [y, Function.comp] using this
    · exact hx.comp (hinj.comp hc.injective)

theorem def_s3_ordered.identity_required : Paper.Statements.def_s3_ordered.identity_required := by
  intro V _ F a b h
  obtain ⟨⟨ha, hb, -, -, -⟩, hlen, hroute⟩ := h
  have key : ∀ e ∈ (a.zip b).toFinset, a.idxOf e.1 = b.idxOf e.2 ∧ e.1 ∈ a ∧ e.2 ∈ b := by
    intro e he
    obtain ⟨i, hia, hib, rfl⟩ := Paper.Lib.Stage3a1.mem_zip_iff_getElem.1 (List.mem_toFinset.1 he)
    refine ⟨?_, List.getElem_mem _, List.getElem_mem _⟩
    simp only
    rw [List.Nodup.idxOf_getElem ha, List.Nodup.idxOf_getElem hb]
  apply hroute
  · refine ⟨fun e he => ⟨(key e he).2.1, (key e he).2.2⟩, ?_, ?_⟩
    · intro e he e' he' h1
      obtain ⟨i, hia, hib, rfl⟩ := Paper.Lib.Stage3a1.mem_zip_iff_getElem.1 (List.mem_toFinset.1 he)
      obtain ⟨j, hja, hjb, rfl⟩ := Paper.Lib.Stage3a1.mem_zip_iff_getElem.1 (List.mem_toFinset.1 he')
      have : i = j := (List.Nodup.getElem_inj_iff ha).1 h1
      subst this; rfl
    · intro e he e' he' h1
      obtain ⟨i, hia, hib, rfl⟩ := Paper.Lib.Stage3a1.mem_zip_iff_getElem.1 (List.mem_toFinset.1 he)
      obtain ⟨j, hja, hjb, rfl⟩ := Paper.Lib.Stage3a1.mem_zip_iff_getElem.1 (List.mem_toFinset.1 he')
      have : i = j := (List.Nodup.getElem_inj_iff hb).1 h1
      subst this; rfl
  · intro e he e' he' h1
    rw [← (key e he).1, ← (key e' he').1]; exact h1
  · intro e he; exact Or.inl (key e he).1
  · intro e he e' _ h1 _
    exact absurd h1 (by unfold IsForwardShift; rw [(key e he).1]; exact lt_irrefl _)

theorem def_s3_ordered.identity_outside_shift :
    Paper.Statements.def_s3_ordered.identity_outside_shift := by
  intro V _ F a b M e₀ _ hM hinc he₀ hfs hid e he hne
  have hide := hid e he hne
  unfold IsIdentityPair at hide
  unfold IsForwardShift at hfs
  rcases lt_trichotomy (a.idxOf e.1) (a.idxOf e₀.1) with h | h | h
  · exact Or.inl h
  · exfalso
    have h1 : e.1 = e₀.1 := by
      have ha1 := (hM.1 e he).1
      have ha2 := (hM.1 e₀ he₀).1
      have := List.getElem?_idxOf ha1
      rw [h, List.getElem?_idxOf ha2] at this
      exact (Option.some_injective _ this).symm
    exact hne (hM.2.1 e he e₀ he₀ h1)
  · right
    have := hinc e₀ he₀ e he h
    omega

theorem par_s3_reverse_orders.step_char : Paper.Statements.par_s3_reverse_orders.step_char := by
  intro V _ F a b M _ hM
  constructor
  · intro hinc e he e' he'
    refine ⟨hinc e he e' he', fun hlt => ?_⟩
    rcases lt_trichotomy (a.idxOf e.1) (a.idxOf e'.1) with h | h | h
    · exact h
    · -- equal positions: the first entries are equal, so the pairs are equal
      have h1 : e.1 = e'.1 :=
        Paper.Lib.Stage3a1.eq_of_idxOf_eq' (hM.1 e he).1 (hM.1 e' he').1 h
      have := hM.2.1 e he e' he' h1
      subst this
      exact absurd hlt (lt_irrefl _)
    · exact absurd (hinc e' he' e he h) (lt_asymm hlt)
  · intro h e he e' he' hlt
    exact (h e he e' he').1 hlt

theorem par_s3_reverse_orders.step_reverse : Paper.Statements.par_s3_reverse_orders.step_reverse := by
  intro V _ F a b M hab hM h e he e' he'
  obtain ⟨ha, hb, -, -, -⟩ := hab
  have h1 := (hM.1 e he).1
  have h2 := (hM.1 e' he').1
  have h3 := (hM.1 e he).2
  have h4 := (hM.1 e' he').2
  have hl1 : a.idxOf e.1 < a.length := List.idxOf_lt_length_iff.2 h1
  have hl2 : a.idxOf e'.1 < a.length := List.idxOf_lt_length_iff.2 h2
  have hl3 : b.idxOf e.2 < b.length := List.idxOf_lt_length_iff.2 h3
  have hl4 : b.idxOf e'.2 < b.length := List.idxOf_lt_length_iff.2 h4
  rw [Paper.Lib.Stage3a1.idxOf_reverse ha h1, Paper.Lib.Stage3a1.idxOf_reverse ha h2,
    Paper.Lib.Stage3a1.idxOf_reverse hb h3, Paper.Lib.Stage3a1.idxOf_reverse hb h4]
  have key := h e' he' e he
  constructor
  · intro hlt; have := key.1 (by omega); omega
  · intro hlt; have := key.2 (by omega); omega

/-- The proof follows the paper's justification: a partial matching for the reversed orders is a partial
matching for the original orders; it is increasing for the reversed orders exactly when its pairs compare
in the same way in both entries for the reversed orders (`step_char`), and then also for the original
orders (`step_reverse`, applied to the reversed orders), so it is increasing for the original orders
(`step_char`) and is realized. -/
theorem par_s3_reverse_orders (h_char : Paper.Statements.par_s3_reverse_orders.step_char)
    (h_rev : Paper.Statements.par_s3_reverse_orders.step_reverse) :
    Paper.Statements.par_s3_reverse_orders := by
  intro V _ F a b p h
  obtain ⟨⟨ha, hb, hab, haF, hbF⟩, hroute⟩ := h
  have ha' : a.reverse.Nodup := List.nodup_reverse.2 ha
  have hb' : b.reverse.Nodup := List.nodup_reverse.2 hb
  have hord : IsOrderedPair F a b := ⟨ha, hb, hab, haF, hbF⟩
  have hord' : IsOrderedPair F a.reverse b.reverse :=
    ⟨ha', hb', by simpa using hab, by simpa using haF, by simpa using hbF⟩
  refine ⟨hord', ?_⟩
  intro M hM hinc hcard
  have hM' : IsPartialMatching a b M :=
    ⟨fun e he => by simpa using hM.1 e he, hM.2.1, hM.2.2⟩
  apply hroute M hM' _ hcard
  have hc' := (h_char V F a.reverse b.reverse M hord' hM).1 hinc
  have hc := h_rev V F a.reverse b.reverse M hord' hM hc'
  simp only [List.reverse_reverse] at hc
  exact (h_char V F a b M hord hM').2 hc

theorem fig_s3_oneshift : Paper.Statements.fig_s3_oneshift := by
  intro V _ a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ hnd
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true, and_self]
    at hnd
  obtain ⟨⟨h12, h13, h14, h15, h16, h1b1, h1b2, h1b3, h1b4, h1b5, h1b6⟩,
    ⟨h23, h24, h25, h26, h2b1, h2b2, h2b3, h2b4, h2b5, h2b6⟩,
    ⟨h34, h35, h36, h3b1, h3b2, h3b3, h3b4, h3b5, h3b6⟩,
    ⟨h45, h46, h4b1, h4b2, h4b3, h4b4, h4b5, h4b6⟩,
    ⟨h56, h5b1, h5b2, h5b3, h5b4, h5b5, h5b6⟩,
    ⟨h6b1, h6b2, h6b3, h6b4, h6b5, h6b6⟩,
    ⟨g12, g13, g14, g15, g16⟩, ⟨g23, g24, g25, g26⟩, ⟨g34, g35, g36⟩, ⟨g45, g46⟩, g56⟩ := hnd
  intro a b M
  have ia1 : a.idxOf a₁ = 0 := by simp [a]
  have ia2 : a.idxOf a₂ = 1 := by simp [a, List.idxOf_cons_ne _ h12]
  have ia3 : a.idxOf a₃ = 2 := by
    simp [a, List.idxOf_cons_ne _ h13, List.idxOf_cons_ne _ h23]
  have ia4 : a.idxOf a₄ = 3 := by
    simp [a, List.idxOf_cons_ne _ h14, List.idxOf_cons_ne _ h24, List.idxOf_cons_ne _ h34]
  have ia6 : a.idxOf a₆ = 5 := by
    simp [a, List.idxOf_cons_ne _ h16, List.idxOf_cons_ne _ h26, List.idxOf_cons_ne _ h36,
      List.idxOf_cons_ne _ h46, List.idxOf_cons_ne _ h56]
  have ib1 : b.idxOf b₁ = 0 := by simp [b]
  have ib3 : b.idxOf b₃ = 2 := by
    simp [b, List.idxOf_cons_ne _ g13, List.idxOf_cons_ne _ g23]
  have ib4 : b.idxOf b₄ = 3 := by
    simp [b, List.idxOf_cons_ne _ g14, List.idxOf_cons_ne _ g24, List.idxOf_cons_ne _ g34]
  have ib5 : b.idxOf b₅ = 4 := by
    simp [b, List.idxOf_cons_ne _ g15, List.idxOf_cons_ne _ g25, List.idxOf_cons_ne _ g35,
      List.idxOf_cons_ne _ g45]
  have ib6 : b.idxOf b₆ = 5 := by
    simp [b, List.idxOf_cons_ne _ g16, List.idxOf_cons_ne _ g26, List.idxOf_cons_ne _ g36,
      List.idxOf_cons_ne _ g46, List.idxOf_cons_ne _ g56]
  have hmem : ∀ e ∈ M, e = (a₁, b₁) ∨ e = (a₂, b₅) ∨ e = (a₆, b₆) := by
    intro e he; simpa [M] using he
  have hPM : IsPartialMatching a b M := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases hmem e he with rfl | rfl | rfl <;> simp [a, b]
    · intro e he e' he' h
      rcases hmem e he with rfl | rfl | rfl <;> rcases hmem e' he' with rfl | rfl | rfl <;>
        simp_all
    · intro e he e' he' h
      rcases hmem e he with rfl | rfl | rfl <;> rcases hmem e' he' with rfl | rfl | rfl <;>
        simp_all
  have hInc : IsIncreasingMatching a b M := by
    intro e he e' he' h
    rcases hmem e he with rfl | rfl | rfl <;> rcases hmem e' he' with rfl | rfl | rfl <;>
      simp only [ia1, ia2, ia6, ib1, ib5, ib6] at h ⊢ <;> omega
  have hFS : IsForwardShift a b (a₂, b₅) := by
    unfold IsForwardShift; simp only [ia2, ib5]; omega
  refine ⟨hPM, hInc, hFS, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsIdentityPair; simp only [ia1, ib1]
  · unfold IsIdentityPair; simp only [ia6, ib6]
  · intro h
    have := h (a₂, b₅) (by simp [M]) (a₃, b₃) (by simp) (by simp only [ia2, ia3]; omega)
    simp only [ib5, ib3] at this; omega
  · intro h
    have := h (a₂, b₅) (by simp [M]) (a₄, b₄) (by simp) (by simp only [ia2, ia4]; omega)
    simp only [ib5, ib4] at this; omega
  · intro F hF
    apply hF.2.2 M hPM hInc
    · intro e he
      rcases hmem e he with rfl | rfl | rfl
      · left; unfold IsIdentityPair; simp only [ia1, ib1]
      · right; exact hFS
      · left; unfold IsIdentityPair; simp only [ia6, ib6]
    · intro e he e' he' h h'
      unfold IsForwardShift at h h'
      rcases hmem e he with rfl | rfl | rfl <;> rcases hmem e' he' with rfl | rfl | rfl <;>
        simp only [ia1, ia2, ia6, ib1, ib5, ib6] at h h' ⊢ <;> omega

theorem sec_s3_grids.meets_subpaths (h_sub : Paper.Statements.obs_subpath.i) :
    Paper.Statements.sec_s3_grids.meets_subpaths := by
  intro V _ D Q X hQ hX
  obtain ⟨Y, hne, hnd, hY⟩ := hX
  have hQQ : IsPath (listGraph Q) Q := ⟨Paper.Lib.IsWalk.isWalk_listGraph hQ.1, hQ.2⟩
  have hYsub : (listGraph Y).IsSubgraph (listGraph Q) := by
    rw [hY]; exact Paper.Lib.inter_isSubgraph_right _ _
  have hYQ : IsPath (listGraph Q) Y :=
    Paper.Lib.Stage3a1.isPath_of_listGraph_isSubgraph hne hnd hYsub
  obtain ⟨a, ha⟩ := Paper.Lib.exists_startsAt hne
  obtain ⟨b, hb⟩ := Paper.Lib.exists_endsAt hne
  obtain ⟨h1, h2⟩ := h_sub V (listGraph Q) Q Y hQQ hYQ hYsub a b ha hb
  exact ⟨a, b, h1, by rw [← hY, ← h2]⟩

theorem sec_s3_grids.meets_dichotomy (h_ms : Paper.Statements.sec_s3_grids.meets_subpaths)
    (h_ii : Paper.Statements.obs_subpath.ii) : Paper.Statements.sec_s3_grids.meets_dichotomy := by
  intro V _ D Q X X' hQ hX hX' hdisj
  obtain ⟨u, v, huv, heq⟩ := h_ms V D Q X hQ hX
  obtain ⟨u', v', huv', heq'⟩ := h_ms V D Q X' hQ hX'
  have hv1 : (X.inter (listGraph Q)).verts = (subpath Q u v).toFinset := by rw [heq]; rfl
  have hv2 : (X'.inter (listGraph Q)).verts = (subpath Q u' v').toFinset := by rw [heq']; rfl
  have hne1 : subpath Q u v ≠ [] := by
    intro h
    have := Paper.Lib.Stage3a1.IsPathDigraph.verts_nonempty hX
    rw [hv1, h] at this; simp at this
  have hne2 : subpath Q u' v' ≠ [] := by
    intro h
    have := Paper.Lib.Stage3a1.IsPathDigraph.verts_nonempty hX'
    rw [hv2, h] at this; simp at this
  have hs1 : IsSubpath Q (subpath Q u v) :=
    ⟨u, v, Paper.Lib.Stage3a1.mem_of_subpath_ne_nil hne1, huv, rfl⟩
  have hs2 : IsSubpath Q (subpath Q u' v') :=
    ⟨u', v', Paper.Lib.Stage3a1.mem_of_subpath_ne_nil hne2, huv', rfl⟩
  rw [Paper.Lib.Stage3a1.inter_listGraph_verts] at hv1 hv2
  have hd : Disjoint (subpath Q u v).toFinset (subpath Q u' v').toFinset := by
    rw [← hv1, ← hv2]; exact hdisj
  have mem1 : ∀ x ∈ X.verts, x ∈ Q → x ∈ subpath Q u v := fun x hx hxQ =>
    List.mem_toFinset.1 (hv1 ▸ Finset.mem_inter.2 ⟨hx, List.mem_toFinset.2 hxQ⟩)
  have mem2 : ∀ x ∈ X'.verts, x ∈ Q → x ∈ subpath Q u' v' := fun x hx hxQ =>
    List.mem_toFinset.1 (hv2 ▸ Finset.mem_inter.2 ⟨hx, List.mem_toFinset.2 hxQ⟩)
  rcases h_ii V D Q _ _ hQ hs1 hs2 hd with h | h
  · exact Or.inl ⟨hX, hX', hdisj, fun x hx hxQ y hy hyQ => h x (mem1 x hx hxQ) y (mem2 y hy hyQ)⟩
  · exact Or.inr ⟨hX', hX, disjoint_comm.1 hdisj,
      fun x hx hxQ y hy hyQ => h y (mem1 y hy hyQ) x (mem2 x hx hxQ)⟩

/-- Tacit use of `sec_prelim_digraphs.subpath_wd`: the segment `Q[u,v]` is the subpath of `Q` from `u`
to `v` (its ends `u` and `v` lie on it). -/
theorem par_s3_between (h_sub : Paper.Statements.sec_prelim_digraphs.subpath_wd) : Paper.Statements.par_s3_between := by
  intro V _ D Q X r c d u v hQ hord hc hcd hdr hu hv
  have hnd := hQ.2
  have hmb := hord c d hc hcd hdr
  have huv : Precedes Q u v := hmb.2.2.2 u hu.1 hu.2.1 v hv.1 hv.2.1
  have hmem : ∀ x, x ∈ subpath Q u v → x = u ∨ x = v ∨ (Precedes Q u x ∧ Precedes Q x v) :=
    fun x hx => (Paper.Lib.mem_subpath_iff_precedes hnd hu.2.1 (Or.inr huv)).1 hx
  have hxQ : ∀ x, x ∈ subpath Q u v → x ∈ Q := fun x hx => Paper.Lib.mem_of_mem_subpath hx
  have huS : u ∈ subpath Q u v :=
    Paper.Lib.StartsAt.mem (Paper.Lib.startsAt_subpath' h_sub hnd hu.2.1 (Or.inr huv))
  have hvS : v ∈ subpath Q u v :=
    Paper.Lib.EndsAt.mem (Paper.Lib.endsAt_subpath' h_sub hnd hu.2.1 (Or.inr huv))
  refine ⟨huv, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hxc⟩
      rcases hu.2.2 x hxc (hxQ x hx) with h | h
      · exact h
      · rcases hmem x hx with h' | h' | ⟨h', -⟩
        · exact h'
        · subst h'; exact absurd (Paper.Lib.Precedes.asymm hnd huv) (not_not.2 h)
        · exact absurd h' (Paper.Lib.Precedes.asymm hnd h)
    · rintro rfl; exact ⟨huS, hu.1⟩
  · ext x
    simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hxd⟩
      rcases hv.2.2 x hxd (hxQ x hx) with h | h
      · exact h
      · rcases hmem x hx with h' | h' | ⟨-, h'⟩
        · subst h'; exact absurd h (Paper.Lib.Precedes.asymm hnd huv)
        · exact h'
        · exact absurd h' (Paper.Lib.Precedes.asymm hnd h)
    · rintro rfl; exact ⟨hvS, hv.1⟩
  · intro e he1 her hed
    rw [Finset.disjoint_left]
    intro x hx hxe
    have hx' := List.mem_toFinset.1 hx
    rcases hed with hec | hde
    · -- every vertex of `X_e` on `Q` precedes `u`
      have hmb' := hord e c he1 hec (le_of_lt (lt_of_lt_of_le hcd hdr))
      have hxu : Precedes Q x u := hmb'.2.2.2 x hxe (hxQ x hx') u hu.1 hu.2.1
      rcases hmem x hx' with h | h | ⟨h, -⟩
      · subst h; exact Paper.Lib.Precedes.ne hxu rfl
      · subst h; exact Paper.Lib.Precedes.asymm hnd huv hxu
      · exact Paper.Lib.Precedes.asymm hnd h hxu
    · have hmb' := hord d e (le_trans hc (le_of_lt hcd)) hde her
      have hvx : Precedes Q v x := hmb'.2.2.2 v hv.1 hv.2.1 x hxe (hxQ x hx')
      rcases hmem x hx' with h | h | ⟨-, h⟩
      · subst h; exact Paper.Lib.Precedes.asymm hnd huv hvx
      · subst h; exact Paper.Lib.Precedes.ne hvx rfl
      · exact Paper.Lib.Precedes.asymm hnd h hvx

theorem def_s3_grid.cell_subpath (h_sub : Paper.Statements.obs_subpath.i)
    (h_ord : Paper.Statements.obs_subpath.i_order) : Paper.Statements.def_s3_grid.cell_subpath := by
  intro V _ D U Z hU hZ hI
  obtain ⟨Y, hne, hnd, hY⟩ := hI
  have hYU : (listGraph Y).IsSubgraph (listGraph U) := by
    rw [hY]; exact Paper.Lib.inter_isSubgraph_left _ _
  have hYZ : (listGraph Y).IsSubgraph (listGraph Z) := by
    rw [hY]; exact Paper.Lib.inter_isSubgraph_right _ _
  -- `obs:subpath`(i) is applied in the digraphs formed by `U` and by `Z`
  have hUU : IsPath (listGraph U) U := ⟨Paper.Lib.IsWalk.isWalk_listGraph hU.1, hU.2⟩
  have hZZ : IsPath (listGraph Z) Z := ⟨Paper.Lib.IsWalk.isWalk_listGraph hZ.1, hZ.2⟩
  have hYU' : IsPath (listGraph U) Y := Paper.Lib.Stage3a1.isPath_of_listGraph_isSubgraph hne hnd hYU
  have hYZ' : IsPath (listGraph Z) Y := Paper.Lib.Stage3a1.isPath_of_listGraph_isSubgraph hne hnd hYZ
  obtain ⟨a, ha⟩ := Paper.Lib.exists_startsAt hne
  obtain ⟨b, hb⟩ := Paper.Lib.exists_endsAt hne
  obtain ⟨h1, h2⟩ := h_sub V (listGraph U) U Y hUU hYU' hYU a b ha hb
  obtain ⟨h1', h2'⟩ := h_sub V (listGraph Z) Z Y hZZ hYZ' hYZ a b ha hb
  have memY : ∀ x ∈ U, x ∈ Z → x ∈ Y := fun x hxU hxZ => by
    have : x ∈ ((listGraph U).inter (listGraph Z)).verts :=
      Finset.mem_inter.2 ⟨Paper.Lib.mem_listGraph_verts.2 hxU, Paper.Lib.mem_listGraph_verts.2 hxZ⟩
    rw [← hY] at this; exact Paper.Lib.mem_listGraph_verts.1 this
  refine ⟨⟨a, b, h1, by rw [← hY, ← h2]⟩, ⟨a, b, h1', by rw [← hY, ← h2']⟩, ?_⟩
  intro x hxU hxZ y hyU hyZ
  rw [← h_ord V (listGraph U) U Y hUU hYU' hYU x (memY x hxU hxZ) y (memY y hyU hyZ),
    h_ord V (listGraph Z) Z Y hZZ hYZ' hYZ x (memY x hxU hxZ) y (memY y hyU hyZ)]

theorem lem_s3_walks.step_monotone : Paper.Statements.lem_s3_walks.step_monotone := by
  intro V _ D p w m L hT i n R hi hin hR R' hR'
  cases n with
  | zero =>
    simp only [walkReach, Finset.mem_singleton] at hR'
    rw [hR', Paper.Lib.Stage3a1.mem_walkReach_succ]
    refine ⟨hR, fun _ => R, ⟨fun g _ => hR, fun g _ => Or.inl rfl⟩, rfl, rfl⟩
  | succ k =>
    rw [Paper.Lib.Stage3a1.mem_walkReach_succ] at hR' ⊢
    obtain ⟨hR'm, X, hX, hXi, hXe⟩ := hR'
    refine ⟨hR'm, _, Paper.Lib.Stage3a1.temporalWalk_extend hX hR'm (Or.inl hXe.symm), ?_, ?_⟩
    · rw [ite_eq_left (by omega)]; exact hXi
    · rw [ite_eq_right (by omega)]

theorem lem_s3_walks.step_grow (h_strong : Paper.Statements.lem_s3_lift.item_s3_lift_strong)
    (h_mono : Paper.Statements.lem_s3_walks.step_monotone) :
    Paper.Statements.lem_s3_walks.step_grow := by
  intro V _ D p w m L hT i n R hi hin hR hne
  have hsub := Paper.Lib.Stage3a1.walkReach_subset (p := p) (i := i) hR n
  have hss : walkReach p (references p L 1 m) i R n ⊂ references p L 1 m := lt_of_le_of_ne hsub hne
  obtain ⟨U', hU'R, hU'Q⟩ := Finset.exists_of_ssubset hss
  -- `R` lies in every `walkReach` up to `n`
  have hRin : ∀ n', n' ≤ n → R ∈ walkReach p (references p L 1 m) i R n' := by
    intro n' hn'
    induction n' with
    | zero => simp [walkReach]
    | succ k ih => exact h_mono V D p w m L hT i k R hi (by omega) hR (ih (by omega))
  have hstrong := h_strong V D p w m L hT (i + n) (Finset.mem_Icc.2 ⟨by omega, hin⟩)
  obtain ⟨Pth, hP, hPs, hPe⟩ := hstrong.2 R hR U' hU'R
  obtain ⟨W, hWQ, W', hW'Q, hWW'⟩ := Paper.Lib.Stage3a1.exists_arc_leaving hP.1 hPs hPe
    (hRin n le_rfl) hU'Q
  have hW'R : W' ∈ references p L 1 m :=
    (auxDigraph (p.S (i + n)) (references p L 1 m)).arcs_sub _ hWW' |>.2
  have hW'next : W' ∈ walkReach p (references p L 1 m) i R (n + 1) := by
    rw [Paper.Lib.Stage3a1.mem_walkReach_succ]
    refine ⟨hW'R, ?_⟩
    cases n with
    | zero =>
      simp only [walkReach, Finset.mem_singleton] at hWQ
      subst hWQ
      refine ⟨_, Paper.Lib.Stage3a1.temporalWalk_single hR hW'R (Or.inr (by simpa using hWW')),
        by simp, by simp⟩
    | succ k =>
      rw [Paper.Lib.Stage3a1.mem_walkReach_succ] at hWQ
      obtain ⟨-, X, hX, hXi, hXe⟩ := hWQ
      refine ⟨_, Paper.Lib.Stage3a1.temporalWalk_extend hX hW'R
        (Or.inr (by rw [hXe]; simpa [Nat.add_assoc] using hWW')), ?_, ?_⟩
      · rw [ite_eq_left (by omega)]; exact hXi
      · rw [ite_eq_right (by omega)]
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.2 ⟨h_mono V D p w m L hT i n R hi hin hR,
    fun h => hW'Q (h ▸ hW'next)⟩

theorem lem_s3_walks.step_count (h_mono : Paper.Statements.lem_s3_walks.step_monotone)
    (h_grow : Paper.Statements.lem_s3_walks.step_grow)
    (h_refs : Paper.Statements.def_s3_temporal.refs_linkage) :
    Paper.Statements.lem_s3_walks.step_count := by
  intro V _ D p w m L hT i j R hi hij hjm hw hR
  have hcard : (references p L 1 m).card = w := (h_refs V D p w m L hT).2
  have key : ∀ n, n ≤ j - i + 1 → walkReach p (references p L 1 m) i R n = references p L 1 m ∨
      n + 1 ≤ (walkReach p (references p L 1 m) i R n).card := by
    intro n hn
    induction n with
    | zero => right; simp [walkReach]
    | succ k ih =>
      have hk : i + k ≤ m := by omega
      rcases ih (by omega) with h | h
      · left
        apply Finset.Subset.antisymm (Paper.Lib.Stage3a1.walkReach_subset hR _)
        intro x hx; exact h_mono V D p w m L hT i k R hi hk hR (by rw [h]; exact hx)
      · by_cases h' : walkReach p (references p L 1 m) i R k = references p L 1 m
        · left
          apply Finset.Subset.antisymm (Paper.Lib.Stage3a1.walkReach_subset hR _)
          intro x hx; exact h_mono V D p w m L hT i k R hi hk hR (by rw [h']; exact hx)
        · right
          have := h_grow V D p w m L hT i k R hi hk hR h'
          omega
  rcases key (j - i + 1) le_rfl with h | h
  · exact h
  · apply Finset.eq_of_subset_of_card_le (Paper.Lib.Stage3a1.walkReach_subset hR _)
    rw [hcard]; omega

theorem lem_s3_walks (h_count : Paper.Statements.lem_s3_walks.step_count) :
    Paper.Statements.lem_s3_walks := by
  intro V _ D p w m L hT i j hi hij hjm hw R hR R' hR'
  have h := h_count V D p w m L hT i j R hi hij hjm hw hR
  have hmem : R' ∈ walkReach p (references p L 1 m) i R (j - i + 1) := by rw [h]; exact hR'
  rw [Paper.Lib.Stage3a1.mem_walkReach_succ] at hmem
  obtain ⟨-, X, hX, hXi, hXe⟩ := hmem
  have e : i + (j - i) = j := by omega
  rw [e] at hX hXe
  exact ⟨X, hX, hXi, hXe⟩

theorem def_s3_temporal.refs_exist : Paper.Statements.def_s3_temporal.refs_exist := by
  intro V _ D p w m hm hW
  classical
  refine ⟨fun i => if h : ∃ R, IsXYLinkage (p.S i) (p.A i) (p.B i) R ∧ R.card = w then h.choose
    else ∅, ?_⟩
  intro i hi
  have hi' := Finset.mem_Icc.1 hi
  obtain ⟨-, -, -, hAc, hBc, hwl⟩ := hW.2.2.2.2.1 i hi'.1 hi'.2
  have hex : ∃ R, IsXYLinkage (p.S i) (p.A i) (p.B i) R ∧ R.card = w := by
    obtain ⟨R, hR, hRc⟩ := hwl (p.A i) subset_rfl (p.B i) subset_rfl (by rw [hAc, hBc])
    exact ⟨R, hR, hRc.trans hAc⟩
  simp only [dite_eq_left hex]
  exact hex.choose_spec

theorem def_s3_temporal.lift_exists : Paper.Statements.def_s3_temporal.lift_exists := by
  intro V _ D p w m L hT i j X hi hij hjm hX
  classical
  refine ⟨fun g => if h : ∃ J, IsHop (p.S g) (references p L 1 m) (X g) (X (g + 1)) J then
    h.choose else [], ?_⟩
  intro g hg hne
  have h1 := (hX.2 g hg).resolve_left hne
  simp only [auxDigraph, Finset.mem_filter] at h1
  have hex := h1.2
  simp only [dite_eq_left hex]
  exact hex.choose_spec

theorem lem_s3_lift.strong_step_1 (h_refs : Paper.Statements.def_s3_temporal.refs_linkage) :
    Paper.Statements.lem_s3_lift.strong_step_1 := by
  intro V _ D p w m L hT i hi
  exact ⟨(h_refs V D p w m L hT).2, hT.2.1.1⟩

theorem lem_s3_lift.strong_step_2 (h_seg : Paper.Statements.def_s3_temporal.segment) :
    Paper.Statements.lem_s3_lift.strong_step_2 := by
  intro V _ D p w m L hT i hi R hR R' hR' _
  have hi' := Finset.mem_Icc.1 hi
  have hL := (hT.2.2 i hi).1
  have hs1 := ((h_seg V D p w m L hT i hi).1 R hR).1
  have hs2 := ((h_seg V D p w m L hT i hi).1 R' hR').1
  obtain ⟨⟨x, hxA, hx⟩, -⟩ := hL.2 _ hs1
  obtain ⟨-, ⟨y, hyB, hy⟩⟩ := hL.2 _ hs2
  obtain ⟨-, -, -, -, -, hwl⟩ := hT.2.1.2.2.2.2.1 i hi'.1 hi'.2
  obtain ⟨Rk, hRk, hRkc⟩ := hwl {x} (Finset.singleton_subset_iff.2 hxA) {y}
    (Finset.singleton_subset_iff.2 hyB) (by simp)
  rw [Finset.card_singleton] at hRkc
  obtain ⟨Q, rfl⟩ := Finset.card_eq_one.1 hRkc
  have hQ := hRk.1.1 Q (Finset.mem_singleton_self Q)
  obtain ⟨⟨x', hx', hQx⟩, ⟨y', hy', hQy⟩⟩ := hRk.2 Q (Finset.mem_singleton_self Q)
  rw [Finset.mem_singleton] at hx' hy'
  subst hx'; subst hy'
  exact ⟨x', y', Q, hx, hy, hQ, hQx, hQy⟩

/-- Tacit use of `sec_prelim_digraphs.subpath_wd`: the subpath of the path between two consecutive
meetings with references (and the rest of the path after the first meeting) is a path with the
expected ends. -/
theorem lem_s3_lift.strong_step_3 (h_refs : Paper.Statements.def_s3_temporal.refs_linkage)
    (h_sub : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_s3_lift.strong_step_3 := by
  intro V _ D p w m L hT i hi R hR R' hR'
  classical
  set Rs := references p L 1 m with hRs
  have hlink := (h_refs V D p w m L hT).1.1
  -- references with a common vertex are equal
  have heq : ∀ U ∈ Rs, ∀ U' ∈ Rs, ∀ z, z ∈ U → z ∈ U' → U = U' := by
    intro U hU U' hU' z hz hz'
    by_contra hne
    exact Finset.disjoint_left.1 (hlink.2 hU hU' hne) (List.mem_toFinset.2 hz)
      (List.mem_toFinset.2 hz')
  -- strong induction on the length of the path
  suffices H : ∀ n (Q : List V) (x y : V) (U : List V), Q.length ≤ n → IsPath (p.S i) Q →
      StartsAt Q x → EndsAt Q y → U ∈ Rs → x ∈ U → y ∈ R' →
      ∃ W, IsWalk (auxDigraph (p.S i) Rs) W ∧ StartsAt W U ∧ EndsAt W R' by
    intro Q x y hQ hx hy hxR hyR'
    exact H Q.length Q x y R le_rfl hQ hx hy hR hxR hyR'
  intro n
  induction n with
  | zero =>
    intro Q x y U hn hQ
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) (Paper.Lib.IsPath.ne_nil hQ)
  | succ n ih =>
    intro Q x y U hn hQ hx hy hU hxU hyR'
    obtain ⟨Q', rfl⟩ : ∃ Q', Q = x :: Q' := ⟨Q.tail, Paper.Lib.StartsAt.eq_cons hx⟩
    by_cases hQ' : Q' = []
    · subst hQ'
      have hxy : x = y := by simpa [EndsAt] using hy
      subst hxy
      have := heq U hU R' hR' x hxU hyR'
      subst this
      exact ⟨[U], Paper.Lib.isWalk_singleton hU, rfl, rfl⟩
    · -- the first vertex of `Q'` on a reference
      let P : V → Bool := fun v => decide (∃ U'' ∈ Rs, v ∈ U'')
      have hyQ' : y ∈ Q' := by
        have := (Paper.Lib.endsAt_cons_of_ne_nil hQ').1 hy
        exact Paper.Lib.EndsAt.mem this
      have hex : ∃ v ∈ Q', P v = true := ⟨y, hyQ', by simp [P]; exact ⟨R', hR', hyR'⟩⟩
      have hk := List.findIdx_lt_length_of_exists hex
      set k := Q'.findIdx P with hkdef
      have hPk : P Q'[k] = true := List.findIdx_getElem (w := hk)
      obtain ⟨U'', hU'', hzU''⟩ : ∃ U'' ∈ Rs, Q'[k] ∈ U'' := by simpa [P] using hPk
      have hnot : ∀ t (ht : t < k), ∀ U''' ∈ Rs, Q'[t]'(lt_trans ht hk) ∉ U''' := by
        intro t ht U''' hU''' hmem
        have := List.not_of_lt_findIdx (p := P) (xs := Q') ht
        simp [P] at this
        exact this U''' hU''' hmem
      -- the subpaths `Q[x, Q'[k]]` and `Q[Q'[k], y]`
      have hzQ : Q'[k] ∈ x :: Q' := List.mem_cons_of_mem _ (List.getElem_mem hk)
      have hxz : x ≠ Q'[k] := fun h => (List.nodup_cons.1 hQ.2).1 (h ▸ List.getElem_mem hk)
      have hidx : (x :: Q').idxOf Q'[k] = k + 1 := by
        have := List.Nodup.idxOf_getElem hQ.2 (k + 1) (by simp; omega)
        simpa using this
      have hzy : Q'[k] = y ∨ Precedes (x :: Q') Q'[k] y := by
        by_cases h : Q'[k] = y
        · exact Or.inl h
        · exact Or.inr (Paper.Lib.EndsAt.precedes hy hzQ h)
      have hdeq : subpath (x :: Q') Q'[k] y = Q'.drop k := by
        rw [Paper.Lib.subpath_eq_drop hQ.2 hy hzQ, hidx, List.drop_succ_cons]
      obtain ⟨hdrop, hdS, hdE, -⟩ := h_sub V (p.S i) (x :: Q') Q'[k] y hQ hzQ hzy
      rw [hdeq] at hdrop hdS hdE
      obtain ⟨W, hW, hWs, hWe⟩ := ih (Q'.drop k) Q'[k] y U'' (by simp at hn ⊢; omega) hdrop hdS
        hdE hU'' hzU'' hyR'
      by_cases hUU : U = U''
      · subst hUU; exact ⟨W, hW, hWs, hWe⟩
      · -- the hop from `U` to `U''`
        have hteq : subpath (x :: Q') x Q'[k] = (x :: Q').take (k + 2) := by
          rw [Paper.Lib.subpath_eq_take hx, hidx]
        obtain ⟨hJ, hJs, hJe, -⟩ := h_sub V (p.S i) (x :: Q') x Q'[k] hQ (Paper.Lib.StartsAt.mem hx)
          (Or.inr (Paper.Lib.StartsAt.precedes hx hzQ hxz))
        rw [hteq] at hJ hJs hJe
        have hJi : ∀ R''' ∈ Rs, InternallyDisjoint ((x :: Q').take (k + 2)) (listGraph R''') := by
          intro R''' hR'''
          unfold InternallyDisjoint
          rw [List.take_succ_cons, Paper.Lib.Stage3a1.innerVerts_cons_take hk]
          rw [Finset.disjoint_left]
          intro v hv hvR
          rw [List.mem_toFinset, List.mem_iff_getElem] at hv
          obtain ⟨t, ht, rfl⟩ := hv
          simp only [List.length_take] at ht
          have ht' : t < k := by omega
          have := hnot t ht' R''' hR'''
          simp only [List.getElem_take] at hvR
          exact this (Paper.Lib.mem_listGraph_verts.1 hvR)
        have harc : (U, U'') ∈ (auxDigraph (p.S i) Rs).arcs := by
          simp only [auxDigraph, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hU, hU''⟩, _, hU, hU'', hUU, hJ, ⟨x, hxU, hJs⟩, ⟨Q'[k], hzU'', hJe⟩, hJi⟩
        refine ⟨U :: W, Paper.Lib.IsWalk.cons hW hWs harc, by simp [StartsAt], ?_⟩
        exact (Paper.Lib.endsAt_cons_of_ne_nil (Paper.Lib.IsWalk.ne_nil hW)).2 hWe

/-- Tacit use of `sec_prelim_digraphs.reach_self`: every reference reaches itself in `Γ_i` (the case
`U = U'` of strong connectivity). -/
theorem lem_s3_lift.item_s3_lift_strong (h_1 : Paper.Statements.lem_s3_lift.strong_step_1)
    (h_2 : Paper.Statements.lem_s3_lift.strong_step_2)
    (h_3 : Paper.Statements.lem_s3_lift.strong_step_3)
    (h_wp : Paper.Statements.obs_walk_path)
    (h_rs : Paper.Statements.sec_prelim_digraphs.reach_self) :
    Paper.Statements.lem_s3_lift.item_s3_lift_strong := by
  intro V _ D p w m L hT i hi
  obtain ⟨hcard, hw⟩ := h_1 V D p w m L hT i hi
  refine ⟨Finset.card_pos.1 (by omega), ?_⟩
  intro U hU U' hU'
  by_cases hUU : U = U'
  · subst hUU; exact Paper.Lib.Reachable.refl h_rs hU
  · obtain ⟨x, y, Q, hx, hy, hQ, hQx, hQy⟩ := h_2 V D p w m L hT i hi U hU U' hU' hUU
    obtain ⟨W, hW, hWs, hWe⟩ := h_3 V D p w m L hT i hi U hU U' hU' Q x y hQ hQx hQy
      (Paper.Lib.Stage3a1.mem_of_mem_refSegment (Paper.Lib.StartsAt.mem hx))
      (Paper.Lib.Stage3a1.mem_of_mem_refSegment (Paper.Lib.EndsAt.mem hy))
    obtain ⟨P, hP, hPs, hPe, -, -⟩ := h_wp _ _ W U U' hW hWs hWe
    exact ⟨P, hP, hPs, hPe⟩

theorem sec_s3_prep.rrst_acyclic : Paper.Statements.sec_s3_prep.rrst_acyclic := by
  intro V _ D
  constructor
  · intro hac ⟨vs, es, hne, hnd, hlen, hes, hinc⟩
    -- the circuit is a cycle of `D`
    have hn : 0 < vs.length := List.length_pos_iff.2 hne
    have hget : ∀ i (hi : i < vs.length), ∃ e ∈ D.arcs, vs[i] = e.1 ∧
        vs[(i + 1) % vs.length]'(Nat.mod_lt _ hn) = e.2 := by
      intro i hi
      have hie : i < es.length := by omega
      obtain ⟨h1, h2⟩ := hinc i es[i] (List.getElem?_eq_getElem hie)
      refine ⟨es[i], hes _ (List.getElem_mem _), ?_, ?_⟩
      · rw [List.getElem?_eq_getElem hi] at h1; exact Option.some_injective _ h1
      · rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn)] at h2; exact Option.some_injective _ h2
    have h2 : 2 ≤ vs.length := by
      by_contra hlt
      have h1 : vs.length = 1 := by omega
      obtain ⟨e, he, h1', h2'⟩ := hget 0 hn
      have : (0 + 1) % vs.length = 0 := by rw [h1]
      simp only [this] at h2'
      exact D.loopless e he (h1'.symm.trans h2')
    apply hac vs
    refine ⟨h2, ⟨?_, hnd⟩, ?_⟩
    · rw [Paper.Lib.isWalk_iff_listArcs]
      refine ⟨hne, fun v hv => ?_, fun e he => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
        obtain ⟨e, he, h1, -⟩ := hget i hi
        rw [h1]; exact (D.arcs_sub e he).1
      · obtain ⟨i, hi, rfl⟩ := Paper.Lib.Stage3a1.mem_listArcs_iff_getElem'.1 he
        obtain ⟨e, he, h1, h2⟩ := hget i (by omega)
        have : (i + 1) % vs.length = i + 1 := Nat.mod_eq_of_lt hi
        simp only [this] at h2
        rw [h1, h2]; exact he
    · obtain ⟨e, he, h1, h2⟩ := hget (vs.length - 1) (by omega)
      have : (vs.length - 1 + 1) % vs.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [this] at h2
      refine ⟨vs[vs.length - 1], vs[0], ?_, ?_, ?_⟩
      · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
      · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
      · rw [h1, h2]; exact he
  · intro hnc C hC
    apply hnc
    obtain ⟨h2, hP, a, b, ha, hb, hab⟩ := hC
    have hn : 0 < C.length := by omega
    refine ⟨C, List.ofFn (fun i : Fin C.length =>
      (C[i.1], C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hn))), Paper.Lib.IsPath.ne_nil hP, hP.2,
      by simp, ?_, ?_⟩
    · intro e he
      obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_ofFn.1 he
      show (C[i], C[(i + 1) % C.length]'(Nat.mod_lt _ hn)) ∈ D.arcs
      by_cases hi1 : i + 1 < C.length
      · have : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hi1
        simp only [this]
        exact Paper.Lib.IsWalk.mem_arcs hP.1
          (Paper.Lib.Stage3a1.mem_listArcs_iff_getElem'.2 ⟨i, hi1, rfl⟩)
      · have hi' : i = C.length - 1 := by omega
        subst hi'
        have : (C.length - 1 + 1) % C.length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [this]
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hn] at hb
        rw [Option.some_injective _ ha, Option.some_injective _ hb]; exact hab
    · intro i e he
      have hi : i < C.length := by
        have := (List.getElem?_eq_some_iff.1 he).1; simpa using this
      rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_ofFn] at he
      obtain rfl := Option.some_injective _ he
      exact ⟨List.getElem?_eq_getElem hi, List.getElem?_eq_getElem _⟩

theorem prop_rrst_column (h_RRST : Paper.Cited.ReedRST96_4_6)
    (h_ac : Paper.Statements.sec_s3_prep.rrst_acyclic)
    (h_paths : Paper.Statements.sec_s3_prep.rrst_paths) : Paper.Statements.prop_rrst_column := by
  intro V _ r hr F U hF hU hdisj hQ
  obtain ⟨hp1, hp2, hp3⟩ := h_paths V F
  obtain ⟨Q, hQp, hQm⟩ := hQ
  obtain ⟨R, hR, I, hI, hIc, hIp⟩ := h_RRST V (V × V) F.toRRST r hr ((h_ac V F).1 hF)
    (fun c => (listGraph (U c)).toRRSTSub)
    (fun c hc => hp1 (U c) (hU c hc))
    (fun c hc c' hc' hne => hdisj c hc c' hc' hne)
    (listGraph Q).toRRSTSub (hp1 Q hQp)
    (fun c hc => by
      obtain ⟨v, hvQ, hvU⟩ := hQm c hc
      rw [Finset.not_disjoint_iff]
      exact ⟨v, List.mem_toFinset.2 hvQ, List.mem_toFinset.2 hvU⟩)
  obtain ⟨Z, hZ, rfl⟩ := hp2 R hR
  refine ⟨Z, hZ, I, hI, hIc, fun c hc => ?_⟩
  exact (hp3 _).1 (hIp c hc)

theorem fig_s3_web : Paper.Statements.fig_s3_web := by
  refine ⟨?_, ?_⟩
  · dsimp only
    refine ⟨⟨?_, by decide, ?_, by decide⟩, Paper.Lib.Stage3a1.gridW1_of_check (by decide),
      Paper.Lib.Stage3a1.gridW2_of_check (by decide), ?_,
      Paper.Lib.Stage3a1.meetsInOrder_of_check (by decide),
      Paper.Lib.Stage3a1.meetsInOrder_of_check (by decide),
      Paper.Lib.Stage3a1.meetsInOrder_of_check (by decide), by decide⟩
    · simp only [Paper.Lib.Stage3a1.isPath_iff_check]; decide
    · simp only [Paper.Lib.Stage3a1.isPath_iff_check]; decide
    · intro h
      have h1 := (h 2 (by decide) 1 2 le_rfl (by norm_num) (by norm_num)).2.2.2 4 (by decide)
        (by decide) 3 (by decide) (by decide)
      rw [Paper.Lib.precedes_iff_idxOf (by decide)] at h1
      revert h1; decide
  · dsimp only
    refine ⟨⟨le_refl _ |>.trans (by norm_num), ⟨?_, by decide, ?_, by decide⟩,
      Paper.Lib.Stage3a1.gridW1_of_check (by decide),
      Paper.Lib.Stage3a1.gridW2_of_check (by decide),
      Paper.Lib.Stage3a1.gridW3_of_check (by decide)⟩, by decide⟩
    · simp only [Paper.Lib.Stage3a1.isPath_iff_check]; decide
    · simp only [Paper.Lib.Stage3a1.isPath_iff_check]; decide

theorem def_s3_grid.w1_w2_not_w3 (h_fig : Paper.Statements.fig_s3_web) :
    Paper.Statements.def_s3_grid.w1_w2_not_w3 := by
  obtain ⟨⟨hB, h1, h2, h3, -⟩, -⟩ := h_fig
  exact ⟨_, 3, _, _, by norm_num, hB, h1, h2, h3⟩

/-- Tacit use of `sec_prelim_digraphs.linkage_distinct_ends`: distinct paths of `𝓛_1` have distinct
starts, so distinct paths of `𝓛_1` give distinct references (the order of `𝓡` is `w`). Tacit use of
`sec_prelim_digraphs.concat_wd`: a reference is the concatenation of its pieces, so its first vertex is the
first vertex of its piece in `𝓛_1` and consecutive pieces match (Lib `temporal_refs_pieces`,
`startsAt_refUpTo`). -/
theorem def_s3_temporal.refs_linkage (h_iii : Paper.Statements.lem_s3_parts.iii_concat)
    (h_full : Paper.Statements.obs_full_linkage) (h_spec : Paper.Statements.def_part.special)
    (h_dist : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends)
    (h_cwd : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.def_s3_temporal.refs_linkage := by
  intro V _ D p w m L hT
  obtain ⟨hLse, hPse⟩ := Paper.Lib.Stage3a1.temporal_ends hT
    (fun E X Y s R => h_full V E X Y s R)
  have hsetup := Paper.Lib.Stage3a1.temporal_setup hT hLse hPse
    (fun μ h1 h2 => h_spec V D p w 1 m hT.2.1 μ h1 h2)
  obtain ⟨R, hRmem, hRlink, hRcard, -, -⟩ := h_iii V D p w 1 m m w _ _ L p.P hT.2.1 hsetup
  have hL1 := (hT.2.2 1 (Finset.mem_Icc.2 ⟨le_rfl, hT.1⟩))
  have hsub : references p L 1 m ⊆ R := by
    intro Q hQ
    obtain ⟨Q₀, -, -, hpieces, rfl⟩ := Paper.Lib.Stage3a1.temporal_refs_pieces h_cwd hT hLse hPse hQ
    exact (hRmem _).2 ⟨_, hpieces, rfl⟩
  have hcard : (references p L 1 m).card = w := by
    unfold references
    rw [Finset.card_image_of_injOn, hL1.2]
    intro Q₁ hQ₁ Q₂ hQ₂ heq
    obtain ⟨x₁, hx₁⟩ := Paper.Lib.exists_startsAt (Paper.Lib.IsLinkage.ne_nil hL1.1.1 hQ₁)
    obtain ⟨x₂, hx₂⟩ := Paper.Lib.exists_startsAt (Paper.Lib.IsLinkage.ne_nil hL1.1.1 hQ₂)
    have h1 := Paper.Lib.Stage3a1.startsAt_refUpTo h_cwd (p := p) (L := L) hx₁ (m - 1)
    have h2 := Paper.Lib.Stage3a1.startsAt_refUpTo h_cwd (p := p) (L := L) hx₂ (m - 1)
    simp only at heq
    rw [heq] at h1
    have := Paper.Lib.StartsAt.unique h1 h2
    subst this
    exact Paper.Lib.IsLinkage.eq_of_startsAt h_dist hL1.1.1 hQ₁ hQ₂ hx₁ hx₂
  have heq : references p L 1 m = R :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hRcard, hcard])
  rw [heq, ← (hLse 1 le_rfl hT.1).1, ← (hLse m hT.1 le_rfl).2]
  exact ⟨hRlink, hRcard⟩

/-- Line 8240: "the segment of a reference `R` in `S_i` is `R_i = R ∩ S_i ∈ 𝓛_i`." Hypotheses:
`def_s3_temporal.refs_linkage` and `lem_s3_parts.iii_inter` (the paths of the concatenation meet `S_i`
exactly in the paths of `𝓛_i`), with the tacit uses `obs_full_linkage` (the ends of the linkages are the
interfaces), `def_part.special` (`D_{i,i} = S_i`) and `sec_prelim_digraphs.concat_wd` (a reference is the
concatenation of its pieces: consecutive pieces match, and each piece is a contiguous part of the
reference; Lib `temporal_refs_pieces`, `refPiece_facts`). -/
theorem def_s3_temporal.segment (h_refs : Paper.Statements.def_s3_temporal.refs_linkage)
    (h_inter : Paper.Statements.lem_s3_parts.iii_inter)
    (h_full : Paper.Statements.obs_full_linkage) (h_spec : Paper.Statements.def_part.special)
    (h_cwd : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.def_s3_temporal.segment := by
  intro V _ D p w m L hT i hi
  have hi' := Finset.mem_Icc.1 hi
  obtain ⟨hLse, hPse⟩ := Paper.Lib.Stage3a1.temporal_ends hT
    (fun E X Y s R => h_full V E X Y s R)
  have hsetup := Paper.Lib.Stage3a1.temporal_setup hT hLse hPse
    (fun μ h1 h2 => h_spec V D p w 1 m hT.2.1 μ h1 h2)
  obtain ⟨hlink, hcard⟩ := h_refs V D p w m L hT
  -- the segment of a reference in `S_i` is its piece `2i-1`
  have key : ∀ R ∈ references p L 1 m, ∃ Y ∈ L i, refSegment R (p.S i) = Y ∧
      listGraph Y = (listGraph R).inter (p.S i) := by
    intro R hR
    obtain ⟨Q, -, hQne, hpieces, hRe⟩ := Paper.Lib.Stage3a1.temporal_refs_pieces h_cwd hT hLse hPse hR
    have hint := (h_inter V D p w 1 m m w _ _ L p.P hT.2.1 hsetup _ hpieces).2 i hi'.1 hi'.2
    rw [h_spec V D p w 1 m hT.2.1 i hi'.1 hi'.2, ← hRe] at hint
    refine ⟨_, hpieces.1 i hi'.1 hi'.2, ?_, hint.symm⟩
    have hnd : R.Nodup := (Paper.Lib.IsLinkage.isPath hlink.1 hR).2
    obtain ⟨hinf, -, -⟩ := Paper.Lib.Stage3a1.refPiece_facts h_cwd (p := p) (L := L) hQne hT.1
    apply Paper.Lib.Stage3a1.filter_eq_of_infix hnd (hRe ▸ hinf _ (by omega) (by omega))
    intro v hv
    have hv' := congrArg Digraph.verts hint
    simp only [Paper.Lib.listGraph_verts] at hv'
    constructor
    · intro hvS
      have : v ∈ ((listGraph R).inter (p.S i)).verts :=
        Finset.mem_inter.2 ⟨Paper.Lib.mem_listGraph_verts.2 hv, hvS⟩
      rw [hv'] at this; exact List.mem_toFinset.1 this
    · intro hvY
      have : v ∈ ((listGraph R).inter (p.S i)).verts := by
        rw [hv']; exact List.mem_toFinset.2 hvY
      exact (Finset.mem_inter.1 this).2
  refine ⟨fun R hR => ?_, ?_⟩
  · obtain ⟨Y, hY, h1, h2⟩ := key R hR
    rw [h1]; exact ⟨hY, h2⟩
  · have hsub : (references p L 1 m).image (fun R => refSegment R (p.S i)) ⊆ L i := by
      intro Y hY
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hY
      obtain ⟨Y, hY, h1, -⟩ := key R hR
      rw [h1]; exact hY
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn, hcard, (hT.2.2 i hi).2]
    intro R hR R' hR' heq
    simp only at heq
    obtain ⟨Y, hY, h1, -⟩ := key R hR
    obtain ⟨x, hx⟩ := Paper.Lib.exists_startsAt
      (Paper.Lib.IsLinkage.ne_nil (hT.2.2 i hi).1.1 hY)
    have hxS : x ∈ refSegment R (p.S i) := by rw [h1]; exact Paper.Lib.StartsAt.mem hx
    have hxS' : x ∈ refSegment R' (p.S i) := by rw [← heq]; exact hxS
    exact Paper.Lib.IsLinkage.eq_of_mem hlink.1 hR hR'
      (Paper.Lib.Stage3a1.mem_of_mem_refSegment hxS) (Paper.Lib.Stage3a1.mem_of_mem_refSegment hxS')

/-- Tacit uses: `obs_full_linkage` (`st(M) ∈ B(S_g)` lies on the piece of the reference in `S_g`, so it is
the end of that piece), `def_part.special` (`D_{g,g} = S_g`, to read the pieces from `lem:s3-parts`(iii)),
and `sec_prelim_digraphs.linkage_distinct_ends` (a path of `𝓟_g` is determined by its start), and
`sec_prelim_digraphs.concat_wd` (a reference is the concatenation of its pieces, with matching ends, and
its vertices are those of its pieces; Lib `temporal_refs_pieces`, `refPiece_facts`). -/
theorem def_s3_temporal.joins (h_inter : Paper.Statements.lem_s3_parts.iii_inter)
    (h_full : Paper.Statements.obs_full_linkage) (h_spec : Paper.Statements.def_part.special)
    (h_dist : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends)
    (h_cwd : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.def_s3_temporal.joins := by
  intro V _ D p w m L hT R hR g hg1 hgm
  classical
  obtain ⟨hLse, hPse⟩ := Paper.Lib.Stage3a1.temporal_ends hT
    (fun E X Y s R => h_full V E X Y s R)
  have hsetup := Paper.Lib.Stage3a1.temporal_setup hT hLse hPse
    (fun μ h1 h2 => h_spec V D p w 1 m hT.2.1 μ h1 h2)
  obtain ⟨Q, -, hQne, hpieces, hRe⟩ := Paper.Lib.Stage3a1.temporal_refs_pieces h_cwd hT hLse hPse hR
  obtain ⟨-, hmem, -⟩ := Paper.Lib.Stage3a1.refPiece_facts h_cwd (p := p) (L := L) hQne hT.1
  set piece := Paper.Lib.Stage3a1.refPiece p L Q with hpiece
  have hM₀ : piece (2 * g) ∈ p.P g := hpieces.2.1 g hg1 hgm
  have hM₀R : ∀ v ∈ piece (2 * g), v ∈ R := fun v hv => by
    rw [hRe]; exact (hmem v).2 ⟨2 * g, by omega, by omega, hv⟩
  have hLg := hT.2.2 g (Finset.mem_Icc.2 ⟨hg1, by omega⟩)
  have hint := (h_inter V D p w 1 m m w _ _ L p.P hT.2.1 hsetup _ hpieces).2 g hg1 (by omega)
  rw [h_spec V D p w 1 m hT.2.1 g hg1 (by omega), ← hRe] at hint
  have huniq : ∀ M ∈ p.P g, (∀ v ∈ M, v ∈ R) → M = piece (2 * g) := by
    intro M hM hMR
    have hPg := (hT.2.1.2.2.2.2.2.2 g hg1 hgm).1
    obtain ⟨⟨s, hsB, hs⟩, -⟩ := hPg.2 M hM
    have hsS : s ∈ (p.S g).verts := (hT.2.1.2.2.2.2.1 g hg1 (by omega)).2.1 hsB
    have hsY : s ∈ piece (2 * g - 1) := by
      have : s ∈ ((listGraph R).inter (p.S g)).verts :=
        Finset.mem_inter.2 ⟨Paper.Lib.mem_listGraph_verts.2 (hMR s (Paper.Lib.StartsAt.mem hs)),
          hsS⟩
      rw [hint] at this; exact Paper.Lib.mem_listGraph_verts.1 this
    -- `s` is the end of some path of `𝓛_g`, hence of the piece `2g-1`
    have hsE : s ∈ ends (L g) := by rw [(hLse g hg1 (by omega)).2]; exact hsB
    obtain ⟨L', hL', hL'e⟩ := Paper.Lib.mem_ends.1 hsE
    have hL'eq : L' = piece (2 * g - 1) := Paper.Lib.IsLinkage.eq_of_mem hLg.1.1 hL'
      (hpieces.1 g hg1 (by omega)) (Paper.Lib.EndsAt.mem hL'e) hsY
    obtain ⟨x, hx1, hx2⟩ := hpieces.2.2 (2 * g - 1) (by omega) (by omega)
    rw [← hL'eq] at hx1
    have hxs : x = s := Paper.Lib.EndsAt.unique hx1 hL'e
    subst hxs
    rw [show 2 * g - 1 + 1 = 2 * g by omega] at hx2
    exact Paper.Lib.IsLinkage.eq_of_startsAt h_dist hPg.1 hM hM₀ hs hx2
  have hex : ∃ M ∈ p.P g, ∀ v ∈ M, v ∈ R := ⟨_, hM₀, hM₀R⟩
  have hdef : refPathOn (p.P g) R = Classical.choose hex := by
    unfold refPathOn; rw [dite_eq_left hex]
  have hspec' := Classical.choose_spec hex
  rw [hdef]
  refine ⟨hspec'.1, hspec'.2, fun M hM hMR => ?_⟩
  rw [huniq M hM hMR, huniq _ hspec'.1 hspec'.2]

/-- Tacit uses: `sec_prelim_digraphs.subpath_wd` (the parts `(X_g)_g[st, x]` and `(X_{g+1})_g[y, en]` of
the segments are paths) and `sec_prelim_digraphs.concat_wd` (their concatenation with the hop is a walk
from `st((X_g)_g)` to `en((X_{g+1})_g)`). -/
theorem lem_s3_lift.path_step_1 (h_seg : Paper.Statements.def_s3_temporal.segment)
    (h_refs : Paper.Statements.def_s3_temporal.refs_linkage)
    (h_sub : Paper.Statements.sec_prelim_digraphs.subpath_wd) (h_cat : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_s3_lift.path_step_1 := by
  intro V _ D p w m L i j X J hLS g hg
  obtain ⟨hT, hi, hij, hjm, hX, hJ⟩ := hLS
  have hg' := Finset.mem_Icc.1 hg
  have hgm : g ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hXg := hX.1 g (Finset.mem_Icc.2 ⟨hg'.1, by omega⟩)
  have hXg1 := hX.1 (g + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hdisj := Paper.Lib.Stage3a1.refs_eq_of_mem (h_refs V D p w m L hT).1.1
  have hLg := (hT.2.2 g hgm).1
  have hseg := ((h_seg V D p w m L hT g hgm).1 (X g) hXg).1
  have hseg' := ((h_seg V D p w m L hT g hgm).1 (X (g + 1)) hXg1).1
  have hsP := Paper.Lib.IsLinkage.isPath hLg.1 hseg
  have hsP' := Paper.Lib.IsLinkage.isPath hLg.1 hseg'
  obtain ⟨a, ha⟩ := Paper.Lib.exists_startsAt (Paper.Lib.IsPath.ne_nil hsP)
  obtain ⟨b, hb⟩ := Paper.Lib.exists_endsAt (Paper.Lib.IsPath.ne_nil hsP')
  by_cases hw : X (g + 1) = X g
  · rw [Paper.Lib.Stage3a1.liftPiece_wait hw]
    refine ⟨hsP, ⟨a, ha, ha⟩, ⟨b, hb, ?_⟩⟩
    rw [hw] at hb; exact hb
  · have hH := hJ g hg hw
    obtain ⟨-, -, hne, hJP, ⟨x, hxR, hx⟩, ⟨y, hyR', hy⟩, -⟩ := id hH
    rw [Paper.Lib.Stage3a1.liftPiece_move hw hx hy]
    have hxS : x ∈ refSegment (X g) (p.S g) := Paper.Lib.Stage3a1.mem_refSegment.2
      ⟨hxR, Paper.Lib.IsPath.mem_verts hJP (Paper.Lib.StartsAt.mem hx)⟩
    have hyS : y ∈ refSegment (X (g + 1)) (p.S g) := Paper.Lib.Stage3a1.mem_refSegment.2
      ⟨hyR', Paper.Lib.IsPath.mem_verts hJP (Paper.Lib.EndsAt.mem hy)⟩
    obtain ⟨hpP, hpS, hpE, hpI⟩ := Paper.Lib.Stage3a1.listPrefixTo_facts h_sub hsP hxS
    obtain ⟨hqP, hqS, hqE, hqI⟩ := Paper.Lib.Stage3a1.listSuffixFrom_facts h_sub hsP' hyS
    have hpR : ∀ v ∈ listPrefixTo (refSegment (X g) (p.S g)) x, v ∈ X g := fun v hv =>
      Paper.Lib.Stage3a1.mem_of_mem_refSegment (hpI.subset hv)
    have hqR : ∀ v ∈ listSuffixFrom (refSegment (X (g + 1)) (p.S g)) y, v ∈ X (g + 1) :=
      fun v hv => Paper.Lib.Stage3a1.mem_of_mem_refSegment (hqI.subset hv)
    have hJ1 : IsPath (p.S g) (concat (listPrefixTo (refSegment (X g) (p.S g)) x) (J g)) := by
      refine Paper.Lib.IsPath.concat h_cat hpP hJP hpE hx (fun v hv hvJ => ?_)
      rcases Paper.Lib.Stage3a1.hop_mem_ref hH hdisj hvJ hXg (hpR v hv) with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact Paper.Lib.StartsAt.unique h1 hx
      · exact absurd h2 (Ne.symm hw)
    have hJ1e : EndsAt (concat (listPrefixTo (refSegment (X g) (p.S g)) x) (J g)) y :=
      Paper.Lib.EndsAt.concat h_cat hpP.1 hJP.1 hpE hx hy
    refine ⟨?_, ⟨a, ha, Paper.Lib.StartsAt.concat h_cat hJ1.1 hqP.1 hJ1e hqS
        (Paper.Lib.StartsAt.concat h_cat hpP.1 hJP.1 hpE hx (hpS a ha))⟩,
      ⟨b, hb, Paper.Lib.EndsAt.concat h_cat hJ1.1 hqP.1 hJ1e hqS (hqE b hb)⟩⟩
    refine Paper.Lib.IsPath.concat h_cat hJ1 hqP hJ1e hqS (fun v hv hvq => ?_)
    have hvR := hqR v hvq
    rcases (Paper.Lib.mem_concat hpE hx).1 hv with hv | hv
    · exact absurd (hdisj _ hXg _ hXg1 v (hpR v hv) hvR) (Ne.symm hw)
    · rcases Paper.Lib.Stage3a1.hop_mem_ref hH hdisj hv hXg1 hvR with ⟨-, h1⟩ | ⟨h2, -⟩
      · exact absurd h1 hw
      · exact Paper.Lib.EndsAt.unique h2 hy

theorem lem_s3_lift.path_step_2 (h_joins : Paper.Statements.def_s3_temporal.joins)
    (h_seg : Paper.Statements.def_s3_temporal.segment)
    (h_full : Paper.Statements.obs_full_linkage) :
    Paper.Statements.lem_s3_lift.path_step_2 := by
  intro V _ D p w m L i j X J hLS g hg1 hg2
  obtain ⟨hT, hi, hij, hjm, hX, hJ⟩ := hLS
  obtain ⟨hLse, hPse⟩ := Paper.Lib.Stage3a1.temporal_ends hT
    (fun E X Y s R => h_full V E X Y s R)
  have hR := hX.1 (g + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  obtain ⟨hM, hMR, -⟩ := h_joins V D p w m L hT _ hR g (by omega) (by omega)
  set M := refPathOn (p.P g) (X (g + 1)) with hMdef
  have hPg := (hT.2.1.2.2.2.2.2.2 g (by omega) (by omega)).1
  obtain ⟨⟨s, hsB, hs⟩, ⟨t, htA, ht⟩⟩ := hPg.2 M hM
  have hgm : g ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hg1m : g + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hseg := ((h_seg V D p w m L hT g hgm).1 _ hR).1
  have hseg' := ((h_seg V D p w m L hT (g + 1) hg1m).1 _ hR).1
  have hLg := (hT.2.2 g hgm).1
  have hLg1 := (hT.2.2 (g + 1) hg1m).1
  refine ⟨hM, ⟨s, ?_, hs⟩, ⟨t, ?_, ht⟩⟩
  · have hsS : s ∈ refSegment (X (g + 1)) (p.S g) := Paper.Lib.Stage3a1.mem_refSegment.2
      ⟨hMR s (Paper.Lib.StartsAt.mem hs), (hT.2.1.2.2.2.2.1 g (by omega) (by omega)).2.1 hsB⟩
    have hsE : s ∈ ends (L g) := by rw [(hLse g (by omega) (by omega)).2]; exact hsB
    obtain ⟨L', hL', hL'e⟩ := Paper.Lib.mem_ends.1 hsE
    have := Paper.Lib.IsLinkage.eq_of_mem hLg.1 hL' hseg (Paper.Lib.EndsAt.mem hL'e) hsS
    rw [← this]; exact hL'e
  · have htS : t ∈ refSegment (X (g + 1)) (p.S (g + 1)) := Paper.Lib.Stage3a1.mem_refSegment.2
      ⟨hMR t (Paper.Lib.EndsAt.mem ht), (hT.2.1.2.2.2.2.1 (g + 1) (by omega) (by omega)).1 htA⟩
    have htS' : t ∈ starts (L (g + 1)) := by
      rw [(hLse (g + 1) (by omega) (by omega)).1]; exact htA
    obtain ⟨L', hL', hL's⟩ := Paper.Lib.mem_starts.1 htS'
    have := Paper.Lib.IsLinkage.eq_of_mem hLg1.1 hL' hseg' (Paper.Lib.StartsAt.mem hL's) htS
    rw [← this]; exact hL's

theorem lem_s3_lift.path_step_3 (h_1 : Paper.Statements.lem_s3_lift.path_step_1)
    (h_2 : Paper.Statements.lem_s3_lift.path_step_2)
    (h_iii : Paper.Statements.lem_s3_parts.iii_concat) (h_spec : Paper.Statements.def_part.special) :
    Paper.Statements.lem_s3_lift.path_step_3 := by
  intro V _ D p w m L i j X J hLS
  have hp1 := h_1 V D p w m L i j X J hLS
  have hp2 := h_2 V D p w m L i j X J hLS
  obtain ⟨hT, hi, hij, hjm, hX, hJ⟩ := hLS
  have hW := hT.2.1
  -- the end of `T_g` is the start of `M_g`, and the end of `M_g` is the start of `T_{g+1}`
  have hTM : ∀ g, i ≤ g → g < j →
      ∃ y, EndsAt (liftPiece p X J g) y ∧ StartsAt (refPathOn (p.P g) (X (g + 1))) y := by
    intro g h1 h2
    obtain ⟨-, -, ⟨y, hy1, hy2⟩⟩ := hp1 g (Finset.mem_Icc.2 ⟨h1, by omega⟩)
    obtain ⟨-, ⟨y', hy1', hy2'⟩, -⟩ := hp2 g h1 h2
    have := Paper.Lib.EndsAt.unique hy1 hy1'; subst this
    exact ⟨y, hy2, hy2'⟩
  have hMT : ∀ g, i ≤ g → g < j →
      ∃ x, EndsAt (refPathOn (p.P g) (X (g + 1))) x ∧ StartsAt (liftPiece p X J (g + 1)) x := by
    intro g h1 h2
    obtain ⟨-, ⟨x, hx1, hx2⟩, -⟩ := hp1 (g + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    obtain ⟨-, -, ⟨x', hx1', hx2'⟩⟩ := hp2 g h1 h2
    have := Paper.Lib.StartsAt.unique hx1 hx1'; subst this
    exact ⟨x, hx2', hx2⟩
  -- the setting of `lem:s3-parts`(iii) with the intervals `[g,g]`, `g ∈ [i,j]`
  have hsetup : IsPartsConcatSetup p 1 m (j - i + 1) 1 (fun μ => i + μ - 1) (fun μ => i + μ - 1)
      (fun μ => {liftPiece p X J (i + μ - 1)})
      (fun μ => {refPathOn (p.P (i + μ - 1)) (X (i + μ - 1 + 1))}) := by
    refine ⟨by omega, by simp; omega, by simp; omega, fun μ _ _ => le_rfl,
      fun μ h1 h2 => by dsimp only; omega, fun μ h1 h2 => ?_, fun μ h1 h2 => ?_⟩
    · have hg : i + μ - 1 ∈ Finset.Icc i j := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      dsimp only
      rw [h_spec V D p w 1 m hW (i + μ - 1) (by omega) (by omega)]
      exact ⟨Paper.Lib.isLinkage_singleton (hp1 _ hg).1, Finset.card_singleton _⟩
    · obtain ⟨y, hy1, hy2⟩ := hTM (i + μ - 1) (by omega) (by omega)
      obtain ⟨x, hx1, hx2⟩ := hMT (i + μ - 1) (by omega) (by omega)
      dsimp only
      refine ⟨Finset.singleton_subset_iff.2 (hp2 (i + μ - 1) (by omega) (by omega)).1, ?_, ?_⟩
      · rw [Paper.Lib.starts_singleton hy2, Paper.Lib.ends_singleton hy1]
      · rw [Paper.Lib.ends_singleton hx1, show i + (μ + 1) - 1 = i + μ - 1 + 1 by omega,
          Paper.Lib.starts_singleton hx2]
  obtain ⟨R, hRmem, hRlink, -, -, -⟩ := h_iii V D p w 1 m (j - i + 1) 1 _ _ _ _ hW hsetup
  -- the lift is the alternating concatenation of these singletons
  have hmatch := Paper.Lib.Stage3a1.liftSeq_matches hTM hMT
  have hlift : liftOf p X J i j ∈ R := by
    refine (hRmem _).2 ⟨Paper.Lib.Stage3a1.liftSeq p X J i, ⟨fun μ h1 h2 => ?_, fun μ h1 h2 => ?_,
      fun c h1 h2 => hmatch c h1 (by omega)⟩, ?_⟩
    · rw [show 2 * μ - 1 = 2 * (μ - 1) + 1 by omega, Paper.Lib.Stage3a1.liftSeq_odd,
        show i + (μ - 1) = i + μ - 1 by omega]
      exact Finset.mem_singleton_self _
    · rw [show 2 * μ = 2 * (μ - 1) + 2 by omega, Paper.Lib.Stage3a1.liftSeq_even,
        show i + (μ - 1) = i + μ - 1 by omega]
      exact Finset.mem_singleton_self _
    · rw [Paper.Lib.Stage3a1.liftOf_eq_concatFrom, concatRange]
      congr 1
  have hP := Paper.Lib.IsLinkage.isPath hRlink.1 hlift
  rw [show i + 1 - 1 = i by omega, show i + (j - i + 1) - 1 = j by omega] at hP
  obtain ⟨⟨x, hx, hxs⟩, ⟨y, hy, hye⟩⟩ := hRlink.2 _ hlift
  obtain ⟨-, ⟨a, ha1, ha2⟩, -⟩ := hp1 i (Finset.mem_Icc.2 ⟨le_rfl, hij⟩)
  obtain ⟨-, -, ⟨b, hb1, hb2⟩⟩ := hp1 j (Finset.mem_Icc.2 ⟨hij, le_rfl⟩)
  simp only [show i + 1 - 1 = i by omega, show i + (j - i + 1) - 1 = j by omega] at hx hy
  rw [Paper.Lib.starts_singleton ha2, Finset.mem_singleton] at hx
  rw [Paper.Lib.ends_singleton hb2, Finset.mem_singleton] at hy
  subst hx; subst hy
  exact ⟨hP, ⟨x, ha1, hxs⟩, ⟨y, hb1, hye⟩⟩

theorem lem_s3_lift.path_step_4 (h_1 : Paper.Statements.lem_s3_lift.path_step_1)
    (h_2 : Paper.Statements.lem_s3_lift.path_step_2) :
    Paper.Statements.lem_s3_lift.path_step_4 := by
  intro V _ D p w m L i j X J hLS g hg
  have hp1 := h_1 V D p w m L i j X J hLS
  have hp2 := h_2 V D p w m L i j X J hLS
  obtain ⟨hT, hi, hij, hjm, hX, hJ⟩ := hLS
  have hTM : ∀ g, i ≤ g → g < j →
      ∃ y, EndsAt (liftPiece p X J g) y ∧ StartsAt (refPathOn (p.P g) (X (g + 1))) y := by
    intro g h1 h2
    obtain ⟨-, -, ⟨y, hy1, hy2⟩⟩ := hp1 g (Finset.mem_Icc.2 ⟨h1, by omega⟩)
    obtain ⟨-, ⟨y', hy1', hy2'⟩, -⟩ := hp2 g h1 h2
    have := Paper.Lib.EndsAt.unique hy1 hy1'; subst this
    exact ⟨y, hy2, hy2'⟩
  have hMT : ∀ g, i ≤ g → g < j →
      ∃ x, EndsAt (refPathOn (p.P g) (X (g + 1))) x ∧ StartsAt (liftPiece p X J (g + 1)) x := by
    intro g h1 h2
    obtain ⟨-, ⟨x, hx1, hx2⟩, -⟩ := hp1 (g + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    obtain ⟨-, -, ⟨x', hx1', hx2'⟩⟩ := hp2 g h1 h2
    have := Paper.Lib.StartsAt.unique hx1 hx1'; subst this
    exact ⟨x, hx2', hx2⟩
  have hmatch := Paper.Lib.Stage3a1.liftSeq_matches hTM hMT
  have hmemT : ∀ g', i ≤ g' → g' ≤ j → ∀ v ∈ liftPiece p X J g', v ∈ liftOf p X J i j := by
    intro g' h1 h2 v hv
    rw [Paper.Lib.Stage3a1.liftOf_eq_concatFrom, Paper.Lib.Stage3a1.mem_concatFrom hmatch]
    refine ⟨2 * (g' - i) + 1, by omega, by omega, ?_⟩
    rw [Paper.Lib.Stage3a1.liftSeq_odd, show i + (g' - i) = g' by omega]; exact hv
  have hg' := Finset.mem_Icc.1 hg
  by_cases hgj : g ≤ j
  · obtain ⟨-, ⟨x, hx1, hx2⟩, -⟩ := hp1 g (Finset.mem_Icc.2 ⟨hg'.1, hgj⟩)
    exact ⟨x, hmemT g hg'.1 hgj x (Paper.Lib.StartsAt.mem hx2),
      Paper.Lib.Stage3a1.mem_of_mem_refSegment (Paper.Lib.StartsAt.mem hx1)⟩
  · have hgeq : g = j + 1 := by omega
    subst hgeq
    obtain ⟨-, -, ⟨y, hy1, hy2⟩⟩ := hp1 j (Finset.mem_Icc.2 ⟨hij, le_rfl⟩)
    exact ⟨y, hmemT j hij le_rfl y (Paper.Lib.EndsAt.mem hy2),
      Paper.Lib.Stage3a1.mem_of_mem_refSegment (Paper.Lib.EndsAt.mem hy1)⟩

theorem lem_s3_lift.item_s3_lift_path (h_3 : Paper.Statements.lem_s3_lift.path_step_3)
    (h_4 : Paper.Statements.lem_s3_lift.path_step_4)
    (h_seg : Paper.Statements.def_s3_temporal.segment) :
    Paper.Statements.lem_s3_lift.item_s3_lift_path := by
  intro V _ D p w m L hT i j X T hi hij hjm hX hlift
  obtain ⟨J, hJ, rfl⟩ := hlift
  have hLS : LiftSetting D p w m L i j X J := ⟨hT, hi, hij, hjm, hX, hJ⟩
  obtain ⟨hP, ⟨x, hx1, hx2⟩, ⟨y, hy1, hy2⟩⟩ := h_3 V D p w m L i j X J hLS
  have him : i ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨hi, by omega⟩
  have hjm' : j ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨by omega, hjm⟩
  have hsi := ((h_seg V D p w m L hT i him).1 (X i) (hX.1 i (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩))).1
  have hsj := ((h_seg V D p w m L hT j hjm').1 (X (j + 1))
    (hX.1 (j + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩))).1
  have hxA : x ∈ p.A i := Paper.Lib.IsXYPath.startsAt_mem ((hT.2.2 i him).1.2 _ hsi) hx1
  have hyB : y ∈ p.B j := Paper.Lib.IsXYPath.endsAt_mem ((hT.2.2 j hjm').1.2 _ hsj) hy1
  refine ⟨hP, ⟨x, hxA, hx1, hx2⟩, ⟨y, hyB, hy1, hy2⟩, fun R ⟨g, hg, hgR⟩ => ?_⟩
  obtain ⟨v, hv, hvX⟩ := h_4 V D p w m L i j X J hLS g hg
  exact ⟨v, hv, hgR ▸ hvX⟩

/-- Line 8366: "Since `T` is a concatenation of these hops and of subpaths of references, `F` is the union of
the references and of these hops." Hypotheses: `lem_s3_lift.path_step_1`, `path_step_2` (the lift is the
concatenation of its pieces `T_g` and of joining paths), `def_s3_temporal.segment`,
`def_s3_temporal.joins` (the joining paths lie on the references). Tacit uses: `obs_full_linkage` (the ends
of the linkages are the interfaces), `sec_prelim_digraphs.concat_wd` (the vertices and arcs of the
concatenations `T_g = X_g[st, x] · J_g · X_{g+1}[y, en]` and of the lift are those of their pieces, which
uses the ends of the partial concatenations; Lib `liftPiece_move_facts`, `mem_listArcs_concatFrom`,
`refPathOn_infix`) and `sec_prelim_digraphs.subpath_wd` ("subpaths of references", line 8366: the parts
`X_g[st, x]` and `X_{g+1}[y, en]` of the segments end at `x` and start at `y`, and their vertices and arcs
are vertices and arcs of the segments, hence of the references; Lib `liftPiece_move_facts`,
`listPrefixTo_isSubgraph`, `listSuffixFrom_isSubgraph`). -/
theorem lem_s3_lift.acyclic_step_1 (h_1 : Paper.Statements.lem_s3_lift.path_step_1)
    (h_2 : Paper.Statements.lem_s3_lift.path_step_2)
    (h_seg : Paper.Statements.def_s3_temporal.segment)
    (h_joins : Paper.Statements.def_s3_temporal.joins)
    (h_full : Paper.Statements.obs_full_linkage)
    (h_cwd : Paper.Statements.sec_prelim_digraphs.concat_wd)
    (h_sub : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_s3_lift.acyclic_step_1 := by
  intro V _ D p w m L i j X J hLS
  have hp1 := h_1 V D p w m L i j X J hLS
  have hp2 := h_2 V D p w m L i j X J hLS
  obtain ⟨hT, hi, hij, hjm, hX, hJ⟩ := hLS
  obtain ⟨hLse, hPse⟩ := Paper.Lib.Stage3a1.temporal_ends hT
    (fun E X Y s R => h_full V E X Y s R)
  -- the lift is the concatenation of its pieces
  have hTM : ∀ g, i ≤ g → g < j →
      ∃ y, EndsAt (liftPiece p X J g) y ∧ StartsAt (refPathOn (p.P g) (X (g + 1))) y := by
    intro g h1 h2
    obtain ⟨-, -, ⟨y, hy1, hy2⟩⟩ := hp1 g (Finset.mem_Icc.2 ⟨h1, by omega⟩)
    obtain ⟨-, ⟨y', hy1', hy2'⟩, -⟩ := hp2 g h1 h2
    have := Paper.Lib.EndsAt.unique hy1 hy1'; subst this
    exact ⟨y, hy2, hy2'⟩
  have hMT : ∀ g, i ≤ g → g < j →
      ∃ x, EndsAt (refPathOn (p.P g) (X (g + 1))) x ∧ StartsAt (liftPiece p X J (g + 1)) x := by
    intro g h1 h2
    obtain ⟨-, ⟨x, hx1, hx2⟩, -⟩ := hp1 (g + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    obtain ⟨-, -, ⟨x', hx1', hx2'⟩⟩ := hp2 g h1 h2
    have := Paper.Lib.StartsAt.unique hx1 hx1'; subst this
    exact ⟨x, hx2', hx2⟩
  have hmatch := Paper.Lib.Stage3a1.liftSeq_matches hTM hMT
  have hmemT : ∀ v, v ∈ liftOf p X J i j ↔
      ∃ k, 1 ≤ k ∧ k ≤ 1 + 2 * (j - i) ∧ v ∈ Paper.Lib.Stage3a1.liftSeq p X J i k := by
    intro v
    rw [Paper.Lib.Stage3a1.liftOf_eq_concatFrom, Paper.Lib.Stage3a1.mem_concatFrom hmatch]
  have harcT : ∀ e, e ∈ listArcs (liftOf p X J i j) ↔
      ∃ k, 1 ≤ k ∧ k ≤ 1 + 2 * (j - i) ∧ e ∈ listArcs (Paper.Lib.Stage3a1.liftSeq p X J i k) := by
    intro e
    rw [Paper.Lib.Stage3a1.liftOf_eq_concatFrom, Paper.Lib.Stage3a1.mem_listArcs_concatFrom h_cwd hmatch]
  have hk : ∀ k, 1 ≤ k → k ≤ 1 + 2 * (j - i) →
      (∃ g, i ≤ g ∧ g ≤ j ∧ Paper.Lib.Stage3a1.liftSeq p X J i k = liftPiece p X J g) ∨
      (∃ g, i ≤ g ∧ g < j ∧
        Paper.Lib.Stage3a1.liftSeq p X J i k = refPathOn (p.P g) (X (g + 1))) := by
    intro k h1 h2
    obtain ⟨μ, rfl | rfl⟩ : ∃ μ, k = 2 * μ + 1 ∨ k = 2 * μ + 2 := ⟨(k - 1) / 2, by omega⟩
    · exact Or.inl ⟨i + μ, by omega, by omega, Paper.Lib.Stage3a1.liftSeq_odd _ _ _ _ _⟩
    · exact Or.inr ⟨i + μ, by omega, by omega, Paper.Lib.Stage3a1.liftSeq_even _ _ _ _ _⟩
  -- the segments and the joining paths lie on the references
  have hrefs := fun g (hg : g ∈ Finset.Icc i (j + 1)) => hX.1 g hg
  have hsegR : ∀ g, i ≤ g → g ≤ j → ∀ R ∈ references p L 1 m,
      (listGraph (refSegment R (p.S g))).IsSubgraph (listGraph R) := by
    intro g h1 h2 R hR
    rw [((h_seg V D p w m L hT g (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).1 R hR).2]
    exact Paper.Lib.inter_isSubgraph_left _ _
  have hsegP : ∀ g, i ≤ g → g ≤ j → ∀ R ∈ references p L 1 m, IsPath (p.S g) (refSegment R (p.S g)) := by
    intro g h1 h2 R hR
    have hgm : g ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    exact Paper.Lib.IsLinkage.isPath (hT.2.2 g hgm).1.1 ((h_seg V D p w m L hT g hgm).1 R hR).1
  have hMinf : ∀ g, i ≤ g → g < j → refPathOn (p.P g) (X (g + 1)) <:+: X (g + 1) := by
    intro g h1 h2
    have hR := hrefs (g + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    obtain ⟨-, -, hu⟩ := h_joins V D p w m L hT _ hR g (by omega) (by omega)
    exact Paper.Lib.Stage3a1.refPathOn_infix h_cwd hT hLse hPse hR (by omega) (by omega) hu
  -- pieces of moves
  have hmove : ∀ g, i ≤ g → g ≤ j → X (g + 1) ≠ X g → ∃ x y,
      StartsAt (J g) x ∧ EndsAt (J g) y ∧ x ∈ refSegment (X g) (p.S g) ∧
      y ∈ refSegment (X (g + 1)) (p.S g) ∧ IsPath (p.S g) (refSegment (X g) (p.S g)) ∧
      IsPath (p.S g) (refSegment (X (g + 1)) (p.S g)) := by
    intro g h1 h2 hw
    obtain ⟨-, -, -, hJP, ⟨x, hxR, hx⟩, ⟨y, hyR, hy⟩, -⟩ := hJ g (Finset.mem_Icc.2 ⟨h1, h2⟩) hw
    exact ⟨x, y, hx, hy,
      Paper.Lib.Stage3a1.mem_refSegment.2 ⟨hxR, Paper.Lib.IsPath.mem_verts hJP (Paper.Lib.StartsAt.mem hx)⟩,
      Paper.Lib.Stage3a1.mem_refSegment.2 ⟨hyR, Paper.Lib.IsPath.mem_verts hJP (Paper.Lib.EndsAt.mem hy)⟩,
      hsegP g h1 h2 _ (hrefs g (Finset.mem_Icc.2 ⟨h1, by omega⟩)),
      hsegP g h1 h2 _ (hrefs (g + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))⟩
  refine Paper.Lib.Digraph.ext' ?_ ?_
  · ext v
    simp only [liftUnion, Paper.Lib.Digraph.union_verts, Finset.mem_union,
      Paper.Lib.mem_listGraph_verts, Paper.Lib.Digraph.biUnion_verts, Finset.mem_biUnion,
      Finset.mem_filter]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · obtain ⟨k, h1, h2, hv⟩ := (hmemT v).1 h
        rcases hk k h1 h2 with ⟨g, hg1, hg2, he⟩ | ⟨g, hg1, hg2, he⟩
        · rw [he] at hv
          by_cases hw : X (g + 1) = X g
          · rw [Paper.Lib.Stage3a1.liftPiece_wait hw] at hv
            exact Or.inl (Paper.Lib.Stage3a1.mem_linkGraph_verts'.2 ⟨X g,
              hrefs g (Finset.mem_Icc.2 ⟨hg1, by omega⟩), Paper.Lib.Stage3a1.mem_of_mem_refSegment hv⟩)
          · obtain ⟨x, y, hx, hy, hxS, hyS, hsP, hsP'⟩ := hmove g hg1 hg2 hw
            rcases ((Paper.Lib.Stage3a1.liftPiece_move_facts h_sub h_cwd hsP.2 hsP'.2 hw hx hy hxS
                hyS).1 v).1 hv with
              h | h | h
            · exact Or.inl (Paper.Lib.Stage3a1.mem_linkGraph_verts'.2 ⟨X g,
                hrefs g (Finset.mem_Icc.2 ⟨hg1, by omega⟩),
                Paper.Lib.Stage3a1.mem_of_mem_refSegment (Paper.Lib.mem_listGraph_verts.1
                  ((Paper.Lib.Stage3a1.listPrefixTo_isSubgraph h_sub hsP hxS).1
                    (Paper.Lib.mem_listGraph_verts.2 h)))⟩)
            · exact Or.inr ⟨g, ⟨Finset.mem_Icc.2 ⟨hg1, hg2⟩, hw⟩, h⟩
            · exact Or.inl (Paper.Lib.Stage3a1.mem_linkGraph_verts'.2 ⟨X (g + 1),
                hrefs (g + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩),
                Paper.Lib.Stage3a1.mem_of_mem_refSegment (Paper.Lib.mem_listGraph_verts.1
                  ((Paper.Lib.Stage3a1.listSuffixFrom_isSubgraph h_sub hsP' hyS).1
                    (Paper.Lib.mem_listGraph_verts.2 h)))⟩)
        · rw [he] at hv
          exact Or.inl (Paper.Lib.Stage3a1.mem_linkGraph_verts'.2 ⟨X (g + 1),
            hrefs (g + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩), (hMinf g hg1 hg2).subset hv⟩)
    · rintro (h | ⟨g, ⟨hg, hw⟩, hv⟩)
      · exact Or.inl h
      · right
        have hg' := Finset.mem_Icc.1 hg
        obtain ⟨x, y, hx, hy, hxS, hyS, hsP, hsP'⟩ := hmove g hg'.1 hg'.2 hw
        refine (hmemT v).2 ⟨2 * (g - i) + 1, by omega, by omega, ?_⟩
        rw [Paper.Lib.Stage3a1.liftSeq_odd, show i + (g - i) = g by omega]
        exact ((Paper.Lib.Stage3a1.liftPiece_move_facts h_sub h_cwd hsP.2 hsP'.2 hw hx hy hxS hyS).1
          v).2 (Or.inr (Or.inl hv))
  · ext e
    simp only [liftUnion, Paper.Lib.Digraph.union_arcs, Finset.mem_union,
      Paper.Lib.Digraph.biUnion_arcs, Finset.mem_biUnion, Finset.mem_filter]
    have hRarc : ∀ R ∈ references p L 1 m, e ∈ listArcs R → e.1 ≠ e.2 →
        e ∈ (linkGraph (references p L 1 m)).arcs := fun R hR he hne =>
      Paper.Lib.mem_linkGraph_arcs.2 ⟨R, hR, Paper.Lib.mem_listGraph_arcs.2 ⟨he, hne⟩⟩
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · obtain ⟨he, hne⟩ := Paper.Lib.mem_listGraph_arcs.1 h
        obtain ⟨k, h1, h2, hek⟩ := (harcT e).1 he
        rcases hk k h1 h2 with ⟨g, hg1, hg2, heq⟩ | ⟨g, hg1, hg2, heq⟩
        · rw [heq] at hek
          have hXg := hrefs g (Finset.mem_Icc.2 ⟨hg1, by omega⟩)
          have hXg1 := hrefs (g + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
          by_cases hw : X (g + 1) = X g
          · rw [Paper.Lib.Stage3a1.liftPiece_wait hw] at hek
            have := (hsegR g hg1 hg2 (X g) hXg).2 (Paper.Lib.mem_listGraph_arcs.2 ⟨hek, hne⟩)
            exact Or.inl (hRarc _ hXg (Paper.Lib.mem_listGraph_arcs.1 this).1 hne)
          · obtain ⟨x, y, hx, hy, hxS, hyS, hsP, hsP'⟩ := hmove g hg1 hg2 hw
            rcases ((Paper.Lib.Stage3a1.liftPiece_move_facts h_sub h_cwd hsP.2 hsP'.2 hw hx hy hxS
                hyS).2 e).1 hek with
              h | h | h
            · have h' := (Paper.Lib.Stage3a1.listPrefixTo_isSubgraph h_sub hsP hxS).2
                (Paper.Lib.mem_listGraph_arcs.2 ⟨h, hne⟩)
              have := (hsegR g hg1 hg2 (X g) hXg).2 h'
              exact Or.inl (hRarc _ hXg (Paper.Lib.mem_listGraph_arcs.1 this).1 hne)
            · exact Or.inr ⟨g, ⟨Finset.mem_Icc.2 ⟨hg1, hg2⟩, hw⟩,
                Paper.Lib.mem_listGraph_arcs.2 ⟨h, hne⟩⟩
            · have h' := (Paper.Lib.Stage3a1.listSuffixFrom_isSubgraph h_sub hsP' hyS).2
                (Paper.Lib.mem_listGraph_arcs.2 ⟨h, hne⟩)
              have := (hsegR g hg1 hg2 (X (g + 1)) hXg1).2 h'
              exact Or.inl (hRarc _ hXg1 (Paper.Lib.mem_listGraph_arcs.1 this).1 hne)
        · rw [heq] at hek
          exact Or.inl (hRarc _ (hrefs (g + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
            (Paper.Lib.listArcs_subset_of_infix (hMinf g hg1 hg2) hek) hne)
    · rintro (h | ⟨g, ⟨hg, hw⟩, he⟩)
      · exact Or.inl h
      · right
        have hg' := Finset.mem_Icc.1 hg
        obtain ⟨x, y, hx, hy, hxS, hyS, hsP, hsP'⟩ := hmove g hg'.1 hg'.2 hw
        obtain ⟨he1, hne⟩ := Paper.Lib.mem_listGraph_arcs.1 he
        refine Paper.Lib.mem_listGraph_arcs.2 ⟨(harcT e).2 ⟨2 * (g - i) + 1, by omega, by omega, ?_⟩, hne⟩
        rw [Paper.Lib.Stage3a1.liftSeq_odd, show i + (g - i) = g by omega]
        exact ((Paper.Lib.Stage3a1.liftPiece_move_facts h_sub h_cwd hsP.2 hsP'.2 hw hx hy hxS hyS).2
          e).2 (Or.inr (Or.inl he1))

theorem lem_s3_lift.acyclic_step_2 (h_refs : Paper.Statements.def_s3_temporal.refs_linkage)
    (h_3 : Paper.Statements.lem_s3_lift.path_step_3) :
    Paper.Statements.lem_s3_lift.acyclic_step_2 := by
  intro V _ D p w m L i j X J hLS v hv
  obtain ⟨hP, -, -⟩ := h_3 V D p w m L i j X J hLS
  obtain ⟨hT, hi, hij, hjm, hX, hJ⟩ := hLS
  have hW := hT.2.1
  have hlink := (h_refs V D p w m L hT).1
  -- κ on the clusters
  have hκS : ∀ g ∈ Finset.Icc 1 m, v ∈ (p.S g).verts → kappa p m v = 2 * g := by
    intro g hg hvg
    have hg' := Finset.mem_Icc.1 hg
    have h : ∃ g, (1 ≤ g ∧ g ≤ m) ∧ v ∈ (p.S g).verts := ⟨g, hg', hvg⟩
    unfold kappa
    rw [dite_eq_left h]
    have hs := Nat.find_spec h
    by_contra hne
    have hne' : Nat.find h ≠ g := fun h' => hne (by rw [h'])
    exact Finset.disjoint_left.1 (hW.2.2.2.1 _ g hs.1.1 hs.1.2 hg'.1 hg'.2 hne') hs.2 hvg
  -- κ on the inner vertices of the joining paths
  have hκP : ∀ g, 1 ≤ g → g < m → ∀ M ∈ p.P g, v ∈ innerVerts M → kappa p m v = 2 * g + 1 := by
    intro g hg1 hgm M hM hvM
    have hnot : ¬ ∃ h, (1 ≤ h ∧ h ≤ m) ∧ v ∈ (p.S h).verts := by
      rintro ⟨h, ⟨h1, h2⟩, hvh⟩
      obtain ⟨hid1, hid2, hoth⟩ := (hW.2.2.2.2.2.2 g hg1 hgm).2.2 M hM
      by_cases hh : h = g
      · subst hh; exact Finset.disjoint_left.1 hid1 hvM hvh
      by_cases hh' : h = g + 1
      · subst hh'; exact Finset.disjoint_left.1 hid2 hvM hvh
      exact Finset.disjoint_left.1 (hoth h h1 h2 hh hh')
        (List.mem_toFinset.2 (List.mem_toFinset.1 (Paper.Lib.innerVerts_subset M hvM))) hvh
    have h' : ∃ g, (1 ≤ g ∧ g < m) ∧ ∃ M ∈ p.P g, v ∈ innerVerts M := ⟨g, ⟨hg1, hgm⟩, M, hM, hvM⟩
    unfold kappa
    rw [dite_eq_right hnot, dite_eq_left h']
    obtain ⟨⟨hs1, hs2⟩, M', hM', hvM'⟩ := Nat.find_spec h'
    by_contra hne
    have hne' : Nat.find h' ≠ g := fun h'' => hne (by rw [h''])
    exact Finset.disjoint_left.1 (hW.2.2.2.2.2.1 _ g hs1 hs2 hg1 hgm hne')
      (Paper.Lib.mem_linkVerts_of_mem hM' (List.mem_toFinset.1 (Paper.Lib.innerVerts_subset M' hvM')))
      (Paper.Lib.mem_linkVerts_of_mem hM (List.mem_toFinset.1 (Paper.Lib.innerVerts_subset M hvM)))
  refine ⟨?_, hκS, hκP⟩
  -- every vertex of `F` lies in `D(𝓢,𝓟)`
  have hvpart : v ∈ (p.part 1 m).verts := by
    simp only [liftUnion, Paper.Lib.Digraph.union_verts, Finset.mem_union] at hv
    rcases hv with hv | hv
    · obtain ⟨R, hR, hvR⟩ := Paper.Lib.Stage3a1.mem_linkGraph_verts'.1 hv
      exact Paper.Lib.IsPath.mem_verts (Paper.Lib.IsLinkage.isPath hlink.1 hR) hvR
    · exact Paper.Lib.Stage3a1.part_verts_mono hi hjm
        (Paper.Lib.IsPath.mem_verts hP (Paper.Lib.mem_listGraph_verts.1 hv))
  rcases Paper.Lib.Stage3a1.mem_part_verts'.1 hvpart with ⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, hQ, hvQ⟩
  · exact Or.inl ⟨h, Finset.mem_Icc.2 ⟨h1, h2⟩, h3⟩
  · by_cases hin : v ∈ innerVerts Q
    · exact Or.inr ⟨g, h1, h2, Q, hQ, hin⟩
    · left
      have hPg := hW.2.2.2.2.2.2 g h1 h2
      obtain ⟨⟨s, hsB, hs⟩, ⟨t, htA, ht⟩⟩ := hPg.1.2 Q hQ
      rcases Paper.Lib.Stage3a1.startsAt_or_endsAt_of_not_inner
        (Paper.Lib.IsLinkage.isPath hPg.1.1 hQ).2 hvQ hin with hv' | hv'
      · have := Paper.Lib.StartsAt.unique hv' hs; subst this
        exact ⟨g, Finset.mem_Icc.2 ⟨h1, by omega⟩, (hW.2.2.2.2.1 g h1 (by omega)).2.1 hsB⟩
      · have := Paper.Lib.EndsAt.unique hv' ht; subst this
        exact ⟨g + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩,
          (hW.2.2.2.2.1 (g + 1) (by omega) (by omega)).1 htA⟩

/-- Tacit uses: `obs_full_linkage` (every reference is the alternating concatenation of its pieces, so each
of its arcs is an arc of a path of some `𝓛_μ` or `𝓟_μ`), `sec_prelim_digraphs.concat_wd` (the arcs of that
concatenation are those of its pieces, which uses the ends of the partial concatenations; Lib
`ref_piece_cases`) and `sec_prelim_digraphs.cycle_subgraph` (the arcs of a cycle `C` of `F` are arcs of
`F`). -/
theorem lem_s3_lift.acyclic_step_3 (h_s1 : Paper.Statements.lem_s3_lift.acyclic_step_1)
    (h_s2 : Paper.Statements.lem_s3_lift.acyclic_step_2)
    (h_full : Paper.Statements.obs_full_linkage) (h_cyc : Paper.Statements.sec_prelim_digraphs.cycle_subgraph)
    (h_cwd : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_s3_lift.acyclic_step_3 := by
  intro V _ D p w m L i j X J hLS
  have hF := h_s1 V D p w m L i j X J hLS
  have hκ := h_s2 V D p w m L i j X J hLS
  obtain ⟨hT, hi, hij, hjm, hX, hJ⟩ := hLS
  have hW := hT.2.1
  obtain ⟨hLse, hPse⟩ := Paper.Lib.Stage3a1.temporal_ends hT
    (fun E X Y s R => h_full V E X Y s R)
  have hmono : ∀ e ∈ (liftUnion p L m X J i j).arcs, kappa p m e.1 ≤ kappa p m e.2 := by
    intro e he
    have hv1 := ((liftUnion p L m X J i j).arcs_sub e he).1
    have hv2 := ((liftUnion p L m X J i j).arcs_sub e he).2
    have hcl : ∀ g ∈ Finset.Icc 1 m, e.1 ∈ (p.S g).verts → e.2 ∈ (p.S g).verts →
        kappa p m e.1 ≤ kappa p m e.2 := fun g hg h1 h2 => by
      rw [(hκ _ hv1).2.1 g hg h1, (hκ _ hv2).2.1 g hg h2]
    rw [hF] at he
    simp only [Paper.Lib.Digraph.union_arcs, Finset.mem_union, Paper.Lib.Digraph.biUnion_arcs,
      Finset.mem_biUnion, Finset.mem_filter] at he
    rcases he with he | ⟨g, ⟨hg, hw⟩, he⟩
    · obtain ⟨R, hR, heR⟩ := Paper.Lib.mem_linkGraph_arcs.1 he
      rcases (Paper.Lib.Stage3a1.ref_piece_cases h_cwd hT hLse hPse hR).2 e
        (Paper.Lib.mem_listGraph_arcs.1 heR).1 with ⟨μ, h1, h2, Y, hY, heY⟩ | ⟨μ, h1, h2, M, hM, heM⟩
      · have hYP := Paper.Lib.IsLinkage.isPath (hT.2.2 μ (Finset.mem_Icc.2 ⟨h1, h2⟩)).1.1 hY
        exact hcl μ (Finset.mem_Icc.2 ⟨h1, h2⟩)
          (Paper.Lib.IsPath.mem_verts hYP (Paper.Lib.fst_mem_of_mem_listArcs heY))
          (Paper.Lib.IsPath.mem_verts hYP (Paper.Lib.snd_mem_of_mem_listArcs heY))
      · have hPμ := hW.2.2.2.2.2.2 μ h1 h2
        have hMP := Paper.Lib.IsLinkage.isPath hPμ.1.1 hM
        obtain ⟨⟨s, hsB, hs⟩, ⟨u, huA, hu⟩⟩ := hPμ.1.2 M hM
        obtain ⟨t, ht, rfl⟩ := Paper.Lib.Stage3a1.mem_listArcs_iff_getElem'.1 heM
        simp only at hv1 hv2 ⊢
        -- the value at the tail
        have hκ1 : kappa p m M[t] ≤ 2 * μ + 1 := by
          by_cases ht0 : t = 0
          · subst ht0
            have := Paper.Lib.StartsAt.unique (Paper.Lib.Stage3a1.startsAt_getElem_zero (by omega)) hs
            rw [(hκ _ hv1).2.1 μ (Finset.mem_Icc.2 ⟨h1, by omega⟩)
              (by rw [this]; exact (hW.2.2.2.2.1 μ h1 (by omega)).2.1 hsB)]
            omega
          · rw [(hκ _ hv1).2.2 μ h1 h2 M hM
              (Paper.Lib.Stage3a1.getElem_mem_innerVerts hMP.2 (by omega) ht)]
        have hκ2 : 2 * μ + 1 ≤ kappa p m M[t + 1] := by
          by_cases ht1 : t + 1 + 1 = M.length
          · have := Paper.Lib.EndsAt.unique
              (by have h := Paper.Lib.Stage3a1.endsAt_getElem_last (M := M) (by omega)
                  simp only [show M.length - 1 = t + 1 by omega] at h; exact h) hu
            rw [(hκ _ hv2).2.1 (μ + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
              (by rw [this]; exact (hW.2.2.2.2.1 (μ + 1) (by omega) (by omega)).1 huA)]
            omega
          · rw [(hκ _ hv2).2.2 μ h1 h2 M hM
              (Paper.Lib.Stage3a1.getElem_mem_innerVerts hMP.2 (by omega) (by omega))]
        omega
    · have hg' := Finset.mem_Icc.1 hg
      obtain ⟨-, -, -, hJP, -, -, -⟩ := hJ g hg hw
      have he' := (Paper.Lib.mem_listGraph_arcs.1 he).1
      exact hcl g (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        (Paper.Lib.IsPath.mem_verts hJP (Paper.Lib.fst_mem_of_mem_listArcs he'))
        (Paper.Lib.IsPath.mem_verts hJP (Paper.Lib.snd_mem_of_mem_listArcs he'))
  refine ⟨hmono, fun C hC => ?_⟩
  exact Paper.Lib.Stage3a1.cycle_const hC (kappa p m) (fun e he =>
    hmono e ((Paper.Lib.IsCycle.cycleGraph_isSubgraph h_cyc hC).2 he))

/-- Tacit uses: `obs_full_linkage` (every reference is the alternating concatenation of its pieces),
`sec_prelim_digraphs.concat_wd` (the arcs of that concatenation are those of its pieces; Lib
`ref_piece_cases`) and `sec_prelim_digraphs.cycle_subgraph` (the vertices and arcs of a cycle `C` of `F` lie
in `F`). -/
theorem lem_s3_lift.acyclic_step_4 (h_s1 : Paper.Statements.lem_s3_lift.acyclic_step_1)
    (h_s2 : Paper.Statements.lem_s3_lift.acyclic_step_2)
    (h_full : Paper.Statements.obs_full_linkage) (h_cyc : Paper.Statements.sec_prelim_digraphs.cycle_subgraph)
    (h_cwd : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_s3_lift.acyclic_step_4 := by
  intro V _ D p w m L i j X J hLS C g hC hall
  have hF := h_s1 V D p w m L i j X J hLS
  have hκ := h_s2 V D p w m L i j X J hLS
  obtain ⟨hT, hi, hij, hjm, hX, hJ⟩ := hLS
  have hW := hT.2.1
  obtain ⟨hLse, hPse⟩ := Paper.Lib.Stage3a1.temporal_ends hT
    (fun E X Y s R => h_full V E X Y s R)
  have hsub := Paper.Lib.IsCycle.cycleGraph_isSubgraph h_cyc hC
  have hCF : ∀ v ∈ C, v ∈ (liftUnion p L m X J i j).verts := fun v hv =>
    hsub.1 (by rw [Paper.Lib.cycleGraph_verts]; exact List.mem_toFinset.2 hv)
  -- no vertex of `C` lies in a cluster
  have hnotS : ∀ v ∈ C, ∀ h ∈ Finset.Icc 1 m, v ∉ (p.S h).verts := by
    intro v hv h hh hvh
    have := (hκ v (hCF v hv)).2.1 h hh hvh
    rw [hall v hv] at this; omega
  -- every vertex of `C` is an inner vertex of a path of `𝓟_g`
  have hin : ∀ v ∈ C, ∃ M ∈ p.P g, v ∈ innerVerts M := by
    intro v hv
    rcases (hκ v (hCF v hv)).1 with ⟨h, hh, hvh⟩ | ⟨h, h1, h2, M, hM, hvM⟩
    · exact absurd hvh (hnotS v hv h hh)
    · have := (hκ v (hCF v hv)).2.2 h h1 h2 M hM hvM
      rw [hall v hv] at this
      have hhg : h = g := by omega
      subst hhg; exact ⟨M, hM, hvM⟩
  have hgm : 1 ≤ g ∧ g < m := by
    obtain ⟨M, hM, hvM⟩ := hin _ (List.getElem_mem (show 0 < C.length by have := hC.1; omega))
    rcases (hκ _ (hCF _ (List.getElem_mem (show 0 < C.length by have := hC.1; omega)))).1 with
      ⟨h, hh, hvh⟩ | ⟨h, h1, h2, M', hM', hvM'⟩
    · exact absurd hvh (hnotS _ (List.getElem_mem _) h hh)
    · have := (hκ _ (hCF _ (List.getElem_mem _))).2.2 h h1 h2 M' hM' hvM'
      rw [hall _ (List.getElem_mem _)] at this
      exact ⟨by omega, by omega⟩
  have hPg := hW.2.2.2.2.2.2 g hgm.1 hgm.2
  apply Paper.Lib.Stage3a1.cycle_not_in_family hC (fun M => M ∈ p.P g)
    (fun M hM => (Paper.Lib.IsLinkage.isPath hPg.1.1 hM).2)
    (fun M M' hM hM' z hz hz' => Paper.Lib.IsLinkage.eq_of_mem hPg.1.1 hM hM' hz hz')
  intro e he
  have he1 := (Paper.Lib.Stage3a1.cycle_mem_of_arc hC he).1
  obtain ⟨M₀, hM₀, he1M₀⟩ := hin _ he1
  have heF := hsub.2 he
  rw [hF] at heF
  simp only [Paper.Lib.Digraph.union_arcs, Finset.mem_union, Paper.Lib.Digraph.biUnion_arcs,
    Finset.mem_biUnion, Finset.mem_filter] at heF
  rcases heF with heF | ⟨g', ⟨hg', hw⟩, heF⟩
  · obtain ⟨R, hR, heR⟩ := Paper.Lib.mem_linkGraph_arcs.1 heF
    rcases (Paper.Lib.Stage3a1.ref_piece_cases h_cwd hT hLse hPse hR).2 e
      (Paper.Lib.mem_listGraph_arcs.1 heR).1 with ⟨μ, h1, h2, Y, hY, heY⟩ | ⟨μ, h1, h2, M, hM, heM⟩
    · exfalso
      have hYP := Paper.Lib.IsLinkage.isPath (hT.2.2 μ (Finset.mem_Icc.2 ⟨h1, h2⟩)).1.1 hY
      exact hnotS _ he1 μ (Finset.mem_Icc.2 ⟨h1, h2⟩)
        (Paper.Lib.IsPath.mem_verts hYP (Paper.Lib.fst_mem_of_mem_listArcs heY))
    · have hμ : μ = g := by
        by_contra hne
        exact Finset.disjoint_left.1 (hW.2.2.2.2.2.1 μ g h1 h2 hgm.1 hgm.2 hne)
          (Paper.Lib.mem_linkVerts_of_mem hM (Paper.Lib.fst_mem_of_mem_listArcs heM))
          (Paper.Lib.mem_linkVerts_of_mem hM₀
            (List.mem_toFinset.1 (Paper.Lib.innerVerts_subset M₀ he1M₀)))
      subst hμ
      exact ⟨M, hM, heM⟩
  · exfalso
    have hg'' := Finset.mem_Icc.1 hg'
    obtain ⟨-, -, -, hJP, -, -, -⟩ := hJ g' hg' hw
    exact hnotS _ he1 g' (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      (Paper.Lib.IsPath.mem_verts hJP
        (Paper.Lib.fst_mem_of_mem_listArcs (Paper.Lib.mem_listGraph_arcs.1 heF).1))

/-- Tacit uses: `obs_full_linkage` (every reference is the alternating concatenation of its pieces),
`sec_prelim_digraphs.concat_wd` (the arcs of that concatenation are those of its pieces; Lib
`ref_piece_cases`) and `sec_prelim_digraphs.cycle_subgraph` (the vertices of a cycle `C` of `F` lie in
`F`). -/
theorem lem_s3_lift.acyclic_step_5 (h_s2 : Paper.Statements.lem_s3_lift.acyclic_step_2)
    (h_s3 : Paper.Statements.lem_s3_lift.acyclic_step_3)
    (h_s4 : Paper.Statements.lem_s3_lift.acyclic_step_4)
    (h_seg : Paper.Statements.def_s3_temporal.segment)
    (h_full : Paper.Statements.obs_full_linkage) (h_cyc : Paper.Statements.sec_prelim_digraphs.cycle_subgraph)
    (h_cwd : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_s3_lift.acyclic_step_5 := by
  intro V _ D p w m L i j X J hLS
  have hκ := h_s2 V D p w m L i j X J hLS
  have hconst := (h_s3 V D p w m L i j X J hLS).2
  have h4 := h_s4 V D p w m L i j X J hLS
  obtain ⟨hT, hi, hij, hjm, hX, hJ⟩ := hLS
  have hW := hT.2.1
  obtain ⟨hLse, hPse⟩ := Paper.Lib.Stage3a1.temporal_ends hT
    (fun E X Y s R => h_full V E X Y s R)
  refine ⟨fun C hC => ?_, fun R hR g hg e he h1 h2 => ?_⟩
  · have hsub := Paper.Lib.IsCycle.cycleGraph_isSubgraph h_cyc hC
    have hCF : ∀ v ∈ C, v ∈ (liftUnion p L m X J i j).verts := fun v hv =>
      hsub.1 (by rw [Paper.Lib.cycleGraph_verts]; exact List.mem_toFinset.2 hv)
    have h0 : C[0]'(by have := hC.1; omega) ∈ C := List.getElem_mem _
    rcases (hκ _ (hCF _ h0)).1 with ⟨g₀, hg₀, hv₀⟩ | ⟨h₀, h1, h2, M, hM, hvM⟩
    · refine ⟨g₀, hg₀, fun v hv => ?_⟩
      have hk := hconst C hC v hv _ h0
      rw [(hκ _ (hCF _ h0)).2.1 g₀ hg₀ hv₀] at hk
      rcases (hκ v (hCF v hv)).1 with ⟨h, hh, hvh⟩ | ⟨h, h1, h2, M, hM, hvM⟩
      · rw [(hκ v (hCF v hv)).2.1 h hh hvh] at hk
        rw [show g₀ = h by omega]; exact hvh
      · rw [(hκ v (hCF v hv)).2.2 h h1 h2 M hM hvM] at hk; omega
    · exfalso
      apply h4 C h₀ hC
      intro v hv
      rw [hconst C hC v hv _ h0]
      exact (hκ _ (hCF _ h0)).2.2 h₀ h1 h2 M hM hvM
  · -- an arc of a reference with both ends in `S_g` is an arc of its segment
    have hg' := Finset.mem_Icc.1 hg
    have hRF : ∀ v ∈ R, v ∈ (liftUnion p L m X J i j).verts := fun v hv => by
      simp only [liftUnion, Paper.Lib.Digraph.union_verts, Finset.mem_union]
      exact Or.inl (Paper.Lib.Stage3a1.mem_linkGraph_verts'.2 ⟨R, hR, hv⟩)
    obtain ⟨heR, hne⟩ := Paper.Lib.mem_listGraph_arcs.1 he
    have hv1 := hRF _ (Paper.Lib.fst_mem_of_mem_listArcs heR)
    have hv2 := hRF _ (Paper.Lib.snd_mem_of_mem_listArcs heR)
    rw [((h_seg V D p w m L hT g hg).1 R hR).2]
    refine Finset.mem_inter.2 ⟨he, ?_⟩
    rcases (Paper.Lib.Stage3a1.ref_piece_cases h_cwd hT hLse hPse hR).2 e heR with
      ⟨μ, hμ1, hμ2, Y, hY, heY⟩ | ⟨μ, hμ1, hμ2, M, hM, heM⟩
    · have hYP := Paper.Lib.IsLinkage.isPath (hT.2.2 μ (Finset.mem_Icc.2 ⟨hμ1, hμ2⟩)).1.1 hY
      have hμg : μ = g := by
        by_contra hne
        exact Finset.disjoint_left.1 (hW.2.2.2.1 μ g hμ1 hμ2 hg'.1 hg'.2 hne)
          (Paper.Lib.IsPath.mem_verts hYP (Paper.Lib.fst_mem_of_mem_listArcs heY)) h1
      subst hμg
      exact Paper.Lib.IsPath.mem_arcs hYP heY
    · exfalso
      have hPμ := hW.2.2.2.2.2.2 μ hμ1 hμ2
      have hMP := Paper.Lib.IsLinkage.isPath hPμ.1.1 hM
      obtain ⟨⟨s, hsB, hs⟩, ⟨u, huA, hu⟩⟩ := hPμ.1.2 M hM
      obtain ⟨t, ht, rfl⟩ := Paper.Lib.Stage3a1.mem_listArcs_iff_getElem'.1 heM
      simp only at h1 h2 hv1 hv2
      have hk1 := (hκ _ hv1).2.1 g hg h1
      have hk2 := (hκ _ hv2).2.1 g hg h2
      -- the tail is the first vertex of `M`, the head its last vertex
      have ht0 : t = 0 := by
        by_contra ht0
        rw [(hκ _ hv1).2.2 μ hμ1 hμ2 M hM
          (Paper.Lib.Stage3a1.getElem_mem_innerVerts hMP.2 (by omega) ht)] at hk1
        omega
      subst ht0
      have ht1 : 0 + 1 + 1 = M.length := by
        by_contra ht1
        rw [(hκ _ hv2).2.2 μ hμ1 hμ2 M hM
          (Paper.Lib.Stage3a1.getElem_mem_innerVerts hMP.2 (by omega) (by omega))] at hk2
        omega
      have hs' := Paper.Lib.StartsAt.unique (Paper.Lib.Stage3a1.startsAt_getElem_zero (by omega)) hs
      have hu' := Paper.Lib.EndsAt.unique
        (by have h := Paper.Lib.Stage3a1.endsAt_getElem_last (M := M) (by omega)
            simp only [show M.length - 1 = 0 + 1 by omega] at h; exact h) hu
      rw [(hκ _ hv1).2.1 μ (Finset.mem_Icc.2 ⟨hμ1, by omega⟩)
        (by rw [hs']; exact (hW.2.2.2.2.1 μ hμ1 (by omega)).2.1 hsB)] at hk1
      rw [(hκ _ hv2).2.1 (μ + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        (by rw [hu']; exact (hW.2.2.2.2.1 (μ + 1) (by omega) (by omega)).1 huA)] at hk2
      omega

/-- Tacit use of `sec_prelim_digraphs.cycle_subgraph`: the arcs of a cycle `C` of `F` are arcs of `F`. -/
theorem lem_s3_lift.acyclic_step_6 (h_s1 : Paper.Statements.lem_s3_lift.acyclic_step_1)
    (h_s5 : Paper.Statements.lem_s3_lift.acyclic_step_5) (h_cyc : Paper.Statements.sec_prelim_digraphs.cycle_subgraph) :
    Paper.Statements.lem_s3_lift.acyclic_step_6 := by
  intro V _ D p w m L i j X J hLS C g hC hg hCg e he
  have hF := h_s1 V D p w m L i j X J hLS
  have h5 := (h_s5 V D p w m L i j X J hLS).2
  obtain ⟨hT, hi, hij, hjm, hX, hJ⟩ := hLS
  have hW := hT.2.1
  have hg' := Finset.mem_Icc.1 hg
  obtain ⟨he1, he2⟩ := Paper.Lib.Stage3a1.cycle_mem_of_arc hC he
  have heF := (Paper.Lib.IsCycle.cycleGraph_isSubgraph h_cyc hC).2 he
  rw [hF] at heF
  simp only [Paper.Lib.Digraph.union_arcs, Finset.mem_union, Paper.Lib.Digraph.biUnion_arcs,
    Finset.mem_biUnion, Finset.mem_filter] at heF
  rcases heF with heF | ⟨g', ⟨hg'', hw⟩, heF⟩
  · obtain ⟨R, hR, heR⟩ := Paper.Lib.mem_linkGraph_arcs.1 heF
    exact Or.inl ⟨R, hR, h5 R hR g hg e heR (hCg _ he1) (hCg _ he2)⟩
  · right
    have hg3 := Finset.mem_Icc.1 hg''
    obtain ⟨-, -, -, hJP, -, -, -⟩ := hJ g' hg'' hw
    have hin := Paper.Lib.IsPath.mem_verts hJP
      (Paper.Lib.fst_mem_of_mem_listArcs (Paper.Lib.mem_listGraph_arcs.1 heF).1)
    have hgg : g' = g := by
      by_contra hne
      exact Finset.disjoint_left.1 (hW.2.2.2.1 g' g (by omega) (by omega) hg'.1 hg'.2 hne) hin
        (hCg _ he1)
    subst hgg
    exact ⟨hg'', hw, heF⟩

theorem lem_s3_lift.acyclic_step_7 (h_s6 : Paper.Statements.lem_s3_lift.acyclic_step_6)
    (h_refs : Paper.Statements.def_s3_temporal.refs_linkage) :
    Paper.Statements.lem_s3_lift.acyclic_step_7 := by
  intro V _ D p w m L i j X J hLS C g hC hg hCg
  have h6 := h_s6 V D p w m L i j X J hLS C g hC hg hCg
  obtain ⟨hT, hi, hij, hjm, hX, hJ⟩ := hLS
  have hlink := (h_refs V D p w m L hT).1
  have hdisj := Paper.Lib.Stage3a1.refs_eq_of_mem hlink.1
  -- some arc of `C` is an arc of `J_g`
  have hex : ∃ e ∈ (cycleGraph C).arcs,
      g ∈ Finset.Icc i j ∧ X (g + 1) ≠ X g ∧ e ∈ (listGraph (J g)).arcs := by
    by_contra hno
    push Not at hno
    apply Paper.Lib.Stage3a1.cycle_not_in_family hC
      (fun Y => ∃ R ∈ references p L 1 m, Y = refSegment R (p.S g))
    · rintro M ⟨R, hR, rfl⟩
      exact (Paper.Lib.IsLinkage.isPath hlink.1 hR).2.sublist List.filter_sublist
    · rintro M M' ⟨R, hR, rfl⟩ ⟨R', hR', rfl⟩ z hz hz'
      rw [hdisj R hR R' hR' z (Paper.Lib.Stage3a1.mem_of_mem_refSegment hz)
        (Paper.Lib.Stage3a1.mem_of_mem_refSegment hz')]
    · intro e he
      rcases h6 e he with ⟨R, hR, heR⟩ | ⟨h1, h2, h3⟩
      · exact ⟨_, ⟨R, hR, rfl⟩, (Paper.Lib.mem_listGraph_arcs.1 heR).1⟩
      · exact absurd h3 (hno e he h1 h2)
  obtain ⟨e₀, he₀, hgij, hw, he₀J⟩ := hex
  refine ⟨hgij, hw, ?_⟩
  obtain ⟨-, -, -, hJP, -, -, hJint⟩ := hJ g hgij hw
  set Jg := J g with hJg
  have hnd := hJP.2
  -- inner vertices of `J_g` lie on no reference
  have hinner : ∀ s (hs0 : 0 < s) (hs : s + 1 < Jg.length), ∀ R ∈ references p L 1 m, Jg[s] ∉ R := by
    intro s hs0 hs R hR hsR
    exact Finset.disjoint_left.1 (hJint R hR)
      (Paper.Lib.Stage3a1.getElem_mem_innerVerts hnd hs0 hs) (Paper.Lib.mem_listGraph_verts.2 hsR)
  obtain ⟨t, ht, he₀eq⟩ := Paper.Lib.Stage3a1.mem_listArcs_iff_getElem'.1
    (Paper.Lib.mem_listGraph_arcs.1 he₀J).1
  -- forward propagation
  have hfw : ∀ k, ∀ (hk : t + k + 1 < Jg.length), (Jg[t + k], Jg[t + k + 1]) ∈ (cycleGraph C).arcs := by
    intro k
    induction k with
    | zero => intro hk; simpa [← he₀eq] using he₀
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hmem := (Paper.Lib.Stage3a1.cycle_mem_of_arc hC hprev).2
      obtain ⟨c, hc⟩ := Paper.Lib.Stage3a1.cycle_succ hC hmem
      rcases h6 _ hc with ⟨R, hR, hcR⟩ | ⟨-, -, hcJ⟩
      · exact absurd (Paper.Lib.Stage3a1.mem_of_mem_refSegment
          (Paper.Lib.fst_mem_of_mem_listArcs (Paper.Lib.mem_listGraph_arcs.1 hcR).1))
          (hinner (t + k + 1) (by omega) (by omega) R hR)
      · have := Paper.Lib.Stage3a1.listArcs_succ_eq hnd (s := t + k + 1) (by omega)
          (Paper.Lib.mem_listGraph_arcs.1 hcJ).1
        subst this
        simpa [show t + (k + 1) = t + k + 1 by omega] using hc
  -- backward propagation
  have hbw : ∀ k, k ≤ t → (Jg[t - k]'(by omega), Jg[t - k + 1]'(by omega)) ∈ (cycleGraph C).arcs := by
    intro k
    induction k with
    | zero => intro _; simpa [← he₀eq] using he₀
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hmem := (Paper.Lib.Stage3a1.cycle_mem_of_arc hC hprev).1
      obtain ⟨c, hc⟩ := Paper.Lib.Stage3a1.cycle_pred hC hmem
      rcases h6 _ hc with ⟨R, hR, hcR⟩ | ⟨-, -, hcJ⟩
      · exact absurd (Paper.Lib.Stage3a1.mem_of_mem_refSegment
          (Paper.Lib.snd_mem_of_mem_listArcs (Paper.Lib.mem_listGraph_arcs.1 hcR).1))
          (hinner (t - k) (by omega) (by omega) R hR)
      · have := Paper.Lib.Stage3a1.listArcs_pred_eq hnd (s := t - k) (by omega) (by omega)
          (Paper.Lib.mem_listGraph_arcs.1 hcJ).1
        subst this
        simpa [show t - k - 1 = t - (k + 1) by omega, show t - (k + 1) + 1 = t - k by omega] using hc
  intro e he
  obtain ⟨s, hs, rfl⟩ := Paper.Lib.Stage3a1.mem_listArcs_iff_getElem'.1
    (Paper.Lib.mem_listGraph_arcs.1 he).1
  by_cases hst : t ≤ s
  · have := hfw (s - t) (by omega)
    simpa [show t + (s - t) = s by omega] using this
  · have := hbw (t - s) (by omega)
    simpa [show t - (t - s) = s by omega] using this

theorem lem_s3_lift.acyclic_step_8 (h_s6 : Paper.Statements.lem_s3_lift.acyclic_step_6)
    (h_refs : Paper.Statements.def_s3_temporal.refs_linkage) :
    Paper.Statements.lem_s3_lift.acyclic_step_8 := by
  intro V _ D p w m L i j X J hLS C g hC hg hCg hgij hw hsub
  have h6 := h_s6 V D p w m L i j X J hLS C g hC hg hCg
  obtain ⟨hT, hi, hij, hjm, hX, hJ⟩ := hLS
  have hlink := (h_refs V D p w m L hT).1
  have hdisj := Paper.Lib.Stage3a1.refs_eq_of_mem hlink.1
  have hH := hJ g hgij hw
  obtain ⟨hR1, hR2, -, hJP, ⟨x, hxR, hx⟩, ⟨y, hyR, hy⟩, -⟩ := id hH
  set Jg := J g with hJg
  have hnd := hJP.2
  have hgij' := Finset.mem_Icc.1 hgij
  -- the hop has at least two vertices
  have hlen : 2 ≤ Jg.length := by
    by_contra hlt
    have hl : Jg.length = 1 := by
      have := Paper.Lib.IsPath.ne_nil hJP
      have : 0 < Jg.length := List.length_pos_iff.2 this
      omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hl
    rw [ha] at hx hy
    simp only [StartsAt, EndsAt, List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hx hy
    subst hx; subst hy
    exact hw (hdisj _ hR2 _ hR1 a hyR hxR)
  have hx0 : Jg[0]'(by omega) = x :=
    Paper.Lib.StartsAt.unique (Paper.Lib.Stage3a1.startsAt_getElem_zero (by omega)) hx
  have hyl : Jg[Jg.length - 1]'(by omega) = y :=
    Paper.Lib.EndsAt.unique (Paper.Lib.Stage3a1.endsAt_getElem_last (by omega)) hy
  have harc : ∀ s (hs : s + 1 < Jg.length), (Jg[s], Jg[s + 1]) ∈ (cycleGraph C).arcs := by
    intro s hs
    apply hsub
    refine Paper.Lib.mem_listGraph_arcs.2
      ⟨Paper.Lib.Stage3a1.mem_listArcs_iff_getElem'.2 ⟨s, hs, rfl⟩, ?_⟩
    intro h
    have := (List.Nodup.getElem_inj_iff hnd).1 h
    omega
  have hxC : x ∈ C := by
    rw [← hx0]; exact (Paper.Lib.Stage3a1.cycle_mem_of_arc hC (harc 0 (by omega))).1
  have hyC : y ∈ C := by
    have := (Paper.Lib.Stage3a1.cycle_mem_of_arc hC (harc (Jg.length - 2) (by omega))).2
    simp only [show Jg.length - 2 + 1 = Jg.length - 1 by omega] at this
    rw [← hyl]; exact this
  -- from `en(J_g)`, the cycle stays on the segment of `X_{g+1}` in `S_g`
  have hall := Paper.Lib.Stage3a1.cycle_closed hC
    (fun v => v ∈ refSegment (X (g + 1)) (p.S g))
    ⟨y, hyC, Paper.Lib.Stage3a1.mem_refSegment.2 ⟨hyR, hCg y hyC⟩⟩ (by
      intro e he h1
      rcases h6 e he with ⟨R, hR, heR⟩ | ⟨-, -, heJ⟩
      · have heR' := (Paper.Lib.mem_listGraph_arcs.1 heR).1
        have hR' := hdisj R hR (X (g + 1)) hR2 e.1
          (Paper.Lib.Stage3a1.mem_of_mem_refSegment (Paper.Lib.fst_mem_of_mem_listArcs heR'))
          (Paper.Lib.Stage3a1.mem_of_mem_refSegment h1)
        subst hR'
        exact Paper.Lib.snd_mem_of_mem_listArcs heR'
      · exfalso
        have heJ' := (Paper.Lib.mem_listGraph_arcs.1 heJ).1
        rcases Paper.Lib.Stage3a1.hop_mem_ref hH hdisj (Paper.Lib.fst_mem_of_mem_listArcs heJ') hR2
          (Paper.Lib.Stage3a1.mem_of_mem_refSegment h1) with ⟨-, h2⟩ | ⟨h2, -⟩
        · exact hw h2
        · obtain ⟨t, ht, rfl⟩ := Paper.Lib.Stage3a1.mem_listArcs_iff_getElem'.1 heJ'
          have := Paper.Lib.EndsAt.unique (Paper.Lib.Stage3a1.endsAt_getElem_last (by omega)) h2
          have := (List.Nodup.getElem_inj_iff hnd).1 this
          omega)
  have hxS := hall x hxC
  exact hw (hdisj _ hR2 _ hR1 x (Paper.Lib.Stage3a1.mem_of_mem_refSegment hxS) hxR)

theorem lem_s3_lift.item_s3_lift_acyclic (h_s5 : Paper.Statements.lem_s3_lift.acyclic_step_5)
    (h_s7 : Paper.Statements.lem_s3_lift.acyclic_step_7)
    (h_s8 : Paper.Statements.lem_s3_lift.acyclic_step_8) :
    Paper.Statements.lem_s3_lift.item_s3_lift_acyclic := by
  intro V _ D p w m L hT i j X T hi hij hjm hX hlift C hC
  obtain ⟨J, hJ, rfl⟩ := hlift
  have hLS : LiftSetting D p w m L i j X J := ⟨hT, hi, hij, hjm, hX, hJ⟩
  obtain ⟨g, hg, hCg⟩ := (h_s5 V D p w m L i j X J hLS).1 C hC
  obtain ⟨hgij, hw, hsub⟩ := h_s7 V D p w m L i j X J hLS C g hC hg hCg
  exact h_s8 V D p w m L i j X J hLS C g hC hg hCg hgij hw hsub

/-- Tacit uses: `path_step_1`, `path_step_2` (the lift is the concatenation `T_1 · M_1 · T_2 · M_2 · T_3`
with matching ends), `def_s3_temporal.refs_linkage` (the references are disjoint paths),
`obs_full_linkage` (`R'` is the concatenation of its segments and joining paths), and
`sec_prelim_digraphs.subpath_wd`, `sec_prelim_digraphs.concat_wd` (the part
`R'[u,v]` is the concatenation of `R'[u, en((R')_1)]`, `M_1`, `(R')_2`, `M_2`, `R'[st((R')_3), v]`, a walk
from `u` to `v`). -/
theorem fig_s3_temporal (h_acyc : Paper.Statements.lem_s3_lift.item_s3_lift_acyclic)
    (h_1 : Paper.Statements.lem_s3_lift.path_step_1)
    (h_2 : Paper.Statements.lem_s3_lift.path_step_2)
    (h_seg : Paper.Statements.def_s3_temporal.segment)
    (h_joins : Paper.Statements.def_s3_temporal.joins)
    (h_refs : Paper.Statements.def_s3_temporal.refs_linkage)
    (h_full : Paper.Statements.obs_full_linkage)
    (h_sub : Paper.Statements.sec_prelim_digraphs.subpath_wd) (h_cat : Paper.Statements.sec_prelim_digraphs.concat_wd) : Paper.Statements.fig_s3_temporal := by
  intro V _ D p w L X J hLS h21 h32 h43
  have hp1 := h_1 V D p w 3 L 1 3 X J hLS
  have hp2 := h_2 V D p w 3 L 1 3 X J hLS
  obtain ⟨hT, -, -, -, hX, hJ⟩ := hLS
  have hW := hT.2.1
  have hlink := (h_refs V D p w 3 L hT).1
  have hdisj := Paper.Lib.Stage3a1.refs_eq_of_mem hlink.1
  obtain ⟨hLse, hPse⟩ := Paper.Lib.Stage3a1.temporal_ends hT
    (fun E X Y s R => h_full V E X Y s R)
  have hR1 := hX.1 1 (by decide)
  have hR2 := hX.1 2 (by decide)
  have hR4 := hX.1 4 (by decide)
  -- the hops of the two moves
  have hH1 := hJ 1 (by decide) h21
  have hH3 := hJ 3 (by decide) h43
  obtain ⟨-, -, -, hJ1P, ⟨x1, hx1R, hx1⟩, ⟨u, huR, hu⟩, -⟩ := id hH1
  obtain ⟨-, -, -, hJ3P, ⟨v, hvR, hv⟩, ⟨y3, hy3R, hy3⟩, -⟩ := id hH3
  rw [h32] at hvR
  refine ⟨u, v, hu, hv, ?_, h_acyc V D p w 3 L hT 1 3 X _ le_rfl (by norm_num) le_rfl hX
    ⟨J, hJ, rfl⟩⟩
  -- notation
  set R' := X 2 with hR'
  set s1 := refSegment (X 1) (p.S 1)
  set s1' := refSegment R' (p.S 1)
  set s2' := refSegment R' (p.S 2)
  set s3' := refSegment R' (p.S 3)
  set s3'' := refSegment (X 4) (p.S 3)
  set M1 := refPathOn (p.P 1) R'
  set M2 := refPathOn (p.P 2) R'
  have hus : u ∈ s1' := Paper.Lib.Stage3a1.mem_refSegment.2
    ⟨huR, Paper.Lib.IsPath.mem_verts hJ1P (Paper.Lib.EndsAt.mem hu)⟩
  have hvs : v ∈ s3' := Paper.Lib.Stage3a1.mem_refSegment.2
    ⟨hvR, Paper.Lib.IsPath.mem_verts hJ3P (Paper.Lib.StartsAt.mem hv)⟩
  have hx1s : x1 ∈ s1 := Paper.Lib.Stage3a1.mem_refSegment.2
    ⟨hx1R, Paper.Lib.IsPath.mem_verts hJ1P (Paper.Lib.StartsAt.mem hx1)⟩
  have hy3s : y3 ∈ s3'' := Paper.Lib.Stage3a1.mem_refSegment.2
    ⟨hy3R, Paper.Lib.IsPath.mem_verts hJ3P (Paper.Lib.EndsAt.mem hy3)⟩
  -- the pieces of the lift
  have hX3 : X 3 = R' := h32
  have hT1 : liftPiece p X J 1 = concat (concat (listPrefixTo s1 x1) (J 1)) (listSuffixFrom s1' u) :=
    Paper.Lib.Stage3a1.liftPiece_move h21 hx1 hu
  have hT2 : liftPiece p X J 2 = s2' := by
    rw [Paper.Lib.Stage3a1.liftPiece_wait h32]
  have hT3 : liftPiece p X J 3 = concat (concat (listPrefixTo s3' v) (J 3)) (listSuffixFrom s3'' y3) := by
    rw [Paper.Lib.Stage3a1.liftPiece_move h43 hv hy3]
    show concat (concat (listPrefixTo (refSegment (X 3) (p.S 3)) v) (J 3)) _ = _
    rw [hX3]
  have hq1 : Paper.Lib.Stage3a1.liftSeq p X J 1 1 = liftPiece p X J 1 :=
    Paper.Lib.Stage3a1.liftSeq_odd p X J 1 0
  have hq2 : Paper.Lib.Stage3a1.liftSeq p X J 1 2 = M1 := Paper.Lib.Stage3a1.liftSeq_even p X J 1 0
  have hq3 : Paper.Lib.Stage3a1.liftSeq p X J 1 3 = liftPiece p X J 2 :=
    Paper.Lib.Stage3a1.liftSeq_odd p X J 1 1
  have hq4 : Paper.Lib.Stage3a1.liftSeq p X J 1 4 = M2 := by
    rw [show (4 : ℕ) = 2 * 1 + 2 from rfl, Paper.Lib.Stage3a1.liftSeq_even]
    show refPathOn (p.P 2) (X 3) = _
    rw [hX3]
  have hq5 : Paper.Lib.Stage3a1.liftSeq p X J 1 5 = liftPiece p X J 3 :=
    Paper.Lib.Stage3a1.liftSeq_odd p X J 1 2
  -- matching ends (from the proof of `lem:s3-lift`(ii))
  obtain ⟨-, -, ⟨e1, he1s, he1T⟩⟩ := hp1 1 (by decide)
  obtain ⟨-, ⟨f2, hf2s, hf2T⟩, ⟨e2, he2s, he2T⟩⟩ := hp1 2 (by decide)
  obtain ⟨-, ⟨f3, hf3s, hf3T⟩, -⟩ := hp1 3 (by decide)
  obtain ⟨hM1mem, ⟨a1, ha1s, ha1M⟩, ⟨b1, hb1s, hb1M⟩⟩ := hp2 1 le_rfl (by norm_num)
  obtain ⟨hM2mem, ⟨a2, ha2s, ha2M⟩, ⟨b2, hb2s, hb2M⟩⟩ := hp2 2 (by norm_num) (by norm_num)
  change M1 ∈ p.P 1 at hM1mem
  change refPathOn (p.P 2) (X 3) ∈ p.P 2 at hM2mem
  rw [hX3] at hM2mem
  change EndsAt s1' a1 at ha1s
  change StartsAt M1 a1 at ha1M
  change StartsAt s2' b1 at hb1s
  change EndsAt M1 b1 at hb1M
  change EndsAt (refSegment (X 3) (p.S 2)) a2 at ha2s
  rw [hX3] at ha2s
  change StartsAt (refPathOn (p.P 2) (X 3)) a2 at ha2M
  rw [hX3] at ha2M
  change StartsAt (refSegment (X 3) (p.S 3)) b2 at hb2s
  rw [hX3] at hb2s
  change EndsAt (refPathOn (p.P 2) (X 3)) b2 at hb2M
  rw [hX3] at hb2M
  -- the five pieces of `W = R'[u,v]`
  set w1 := listSuffixFrom s1' u with hw1
  set w5 := listPrefixTo s3' v with hw5
  have hsegP : ∀ g, 1 ≤ g → g ≤ 3 → IsPath (p.S g) (refSegment R' (p.S g)) := by
    intro g h1 h2
    have hgm : g ∈ Finset.Icc 1 3 := Finset.mem_Icc.2 ⟨h1, h2⟩
    exact Paper.Lib.IsLinkage.isPath (hT.2.2 g hgm).1.1 ((h_seg V D p w 3 L hT g hgm).1 R' hR2).1
  obtain ⟨hw1P', hw1s, hw1e', -⟩ :=
    Paper.Lib.Stage3a1.listSuffixFrom_facts h_sub (hsegP 1 le_rfl (by norm_num)) hus
  obtain ⟨hw5P', hw5s', hw5e, -⟩ :=
    Paper.Lib.Stage3a1.listPrefixTo_facts h_sub (hsegP 3 (by norm_num) le_rfl) hvs
  have hw1e : EndsAt w1 a1 := hw1e' a1 ha1s
  have hw5s : StartsAt w5 b2 := hw5s' b2 hb2s
  obtain ⟨hWmem, hWarc⟩ := Paper.Lib.Stage3a1.concat5_facts h_cat hw1e ha1M hb1M hb1s ha2s ha2M hb2M hw5s
  -- the five pieces are walks of `D`
  have hw1P : IsPath D w1 := Paper.Lib.IsPath.mono (hT.2.1.2.2.1 1 le_rfl (by norm_num)) hw1P'
  have hw5P : IsPath D w5 := Paper.Lib.IsPath.mono (hT.2.1.2.2.1 3 (by norm_num) le_rfl) hw5P'
  have hs2P : IsPath D s2' := Paper.Lib.IsPath.mono (hT.2.1.2.2.1 2 (by norm_num) (by norm_num))
    (hsegP 2 (by norm_num) (by norm_num))
  have hM1P : IsPath D M1 :=
    Paper.Lib.IsXYLinkage.isPath (hT.2.1.2.2.2.2.2.2 1 le_rfl (by norm_num)).1 hM1mem
  have hM2P : IsPath D M2 :=
    Paper.Lib.IsXYLinkage.isPath (hT.2.1.2.2.2.2.2.2 2 (by norm_num) (by norm_num)).1 hM2mem
  have c1 := Paper.Lib.IsWalk.concat h_cat hw1P.1 hM1P.1 hw1e ha1M
  have e1 := Paper.Lib.EndsAt.concat h_cat hw1P.1 hM1P.1 hw1e ha1M hb1M
  have c2 := Paper.Lib.IsWalk.concat h_cat c1 hs2P.1 e1 hb1s
  have e2 := Paper.Lib.EndsAt.concat h_cat c1 hs2P.1 e1 hb1s ha2s
  have c3 := Paper.Lib.IsWalk.concat h_cat c2 hM2P.1 e2 ha2M
  have e3 := Paper.Lib.EndsAt.concat h_cat c2 hM2P.1 e2 ha2M hb2M
  set W := concat (concat (concat (concat w1 M1) s2') M2) w5 with hW
  have hWs : StartsAt W u :=
    Paper.Lib.StartsAt.concat h_cat c3 hw5P.1 e3 hw5s
      (Paper.Lib.StartsAt.concat h_cat c2 hM2P.1 e2 ha2M
        (Paper.Lib.StartsAt.concat h_cat c1 hs2P.1 e1 hb1s
          (Paper.Lib.StartsAt.concat h_cat hw1P.1 hM1P.1 hw1e ha1M hw1s)))
  have hWe : EndsAt W v := Paper.Lib.EndsAt.concat h_cat c3 hw5P.1 e3 hw5s hw5e
  -- the representation of `R'`
  obtain ⟨Q, -, hQne, hpieces, hRe⟩ := Paper.Lib.Stage3a1.temporal_refs_pieces h_cat hT hLse hPse hR2
  obtain ⟨-, hmemR, -⟩ := Paper.Lib.Stage3a1.refPiece_facts h_cat (p := p) (L := L) hQne hT.1
  set pc := Paper.Lib.Stage3a1.refPiece p L Q with hpc
  have hseg_eq : ∀ μ, 1 ≤ μ → μ ≤ 3 → pc (2 * μ - 1) = refSegment R' (p.S μ) := by
    intro μ h1 h2
    have hμ : μ ∈ Finset.Icc 1 3 := Finset.mem_Icc.2 ⟨h1, h2⟩
    have hLμ := (hT.2.2 μ hμ).1
    have hpcL := hpieces.1 μ h1 h2
    have hsL := ((h_seg V D p w 3 L hT μ hμ).1 R' hR2).1
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (Paper.Lib.Stage3a1.refPiece_ne_nil (p := p) (L := L)
      hQne (2 * μ - 1))
    have hzR : z ∈ R' := by rw [hRe]; exact (hmemR z).2 ⟨2 * μ - 1, by omega, by omega, hz⟩
    have hzS : z ∈ (p.S μ).verts :=
      Paper.Lib.IsPath.mem_verts (Paper.Lib.IsLinkage.isPath hLμ.1 hpcL) hz
    exact Paper.Lib.IsLinkage.eq_of_mem hLμ.1 hpcL hsL hz
      (Paper.Lib.Stage3a1.mem_refSegment.2 ⟨hzR, hzS⟩)
  have hM_eq : ∀ g, 1 ≤ g → g < 3 → pc (2 * g) = refPathOn (p.P g) R' := by
    intro g h1 h2
    obtain ⟨-, -, hu'⟩ := h_joins V D p w 3 L hT R' hR2 g h1 h2
    exact hu' _ (hpieces.2.1 g h1 h2) (fun z hz => by
      rw [hRe]; exact (hmemR z).2 ⟨2 * g, by omega, by omega, hz⟩)
  have hR'eq : R' = concat (concat (concat (concat s1' M1) s2') M2) s3' := by
    rw [hRe]
    have e1 := hseg_eq 1 le_rfl (by norm_num)
    have e3 := hseg_eq 2 (by norm_num) (by norm_num)
    have e5 := hseg_eq 3 (by norm_num) le_rfl
    have e2 := hM_eq 1 le_rfl (by norm_num)
    have e4 := hM_eq 2 (by norm_num) (by norm_num)
    simp only [show 2 * 1 - 1 = 1 from rfl, show 2 * 2 - 1 = 3 from rfl, show 2 * 3 - 1 = 5 from rfl,
      show 2 * 1 = 2 from rfl, show 2 * 2 = 4 from rfl] at e1 e2 e3 e4 e5
    show concatFrom pc 1 4 = _
    rw [show concatFrom pc 1 4 = concat (concat (concat (concat (pc 1) (pc 2)) (pc 3)) (pc 4)) (pc 5)
      from rfl, e1, e2, e3, e4, e5]
  have hWinf : W <:+: R' := by
    rw [hR'eq]
    have hs1 : s1' = s1'.take (s1'.idxOf u) ++ w1 := (List.take_append_drop _ _).symm
    have hs3 : s3' = w5 ++ s3'.drop (s3'.idxOf v + 1) := (List.take_append_drop _ _).symm
    conv_rhs => rw [hs1, hs3]
    exact Paper.Lib.Stage3a1.infix_concat5 (Paper.Lib.StartsAt.ne_nil hw5s)
  have hR'nd : R'.Nodup := (Paper.Lib.IsLinkage.isPath hlink.1 hR2).2
  have hWnd : W.Nodup := hR'nd.sublist hWinf.sublist
  have hsub : subpath R' u v = W := by
    rw [Paper.Lib.Stage3a1.subpath_eq_of_infix hR'nd hWinf (Paper.Lib.StartsAt.mem hWs)
      (Paper.Lib.EndsAt.mem hWe), Paper.Lib.subpath_eq_self hWnd hWs hWe]
  rw [hsub]
  -- the lift as a concatenation of its pieces
  have hTM : ∀ g, 1 ≤ g → g < 3 →
      ∃ y, EndsAt (liftPiece p X J g) y ∧ StartsAt (refPathOn (p.P g) (X (g + 1))) y := by
    intro g h1 h2
    obtain ⟨-, -, ⟨y, hy1, hy2⟩⟩ := hp1 g (Finset.mem_Icc.2 ⟨h1, by omega⟩)
    obtain ⟨-, ⟨y', hy1', hy2'⟩, -⟩ := hp2 g h1 h2
    have := Paper.Lib.EndsAt.unique hy1 hy1'; subst this
    exact ⟨y, hy2, hy2'⟩
  have hMT : ∀ g, 1 ≤ g → g < 3 →
      ∃ x, EndsAt (refPathOn (p.P g) (X (g + 1))) x ∧ StartsAt (liftPiece p X J (g + 1)) x := by
    intro g h1 h2
    obtain ⟨-, ⟨x, hx1, hx2⟩, -⟩ := hp1 (g + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    obtain ⟨-, -, ⟨x', hx1', hx2'⟩⟩ := hp2 g h1 h2
    have := Paper.Lib.StartsAt.unique hx1 hx1'; subst this
    exact ⟨x, hx2', hx2⟩
  have hmatch := Paper.Lib.Stage3a1.liftSeq_matches hTM hMT
  have hLmem : ∀ z, z ∈ liftOf p X J 1 3 ↔
      ∃ k, 1 ≤ k ∧ k ≤ 1 + 2 * (3 - 1) ∧ z ∈ Paper.Lib.Stage3a1.liftSeq p X J 1 k := by
    intro z
    rw [Paper.Lib.Stage3a1.liftOf_eq_concatFrom, Paper.Lib.Stage3a1.mem_concatFrom hmatch]
  have hLarc : ∀ f, f ∈ listArcs (liftOf p X J 1 3) ↔
      ∃ k, 1 ≤ k ∧ k ≤ 1 + 2 * (3 - 1) ∧ f ∈ listArcs (Paper.Lib.Stage3a1.liftSeq p X J 1 k) := by
    intro f
    rw [Paper.Lib.Stage3a1.liftOf_eq_concatFrom, Paper.Lib.Stage3a1.mem_listArcs_concatFrom h_cat hmatch]
  have hs1nd : s1.Nodup :=
    (Paper.Lib.IsLinkage.isPath hlink.1 hR1).2.filter (fun z => decide (z ∈ (p.S 1).verts))
  have hs3nd : s3''.Nodup :=
    (Paper.Lib.IsLinkage.isPath hlink.1 hR4).2.filter (fun z => decide (z ∈ (p.S 3).verts))
  obtain ⟨hT1m, hT1a⟩ := Paper.Lib.Stage3a1.concat3_facts h_cat
    (Paper.Lib.Stage3a1.endsAt_listPrefixTo h_sub hs1nd hx1s) hx1 hu hw1s
  obtain ⟨hT3m, hT3a⟩ := Paper.Lib.Stage3a1.concat3_facts h_cat hw5e hv hy3
    (Paper.Lib.Stage3a1.startsAt_listSuffixFrom h_sub hs3nd hy3s)
  have hpre1 : ∀ z ∈ listPrefixTo s1 x1, z ∈ X 1 := fun z hz =>
    Paper.Lib.Stage3a1.mem_of_mem_refSegment ((List.take_prefix _ _).subset hz)
  have hsuf3 : ∀ z ∈ listSuffixFrom s3'' y3, z ∈ X 4 := fun z hz =>
    Paper.Lib.Stage3a1.mem_of_mem_refSegment ((List.drop_suffix _ _).subset hz)
  have hne1 : X 1 ≠ R' := fun h => h21 h.symm
  have hne4 : X 4 ≠ R' := fun h => h43 (h.trans hX3.symm)
  -- vertices of `J_1` and `J_3` on `R'`
  have hJ1R : ∀ z ∈ J 1, z ∈ R' → z = u := by
    intro z hz hzR
    rcases Paper.Lib.Stage3a1.hop_mem_ref hH1 hdisj hz hR2 hzR with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h.symm hne1
    · exact Paper.Lib.EndsAt.unique h hu
  have hJ3R : ∀ z ∈ J 3, z ∈ R' → z = v := by
    intro z hz hzR
    rcases Paper.Lib.Stage3a1.hop_mem_ref hH3 hdisj hz hR2 hzR with ⟨h, -⟩ | ⟨-, h⟩
    · exact Paper.Lib.StartsAt.unique h hv
    · exact absurd h.symm hne4
  have hpieceW : ∀ k, 1 ≤ k → k ≤ 5 → ∀ z ∈ Paper.Lib.Stage3a1.liftSeq p X J 1 k, z ∈ R' → z ∈ W := by
    intro k h1 h2 z hz hzR
    interval_cases k
    · rw [hq1, hT1] at hz
      rcases (hT1m z).1 hz with h | h | h
      · exact absurd (hdisj _ hR1 _ hR2 z (hpre1 z h) hzR) hne1
      · rw [hJ1R z h hzR]; exact Paper.Lib.StartsAt.mem hWs
      · exact (hWmem z).2 (Or.inl h)
    · rw [hq2] at hz; exact (hWmem z).2 (Or.inr (Or.inl hz))
    · rw [hq3, hT2] at hz; exact (hWmem z).2 (Or.inr (Or.inr (Or.inl hz)))
    · rw [hq4] at hz; exact (hWmem z).2 (Or.inr (Or.inr (Or.inr (Or.inl hz))))
    · rw [hq5, hT3] at hz
      rcases (hT3m z).1 hz with h | h | h
      · exact (hWmem z).2 (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · rw [hJ3R z h hzR]; exact Paper.Lib.EndsAt.mem hWe
      · exact absurd (hdisj _ hR4 _ hR2 z (hsuf3 z h) hzR) hne4
  have hWlift : ∀ z ∈ W, z ∈ liftOf p X J 1 3 := by
    intro z hz
    rw [hLmem]
    rcases (hWmem z).1 hz with h | h | h | h | h
    · exact ⟨1, le_rfl, by norm_num, by rw [hq1, hT1]; exact (hT1m z).2 (Or.inr (Or.inr h))⟩
    · exact ⟨2, by norm_num, by norm_num, by rw [hq2]; exact h⟩
    · exact ⟨3, by norm_num, by norm_num, by rw [hq3, hT2]; exact h⟩
    · exact ⟨4, by norm_num, by norm_num, by rw [hq4]; exact h⟩
    · exact ⟨5, by norm_num, by norm_num, by rw [hq5, hT3]; exact (hT3m z).2 (Or.inl h)⟩
  refine Paper.Lib.Digraph.ext' ?_ ?_
  · ext z
    simp only [Paper.Lib.Digraph.inter_verts, Finset.mem_inter, Paper.Lib.listGraph_verts,
      List.mem_toFinset]
    constructor
    · rintro ⟨hz, hzR⟩
      obtain ⟨k, h1, h2, hk⟩ := (hLmem z).1 hz
      exact hpieceW k h1 (by omega) z hk hzR
    · intro hz
      exact ⟨hWlift z hz, hWinf.subset hz⟩
  · ext f
    simp only [Paper.Lib.Digraph.inter_arcs, Finset.mem_inter, Paper.Lib.mem_listGraph_arcs]
    constructor
    · rintro ⟨⟨hf, hne⟩, hfR, -⟩
      refine ⟨?_, hne⟩
      have hf1R := Paper.Lib.fst_mem_of_mem_listArcs hfR
      have hf2R := Paper.Lib.snd_mem_of_mem_listArcs hfR
      obtain ⟨k, h1, h2, hk⟩ := (hLarc f).1 hf
      interval_cases k
      · rw [hq1, hT1] at hk
        rcases (hT1a f).1 hk with h | h | h
        · exact absurd (hdisj _ hR1 _ hR2 _ (hpre1 _ (Paper.Lib.fst_mem_of_mem_listArcs h)) hf1R)
            hne1
        · exact absurd ((hJ1R _ (Paper.Lib.fst_mem_of_mem_listArcs h) hf1R).trans
            (hJ1R _ (Paper.Lib.snd_mem_of_mem_listArcs h) hf2R).symm) hne
        · exact (hWarc f).2 (Or.inl h)
      · rw [hq2] at hk; exact (hWarc f).2 (Or.inr (Or.inl hk))
      · rw [hq3, hT2] at hk; exact (hWarc f).2 (Or.inr (Or.inr (Or.inl hk)))
      · rw [hq4] at hk; exact (hWarc f).2 (Or.inr (Or.inr (Or.inr (Or.inl hk))))
      · rw [hq5, hT3] at hk
        rcases (hT3a f).1 hk with h | h | h
        · exact (hWarc f).2 (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · exact absurd ((hJ3R _ (Paper.Lib.fst_mem_of_mem_listArcs h) hf1R).trans
            (hJ3R _ (Paper.Lib.snd_mem_of_mem_listArcs h) hf2R).symm) hne
        · exact absurd (hdisj _ hR4 _ hR2 _ (hsuf3 _ (Paper.Lib.fst_mem_of_mem_listArcs h)) hf1R)
            hne4
    · rintro ⟨hf, hne⟩
      refine ⟨⟨?_, hne⟩, Paper.Lib.listArcs_subset_of_infix hWinf hf, hne⟩
      rw [hLarc]
      rcases (hWarc f).1 hf with h | h | h | h | h
      · exact ⟨1, le_rfl, by norm_num, by rw [hq1, hT1]; exact (hT1a f).2 (Or.inr (Or.inr h))⟩
      · exact ⟨2, by norm_num, by norm_num, by rw [hq2]; exact h⟩
      · exact ⟨3, by norm_num, by norm_num, by rw [hq3, hT2]; exact h⟩
      · exact ⟨4, by norm_num, by norm_num, by rw [hq4]; exact h⟩
      · exact ⟨5, by norm_num, by norm_num, by rw [hq5, hT3]; exact (hT3a f).2 (Or.inl h)⟩

section FigHops

open Paper.Lib.Stage3a1

/-- Tacit use of `sec_prelim_digraphs.reach_self`: in the strong connectivity of `Γ_i`, every reference
reaches itself. The other reachabilities are checked by explicit paths of `Γ_i`. -/
theorem fig_s3_hops (h_rs : Paper.Statements.sec_prelim_digraphs.reach_self) :
    Paper.Statements.fig_s3_hops := by
  let p : WLData ℕ := ⟨fun _ => hopsS, fun _ => hopsA, fun _ => hopsB, fun _ => ∅⟩
  let L : ℕ → Finset (List ℕ) := fun _ => {hopsR1, hopsR2, hopsR3}
  have hrefs : references p L 1 1 = {hopsR1, hopsR2, hopsR3} := by
    simp [references, refUpTo, L]
  have hTS : TemporalSetting hopsS p 3 1 L := by
    have hint : hopsA ⊆ hopsS.verts ∧ hopsB ⊆ hopsS.verts ∧ Disjoint hopsA hopsB ∧
        hopsA.card = 3 ∧ hopsB.card = 3 ∧ WellLinkedTo hopsS hopsA hopsB :=
      ⟨by decide, by decide, by decide, by decide, by decide, hops_wl⟩
    have hL : IsXYLinkage hopsS hopsA hopsB {hopsR1, hopsR2, hopsR3} ∧
        ({hopsR1, hopsR2, hopsR3} : Finset (List ℕ)).card = 3 :=
      ⟨isXYLinkage_of_check (by decide), by decide⟩
    refine ⟨le_rfl, ⟨by norm_num, le_rfl, fun i _ _ => Paper.Lib.isSubgraph_refl _,
      fun i j h1 h2 h3 h4 hne => absurd (by omega) hne, fun i _ _ => hint,
      fun i j h1 h2 => absurd h2 (by omega), fun i h1 h2 => absurd h2 (by omega)⟩,
      fun i hi => hL⟩
  have hcover : ∀ v ∈ hopsS.verts, ∃ U ∈ ({hopsR1, hopsR2, hopsR3} : Finset (List ℕ)), v ∈ U := by
    decide
  have hdisj : ∀ U ∈ ({hopsR1, hopsR2, hopsR3} : Finset (List ℕ)),
      ∀ U' ∈ ({hopsR1, hopsR2, hopsR3} : Finset (List ℕ)), ∀ z, z ∈ U → z ∈ U' → U = U' := by
    decide
  have hhop := fun R R' J => isHop_iff_arc (S := hopsS) (R := R) (R' := R') (J := J) hcover hdisj
  have harcs0 : (auxDigraph hopsS {hopsR1, hopsR2, hopsR3}).arcs =
      (({hopsR1, hopsR2, hopsR3} : Finset (List ℕ)) ×ˢ {hopsR1, hopsR2, hopsR3}).filter
        (fun e => e.1 ≠ e.2 ∧ ∃ f ∈ hopsArcs, f.1 ∈ e.1 ∧ f.2 ∈ e.2) := by
    ext e
    simp only [auxDigraph, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨he, J, hJ⟩
      obtain ⟨-, -, hne, x, hx, y, hy, -, hxy⟩ := (hhop _ _ _).1 hJ
      exact ⟨he, hne, (x, y), hxy, hx, hy⟩
    · rintro ⟨he, hne, f, hf, h1, h2⟩
      exact ⟨he, [f.1, f.2], (hhop _ _ _).2 ⟨he.1, he.2, hne, f.1, h1, f.2, h2, rfl, hf⟩⟩
  have harcs : (auxDigraph hopsS {hopsR1, hopsR2, hopsR3}).arcs =
      {(hopsR1, hopsR2), (hopsR2, hopsR3), (hopsR2, hopsR1), (hopsR3, hopsR2)} := by
    rw [harcs0]; decide
  refine ⟨hopsS, p, 3, 1, L, 1, hopsR1, hopsR2, hopsR3, hTS, by decide, hrefs, by decide, by decide,
    by decide, ?_, ?_, ?_, ?_⟩
  · rw [hrefs]; exact harcs
  · rw [hrefs]
    intro R R' J J' hJ hJ'
    obtain ⟨hR, hR', hne, x, hx, y, hy, rfl, hxy⟩ := (hhop _ _ _).1 hJ
    obtain ⟨-, -, -, x', hx', y', hy', rfl, hxy'⟩ := (hhop _ _ _).1 hJ'
    have key : ∀ U ∈ ({hopsR1, hopsR2, hopsR3} : Finset (List ℕ)),
        ∀ U' ∈ ({hopsR1, hopsR2, hopsR3} : Finset (List ℕ)), U ≠ U' →
        ∀ e ∈ hopsArcs, ∀ e' ∈ hopsArcs, e.1 ∈ U → e.2 ∈ U' → e'.1 ∈ U → e'.2 ∈ U' → e = e' := by
      decide
    have := key R hR R' hR' hne (x, y) hxy (x', y') hxy' hx hy hx' hy'
    simp only [Prod.mk.injEq] at this
    rw [this.1, this.2]
  · rw [hrefs]
    refine ⟨⟨hopsR1, by decide⟩, ?_⟩
    have a12 : (hopsR1, hopsR2) ∈ (auxDigraph hopsS {hopsR1, hopsR2, hopsR3}).arcs := by
      rw [harcs]; decide
    have a23 : (hopsR2, hopsR3) ∈ (auxDigraph hopsS {hopsR1, hopsR2, hopsR3}).arcs := by
      rw [harcs]; decide
    have a21 : (hopsR2, hopsR1) ∈ (auxDigraph hopsS {hopsR1, hopsR2, hopsR3}).arcs := by
      rw [harcs]; decide
    have a32 : (hopsR3, hopsR2) ∈ (auxDigraph hopsS {hopsR1, hopsR2, hopsR3}).arcs := by
      rw [harcs]; decide
    have r12 := Paper.Lib.Reachable.of_arc a12
    have r23 := Paper.Lib.Reachable.of_arc a23
    have r21 := Paper.Lib.Reachable.of_arc a21
    have r32 := Paper.Lib.Reachable.of_arc a32
    -- the paths `R¹R²R³` and `R³R²R¹` of `Γ_i`
    have r13 : Reachable (auxDigraph hopsS {hopsR1, hopsR2, hopsR3}) hopsR1 hopsR3 :=
      ⟨[hopsR1, hopsR2, hopsR3], ⟨Paper.Lib.IsWalk.cons (Paper.Lib.isPath_pair.2 a23).1
        (by simp [StartsAt]) a12, by decide⟩, by simp [StartsAt], by simp [EndsAt]⟩
    have r31 : Reachable (auxDigraph hopsS {hopsR1, hopsR2, hopsR3}) hopsR3 hopsR1 :=
      ⟨[hopsR3, hopsR2, hopsR1], ⟨Paper.Lib.IsWalk.cons (Paper.Lib.isPath_pair.2 a21).1
        (by simp [StartsAt]) a32, by decide⟩, by simp [StartsAt], by simp [EndsAt]⟩
    intro U hU U' hU'
    have hU2 : U ∈ ({hopsR1, hopsR2, hopsR3} : Finset (List ℕ)) := hU
    have hU'2 : U' ∈ ({hopsR1, hopsR2, hopsR3} : Finset (List ℕ)) := hU'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU2 hU'2
    rcases hU2 with rfl | rfl | rfl <;> rcases hU'2 with rfl | rfl | rfl
    · exact Paper.Lib.Reachable.refl h_rs hU
    · exact r12
    · exact r13
    · exact r21
    · exact Paper.Lib.Reachable.refl h_rs hU
    · exact r23
    · exact r31
    · exact r32
    · exact Paper.Lib.Reachable.refl h_rs hU
  · rw [hrefs]
    intro J J' hJ hJ'
    obtain ⟨-, -, -, x, hx, y, hy, rfl, hxy⟩ := (hhop _ _ _).1 hJ
    obtain ⟨-, -, -, x', hx', y', hy', rfl, hxy'⟩ := (hhop _ _ _).1 hJ'
    have k1 : ∀ e ∈ hopsArcs, e.1 ∈ hopsR1 → e.2 ∈ hopsR2 → e = (1, 7) := by decide
    have k2 : ∀ e ∈ hopsArcs, e.1 ∈ hopsR2 → e.2 ∈ hopsR3 → e = (6, 13) := by decide
    have e1 := k1 (x, y) hxy hx hy
    have e2 := k2 (x', y') hxy' hx' hy'
    simp only [Prod.mk.injEq] at e1 e2
    obtain ⟨rfl, rfl⟩ := e1
    obtain ⟨rfl, rfl⟩ := e2
    refine ⟨⟨7, 6, rfl, rfl, (Paper.Lib.precedes_iff_idxOf (by decide)).2 (by decide)⟩, ?_⟩
    rintro ⟨Q, a, b, ha, hb, hQ, hQa, hQb⟩
    simp only [StartsAt, EndsAt, List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.some.injEq] at ha hb
    subst ha; subst hb
    have hcl := walk_closed_set (G := ((listGraph [1, 7]).union (listGraph hopsR2)).union
      (listGraph [6, 13])) (T := {1, 7, 8, 9, 10, 11}) (by decide) hQ.1 hQa (by decide)
    have := hcl 13 (Paper.Lib.EndsAt.mem hQb)
    revert this; decide

end FigHops

end Paper.Proofs
