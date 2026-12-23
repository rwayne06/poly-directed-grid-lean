import Paper.Statements.PrelimDigraphs
import Paper.Cited.Textbook
import Paper.Lib.PrelimDigraphs

/-!
# Proofs of `obs:walk-path` and `prop:menger` (Section 3.1)

`obs:walk-path` is cited by the paper from Bang-Jensen and Gutin, Proposition 1.4.1; that proposition,
in the form the paper uses (`obs_walk_path.source`), is proved here (walk-to-path induction), so it is
not an assumption, and `obs_walk_path` follows from it by the paper's remark. `prop:menger` is derived from
Schrijver, Theorem 9.1 (cited result). The other claims of the subsection are in
`Paper.Proofs.PrelimDigraphs`.
-/

namespace Paper.Proofs

open Paper.Defs

/-- The cited result of `obs:walk-path`, [BangJensenG02, Proposition 1.4.1] (first sentence), in the
form of the paper's remark (lines 3277-3282): for `u ≠ v`, a path from `u` to `v` whose arcs are arcs
of the walk. The paper cites it without proof; the proof is the textbook walk-to-path induction on the
walk, generalized over its first vertex: for `W = a W'`, take the path `Q'` of `W'`; if `a` lies on `Q'`,
cut `Q'` at `a` (the subpath `Q'[a, en(Q')]`), otherwise prepend `a`.

Tacit hypotheses (uses inside this textbook proof): `sec_prelim_digraphs.trivial_path` (the one-vertex
walk at the end of the induction is a trivial path) and `sec_prelim_digraphs.subpath_wd` (the part
`Q'[a, en(Q')]` of the path `Q'` is a path from `a` to `en(Q')`). The hypothesis `u ≠ v` of the
statement is the source's; the induction does not need it (for `u = v` it gives the trivial path). -/
theorem obs_walk_path.source (h_trivial_path : Paper.Statements.sec_prelim_digraphs.trivial_path)
    (h_subpath_wd : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.obs_walk_path.source := by
  intro V _ F W u v _ hW hu hv
  -- the walk-to-path induction: a path from `u'` to `v` all of whose arcs are arcs of the walk
  have key : ∀ (W' : List V) (u' : V), IsWalk F W' → StartsAt W' u' → EndsAt W' v →
      ∃ P, IsPath F P ∧ StartsAt P u' ∧ EndsAt P v ∧ ∀ e ∈ listArcs P, e ∈ listArcs W' := by
    intro W'
    induction W' with
    | nil => intro u' _ hu' _; exact absurd hu' (Paper.Lib.not_startsAt_nil u')
    | cons a W' ih =>
      intro u' hW' hu' hv'
      rw [Paper.Lib.startsAt_cons] at hu'
      subst hu'
      by_cases hW'' : W' = []
      · subst hW''
        rw [Paper.Lib.endsAt_singleton] at hv'
        subst hv'
        exact ⟨[a], h_trivial_path V F a (Paper.Lib.IsWalk.mem_verts hW' (List.mem_singleton_self a)),
          by simp, by simp, by simp⟩
      · obtain ⟨b, hb⟩ := Paper.Lib.exists_startsAt hW''
        have hWw : IsWalk F W' := Paper.Lib.IsWalk.of_cons hW' hW''
        obtain ⟨Q', hQ'P, hQ's, hQ'e, hQ'arcs⟩ :=
          ih b hWw hb ((Paper.Lib.endsAt_cons_of_ne_nil hW'').1 hv')
        have hsuf : listArcs W' ⊆ listArcs (a :: W') :=
          Paper.Lib.listArcs_subset_of_infix (List.suffix_cons a W').isInfix
        by_cases ha : a ∈ Q'
        · -- cut `Q'` at `a`: the subpath `Q'[a, v]`
          have hav : a = v ∨ Precedes Q' a v := by
            by_cases h : a = v
            · exact Or.inl h
            · exact Or.inr (Paper.Lib.EndsAt.precedes hQ'e ha h)
          obtain ⟨hP, hPs, hPe, -⟩ := h_subpath_wd V F Q' a v hQ'P ha hav
          refine ⟨subpath Q' a v, hP, hPs, hPe, ?_⟩
          exact fun e he => hsuf (hQ'arcs e
            (Paper.Lib.listArcs_subset_of_infix (Paper.Lib.subpath_infix Q' a v) he))
        · have hab : (a, b) ∈ F.arcs := by
            rw [Paper.Lib.StartsAt.eq_cons hb] at hW'
            exact (Paper.Lib.isWalk_cons_cons.1 hW').1
          refine ⟨a :: Q', Paper.Lib.IsPath.cons hQ'P hQ's hab ha, by simp,
            (Paper.Lib.endsAt_cons_of_ne_nil (Paper.Lib.StartsAt.ne_nil hQ's)).2 hQ'e, ?_⟩
          intro e he
          rw [Paper.Lib.StartsAt.eq_cons hQ's, Paper.Lib.listArcs_cons_cons] at he
          rcases List.mem_cons.1 he with rfl | he
          · rw [Paper.Lib.StartsAt.eq_cons hb, Paper.Lib.listArcs_cons_cons]
            exact List.mem_cons_self
          · rw [← Paper.Lib.StartsAt.eq_cons hQ's] at he; exact hsuf (hQ'arcs e he)
  exact key W u hW hu hv

/-- `obs:walk-path` (lines 3277-3284), by the paper's remark: for `u ≠ v`, the cited proposition in the
form `obs_walk_path.source` gives a path from `u` to `v` whose arcs are arcs of `W`, and its vertices are
vertices of `W` by the step `obs_walk_path.step_vertices` (line 3283); for `u = v`, the trivial path `u`
is the required path (line 3284; `sec_prelim_digraphs.trivial_path`). -/
theorem obs_walk_path (h_source : Paper.Statements.obs_walk_path.source)
    (h_step_vertices : Paper.Statements.obs_walk_path.step_vertices)
    (h_trivial_path : Paper.Statements.sec_prelim_digraphs.trivial_path) :
    Paper.Statements.obs_walk_path := by
  intro V _ F W u v hW hu hv
  have huF : u ∈ F.verts := Paper.Lib.IsWalk.mem_verts hW (Paper.Lib.StartsAt.mem hu)
  by_cases huv : u = v
  · subst huv
    refine ⟨[u], h_trivial_path V F u huF, rfl, rfl, fun x hx => ?_, fun e he => ?_⟩
    · rw [List.mem_singleton] at hx
      subst hx
      exact Paper.Lib.StartsAt.mem hu
    · simp at he
  · obtain ⟨P, hP, hPu, hPv, hPa⟩ := h_source V F W u v huv hW hu hv
    exact ⟨P, hP, hPu, hPv, h_step_vertices V F W P u v huv hP hPu hPv hPa, hPa⟩

/-- `prop:menger`, from Schrijver's Theorem 9.1: a separator inside `V(F)` is a disconnecting set
and conversely, so the minimum size of a separator equals the maximum order of a linkage; a linkage
of order `s` is a subset of a maximum linkage. -/
theorem prop_menger (h_cited : Paper.Cited.Schrijver03_thm_9_1) : Paper.Statements.prop_menger := by
  intro V _ F X Y s hX hY
  obtain ⟨R, C, hR, hRmax, hCsub, hCdis, hCmin, hRC⟩ := h_cited V F X Y hX hY
  have hsep_dis : ∀ Z, IsSeparator F X Y Z →
      ∀ P, IsPath F P → IsXYPath X Y P → ∃ v ∈ P, v ∈ Z := by
    intro Z hZ P hP hXY
    by_contra hno
    push Not at hno
    exact hZ P (Paper.Lib.isPath_deleteVerts_iff.2 ⟨hP, hno⟩) hXY
  have hdis_sep : ∀ Z, (∀ P, IsPath F P → IsXYPath X Y P → ∃ v ∈ P, v ∈ Z) →
      IsSeparator F X Y Z := by
    intro Z hZ P hP hXY
    obtain ⟨hP', hno⟩ := Paper.Lib.isPath_deleteVerts_iff.1 hP
    obtain ⟨v, hv, hvZ⟩ := hZ P hP' hXY
    exact hno v hv hvZ
  constructor
  · rintro ⟨R', hR', rfl⟩ Z hZsub hZ
    calc R'.card ≤ R.card := hRmax R' hR'
      _ = C.card := hRC
      _ ≤ Z.card := hCmin Z hZsub (hsep_dis Z hZ)
  · intro h
    have hs : s ≤ R.card := hRC ▸ h C hCsub (hdis_sep C hCdis)
    obtain ⟨R', hR'sub, hR'card⟩ := Finset.exists_subset_card_eq hs
    exact ⟨R', Paper.Lib.IsXYLinkage.subset hR hR'sub, hR'card⟩

end Paper.Proofs
