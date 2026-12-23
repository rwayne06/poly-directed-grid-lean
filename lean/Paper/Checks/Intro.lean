import Paper.Defs.Intro
import Paper.Statements.Intro
import Paper.Lib.Paths
import Paper.Lib.Linkages
import Paper.Checks.Instances
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Paper.Checks.LibCopy
import Paper.Checks.Time

/-!
# Checks for the introduction

## Question 6.4 of [HKMM26b], without restriction on `c`, has the answer "no"

The paper states at line 328: "By a remark of [HKMM26b, Section 6], `thm:grid-main` also answers
their questions 6.2 and 6.4 on webs positively, where we restrict the answer to Question 6.4 to the
case `c ≥ h`." The claim is the restricted answer (`Paper.Defs.HKMM26bQuestion64YesRestricted`,
`Paper.Statements.sec_intro.webs_questions.q64`). This file refutes the affirmative answer to
Question 6.4 as the source states it, without the restriction (`Paper.Defs.HKMM26bQuestion64Yes`),
independently of any grid theorem. The refuting case `(h, v, c) = (2, 3, 1)` has `c < h`, so the
refutation does not concern the restricted claim; it shows that the remark of [HKMM26b, Section 6] is
false for Question 6.4 as the source states it, and that a restriction is needed:

* `no_weakly_one_minimal_web`: no `2`-horizontal web `(𝓗, 𝓥)` (`IsTwoHorizontalWebHKMM26b`) with
  `|𝓗| ≥ 2` and `|𝓥| ≥ 3` has `𝓗` weakly `1`-minimal with respect to `𝓥`
  (`IsWeaklyMinimalHKMM26b 𝓗 (linkGraph 𝓥) 1`); `no_weakly_one_minimal_web'` is the case `|𝓗| ≥ 3`,
  `|𝓥| ≥ 2`.
* `dtwHKMM26b_completeDigraph_ge`: the bidirected complete digraph on `n` vertices has directed
  treewidth (in the sense of [HKMM26b, Definition 2.10], `dtwHKMM26b`) at least `n - 1`.
* `sec_intro_webs_q64_false`: hence `¬ HKMM26bQuestion64Yes`: for `(h, v, c) = (2, 3, 1)` and any
  polynomial `w`, the bidirected complete digraph with `n - 1 ≥ w(2, 3, 1)` has no web as required.
* `webExample`: a `2`-horizontal web with `|𝓗| = |𝓥| = 2` in which `𝓗` is weakly `1`-minimal with
  respect to `𝓥` (so the bounds of the first item are sharp, and the two notions are not vacuous).

Proof of the first item (for `|𝓗| ≥ 2`, `|𝓥| ≥ 3`). Write `H^1 · H^2` and `V^1 · V^2` for the chosen
decompositions and `U = D(𝓗 ∪ 𝓥)`. For `k = 1` the separator of weak minimality is empty, so weak
`1`-minimality says: if `H = L₁ · e · L₂ ∈ 𝓗` and `e` is not an arc of `D(𝓥)`, then `U - e` has no
`V(L₁)`-`V(L₂)`-path.
1. For `H_a ∈ 𝓗`, let `x'` be the last vertex of `H_a^1` that lies on some `V^2`, say on `V_k^2`.
2. Let `V_j ∈ 𝓥` with `j ≠ k`, and let `z` be the last vertex of `V_j^2` that lies on a path of `𝓗`, say
   on `H_c`. Then `H_c = H_a` (`web_core`). Indeed, suppose `H_c ≠ H_a`. Some `x ∈ V_j^2` lies on
   `H_a^1`; it comes before `x'` on `H_a`. A run of consecutive arcs of `D(𝓥)` stays on one path of
   `𝓥`, so some arc `e` of `H_a` between `x` and `x'` is not an arc of `D(𝓥)`; split `H_a` there. The
   walk that follows `V_j` from `x` to `z`, then `H_c` from `z ∈ H_c^1` to some `y ∈ V_k^1 ∩ H_c^2`, then
   `V_k` from `y` to `x' ∈ V_k^2`, avoids `e` and joins the two sides: a contradiction.
3. Take `H_a ≠ H_b` with their indices `k(a)`, `k(b)`, and `V_j` with `j ∉ {k(a), k(b)}` (possible as
   `|𝓥| ≥ 3`). By 2, the path of `𝓗` through the last such `z` of `V_j^2` is both `H_a` and `H_b`.
For `|𝓗| ≥ 3`, `|𝓥| = 2`, item 2 gives an injection `H_a ↦ V_j` (with `j ≠ k(a)`) from `𝓗` into `𝓥`.

## Non-vacuity of the claims of the introduction, and evaluations of its definitions

The last part of the file shows, for every claim of `Statements/Intro.lean` and every cited result of
`Cited/CLNS26Sec1.lean` whose hypotheses are not themselves claims of the paper, that its hypotheses
can be satisfied by explicit instances (theorems `<claim>_hyps`). For the claims that begin with an
existential quantifier over threshold functions (`thm_grid_main`, `thm_intro_stage1`,
`thm_intro_stage2`, `thm_intro_stage3`, `sec_intro.poly_dgt`, `sec_intro.webs_questions.q64`), the
witnesses show more: whatever the threshold functions, the hypotheses that involve them can be
satisfied (digraphs of arbitrarily large directed treewidth, good paths and cycles of well-linked sets
of arbitrarily large width and length), so that no choice of the thresholds makes these claims hold
vacuously. For `sec_intro.webs_questions.q62` the witness is partial (see
`sec_intro_webs_questions_q62_hyps`). The hypothesis of `sec_intro.webs_questions.q64_remark`, like
that of `Paper.Cited.HKMM26b_sec_6_remark`, is the main theorem in polynomial form
(`HasPolynomialDGT`, the claim `sec_intro.poly_dgt`), a closed proposition: its witness
`sec_intro_webs_questions_q64_remark_hyps` is the identity, and the hypothesis holds by
`Paper.Main.sec_intro.poly_dgt`. For the claims of line 330 (`sec_intro.webs_questions.obs61`,
`grid_web_minimal`, `grid_web_weakly_minimal`, `obs26`) the witnesses give every number `h ≤ k` of kept
horizontal paths, and a minimal linkage with an arc outside the subgraph (the instance of
`lem_chain_of_cuts_hyps`); the web of [HKMM26b, Observation 6.1] is evaluated for `k = 1, 2`. The
part also evaluates the definitions of the introduction on small digraphs: brambles in `G_2`, the edge
case `k = 1` of the two notions of brambles, `(k,c)`-linked digraphs, the two definitions of paths
and cycles of well-linked sets on small instances (and the case `w = 0`, where they differ), and the
counterexample of the docstring of `sec_intro_stages.good_routable`
(`IntroAux.good_routable_converse_fails`).
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib

/-! Auxiliary lemmas and examples are in the namespace `Paper.Checks.IntroAux`. -/

section Web

variable {V : Type} [DecidableEq V]

namespace IntroAux

omit [DecidableEq V] in
/-- A list with an element satisfying `p` splits at its last such element. -/
theorem exists_last_split (p : V → Prop) :
    ∀ l : List V, (∃ y ∈ l, p y) → ∃ A z B, l = A ++ z :: B ∧ p z ∧ ∀ y ∈ B, ¬ p y
  | [], h => by simp at h
  | a :: t, h => by
    by_cases ht : ∃ y ∈ t, p y
    · obtain ⟨A, z, B, rfl, hz, hB⟩ := exists_last_split p t ht
      exact ⟨a :: A, z, B, by simp, hz, hB⟩
    · push Not at ht
      obtain ⟨y, hy, hpy⟩ := h
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨[], y, t, by simp, hpy, ht⟩
      · exact absurd hpy (ht y hy)

/-- If a list starts in a set `S` that the pairs of `A` cannot leave, and has an element `x'`
outside `S`, then it has two consecutive entries `u, v`, before `x'`, with `(u, v) ∉ A`. -/
theorem exists_split_bad_arc (A : Finset (V × V)) (S : V → Prop)
    (hA : ∀ u v, (u, v) ∈ A → S u → S v) (x' : V) (hx' : ¬ S x') :
    ∀ (l : List V) (a : V), S a → x' ∈ l →
      ∃ M₁ M₂ u v, a :: l = M₁ ++ M₂ ∧ M₁.getLast? = some u ∧ M₂.head? = some v ∧
        (u, v) ∉ A ∧ x' ∈ M₂
  | [], _, _, h => by simp at h
  | b :: t, a, ha, h => by
    by_cases hab : (a, b) ∈ A
    · have hb : S b := hA a b hab ha
      have hx't : x' ∈ t := by
        rcases List.mem_cons.1 h with rfl | h
        · exact absurd hb hx'
        · exact h
      obtain ⟨M₁, M₂, u, v, heq, hu, hv, huv, hx⟩ :=
        exists_split_bad_arc A S hA x' hx' t b hb hx't
      have hM₁ : M₁ ≠ [] := by rintro rfl; simp at hu
      refine ⟨a :: M₁, M₂, u, v, by rw [heq]; rfl, ?_, hv, huv, hx⟩
      rw [show a :: M₁ = [a] ++ M₁ from rfl, List.getLast?_append_of_ne_nil _ hM₁]
      exact hu
    · exact ⟨[a], b :: t, a, b, rfl, rfl, rfl, hab, h⟩

omit [DecidableEq V] in
/-- The first piece of a decomposition `W = W₁ · W₂` is a prefix of `W`. -/
theorem IsDecompHKMM26b.prefix {W W₁ W₂ : List V} (h : IsDecompHKMM26b W W₁ W₂) : W₁ <+: W := by
  obtain ⟨-, -, -, rfl⟩ := h
  exact ⟨W₂.tail, rfl⟩

omit [DecidableEq V] in
/-- The second piece of a decomposition `W = W₁ · W₂` is a suffix of `W`. -/
theorem IsDecompHKMM26b.suffix {W W₁ W₂ : List V} (h : IsDecompHKMM26b W W₁ W₂) : W₂ <:+ W := by
  obtain ⟨h₁, h₂, h₃, rfl⟩ := h
  obtain ⟨m, hm⟩ := exists_startsAt h₂
  have hm' : EndsAt W₁ m := by rw [EndsAt, h₃]; exact hm
  refine ⟨W₁.dropLast, ?_⟩
  conv_rhs => rw [EndsAt.eq_dropLast_append hm']
  rw [concat_eq, StartsAt.eq_cons hm]
  simp

omit [DecidableEq V] in
/-- Along a walk `W = W₁ · W₂`, every vertex of `W₂` is reachable from every vertex of `W₁`. -/
theorem reachable_of_decomp {F : Digraph V} {W W₁ W₂ : List V} (h : IsDecompHKMM26b W W₁ W₂)
    (hW : IsWalk F W) {y y' : V} (hy : y ∈ W₁) (hy' : y' ∈ W₂) : Reachable F y y' := by
  obtain ⟨m, hm⟩ := exists_startsAt h.2.1
  have hm' : EndsAt W₁ m := by rw [EndsAt, h.2.2.1]; exact hm
  have hw₁ : IsWalk F W₁ := IsWalk.infix hW (IsDecompHKMM26b.prefix h).isInfix h.1
  have hw₂ : IsWalk F W₂ := IsWalk.infix hW (IsDecompHKMM26b.suffix h).isInfix h.2.1
  exact Paper.Checks.LibCopy.Reachable.trans (Paper.Checks.LibCopy.IsWalk.reachable_to_of_mem hw₁ hm' hy) (Paper.Checks.LibCopy.IsWalk.reachable_of_mem hw₂ hm hy')

/-- A walk that does not traverse the arc `e` is a walk of `F - e`. -/
theorem IsWalk.deleteArc' {F : Digraph V} {W : List V} {e : V × V} (h : IsWalk F W)
    (he : e ∉ listArcs W) : IsWalk (F.deleteArc e) W := by
  rw [isWalk_iff_listArcs] at h ⊢
  refine ⟨h.1, h.2.1, fun f hf => ?_⟩
  rw [Digraph.deleteArc_arcs, Finset.mem_erase]
  exact ⟨fun hfe => he (hfe ▸ hf), h.2.2 f hf⟩

/-- Step 2 of the proof of `no_weakly_one_minimal_web` (see the module docstring). Let `(𝓗, 𝓥)` be a
`2`-horizontal web, with decompositions `h₁ · h₂` and `v₁ · v₂`, such that `𝓗` is weakly `1`-minimal
with respect to `𝓥`. Let `H_a ∈ 𝓗`, let `x'` be the last vertex of `h₁ H_a` that lies on some `v₂ V`
(`V ∈ 𝓥`), on `v₂ V_k`, say; let `V_j ∈ 𝓥` with `V_j ≠ V_k`, and let `z` be the last vertex of `v₂ V_j`
that lies on a path of `𝓗`, on `H_c ∈ 𝓗`, say. Then `H_c = H_a`. -/
theorem web_core {D : Digraph V} {𝓗 𝓥 : Finset (List V)} (hHl : IsLinkage D 𝓗)
    (hVl : IsLinkage D 𝓥) {h₁ h₂ v₁ v₂ : List V → List V}
    (hHd : ∀ P ∈ 𝓗, IsDecompHKMM26b P (h₁ P) (h₂ P))
    (hVd : ∀ Q ∈ 𝓥, IsDecompHKMM26b Q (v₁ Q) (v₂ Q))
    (hc : ∀ P ∈ 𝓗, ∀ Q ∈ 𝓥,
      ((∀ x ∈ v₁ Q, x ∈ P → x ∈ h₁ P ∨ x ∈ h₂ P) ∧ (∃ x ∈ v₁ Q, x ∈ h₂ P)) ∧
      ((∀ x ∈ v₂ Q, x ∈ P → x ∈ h₁ P) ∧ (∃ x ∈ v₂ Q, x ∈ h₁ P)))
    (hmin : IsWeaklyMinimalHKMM26b 𝓗 (linkGraph 𝓥) 1)
    {Pa : List V} (hPa : Pa ∈ 𝓗) {A' B' : List V} {x' : V} (hsplit : h₁ Pa = A' ++ x' :: B')
    (hB' : ∀ y ∈ B', ¬ ∃ Q ∈ 𝓥, y ∈ v₂ Q) {Qk : List V} (hQk : Qk ∈ 𝓥) (hx'k : x' ∈ v₂ Qk)
    {Qj : List V} (hQj : Qj ∈ 𝓥) (hjk : Qj ≠ Qk) {A B : List V} {z : V}
    (hzsplit : v₂ Qj = A ++ z :: B) (hB : ∀ y ∈ B, ¬ ∃ P ∈ 𝓗, y ∈ P)
    {Pc : List V} (hPc : Pc ∈ 𝓗) (hz : z ∈ Pc) : Pc = Pa := by
  by_contra hca
  have hv₂sub : ∀ Q ∈ 𝓥, ∀ y ∈ v₂ Q, y ∈ Q :=
    fun Q hQ y hy => (IsDecompHKMM26b.suffix (hVd Q hQ)).subset hy
  have hh₁sub : ∀ P ∈ 𝓗, ∀ y ∈ h₁ P, y ∈ P :=
    fun P hP y hy => (IsDecompHKMM26b.prefix (hHd P hP)).subset hy
  -- a vertex `x` of `v₂ V_j` on `h₁ H_a`; it lies before `x'`
  obtain ⟨x, hxj, hxa⟩ := (hc Pa hPa Qj hQj).2.2
  have hxx' : x ≠ x' := by
    rintro rfl
    exact hjk (IsLinkage.eq_of_mem hVl hQj hQk (hv₂sub Qj hQj x hxj) (hv₂sub Qk hQk x hx'k))
  have hxA' : x ∈ A' := by
    have hx : x ∈ A' ++ x' :: B' := hsplit ▸ hxa
    rcases List.mem_append.1 hx with h | h
    · exact h
    · rcases List.mem_cons.1 h with h | h
      · exact absurd h hxx'
      · exact absurd ⟨Qj, hQj, hxj⟩ (hB' x h)
  obtain ⟨A₁, A₂, hA'⟩ := List.append_of_mem hxA'
  have hPaeq : Pa = A₁ ++ x :: (A₂ ++ x' :: B' ++ (h₂ Pa).tail) := by
    calc Pa = h₁ Pa ++ (h₂ Pa).tail := (hHd Pa hPa).2.2.2
      _ = _ := by rw [hsplit, hA']; simp
  -- an arc of `H_a` between `x` and `x'` that is not an arc of `D(𝓥)`
  have hSA : ∀ u v, (u, v) ∈ (linkGraph 𝓥).arcs → u ∈ Qj → v ∈ Qj := by
    intro u v huv hu
    obtain ⟨Q, hQ, he⟩ := mem_linkGraph_arcs.1 huv
    have he' := (mem_listGraph_arcs.1 he).1
    have hQ' : Q = Qj := IsLinkage.eq_of_mem hVl hQ hQj (fst_mem_of_mem_listArcs he') hu
    exact hQ' ▸ snd_mem_of_mem_listArcs he'
  have hx'j : x' ∉ Qj := fun h => hjk (IsLinkage.eq_of_mem hVl hQj hQk h (hv₂sub Qk hQk x' hx'k))
  obtain ⟨M₁, M₂, u, v, hM, hu, hv, huv, hx'M₂⟩ :=
    exists_split_bad_arc (linkGraph 𝓥).arcs (· ∈ Qj) hSA x' hx'j
      (A₂ ++ x' :: B' ++ (h₂ Pa).tail) x (hv₂sub Qj hQj x hxj) (by simp)
  have hM₁ : M₁ ≠ [] := by rintro rfl; simp at hu
  have hxM₁ : x ∈ M₁ := by
    obtain ⟨c, M₁', rfl⟩ := List.exists_cons_of_ne_nil hM₁
    simp only [List.cons_append, List.cons.injEq] at hM
    rw [hM.1]; exact List.mem_cons_self
  have hPaL : Pa = (A₁ ++ M₁) ++ M₂ := by rw [hPaeq, hM]; simp
  have hL₁u : (A₁ ++ M₁).getLast? = some u := by
    rw [List.getLast?_append_of_ne_nil _ hM₁]; exact hu
  -- weak `1`-minimality: the empty set separates the two sides in `U - (u, v)`
  obtain ⟨X, -, hXc, hsep⟩ := hmin Pa hPa (A₁ ++ M₁) M₂ hPaL u v hL₁u hv huv
  have hX : X = ∅ := Finset.card_eq_zero.1 (by omega)
  subst hX
  have huPa : u ∈ Pa := by
    rw [hPaL]; exact List.mem_append_left _ (List.mem_of_getLast? hL₁u)
  -- the paths of `𝓥`, and those of `𝓗` other than `H_a`, are walks of `U - (u, v)`
  have hVwalk : ∀ Q ∈ 𝓥,
      IsWalk (((linkGraph 𝓗).union (linkGraph 𝓥)).deleteArc (u, v)) Q := by
    intro Q hQ
    have hw : IsWalk (linkGraph 𝓥) Q := isWalk_linkGraph hQ (IsLinkage.isPath hVl hQ).1
    refine IsWalk.deleteArc' (IsWalk.mono (isSubgraph_union_right _ _) hw) ?_
    intro he; exact huv (IsWalk.mem_arcs hw he)
  have hHwalk : ∀ P ∈ 𝓗, P ≠ Pa →
      IsWalk (((linkGraph 𝓗).union (linkGraph 𝓥)).deleteArc (u, v)) P := by
    intro P hP hne
    have hw : IsWalk (linkGraph 𝓗) P := isWalk_linkGraph hP (IsLinkage.isPath hHl hP).1
    refine IsWalk.deleteArc' (IsWalk.mono (isSubgraph_union_left _ _) hw) ?_
    intro he
    exact hne (IsLinkage.eq_of_mem hHl hP hPa (fst_mem_of_mem_listArcs he) huPa)
  -- `x → z` along `v₂ V_j`
  have hr1 : Reachable (((linkGraph 𝓗).union (linkGraph 𝓥)).deleteArc (u, v)) x z := by
    have hw : IsWalk (((linkGraph 𝓗).union (linkGraph 𝓥)).deleteArc (u, v)) (v₂ Qj) :=
      IsWalk.infix (hVwalk Qj hQj) (IsDecompHKMM26b.suffix (hVd Qj hQj)).isInfix (hVd Qj hQj).2.1
    have hpre : A ++ [z] <+: v₂ Qj := ⟨B, by rw [hzsplit]; simp⟩
    have hw' := IsWalk.infix hw hpre.isInfix (by simp)
    have hxAz : x ∈ A ++ [z] := by
      have hx : x ∈ A ++ z :: B := hzsplit ▸ hxj
      rcases List.mem_append.1 hx with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.1 h with h | h
        · simp [h]
        · exact absurd ⟨Pa, hPa, hh₁sub Pa hPa x hxa⟩ (hB x h)
    exact Paper.Checks.LibCopy.IsWalk.reachable_to_of_mem hw' (by simp [EndsAt]) hxAz
  -- `z → y` along `H_c` and `y → x'` along `V_k`
  obtain ⟨y, hyk, hyc⟩ := (hc Pc hPc Qk hQk).1.2
  have hzc1 : z ∈ h₁ Pc := (hc Pc hPc Qj hQj).2.1 z (by rw [hzsplit]; simp) hz
  have hr2 := reachable_of_decomp (hHd Pc hPc) (hHwalk Pc hPc hca) hzc1 hyc
  have hr3 := reachable_of_decomp (hVd Qk hQk) (hVwalk Qk hQk) hyk hx'k
  obtain ⟨R, hR, hRs, hRe⟩ := Paper.Checks.LibCopy.Reachable.trans (Paper.Checks.LibCopy.Reachable.trans hr1 hr2) hr3
  refine hsep R ?_ ⟨⟨x, List.mem_toFinset.2 (List.mem_append_right _ hxM₁), hRs⟩,
    ⟨x', List.mem_toFinset.2 hx'M₂, hRe⟩⟩
  rw [isPath_deleteVerts_iff]
  exact ⟨hR, by simp⟩

omit [DecidableEq V] in
/-- For every path `P` of a `2`-horizontal web, `h₁ P` splits at its last vertex that lies on some
`v₂ Q`, `Q ∈ 𝓥` (step 1 of the module docstring). -/
theorem web_last_H {𝓗 𝓥 : Finset (List V)} {h₁ h₂ v₁ v₂ : List V → List V}
    (hc : ∀ P ∈ 𝓗, ∀ Q ∈ 𝓥,
      ((∀ x ∈ v₁ Q, x ∈ P → x ∈ h₁ P ∨ x ∈ h₂ P) ∧ (∃ x ∈ v₁ Q, x ∈ h₂ P)) ∧
      ((∀ x ∈ v₂ Q, x ∈ P → x ∈ h₁ P) ∧ (∃ x ∈ v₂ Q, x ∈ h₁ P)))
    (hVne : 𝓥.Nonempty) {P : List V} (hP : P ∈ 𝓗) :
    ∃ A' x' B', h₁ P = A' ++ x' :: B' ∧ (∃ Q ∈ 𝓥, x' ∈ v₂ Q) ∧
      ∀ y ∈ B', ¬ ∃ Q ∈ 𝓥, y ∈ v₂ Q := by
  obtain ⟨Q, hQ⟩ := hVne
  obtain ⟨x, hx2, hx1⟩ := (hc P hP Q hQ).2.2
  exact exists_last_split (fun y => ∃ Q ∈ 𝓥, y ∈ v₂ Q) (h₁ P) ⟨x, hx1, Q, hQ, hx2⟩

omit [DecidableEq V] in
/-- For every path `Q` of `𝓥` in a `2`-horizontal web with `𝓗` non-empty, `v₂ Q` splits at its last
vertex that lies on a path of `𝓗` (the vertex `z` of step 2 of the module docstring). -/
theorem web_last_V {𝓗 𝓥 : Finset (List V)} {h₁ h₂ v₁ v₂ : List V → List V}
    (hc : ∀ P ∈ 𝓗, ∀ Q ∈ 𝓥,
      ((∀ x ∈ v₁ Q, x ∈ P → x ∈ h₁ P ∨ x ∈ h₂ P) ∧ (∃ x ∈ v₁ Q, x ∈ h₂ P)) ∧
      ((∀ x ∈ v₂ Q, x ∈ P → x ∈ h₁ P) ∧ (∃ x ∈ v₂ Q, x ∈ h₁ P)))
    (hHd : ∀ P ∈ 𝓗, IsDecompHKMM26b P (h₁ P) (h₂ P))
    (hHne : 𝓗.Nonempty) {Q : List V} (hQ : Q ∈ 𝓥) :
    ∃ A z B, v₂ Q = A ++ z :: B ∧ (∃ P ∈ 𝓗, z ∈ P) ∧ ∀ y ∈ B, ¬ ∃ P ∈ 𝓗, y ∈ P := by
  obtain ⟨P, hP⟩ := hHne
  obtain ⟨x, hx2, hx1⟩ := (hc P hP Q hQ).2.2
  exact exists_last_split (fun y => ∃ P ∈ 𝓗, y ∈ P) (v₂ Q)
    ⟨x, hx2, P, hP, (IsDecompHKMM26b.prefix (hHd P hP)).subset hx1⟩

end IntroAux

open IntroAux

/-- **Lemma.** No `2`-horizontal web
`(𝓗, 𝓥)` of [HKMM26b] (`IsTwoHorizontalWebHKMM26b`) with `|𝓗| ≥ 2` and `|𝓥| ≥ 3` has `𝓗` weakly
`1`-minimal with respect to `𝓥` (`IsWeaklyMinimalHKMM26b 𝓗 (linkGraph 𝓥) 1`). Proof: see the module
docstring. -/
theorem no_weakly_one_minimal_web (D : Digraph V) (𝓗 𝓥 : Finset (List V))
    (hweb : IsTwoHorizontalWebHKMM26b D 𝓗 𝓥) (hH : 2 ≤ 𝓗.card) (hV : 3 ≤ 𝓥.card) :
    ¬ IsWeaklyMinimalHKMM26b 𝓗 (linkGraph 𝓥) 1 := by
  intro hmin
  obtain ⟨⟨hHl, hVl, -⟩, h₁, h₂, v₁, v₂, hHd, hVd, hc⟩ := hweb
  have hVne : 𝓥.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨Pa, hPa, Pb, hPb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < 𝓗.card)
  obtain ⟨A'a, x'a, B'a, hsa, ⟨Qka, hQka, hxa⟩, hBa⟩ := web_last_H hc hVne hPa
  obtain ⟨A'b, x'b, B'b, hsb, ⟨Qkb, hQkb, hxb⟩, hBb⟩ := web_last_H hc hVne hPb
  obtain ⟨Qj, hQj, hQjn⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {Qka, Qkb}) (t := 𝓥)
    (lt_of_le_of_lt Finset.card_le_two (by omega))
  have hja : Qj ≠ Qka := fun h => hQjn (by simp [h])
  have hjb : Qj ≠ Qkb := fun h => hQjn (by simp [h])
  obtain ⟨A, z, B, hzs, ⟨Pc, hPc, hz⟩, hB⟩ := web_last_V hc hHd ⟨Pa, hPa⟩ hQj
  have e1 := web_core hHl hVl hHd hVd hc hmin hPa hsa hBa hQka hxa hQj hja hzs hB hPc hz
  have e2 := web_core hHl hVl hHd hVd hc hmin hPb hsb hBb hQkb hxb hQj hjb hzs hB hPc hz
  exact hab (e1.symm.trans e2)

/-- The other case of the Lemma (`no_weakly_one_minimal_web`): no
`2`-horizontal web `(𝓗, 𝓥)` with `|𝓗| ≥ 3` and `|𝓥| ≥ 2` has `𝓗` weakly `1`-minimal with respect to
`𝓥`. For `|𝓥| ≥ 3` this is `no_weakly_one_minimal_web`; otherwise step 2 of the module docstring gives
an injective map from `𝓗` to `𝓥`. -/
theorem no_weakly_one_minimal_web' (D : Digraph V) (𝓗 𝓥 : Finset (List V))
    (hweb : IsTwoHorizontalWebHKMM26b D 𝓗 𝓥) (hH : 3 ≤ 𝓗.card) (hV : 2 ≤ 𝓥.card) :
    ¬ IsWeaklyMinimalHKMM26b 𝓗 (linkGraph 𝓥) 1 := by
  intro hmin
  by_cases hV3 : 3 ≤ 𝓥.card
  · exact no_weakly_one_minimal_web D 𝓗 𝓥 hweb (by omega) hV3 hmin
  obtain ⟨⟨hHl, hVl, -⟩, h₁, h₂, v₁, v₂, hHd, hVd, hc⟩ := hweb
  have hVne : 𝓥.Nonempty := Finset.card_pos.1 (by omega)
  have hJ : ∀ P ∈ 𝓗, ∃ Qj ∈ 𝓥, ∀ Pc ∈ 𝓗, ∀ A z B, v₂ Qj = A ++ z :: B → z ∈ Pc →
      (∀ y ∈ B, ¬ ∃ P ∈ 𝓗, y ∈ P) → Pc = P := by
    intro P hP
    obtain ⟨A', x', B', hs, ⟨Qk, hQk, hx⟩, hB'⟩ := web_last_H hc hVne hP
    obtain ⟨Qj, hQj, hjk⟩ := Finset.exists_mem_ne (by omega : 1 < 𝓥.card) Qk
    exact ⟨Qj, hQj, fun Pc hPc A z B hzs hz hB =>
      web_core hHl hVl hHd hVd hc hmin hP hs hB' hQk hx hQj hjk hzs hB hPc hz⟩
  choose! j hj hjeq using hJ
  have hinj : Set.InjOn j 𝓗 := by
    intro P hP P' hP' hPP'
    obtain ⟨A, z, B, hzs, ⟨Pc, hPc, hz⟩, hB⟩ :=
      web_last_V hc hHd ⟨P, hP⟩ (hj P hP)
    have e1 := hjeq P hP Pc hPc A z B hzs hz hB
    have e2 := hjeq P' hP' Pc hPc A z B (hPP' ▸ hzs) hz hB
    exact e1.symm.trans e2
  have := Finset.card_le_card_of_injOn j (fun P hP => hj P hP) hinj
  omega

end Web

/-! ### The bidirected complete digraph has large directed treewidth -/

section Complete

namespace IntroAux

/-- The bidirected complete digraph on the vertices `0, …, n-1`: every ordered pair of distinct
vertices is an arc. -/
def completeDigraph (n : ℕ) : Digraph ℕ where
  verts := Finset.range n
  arcs := ((Finset.range n) ×ˢ (Finset.range n)).filter (fun e => e.1 ≠ e.2)
  arcs_sub := by
    intro e he
    rw [Finset.mem_filter, Finset.mem_product] at he
    exact he.1
  loopless := fun e he => (Finset.mem_filter.1 he).2

theorem mem_completeDigraph_arcs {n a b : ℕ} :
    (a, b) ∈ (completeDigraph n).arcs ↔ a < n ∧ b < n ∧ a ≠ b := by
  simp [completeDigraph, and_assoc]

/-- In a digraph `Y`, a vertex `y ≠ t` reachable from `t` is reachable from an out-neighbour of `t`. -/
theorem exists_child_of_reachable {Y : Digraph ℕ} {t y : ℕ} (h : Reachable Y t y) (hne : y ≠ t) :
    ∃ c, (t, c) ∈ Y.arcs ∧ Reachable Y c y := by
  obtain ⟨Q, hQ, hs, he⟩ := h
  rw [StartsAt.eq_cons hs] at hQ he
  cases hrest : Q.tail with
  | nil => rw [hrest] at he; exact absurd (endsAt_singleton.1 he).symm hne
  | cons c rest =>
    rw [hrest] at hQ he
    have hW := hQ.1
    rw [isWalk_cons_cons] at hW
    exact ⟨c, hW.1, Paper.Checks.LibCopy.IsWalk.reachable hW.2 (by simp) ((endsAt_cons_of_ne_nil (by simp)).1 he)⟩

/-- A walk of `Y` none of whose arcs joins `t` and `c` (in either direction) gives a walk of the
underlying graph of `Y` minus the edge `tc`. -/
theorem reachable_underlying_of_walk {Y : Digraph ℕ} {t c : ℕ} (ht : t ∈ Y.verts)
    (hc : c ∈ Y.verts) :
    ∀ (W : List ℕ) (a b : ℕ) (ha : a ∈ Y.verts) (hb : b ∈ Y.verts), IsWalk Y W → StartsAt W a →
      EndsAt W b → (∀ e ∈ listArcs W, e ≠ (t, c) ∧ e ≠ (c, t)) →
      ((underlyingGraph Y).deleteEdges {s(⟨t, ht⟩, ⟨c, hc⟩)}).Reachable ⟨a, ha⟩ ⟨b, hb⟩
  | [], _, _, _, _, h, _, _, _ => absurd rfl h.1
  | [w], a, b, ha, hb, _, hs, he, _ => by
    have h1 : w = a := startsAt_cons.1 hs
    have h2 : w = b := endsAt_singleton.1 he
    subst h1; subst h2; rfl
  | w :: w' :: W, a, b, ha, hb, hW, hs, he, harcs => by
    have h1 : w = a := startsAt_cons.1 hs
    subst h1
    rw [isWalk_cons_cons] at hW
    have hw' : w' ∈ Y.verts := IsWalk.mem_verts hW.2 (by simp)
    have ih := reachable_underlying_of_walk ht hc (w' :: W) w' b hw' hb hW.2 (by simp)
      ((endsAt_cons_cons).1 he) (fun e he' => harcs e (by rw [listArcs_cons_cons]; simp [he']))
    refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih
    rw [SimpleGraph.deleteEdges_adj]
    have hne := harcs (w, w') (by rw [listArcs_cons_cons]; simp)
    refine ⟨?_, ?_⟩
    · rw [underlyingGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => Y.loopless _ hW.1 (congrArg Subtype.val h), Or.inl hW.1⟩
    · rw [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · simp only [Subtype.mk.injEq] at h1 h2
        exact hne.1 (by rw [h1, h2])
      · simp only [Subtype.mk.injEq] at h1 h2
        exact hne.2 (by rw [h1, h2])

/-- In an arborescence, the tail of an arc is not reachable from its head. -/
theorem not_reachable_of_arc {Y : Digraph ℕ} {r t c : ℕ} (hY : IsArborescence Y r)
    (htc : (t, c) ∈ Y.arcs) : ¬ Reachable Y c t := by
  rintro ⟨Q, hQ, hs, he⟩
  have ht : t ∈ Y.verts := (Y.arcs_sub _ htc).1
  have hc : c ∈ Y.verts := (Y.arcs_sub _ htc).2
  have hadj : (underlyingGraph Y).Adj ⟨t, ht⟩ ⟨c, hc⟩ := by
    rw [underlyingGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun h => Y.loopless _ htc (congrArg Subtype.val h), Or.inl htc⟩
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hY.2.1.isAcyclic hadj
  rw [SimpleGraph.isBridge_iff] at hbr
  apply hbr
  refine SimpleGraph.Reachable.symm (reachable_underlying_of_walk ht hc Q c t hc ht hQ.1 hs he ?_)
  intro e he'
  refine ⟨?_, ?_⟩
  · rintro rfl
    -- `(t, c)` would be traversed by a path that starts at `c`
    rw [StartsAt.eq_cons hs, mem_listArcs] at he'
    rcases List.infix_cons_iff.1 he' with hp | hi
    · obtain ⟨u, hu⟩ := hp
      simp only [List.cons_append, List.cons.injEq] at hu
      exact Y.loopless _ htc hu.1
    · have hnd := hQ.2
      rw [StartsAt.eq_cons hs, List.nodup_cons] at hnd
      exact hnd.1 (hi.subset (by simp))
  · rintro rfl
    exact hY.1 _ htc (IsPath.mem_arcs hQ he')

/-- Every directed tree-decomposition (in the sense of [HKMM26b, Definition 2.10]) of the
bidirected complete digraph on `n` vertices has width at least `n - 1`. -/
theorem completeDigraph_width_ge (n : ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ)
    (Ω : ℕ → Finset ℕ) (h : IsDirTreeDecompHKMM26b (completeDigraph n) Y Θ Ω) :
    (n : ℤ) - 1 ≤ decompWidth Y Θ Ω := by
  obtain ⟨⟨r, harb⟩, -, -, -, hcov, hguard⟩ := h
  -- it suffices to find a node `t` with `V(D) ⊆ Γ(t)`
  suffices hs : ∃ t ∈ Y.verts, ∀ x ∈ (completeDigraph n).verts,
      x ∈ Ω t ∪ (Y.arcs.filter (fun e => e.1 = t ∨ e.2 = t)).biUnion Θ by
    obtain ⟨t, ht, hsub⟩ := hs
    have h1 : n ≤ (Ω t ∪ (Y.arcs.filter (fun e => e.1 = t ∨ e.2 = t)).biUnion Θ).card := by
      have := Finset.card_le_card (show (completeDigraph n).verts ⊆ _ from hsub)
      simpa [completeDigraph] using this
    have h2 := Finset.le_sup (f := fun y =>
      (Ω y ∪ (Y.arcs.filter (fun e => e.1 = y ∨ e.2 = y)).biUnion Θ).card) ht
    unfold decompWidth
    have h3 : (n : ℤ) ≤ ((Y.verts.sup (fun y =>
        (Ω y ∪ (Y.arcs.filter (fun e => e.1 = y ∨ e.2 = y)).biUnion Θ).card) : ℕ) : ℤ) := by
      exact_mod_cast h1.trans h2
    omega
  have hmemΓ : ∀ t x e, e ∈ Y.arcs → (e.1 = t ∨ e.2 = t) → x ∈ Θ e →
      x ∈ Ω t ∪ (Y.arcs.filter (fun e => e.1 = t ∨ e.2 = t)).biUnion Θ := by
    intro t x e he hinc hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨he, hinc⟩, hx⟩)
  -- for every arc `e`, `A_e ⊆ Θ_e` or `B_e ⊆ Θ_e` (a closed walk `a b a`)
  have hF1 : ∀ e ∈ Y.arcs, ¬ (∀ a ∈ (completeDigraph n).verts,
      a ∈ (subtreeBelow Y e).biUnion Ω → a ∈ Θ e) →
      ∀ b ∈ (completeDigraph n).verts, b ∉ (subtreeBelow Y e).biUnion Ω → b ∈ Θ e := by
    intro e he hdown b hb hbA
    by_contra hbΘ
    push Not at hdown
    obtain ⟨a, ha, haA, haΘ⟩ := hdown
    have hab : a ≠ b := by rintro rfl; exact hbA haA
    have hW : IsWalk ((completeDigraph n).deleteVerts (Θ e)) [a, b, a] := by
      rw [isWalk_deleteVerts_iff]
      have ha' : a < n := by simpa [completeDigraph] using ha
      have hb' : b < n := by simpa [completeDigraph] using hb
      refine ⟨?_, ?_⟩
      · rw [isWalk_cons_cons, isWalk_pair, mem_completeDigraph_arcs, mem_completeDigraph_arcs]
        exact ⟨⟨ha', hb', hab⟩, hb', ha', hab.symm⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
    exact hbA (hguard e he [a, b, a] hW rfl ⟨a, by simp, haA⟩ b (by simp) hb)
  classical
  have hsubmem : ∀ e y, y ∈ subtreeBelow Y e ↔ y ∈ Y.verts ∧ Reachable Y e.2 y := by
    intro e y; unfold subtreeBelow; exact Finset.mem_filter
  by_cases hDn : (Y.arcs.filter (fun e => ¬ ∀ a ∈ (completeDigraph n).verts,
      a ∈ (subtreeBelow Y e).biUnion Ω → a ∈ Θ e)).Nonempty
  · -- a lowest arc `e = (s, t)` with `A_e ⊄ Θ_e`: then `V(D) ⊆ Γ(t)`
    obtain ⟨e, heDn, hmin⟩ := Finset.exists_min_image _ (fun e => (subtreeBelow Y e).card) hDn
    obtain ⟨he, hedown⟩ := Finset.mem_filter.1 heDn
    refine ⟨e.2, (Y.arcs_sub e he).2, fun x hx => ?_⟩
    by_cases hxA : x ∈ (subtreeBelow Y e).biUnion Ω
    · obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.1 hxA
      obtain ⟨hyY, hyr⟩ := (hsubmem e y).1 hy
      by_cases hyt : y = e.2
      · subst hyt; exact Finset.mem_union_left _ hxy
      obtain ⟨c, htc, hcy⟩ := exists_child_of_reachable hyr hyt
      have hxA' : x ∈ (subtreeBelow Y (e.2, c)).biUnion Ω :=
        Finset.mem_biUnion.2 ⟨y, (hsubmem _ y).2 ⟨hyY, hcy⟩, hxy⟩
      by_cases hdown' : ∀ a ∈ (completeDigraph n).verts,
          a ∈ (subtreeBelow Y (e.2, c)).biUnion Ω → a ∈ Θ (e.2, c)
      · exact hmemΓ _ x (e.2, c) htc (Or.inl rfl) (hdown' x hx hxA')
      · have hle := hmin (e.2, c) (Finset.mem_filter.2 ⟨htc, hdown'⟩)
        have hss : subtreeBelow Y (e.2, c) ⊂ subtreeBelow Y e := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, fun heq => ?_⟩
          · obtain ⟨hzY, hzr⟩ := (hsubmem _ z).1 hz
            exact (hsubmem e z).2 ⟨hzY, Paper.Checks.LibCopy.Reachable.arc_trans htc hzr⟩
          · have hte : e.2 ∈ subtreeBelow Y e :=
              (hsubmem e e.2).2 ⟨(Y.arcs_sub e he).2, Paper.Checks.LibCopy.Reachable.refl (Y.arcs_sub e he).2⟩
            rw [← heq] at hte
            exact not_reachable_of_arc harb htc ((hsubmem _ _).1 hte).2
        exact absurd (Finset.card_lt_card hss) (not_lt.2 hle)
    · exact hmemΓ _ x e he (Or.inr rfl) (hF1 e he hedown x hx hxA)
  · -- no such arc: `V(D) ⊆ Γ(r)` for the root `r`
    refine ⟨r, harb.2.2.1, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hcov x hx
    by_cases hyr : y = r
    · subst hyr; exact Finset.mem_union_left _ hxy
    obtain ⟨c, hrc, hcy⟩ := exists_child_of_reachable (harb.2.2.2 y hy) hyr
    have hnd : ∀ a ∈ (completeDigraph n).verts,
        a ∈ (subtreeBelow Y (r, c)).biUnion Ω → a ∈ Θ (r, c) := by
      by_contra hcon
      exact hDn ⟨(r, c), Finset.mem_filter.2 ⟨hrc, hcon⟩⟩
    exact hmemΓ _ x (r, c) hrc (Or.inl rfl)
      (hnd x hx (Finset.mem_biUnion.2 ⟨y, (hsubmem _ y).2 ⟨hy, hcy⟩, hxy⟩))

/-- The arborescence with the single vertex `0`. -/
def pointTree : Digraph ℕ := ⟨{0}, ∅, by simp, by simp⟩

theorem pointTree_isArborescence : IsArborescence pointTree 0 := by
  have hbot : underlyingGraph pointTree = ⊥ := by
    ext a b
    rw [underlyingGraph, SimpleGraph.fromRel_adj, SimpleGraph.bot_adj, iff_false]
    simp [pointTree]
  refine ⟨by simp [pointTree], ?_, by simp [pointTree], ?_⟩
  · rw [hbot]
    have hne : Nonempty (pointTree.verts) := ⟨⟨0, by simp [pointTree]⟩⟩
    refine ⟨(SimpleGraph.connected_iff _).2 ⟨fun a b => ?_, hne⟩, SimpleGraph.isAcyclic_bot⟩
    have ha := a.2; have hb := b.2
    simp only [pointTree, Finset.mem_singleton] at ha hb
    have : a = b := Subtype.ext (ha.trans hb.symm)
    subst this; rfl
  · intro y hy
    simp only [pointTree, Finset.mem_singleton] at hy
    subst hy
    exact Paper.Checks.LibCopy.Reachable.refl (by simp [pointTree])

/-- Every digraph has the directed tree-decomposition with one node whose bag is `V(D)`. -/
theorem isDirTreeDecompHKMM26b_point {V : Type} [DecidableEq V] (D : Digraph V) :
    IsDirTreeDecompHKMM26b D pointTree (fun _ => ∅) (fun _ => D.verts) := by
  refine ⟨⟨0, pointTree_isArborescence⟩, by simp [pointTree], fun _ _ => subset_rfl, ?_, ?_, ?_⟩
  · intro y hy y' hy' hne
    simp only [pointTree, Finset.mem_singleton] at hy hy'
    exact absurd (hy.trans hy'.symm) hne
  · intro v hv; exact ⟨0, by simp [pointTree], hv⟩
  · intro e he; simp [pointTree] at he

end IntroAux

open IntroAux

/-- The bidirected complete digraph on `n` vertices has directed treewidth at least `n - 1` in the
sense of [HKMM26b, Definition 2.10] (`dtwHKMM26b`). -/
theorem dtwHKMM26b_completeDigraph_ge (n : ℕ) :
    (n : ℤ) - 1 ≤ dtwHKMM26b (completeDigraph n) := by
  unfold dtwHKMM26b
  refine le_csInf ⟨_, pointTree, fun _ => ∅, fun _ => (completeDigraph n).verts,
    isDirTreeDecompHKMM26b_point _, rfl⟩ ?_
  rintro k ⟨Y, Θ, Ω, h, rfl⟩
  exact completeDigraph_width_ge n Y Θ Ω h

end Complete

/-! ### A weakly `1`-minimal `2`-horizontal web with `|𝓗| = |𝓥| = 2`

Non-vacuity of `IsTwoHorizontalWebHKMM26b` and `IsWeaklyMinimalHKMM26b` with two paths on each
side, and sharpness of `no_weakly_one_minimal_web` and `no_weakly_one_minimal_web'`: the web below
is `2`-horizontal and its `𝓗` is weakly `1`-minimal with respect to `𝓥`. -/

section Example

namespace IntroAux

/-- A walk that starts in a set `S` closed under the arcs of `G` stays in `S`. -/
theorem mem_of_isWalk_closed {V : Type} [DecidableEq V] {G : Digraph V} {S : Finset V}
    (hS : ∀ e ∈ G.arcs, e.1 ∈ S → e.2 ∈ S) :
    ∀ (W : List V) (x : V), IsWalk G W → StartsAt W x → x ∈ S → ∀ y ∈ W, y ∈ S
  | [], _, h, _, _ => absurd rfl h.1
  | [w], x, _, hs, hx => by
    have : w = x := startsAt_cons.1 hs
    subst this; simpa using hx
  | w :: w' :: W, x, hW, hs, hx => by
    have : w = x := startsAt_cons.1 hs
    subst this
    rw [isWalk_cons_cons] at hW
    have hw' : w' ∈ S := hS _ hW.1 hx
    have ih := mem_of_isWalk_closed hS (w' :: W) w' hW.2 (by simp) hw'
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact ih y hy

/-- If `S ⊇ X` is closed under the arcs of `G` and disjoint from `Y`, the empty set is an
`X`-`Y`-separator of `G`. -/
theorem isSeparator_empty_of_closed {V : Type} [DecidableEq V] {G : Digraph V} {X Y S : Finset V}
    (hX : X ⊆ S) (hS : ∀ e ∈ G.arcs, e.1 ∈ S → e.2 ∈ S) (hY : Disjoint S Y) :
    IsSeparator G X Y ∅ := by
  rintro Q hQ ⟨⟨x, hx, hxs⟩, ⟨y, hy, hye⟩⟩
  rw [isPath_deleteVerts_iff] at hQ
  have := mem_of_isWalk_closed hS Q x hQ.1.1 hxs (hX hx) y (EndsAt.mem hye)
  exact Finset.disjoint_left.1 hY this hy

/-- The ways to split a list of three entries into two parts. -/
theorem split3 {V : Type} {a b c : V} {L₁ L₂ : List V} (h : [a, b, c] = L₁ ++ L₂) :
    (L₁ = [] ∧ L₂ = [a, b, c]) ∨ (L₁ = [a] ∧ L₂ = [b, c]) ∨ (L₁ = [a, b] ∧ L₂ = [c]) ∨
      (L₁ = [a, b, c] ∧ L₂ = []) := by
  rcases L₁ with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, L⟩⟩⟩⟩ <;> simp_all

/-- The paths of `𝓗` of the example web: `H_0 = (a_0, b, a_1)` and `H_1 = (d_0, c, d_1)`, with
`a_0 = 0`, `b = 1`, `a_1 = 2`, `d_0 = 3`, `c = 4`, `d_1 = 5`. -/
def webExampleH : Finset (List ℕ) := {[0, 1, 2], [3, 4, 5]}
/-- The paths of `𝓥` of the example web: `V_0 = (a_1, c, a_0)` and `V_1 = (d_1, b, d_0)`. -/
def webExampleV : Finset (List ℕ) := {[2, 4, 0], [5, 1, 3]}
/-- The digraph of the example web: the union of its paths. -/
def webExampleD : Digraph ℕ := linkGraph (webExampleH ∪ webExampleV)

/-- The example web is a `2`-horizontal web, with the decompositions `(a_0, b) · (b, a_1)`,
`(d_0, c) · (c, d_1)`, `(a_1, c) · (c, a_0)` and `(d_1, b) · (b, d_0)`. -/
theorem webExample_isTwoHorizontal :
    IsTwoHorizontalWebHKMM26b webExampleD webExampleH webExampleV := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by decide⟩,
    fun P => if P = [0, 1, 2] then [0, 1] else [3, 4],
    fun P => if P = [0, 1, 2] then [1, 2] else [4, 5],
    fun Q => if Q = [2, 4, 0] then [2, 4] else [5, 1],
    fun Q => if Q = [2, 4, 0] then [4, 0] else [1, 3], ?_, ?_, ?_⟩
  · unfold IsPath IsWalk; decide
  · unfold Set.Pairwise; simp [webExampleH]
  · unfold IsPath IsWalk; decide
  · unfold Set.Pairwise; simp [webExampleV]
  · unfold IsDecompHKMM26b; decide
  · unfold IsDecompHKMM26b; decide
  · intro P hP Q hQ
    simp only [webExampleH, webExampleV, Finset.mem_insert, Finset.mem_singleton] at hP hQ
    rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl <;> decide

/-- In the example web, `𝓗` is weakly `1`-minimal with respect to `𝓥`. -/
theorem webExample_isWeaklyMinimal :
    IsWeaklyMinimalHKMM26b webExampleH (linkGraph webExampleV) 1 := by
  intro P hP L₁ L₂ hPL u v hu hv _
  refine ⟨∅, by simp, by simp, ?_⟩
  simp only [webExampleH, Finset.mem_insert, Finset.mem_singleton] at hP
  rcases hP with rfl | rfl
  · rcases split3 hPL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp at hu
    · simp at hu hv; subst hu; subst hv
      exact isSeparator_empty_of_closed (S := {0}) (by decide) (by decide) (by decide)
    · simp at hu hv; subst hu; subst hv
      exact isSeparator_empty_of_closed (S := {0, 1, 3, 4, 5}) (by decide) (by decide) (by decide)
    · simp at hv
  · rcases split3 hPL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp at hu
    · simp at hu hv; subst hu; subst hv
      exact isSeparator_empty_of_closed (S := {3}) (by decide) (by decide) (by decide)
    · simp at hu hv; subst hu; subst hv
      exact isSeparator_empty_of_closed (S := {3, 4, 0, 1, 2}) (by decide) (by decide) (by decide)
    · simp at hv

end IntroAux

open IntroAux

/-- Summary: a `2`-horizontal web with `|𝓗| = |𝓥| = 2` in which `𝓗` is weakly `1`-minimal with
respect to `𝓥`. -/
theorem webExample : IsTwoHorizontalWebHKMM26b webExampleD webExampleH webExampleV ∧
    IsWeaklyMinimalHKMM26b webExampleH (linkGraph webExampleV) 1 ∧
    webExampleH.card = 2 ∧ webExampleV.card = 2 :=
  ⟨webExample_isTwoHorizontal, webExample_isWeaklyMinimal, by decide, by decide⟩

end Example

/-! ### Question 6.4 of [HKMM26b], without restriction on `c`, has the answer "no" -/

open IntroAux

/-- **Refutation of `HKMM26bQuestion64Yes`** (the affirmative answer to [HKMM26b, Question 6.4], as
the source states it, with no restriction on `c`; the remark of [HKMM26b, Section 6] asserts it under
a polynomial bound for the Directed Grid Theorem). The paper (lines 328-329) claims the answer only in
the case `c ≥ h` (`HKMM26bQuestion64YesRestricted`, the claim
`Paper.Statements.sec_intro.webs_questions.q64`), which this refutation does not concern: its case
has `c < h`, and it shows why a restriction is needed.
For `(h, v, c) = (2, 3, 1)` and any polynomial `w`, choose `n` with `n - 1 ≥ w(2, 3, 1)`: the
bidirected complete digraph on `n` vertices has `dtwHKMM26b ≥ n - 1`
(`dtwHKMM26b_completeDigraph_ge`), but no `2`-horizontal web with `|𝓗| ≥ 2`, `|𝓥| ≥ 3` has `𝓗`
weakly `1`-minimal with respect to `𝓥` (`no_weakly_one_minimal_web`). -/
theorem sec_intro_webs_q64_false : ¬ HKMM26bQuestion64Yes := by
  rintro ⟨pw, hpw⟩
  obtain ⟨n, hn⟩ := exists_nat_ge
    (MvPolynomial.eval ![((2 : ℕ) : ℝ), ((3 : ℕ) : ℝ), ((1 : ℕ) : ℝ)] pw + 1)
  have hd : MvPolynomial.eval ![((2 : ℕ) : ℝ), ((3 : ℕ) : ℝ), ((1 : ℕ) : ℝ)] pw ≤
      (dtwHKMM26b (completeDigraph n) : ℝ) := by
    have h1 : (((n : ℤ) - 1 : ℤ) : ℝ) ≤ (dtwHKMM26b (completeDigraph n) : ℝ) :=
      Int.cast_le.2 (dtwHKMM26b_completeDigraph_ge n)
    push_cast at h1
    linarith
  obtain ⟨𝓗, 𝓥, hweb, hmin, hh, hv⟩ := hpw 2 3 1 le_rfl ℕ (completeDigraph n) hd
  exact no_weakly_one_minimal_web _ _ _ hweb hh hv hmin

/-! ### Non-vacuity of the claims of the introduction

Auxiliary lemmas and small instances. -/

namespace IntroAux

/-- Every digraph is a butterfly minor of itself. -/
theorem isButterflyMinor_refl {V : Type} [DecidableEq V] (D : Digraph V) : IsButterflyMinor D D :=
  ⟨D, D, isSubgraph_refl D, ButterflyContracts.refl D, id, Set.bijOn_id _, fun _ _ _ _ => Iff.rfl⟩

/-- Weak minimality is monotone in its parameter. -/
theorem isWeaklyMinimalHKMM26b_mono {V : Type} [DecidableEq V] {𝓛 : Finset (List V)}
    {H : Digraph V} {c c' : ℕ} (h : IsWeaklyMinimalHKMM26b 𝓛 H c) (hc : c ≤ c') :
    IsWeaklyMinimalHKMM26b 𝓛 H c' := by
  intro P hP L₁ L₂ hPL u v hu hv he
  obtain ⟨X, hX, hXc, hsep⟩ := h P hP L₁ L₂ hPL u v hu hv he
  exact ⟨X, hX, by omega, hsep⟩

/-- The single arc `ab` is an `{a}`-`{b}`-linkage. -/
theorem isXYLinkage_pair {V : Type} [DecidableEq V] {D : Digraph V} {a b : V}
    (h : (a, b) ∈ D.arcs) : IsXYLinkage D {a} {b} {[a, b]} := by
  refine ⟨isLinkage_singleton (isPath_pair.2 h), ?_⟩
  intro Q hQ
  rw [Finset.mem_singleton] at hQ; subst hQ
  exact ⟨⟨a, by simp, rfl⟩, b, by simp, rfl⟩

/-- If `ab` is an arc, then `{a}` is well-linked to `{b}`. -/
theorem wellLinkedTo_singleton_of_arc {V : Type} [DecidableEq V] {D : Digraph V} {a b : V}
    (h : (a, b) ∈ D.arcs) : WellLinkedTo D {a} {b} := by
  intro X' hX' Y' hY' hc
  rcases Finset.subset_singleton_iff.1 hX' with rfl | rfl <;>
    rcases Finset.subset_singleton_iff.1 hY' with rfl | rfl
  · exact ⟨∅, isXYLinkage_empty, rfl⟩
  · simp at hc
  · simp at hc
  · exact ⟨{[a, b]}, IntroAux.isXYLinkage_pair h, by simp⟩

/-- The bidirected `2`-cycle on `{0, 1}`. -/
def twoCycleD : Digraph ℕ := ⟨{0, 1}, {(0, 1), (1, 0)}, by decide, by decide⟩

/-- One cluster `S_0 = (0 → 1)` (the digraph `arcD`) with `A(S_0) = {0}`, `B(S_0) = {1}`, and the
linkage `{(1, 0)}` (used as return linkage). -/
def oneClusterP : WLData ℕ := ⟨fun _ => arcD, fun _ => {0}, fun _ => {1}, fun _ => {[1, 0]}⟩

/-- A path of well-linked sets of width `1` and length `0` in the bidirected `2`-cycle. -/
theorem oneCluster_isWLPath : IsWLPath twoCycleD oneClusterP 1 0 0 := by
  refine ⟨le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _ _; dsimp only [oneClusterP]; exact ⟨by decide, by decide⟩
  · intro i j _ hi _ hj hij; omega
  · intro i _ _
    dsimp only [oneClusterP]
    exact ⟨by decide, by decide, by decide, rfl, rfl,
      IntroAux.wellLinkedTo_singleton_of_arc (by decide)⟩
  · intro i j _ hi; omega
  · intro i _ hi; omega

/-- The path of `oneCluster_isWLPath` is good. -/
theorem oneCluster_isGoodWLPath : IsGoodWLPath twoCycleD oneClusterP 1 0 0 :=
  ⟨IntroAux.oneCluster_isWLPath, IntroAux.wellLinkedTo_singleton_of_arc (by decide)⟩

/-- With the return linkage `{(1, 0)}`, a cycle of well-linked sets of width `1` and length `1`. -/
theorem oneCluster_isWLCycle : IsWLCycle twoCycleD oneClusterP 1 1 := by
  refine ⟨le_rfl, IntroAux.oneCluster_isWLPath, IntroAux.isXYLinkage_pair (by decide), rfl, ?_⟩
  intro R hR v hv _
  simp only [oneClusterP, Finset.mem_singleton] at hR; subst hR
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · left; rfl
  · right; rfl

/-- The same instance in the wording of the introduction (`IsIntroWLPath`). -/
theorem oneCluster_isIntroWLPath : IsIntroWLPath twoCycleD oneClusterP 1 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; dsimp only [oneClusterP]; exact ⟨by decide, by decide⟩
  · intro i j hi hj hij; omega
  · intro i hi; omega
  · intro i j hi; omega
  · intro i _
    dsimp only [oneClusterP]
    exact ⟨by decide, by decide, by decide, rfl, rfl,
      IntroAux.wellLinkedTo_singleton_of_arc (by decide)⟩
  · intro i hi; omega

theorem oneCluster_isIntroGoodWLPath : IsIntroGoodWLPath twoCycleD oneClusterP 1 0 :=
  ⟨IntroAux.oneCluster_isIntroWLPath, IntroAux.wellLinkedTo_singleton_of_arc (by decide)⟩

theorem oneCluster_isIntroWLCycle : IsIntroWLCycle twoCycleD oneClusterP 1 1 := by
  refine ⟨le_rfl, IntroAux.oneCluster_isIntroWLPath, IntroAux.isXYLinkage_pair (by decide), rfl, ?_⟩
  intro R hR v hv _
  simp only [oneClusterP, Finset.mem_singleton] at hR; subst hR
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · left; rfl
  · right; rfl

/-- The directed `4`-cycle `0 → 1 → 2 → 3 → 0`. -/
def fourCycleD : Digraph ℕ :=
  ⟨{0, 1, 2, 3}, {(0, 1), (1, 2), (2, 3), (3, 0)}, by decide, by decide⟩

/-- The digraph with the two vertices `2, 3` and the arc `2 → 3`. -/
def arc23D : Digraph ℕ := ⟨{2, 3}, {(2, 3)}, by decide, by decide⟩

/-- Two clusters `S_0 = (0 → 1)`, `S_1 = (2 → 3)`, with `A(S_i) = {2i}`, `B(S_i) = {2i+1}`, the
linkage `𝓟_0 = {(1, 2)}` and the return linkage `𝓟_1 = {(3, 0)}`. -/
def twoClusterP : WLData ℕ :=
  ⟨fun i => if i = 0 then arcD else arc23D, fun i => {2 * i}, fun i => {2 * i + 1},
    fun i => if i = 0 then {[1, 2]} else {[3, 0]}⟩

/-- A path of well-linked sets of width `1` and length `1` in the directed `4`-cycle. -/
theorem twoCluster_isWLPath : IsWLPath fourCycleD twoClusterP 1 0 1 := by
  refine ⟨le_rfl, zero_le_one, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _ hi
    interval_cases i <;> exact ⟨by decide, by decide⟩
  · intro i j _ hi _ hj hij
    interval_cases i <;> interval_cases j <;> first | omega | (unfold VDisjoint; decide)
  · intro i _ hi
    interval_cases i
    · exact ⟨by decide, by decide, by decide, rfl, rfl,
        IntroAux.wellLinkedTo_singleton_of_arc (by decide)⟩
    · exact ⟨by decide, by decide, by decide, rfl, rfl,
        IntroAux.wellLinkedTo_singleton_of_arc (by decide)⟩
  · intro i j _ hi _ hj hij; omega
  · intro i _ hi
    have : i = 0 := by omega
    subst this
    refine ⟨IntroAux.isXYLinkage_pair (by decide), rfl, ?_⟩
    intro Q hQ
    simp only [twoClusterP, ite_true, Finset.mem_singleton] at hQ; subst hQ
    refine ⟨by unfold InternallyDisjoint; decide, by unfold InternallyDisjoint; decide, ?_⟩
    intro h _ hh h0 h1; omega

theorem twoCluster_isGoodWLPath : IsGoodWLPath fourCycleD twoClusterP 1 0 1 :=
  ⟨IntroAux.twoCluster_isWLPath, IntroAux.wellLinkedTo_singleton_of_arc (by decide)⟩

/-- With the return linkage `{(3, 0)}`, a cycle of well-linked sets of width `1` and length `2`. -/
theorem twoCluster_isWLCycle : IsWLCycle fourCycleD twoClusterP 1 2 := by
  refine ⟨by norm_num, IntroAux.twoCluster_isWLPath, IntroAux.isXYLinkage_pair (by decide), rfl, ?_⟩
  intro R hR v hv _
  simp only [twoClusterP, Nat.add_one_sub_one, one_ne_zero, ite_false, Finset.mem_singleton] at hR
  subst hR
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · left; rfl
  · right; rfl

theorem twoCluster_isIntroWLPath : IsIntroWLPath fourCycleD twoClusterP 1 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> exact ⟨by decide, by decide⟩
  · intro i j hi hj hij
    interval_cases i <;> interval_cases j <;> first | omega | (unfold VDisjoint; decide)
  · intro i hi
    have : i = 0 := by omega
    subst this
    exact ⟨(IntroAux.isXYLinkage_pair (by decide)).1, rfl⟩
  · intro i j hi hj hij; omega
  · intro i hi
    interval_cases i
    · exact ⟨by decide, by decide, by decide, rfl, rfl,
        IntroAux.wellLinkedTo_singleton_of_arc (by decide)⟩
    · exact ⟨by decide, by decide, by decide, rfl, rfl,
        IntroAux.wellLinkedTo_singleton_of_arc (by decide)⟩
  · intro i hi
    have : i = 0 := by omega
    subst this
    intro Q hQ
    simp only [twoClusterP, ite_true, Finset.mem_singleton] at hQ; subst hQ
    refine ⟨⟨⟨1, by decide, rfl⟩, 2, by decide, rfl⟩, ?_⟩
    intro h _ v hv _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · left; rfl
    · right; rfl

theorem twoCluster_isIntroGoodWLPath : IsIntroGoodWLPath fourCycleD twoClusterP 1 1 :=
  ⟨IntroAux.twoCluster_isIntroWLPath, IntroAux.wellLinkedTo_singleton_of_arc (by decide)⟩

/-- A closed walk through every vertex makes a digraph with a vertex strongly connected. -/
theorem isStronglyConnected_of_closedWalk {V : Type} [DecidableEq V] {F : Digraph V} {W : List V}
    {v₀ : V} (hW : IsWalk F W) (hs : StartsAt W v₀) (he : EndsAt W v₀)
    (hall : ∀ v ∈ F.verts, v ∈ W) (hne : F.verts.Nonempty) : IsStronglyConnected F :=
  ⟨hne, fun u hu v hv => Paper.Checks.LibCopy.Reachable.trans (Paper.Checks.LibCopy.IsWalk.reachable_to_of_mem hW he (hall u hu))
    (Paper.Checks.LibCopy.IsWalk.reachable_of_mem hW hs (hall v hv))⟩

/-- The two cycles of `G_2`: `C_{i+1} = ((i+1,1), (i+1,2), (i+1,3), (i+1,4))` for `i = 0, 1`. -/
def gridRows (i : Fin 2) : Digraph (ℕ × ℕ) :=
  cycleGraph [((i : ℕ) + 1, 1), ((i : ℕ) + 1, 2), ((i : ℕ) + 1, 3), ((i : ℕ) + 1, 4)]

theorem gridRows_isStronglyConnected (i : Fin 2) : IsStronglyConnected (gridRows i) := by
  fin_cases i
  · refine IntroAux.isStronglyConnected_of_closedWalk
      (W := [(1, 1), (1, 2), (1, 3), (1, 4), (1, 1)]) (v₀ := (1, 1)) ?_ rfl rfl ?_
      ⟨(1, 1), by decide⟩
    · unfold IsWalk; decide
    · decide
  · refine IntroAux.isStronglyConnected_of_closedWalk
      (W := [(2, 1), (2, 2), (2, 3), (2, 4), (2, 1)]) (v₀ := (2, 1)) ?_ rfl rfl ?_
      ⟨(2, 1), by decide⟩
    · unfold IsWalk; decide
    · decide

theorem gridRows_injective : Function.Injective gridRows := by
  intro i j h
  have := congrArg Digraph.verts h
  fin_cases i <;> fin_cases j <;> first | rfl | (revert this; decide)

end IntroAux

/-! #### Witnesses -/

/-- `sec_intro.bramble_from_grid` (line 314): `k = 2` and `D = G_2` satisfy its hypotheses `k ≥ 2` and
"`G_k` is a butterfly minor of `D`". -/
theorem sec_intro_bramble_from_grid_hyps :
    ∃ (k : ℕ) (D : Digraph (ℕ × ℕ)), 2 ≤ k ∧ IsButterflyMinor (cylGrid k) D :=
  ⟨2, cylGrid 2, le_rfl, IntroAux.isButterflyMinor_refl _⟩

/-- `sec_intro.bramble_from_grid`, for every `k`: `G_k` is a butterfly minor of itself. -/
theorem sec_intro_bramble_from_grid_hyps_all (k : ℕ) :
    ∃ D : Digraph (ℕ × ℕ), IsButterflyMinor (cylGrid k) D :=
  ⟨cylGrid k, IntroAux.isButterflyMinor_refl _⟩

/-- `Paper.Cited.CLNS26_sec_1_grid_bramble`: same hypotheses as `sec_intro.bramble_from_grid`. -/
theorem CLNS26_sec_1_grid_bramble_hyps :
    ∃ (k : ℕ) (D : Digraph (ℕ × ℕ)), 2 ≤ k ∧ IsButterflyMinor (cylGrid k) D :=
  sec_intro_bramble_from_grid_hyps

/-- `thm_grid_main` (lines 320-323): the growth condition on `f` is satisfiable (by `f = 0`), and
whatever the function `f`, for every `k` the hypothesis `dtw(D) ≥ f(k)` holds for the bidirected
complete digraph on `f(k) + 1` vertices (`dtw = f(k)`). -/
theorem thm_grid_main_hyps :
    (∃ f : ℕ → ℕ, ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → f k ≤ C * k ^ 20031568) ∧
    ∀ (f : ℕ → ℕ) (k : ℕ), ∃ n : ℕ, (f k : ℤ) ≤ dtw (completeD n) :=
  ⟨⟨fun _ => 0, 0, fun _ _ => Nat.zero_le _⟩, fun f k => ⟨f k + 1, le_dtw_completeD (f k)⟩⟩

/-- `sec_intro.poly_dgt` (`HasPolynomialDGT`, line 317): whatever the polynomial `p` and the integer
`k`, the hypothesis `dtw(D) ≥ p(k)` holds for a bidirected complete digraph. -/
theorem sec_intro_poly_dgt_hyps :
    ∀ (p : Polynomial ℝ) (k : ℕ), ∃ n : ℕ, p.eval (k : ℝ) ≤ (dtw (completeD n) : ℝ) := by
  intro p k
  obtain ⟨m, hm⟩ := exists_nat_ge (p.eval (k : ℝ))
  refine ⟨m + 1, ?_⟩
  rw [dtw_completeD]; push_cast; linarith

/-- `sec_intro.webs_questions.q62` (`HKMM26bQuestion62Yes`, line 328), in the literal form: for all
`w, ℓ, c ≥ 1` and all polynomials `h, v` with `h(w, ℓ, c) ≤ 2` and `v(w, ℓ, c) ≤ 2` (here the zero
polynomials), the web `webExample` (`|𝓗| = |𝓥| = 2`, weakly `1`-minimal, hence weakly `c`-minimal)
satisfies all hypotheses. This witness is partial: the claim is an existential statement over the
polynomials `h, v`, and the hypotheses cannot be satisfied for every choice of them. For `c = 1` no
weakly `1`-minimal `2`-horizontal web has `|𝓗| ≥ 2` and `|𝓥| ≥ 3` (`no_weakly_one_minimal_web`). For
every `c ≥ 1`, an argument on paper (not formalized) shows that no `2`-horizontal web with `𝓗` weakly
`c`-minimal with respect to `𝓥` has `|𝓥| ≥ 2c` and `|𝓗| ≥ 8c`. Then the polynomials
`h(w, ℓ, c) = 8c` and `v(w, ℓ, c) = 2c` make the hypotheses unsatisfiable, and the claim holds
vacuously. -/
theorem sec_intro_webs_questions_q62_hyps (w ℓ c : ℕ) (hw : 1 ≤ w) (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c) :
    ∃ (ph pv : MvPolynomial (Fin 3) ℝ) (D : Digraph ℕ) (𝓗 𝓥 : Finset (List ℕ)),
      1 ≤ w ∧ 1 ≤ ℓ ∧ 1 ≤ c ∧ IsTwoHorizontalWebHKMM26b D 𝓗 𝓥 ∧
      IsWeaklyMinimalHKMM26b 𝓗 (linkGraph 𝓥) c ∧
      MvPolynomial.eval ![(w : ℝ), (ℓ : ℝ), (c : ℝ)] ph ≤ (𝓗.card : ℝ) ∧
      MvPolynomial.eval ![(w : ℝ), (ℓ : ℝ), (c : ℝ)] pv ≤ (𝓥.card : ℝ) :=
  ⟨0, 0, webExampleD, webExampleH, webExampleV, hw, hℓ, hc, webExample_isTwoHorizontal,
    IntroAux.isWeaklyMinimalHKMM26b_mono webExample_isWeaklyMinimal hc,
    by simp, by simp⟩

/-- `sec_intro.webs_questions.q64` (`HKMM26bQuestion64YesRestricted`, lines 328-329): the range
`c ≥ h` contains a triple for every `h` (take `c = h`), and whatever the polynomial `w` and `h, v, c`,
the hypothesis `dtw(D) ≥ w(h, v, c)` (in the sense of [HKMM26b]) holds for a bidirected complete
digraph. -/
theorem sec_intro_webs_questions_q64_hyps :
    (∀ h : ℕ, ∃ c : ℕ, h ≤ c) ∧
    ∀ (pw : MvPolynomial (Fin 3) ℝ) (h v c : ℕ), ∃ n : ℕ,
      MvPolynomial.eval ![(h : ℝ), (v : ℝ), (c : ℝ)] pw ≤ (dtwHKMM26b (completeDigraph n) : ℝ) := by
  refine ⟨fun h => ⟨h, le_rfl⟩, ?_⟩
  intro pw h v c
  obtain ⟨n, hn⟩ := exists_nat_ge (MvPolynomial.eval ![(h : ℝ), (v : ℝ), (c : ℝ)] pw + 1)
  refine ⟨n, ?_⟩
  have h1 : (((n : ℤ) - 1 : ℤ) : ℝ) ≤ (dtwHKMM26b (completeDigraph n) : ℝ) :=
    Int.cast_le.2 (dtwHKMM26b_completeDigraph_ge n)
  push_cast at h1
  linarith

example (hq : Paper.Statements.sec_intro.webs_questions.q64) : True := by
  obtain ⟨pw, hpw⟩ := hq
  obtain ⟨c, hhc⟩ := sec_intro_webs_questions_q64_hyps.1 2
  obtain ⟨n, hn⟩ := sec_intro_webs_questions_q64_hyps.2 pw 2 3 c
  have _ := hpw 2 3 c hhc ℕ (completeDigraph n) hn
  trivial

/-- `sec_intro.webs_questions.q64_remark` (line 328). This witness is the identity: it assumes its
conclusion. The hypothesis of `q64_remark` is the closed proposition `HasPolynomialDGT` (the claim
`sec_intro.poly_dgt`, line 317, the main theorem in polynomial form), with no parameter to instantiate.
It holds by `Paper.Main.sec_intro.poly_dgt`, from the cited results alone; this file cannot use
`Paper.Main`, and no witness independent of the main theorem exists. The same holds for the cited remark
`Paper.Cited.HKMM26b_sec_6_remark`, which has the same hypothesis. The hypotheses inside the
conclusion are those of `sec_intro.webs_questions.q64` (`sec_intro_webs_questions_q64_hyps`). -/
theorem sec_intro_webs_questions_q64_remark_hyps (hpoly : Paper.Statements.sec_intro.poly_dgt) :
    ∃ p : Polynomial ℝ, ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V),
      p.eval (k : ℝ) ≤ (dtw D : ℝ) → IsButterflyMinor (cylGrid k) D :=
  hpoly

example (h : Paper.Statements.sec_intro.webs_questions.q64_remark)
    (hpoly : Paper.Statements.sec_intro.poly_dgt) : True := by
  obtain ⟨pw, hpw⟩ := h (sec_intro_webs_questions_q64_remark_hyps hpoly)
  obtain ⟨c, hhc⟩ := sec_intro_webs_questions_q64_hyps.1 2
  obtain ⟨n, hn⟩ := sec_intro_webs_questions_q64_hyps.2 pw 2 3 c
  have _ := hpw 2 3 c hhc ℕ (completeDigraph n) hn
  trivial

/-! #### The claims of line 330 (the web of [HKMM26b, Observation 6.1], Observation 2.6) -/

namespace IntroAux

/-- The first vertex of the `t`-th horizontal path of the web of [HKMM26b, Observation 6.1] is
`v_{2k,2t}` (for `k ≥ 1`). -/
theorem obs61Hor_head? {k : ℕ} (t : ℕ) (hk : 1 ≤ k) :
    (obs61Hor k t).head? = some (2 * k, 2 * t) := by
  unfold obs61Hor
  obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 1 := ⟨2 * k - 1, by omega⟩
  rw [hm, List.range'_succ]
  simp

/-- The horizontal paths of the web of [HKMM26b, Observation 6.1] are pairwise distinct. -/
theorem obs61Hor_injective {k : ℕ} (hk : 1 ≤ k) : Function.Injective (obs61Hor k) := by
  intro t t' h
  have h1 := obs61Hor_head? t hk
  rw [h, obs61Hor_head? t' hk] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  omega

/-- For `k = 1`: the web of [HKMM26b, Observation 6.1] in `G_2` has the horizontal path
`v_{2,2} v_{1,2}` and the vertical path `v_{1,2} v_{1,3} v_{2,3} v_{2,4} v_{2,1} v_{2,2}`, and both are
paths of `G_2`. -/
theorem obs61_one :
    obs61H 1 = {[(2, 2), (1, 2)]} ∧ obs61V 1 = {[(1, 2), (1, 3), (2, 3), (2, 4), (2, 1), (2, 2)]} ∧
      IsPath (cylGrid 2) (obs61Hor 1 1) ∧ IsPath (cylGrid 2) (obs61Ver 1 1) := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;> (unfold IsPath IsWalk; decide)

set_option maxRecDepth 10000 in
/-- For `k = 2`: the two horizontal and the two vertical paths of the web of [HKMM26b,
Observation 6.1] are paths of `G_4`. -/
theorem obs61_two :
    (∀ t ∈ Finset.Icc 1 2, IsPath (cylGrid 4) (obs61Hor 2 t)) ∧
      ∀ p ∈ Finset.Icc 1 2, IsPath (cylGrid 4) (obs61Ver 2 p) := by
  refine ⟨?_, ?_⟩ <;> (unfold IsPath IsWalk; decide)

end IntroAux

/-- `sec_intro.webs_questions.obs61` ([HKMM26b, Observation 6.1], cited at line 330): its range `k ≥ 1`
is inhabited. The web itself is evaluated for `k = 1, 2` in `IntroAux.obs61_one` and
`IntroAux.obs61_two`. -/
theorem sec_intro_webs_questions_obs61_hyps : ∃ k : ℕ, 1 ≤ k := ⟨1, le_rfl⟩

example (h : Paper.Statements.sec_intro.webs_questions.obs61) : True := by
  obtain ⟨k, hk⟩ := sec_intro_webs_questions_obs61_hyps
  have _ := h k hk
  trivial

/-- `sec_intro.webs_questions.grid_web_minimal` (line 330, first half): for every `k ≥ 1` and every
`h ≤ k` there is a set of `h` horizontal paths of the web of [HKMM26b, Observation 6.1] in `G_{2k}`
(those of the columns `2, 4, …, 2h`). -/
theorem sec_intro_webs_questions_grid_web_minimal_hyps (k h : ℕ) (hk : 1 ≤ k) (hh : h ≤ k) :
    ∃ 𝓗 : Finset (List (ℕ × ℕ)), 1 ≤ k ∧ 𝓗 ⊆ obs61H k ∧ 𝓗.card = h := by
  refine ⟨(Finset.Icc 1 h).image (obs61Hor k), hk,
    Finset.image_subset_image (Finset.Icc_subset_Icc le_rfl hh), ?_⟩
  rw [Finset.card_image_of_injective _ (IntroAux.obs61Hor_injective hk), Nat.card_Icc]
  omega

example (h : Paper.Statements.sec_intro.webs_questions.grid_web_minimal) : True := by
  obtain ⟨𝓗, hk, hsub, -⟩ := sec_intro_webs_questions_grid_web_minimal_hyps 3 2 (by norm_num)
    (by norm_num)
  have _ := h 3 hk 𝓗 hsub
  trivial

/-- `sec_intro.webs_questions.grid_web_weakly_minimal` (line 330, second half): same hypotheses as
`sec_intro.webs_questions.grid_web_minimal`. -/
theorem sec_intro_webs_questions_grid_web_weakly_minimal_hyps (k h : ℕ) (hk : 1 ≤ k) (hh : h ≤ k) :
    ∃ 𝓗 : Finset (List (ℕ × ℕ)), 1 ≤ k ∧ 𝓗 ⊆ obs61H k ∧ 𝓗.card = h :=
  sec_intro_webs_questions_grid_web_minimal_hyps k h hk hh

example (h : Paper.Statements.sec_intro.webs_questions.grid_web_weakly_minimal) : True := by
  obtain ⟨𝓗, hk, hsub, -⟩ := sec_intro_webs_questions_grid_web_weakly_minimal_hyps 3 2 (by norm_num)
    (by norm_num)
  have _ := h 3 hk 𝓗 hsub
  trivial

/-- `sec_intro.webs_questions.obs26` ([HKMM26b, Observation 2.6], cited at line 330): a subgraph `G`
of `D` and a `G`-minimal linkage `𝓡` of `D` with an arc outside `G`, so that the conclusion is not
vacuous (the instance of `lem_chain_of_cuts_hyps`: the row `(0, 1)` and `G` with the arc `(1, 2)`). -/
theorem sec_intro_webs_questions_obs26_hyps :
    ∃ (D H : Digraph ℕ) (𝓛 : Finset (List ℕ)), H.IsSubgraph D ∧ IsLinkage D 𝓛 ∧
      IsMinimalWrt H 𝓛 ∧ ∃ e ∈ (linkGraph 𝓛).arcs, e ∉ H.arcs :=
  lem_chain_of_cuts_step_1_hyps

example (h : Paper.Statements.sec_intro.webs_questions.obs26) : True := by
  obtain ⟨D, H, 𝓛, hH, hL, hm, -⟩ := sec_intro_webs_questions_obs26_hyps
  have _ := h ℕ D H 𝓛 hH hL hm
  trivial

/-- `sec_intro_stages.good_routable` (lines 383-384): a good path of well-linked sets (width `1`,
length `1`, in the directed `4`-cycle). -/
theorem sec_intro_stages_good_routable_hyps :
    ∃ (D : Digraph ℕ) (p : WLData ℕ) (w ℓ : ℕ), IsGoodWLPath D p w 0 ℓ :=
  ⟨_, _, 1, 1, IntroAux.twoCluster_isGoodWLPath⟩

/-- `sec_intro_stages.good_routable`, for every width `w ≥ 1` and length `ℓ`: the digraph `H(w, ℓ)`
with identity bijections has a good path of well-linked sets of width `w` and length `ℓ`. -/
theorem sec_intro_stages_good_routable_hyps_all (w ℓ : ℕ) (hw : 1 ≤ w) :
    ∃ (D : Digraph (ℕ × Bool × ℕ)) (p : WLData (ℕ × Bool × ℕ)), IsGoodWLPath D p w 0 ℓ :=
  ⟨_, _, isGoodWLPath_Hwl hw ℓ⟩

/-- `sec_intro_stages.formal_defs` (line 388): its only hypothesis is `w ≥ 1`. The instances
`IntroAux.twoCluster_*` and `IntroAux.oneCluster_*` show both sides of each of its equivalences
true on small digraphs; `IntroAux.introWLPath_width_zero` shows the hypothesis `w ≥ 1` is needed. -/
theorem sec_intro_stages_formal_defs_hyps :
    ∃ (D : Digraph ℕ) (p : WLData ℕ) (w ℓ : ℕ), 1 ≤ w ∧ IsIntroWLPath D p w ℓ ∧ IsWLPath D p w 0 ℓ :=
  ⟨_, _, 1, 1, le_rfl, IntroAux.twoCluster_isIntroWLPath, IntroAux.twoCluster_isWLPath⟩

/-- `thm_intro_stage1` (lines 396-404): the growth condition on `g` is satisfiable (by `g = 0`), and
whatever the function `g`, for all `w, ℓ` the hypothesis `dtw(D) ≥ g(w, ℓ)` holds for a bidirected
complete digraph. -/
theorem thm_intro_stage1_hyps :
    (∃ g : ℕ → ℕ → ℕ, ∃ C : ℕ, ∀ w ℓ : ℕ, 1 ≤ w → 1 ≤ ℓ → g w ℓ ≤ C * w ^ 4512 * ℓ ^ 5164) ∧
    ∀ (g : ℕ → ℕ → ℕ) (w ℓ : ℕ), ∃ n : ℕ, (g w ℓ : ℤ) ≤ dtw (completeD n) :=
  ⟨⟨fun _ _ => 0, 0, fun _ _ _ _ => Nat.zero_le _⟩,
    fun g w ℓ => ⟨g w ℓ + 1, le_dtw_completeD (g w ℓ)⟩⟩

/-- `thm_intro_stage1.step_O_bound`: its hypotheses are `w ≥ 1` and `ℓ ≥ 1`. -/
theorem thm_intro_stage1_step_O_bound_hyps : ∃ w ℓ : ℕ, 1 ≤ w ∧ 1 ≤ ℓ := ⟨1, 1, le_rfl, le_rfl⟩

/-- `thm_intro_stage2` (lines 406-413): the growth conditions are satisfiable (by zero functions),
and whatever the threshold functions `wthr, ℓthr`, for all `w, ℓ` there are a digraph and
`w₁ ≥ wthr(w, ℓ)`, `ℓ₁ ≥ ℓthr(w, ℓ)` such that the digraph has a good path of well-linked sets of width
`w₁` and length `ℓ₁` (the digraph `H(w₁, ℓ₁)` with identity bijections). -/
theorem thm_intro_stage2_hyps :
    (∃ wthr ℓthr : ℕ → ℕ → ℕ,
      (∃ C : ℕ, ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → wthr w ℓ ≤ C * w ^ 29 * ℓ ^ 30) ∧
      (∃ C : ℕ, ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → ℓthr w ℓ ≤ C * w ^ 23 * ℓ ^ 24)) ∧
    ∀ (wthr ℓthr : ℕ → ℕ → ℕ) (w ℓ : ℕ), ∃ (D : Digraph (ℕ × Bool × ℕ)) (w₁ ℓ₁ : ℕ),
      wthr w ℓ ≤ w₁ ∧ ℓthr w ℓ ≤ ℓ₁ ∧ HasGoodWLPath D w₁ ℓ₁ :=
  ⟨⟨fun _ _ => 0, fun _ _ => 0, ⟨0, fun _ _ _ _ => Nat.zero_le _⟩,
      ⟨0, fun _ _ _ _ => Nat.zero_le _⟩⟩,
    fun wthr ℓthr w ℓ => ⟨_, wthr w ℓ + 1, ℓthr w ℓ, Nat.le_succ _, le_rfl,
      hasGoodWLPath_Hwl (Nat.succ_pos _) _⟩⟩

/-- `thm_intro_stage3` (lines 415-420): the growth conditions are satisfiable (by zero functions), and
whatever the threshold functions `wthr, ℓthr`, for every `k` there are a digraph and `w₁ ≥ wthr(k)`,
`ℓ₁ ≥ ℓthr(k)` such that the digraph has a cycle of well-linked sets of width `w₁` and length `ℓ₁`. -/
theorem thm_intro_stage3_hyps :
    (∃ wthr ℓthr : ℕ → ℕ,
      (∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → wthr k ≤ C * k ^ 20) ∧
      (∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ℓthr k ≤ C * k ^ 58)) ∧
    ∀ (wthr ℓthr : ℕ → ℕ) (k : ℕ), ∃ (D : Digraph (ℕ × Bool × ℕ)) (w₁ ℓ₁ : ℕ),
      wthr k ≤ w₁ ∧ ℓthr k ≤ ℓ₁ ∧ HasWLCycle D w₁ ℓ₁ :=
  ⟨⟨fun _ => 0, fun _ => 0, ⟨0, fun _ _ => Nat.zero_le _⟩, ⟨0, fun _ _ => Nat.zero_le _⟩⟩,
    fun wthr ℓthr k => ⟨_, wthr k + 1, ℓthr k + 1, Nat.le_succ _, Nat.le_succ _,
      hasWLCycle_wlCycleD (Nat.succ_pos _) (Nat.succ_pos _)⟩⟩

/-- `sec_intro.long_cycle_width` (line 356): its hypotheses are `k ≥ 1` and `ℓ ≥ 2`. -/
theorem sec_intro_long_cycle_width_hyps : ∃ k ℓ : ℕ, 1 ≤ k ∧ 2 ≤ ℓ := ⟨1, 2, le_rfl, le_rfl⟩

/-- `sec_intro.long_cycle_width` applies to its witness (the bound is not evaluated). -/
example (h : Paper.Statements.sec_intro.long_cycle_width) : True := by
  obtain ⟨Q, hQ⟩ := h
  obtain ⟨k, ℓ, hk, hℓ⟩ := sec_intro_long_cycle_width_hyps
  have := hQ k ℓ hk hℓ
  trivial

/-! #### Evaluations of the definitions of the introduction -/

namespace IntroAux

/-- `HasBramble` (line 312) on `G_2`: the two cycles of `G_2` form a bramble of size `2` and
congestion `2` (the conclusion of `sec_intro.bramble_from_grid` for `k = 2` and `D = G_2`). -/
theorem hasBramble_cylGrid_two : HasBramble (cylGrid 2) 2 2 := by
  refine ⟨gridRows, gridRows_injective, ⟨fun i => ⟨?_, gridRows_isStronglyConnected i⟩, ?_⟩, ?_⟩
  · fin_cases i <;> (unfold Digraph.IsSubgraph; decide)
  · decide
  · decide

/-- The same bramble has congestion `1`. -/
theorem hasBramble_cylGrid_two_one : HasBramble (cylGrid 2) 2 1 := by
  refine ⟨gridRows, gridRows_injective, ⟨fun i => ⟨?_, gridRows_isStronglyConnected i⟩, ?_⟩, ?_⟩
  · fin_cases i <;> (unfold Digraph.IsSubgraph; decide)
  · decide
  · decide

/-- `HasBrambleCLNS26` on `G_2` (the conclusion of `Paper.Cited.CLNS26_sec_1_grid_bramble` for
`k = 2` and `D = G_2`). -/
theorem hasBrambleCLNS26_cylGrid_two : HasBrambleCLNS26 (cylGrid 2) 2 2 := by
  refine ⟨gridRows, gridRows_injective, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · fin_cases i <;> (unfold Digraph.IsSubgraph; decide)
  · exact fun u hu v hv => (gridRows_isStronglyConnected i).2 u hu v hv
  · decide
  · decide

/-- Edge case `k = 1`: the bramble notion of [CLNS26] (`HasBrambleCLNS26`) admits an empty bag, so
the digraph without vertices has a bramble of size `1` in that sense ... -/
theorem hasBrambleCLNS26_emptyD_one : HasBrambleCLNS26 emptyD 1 0 :=
  ⟨fun _ => Digraph.empty, fun i j _ => Subsingleton.elim i j,
    fun _ => ⟨⟨by simp [Digraph.empty], by simp [Digraph.empty]⟩, fun u hu => by
      simp [Digraph.empty] at hu⟩, fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun v hv => by simp at hv⟩

/-- ... but not in the sense of the paper (`HasBramble`, whose bags are strongly connected, hence
non-empty). The two notions differ only for `k ≤ 1`, outside the range `k ≥ 2` of the claims. -/
theorem not_hasBramble_emptyD_one (c : ℕ) : ¬ HasBramble emptyD 1 c := by
  rintro ⟨B, -, ⟨hB, -⟩, -⟩
  obtain ⟨⟨hsub, -⟩, ⟨v, hv⟩, -⟩ := hB 0
  simpa using hsub hv

/-- `IsKCLinked` (line 361): the bidirected `2`-cycle is `(1, 1)`-linked. -/
theorem isKCLinked_twoCycleD : IsKCLinked twoCycleD 1 1 := by
  intro s t hs ht _ _ hst
  refine ⟨fun i => [s i, t i], fun i => ⟨?_, rfl, rfl⟩, fun v _ => ?_⟩
  · rw [isPath_pair]
    have h1 := hs i
    have h2 := ht i
    have h3 := hst i i
    simp only [twoCycleD, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2 ⊢
    omega
  · exact (Finset.card_le_univ _).trans (by simp)

/-- `IsKCLinked`: the single arc `0 → 1` is not `(1, c)`-linked (no path from `1` to `0`). -/
theorem not_isKCLinked_arcD (c : ℕ) : ¬ IsKCLinked arcD 1 c := by
  intro h
  obtain ⟨P, hP, -⟩ := h (fun _ => 1) (fun _ => 0) (fun _ => by simp) (fun _ => by simp)
    (fun i j _ => Subsingleton.elim i j) (fun i j _ => Subsingleton.elim i j) (fun _ _ => by simp)
  obtain ⟨hp, hs, he⟩ := hP 0
  rcases hq : P 0 with _ | ⟨a, _ | ⟨b, Q⟩⟩
  · rw [hq] at hp; exact hp.1.1 rfl
  · rw [hq] at hs he
    rw [startsAt_cons] at hs; rw [endsAt_singleton] at he; omega
  · rw [hq] at hs hp
    rw [startsAt_cons] at hs; subst hs
    have := (isWalk_cons_cons.1 hp.1).1
    simp [arcD] at this

/-- The hypothesis `w ≥ 1` of `sec_intro_stages.formal_defs` is needed: for `w = 0`, a cluster with
empty interfaces is a path of well-linked sets in the wording of the introduction
(`IsIntroWLPath`, which states no range of `w`) but not in the sense of `def:wl-path` (`w ≥ 1`). -/
theorem introWLPath_width_zero :
    IsIntroWLPath twoCycleD ⟨fun _ => arcD, fun _ => ∅, fun _ => ∅, fun _ => ∅⟩ 0 0 ∧
    ¬ IsWLPath twoCycleD ⟨fun _ => arcD, fun _ => ∅, fun _ => ∅, fun _ => ∅⟩ 0 0 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h.1 (by norm_num)⟩
  · intro i _; exact ⟨show arcD.verts ⊆ twoCycleD.verts by decide,
      show arcD.arcs ⊆ twoCycleD.arcs by decide⟩
  · intro i j hi hj hij; omega
  · intro i hi; omega
  · intro i j hi; omega
  · intro i _
    exact ⟨Finset.empty_subset _, Finset.empty_subset _, disjoint_bot_left, rfl, rfl,
      wellLinkedTo_empty_left⟩
  · intro i hi; omega

/-! The counterexample of the docstring of `sec_intro_stages.good_routable`: a path of well-linked
sets of width `3` and length `0` whose digraph has a `B(S_0)`-`A(S_0)`-linkage of order `3`, but which
is not good. So "good" is strictly stronger than "the end of the path can be routed back to its
beginning by one linkage of order `w`". -/

/-- The cluster `S_0` of the counterexample, with `a_1, a_2, a_3 = 1, 2, 3` and `b_1, b_2, b_3 = 4, 5, 6`:
the arcs `a_2b_1`, `a_2b_2`, `b_1b_3` and all arcs from `a_1` and from `a_3` to `B(S_0)`. -/
def routS : Digraph ℕ :=
  ⟨{1, 2, 3, 4, 5, 6}, {(2, 4), (2, 5), (4, 6), (1, 4), (1, 5), (1, 6), (3, 4), (3, 5), (3, 6)},
    by decide, by decide⟩

/-- The digraph `D` of the counterexample: `S_0` with the arcs `b_1a_1`, `b_2a_2`, `b_3a_3`. -/
def routD : Digraph ℕ :=
  ⟨{1, 2, 3, 4, 5, 6}, {(2, 4), (2, 5), (4, 6), (1, 4), (1, 5), (1, 6), (3, 4), (3, 5), (3, 6),
    (4, 1), (5, 2), (6, 3)}, by decide, by decide⟩

/-- The path of well-linked sets of length `0` and width `3` of the counterexample. -/
def routP : WLData ℕ := ⟨fun _ => routS, fun _ => {1, 2, 3}, fun _ => {4, 5, 6}, fun _ => ∅⟩

theorem routS_wl13 : WellLinkedTo routS {1, 3} {4, 5, 6} :=
  wellLinkedTo_of_forall_arcs (by decide) (by decide)

/-- `A(S_0)` is well-linked to `B(S_0)` in `S_0`. -/
theorem routS_wellLinked : WellLinkedTo routS {1, 2, 3} {4, 5, 6} := by
  intro X' hX' Y' hY' hc
  by_cases h2 : 2 ∈ X'
  · have hX'' : X'.erase 2 ⊆ {1, 3} := by
      intro x hx
      have h1 := hX' (Finset.mem_of_mem_erase hx)
      have h2' := Finset.ne_of_mem_erase hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
      omega
    by_cases h45 : ∃ y ∈ Y', y = 4 ∨ y = 5
    · obtain ⟨y, hy, hy45⟩ := h45
      have hwl : WellLinkedTo (routS.deleteVerts {2, y}) {1, 3} ({4, 5, 6} \ {y}) := by
        rcases hy45 with rfl | rfl <;> exact wellLinkedTo_of_forall_arcs (by decide) (by decide)
      have hY'' : Y'.erase y ⊆ {4, 5, 6} \ {y} := by
        intro x hx
        rw [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨hY' (Finset.mem_of_mem_erase hx), Finset.ne_of_mem_erase hx⟩
      obtain ⟨R, hR, hRc⟩ := hwl (X'.erase 2) hX'' (Y'.erase y) hY''
        (by rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem hy, hc])
      have hRv : linkVerts R ⊆ (routS.deleteVerts {2, y}).verts := IsLinkage.linkVerts_subset hR.1
      have hd : Disjoint ([2, y] : List ℕ).toFinset (linkVerts R) := by
        rw [Finset.disjoint_left]
        intro x hx hxR
        have := hRv hxR
        simp only [Digraph.deleteVerts, Digraph.induce, Finset.mem_inter, Finset.mem_sdiff] at this
        simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
          Finset.mem_singleton] at hx this
        rcases hx with rfl | rfl <;> simp at this
      have hpath : IsPath routS [2, y] := by
        rw [isPath_pair]; rcases hy45 with rfl | rfl <;> decide
      have hnot : [2, y] ∉ R := fun hm =>
        Finset.disjoint_left.1 hd (show (2 : ℕ) ∈ ([2, y] : List ℕ).toFinset by simp)
          (mem_linkVerts_of_mem hm (by simp))
      refine ⟨insert [2, y] R, ⟨IsLinkage.insert (IsLinkage.mono (deleteVerts_isSubgraph _ _) hR.1)
        hpath hd, ?_⟩, ?_⟩
      · intro Q hQ
        rcases Finset.mem_insert.1 hQ with rfl | hQ
        · exact ⟨⟨2, h2, rfl⟩, y, hy, rfl⟩
        · exact IsXYPath.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) (hR.2 Q hQ)
      · rw [Finset.card_insert_of_notMem hnot, hRc, Finset.card_erase_of_mem h2]
        have : 1 ≤ X'.card := Finset.card_pos.2 ⟨2, h2⟩
        omega
    · have hY6 : Y' ⊆ {6} := by
        intro x hx
        have h1 := hY' hx
        have h2' : ¬ (x = 4 ∨ x = 5) := fun h => h45 ⟨x, hx, h⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
        omega
      have hX1 : X'.card = 1 := by
        have h1 := Finset.card_le_card hY6
        rw [Finset.card_singleton] at h1
        have : 1 ≤ X'.card := Finset.card_pos.2 ⟨2, h2⟩
        omega
      have hXe : X' = {2} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hX1
        rw [ha] at h2 ⊢; rw [Finset.mem_singleton] at h2; rw [h2]
      have hYe : Y' = {6} := by
        rcases Finset.subset_singleton_iff.1 hY6 with h | h
        · rw [h] at hc; simp [hX1] at hc
        · exact h
      subst hXe; subst hYe
      refine ⟨{[2, 4, 6]}, ⟨isLinkage_singleton (by unfold IsPath IsWalk; decide), ?_⟩, rfl⟩
      intro Q hQ
      rw [Finset.mem_singleton] at hQ; subst hQ
      exact ⟨⟨2, by simp, rfl⟩, 6, by simp, rfl⟩
  · have hX'' : X' ⊆ {1, 3} := by
      intro x hx
      have h1 := hX' hx
      have : x ≠ 2 := fun h => h2 (h ▸ hx)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
      omega
    exact routS_wl13 X' hX'' Y' hY' hc

/-- The counterexample is a path of well-linked sets of width `3` and length `0` in `D`. -/
theorem rout_isWLPath : IsWLPath routD routP 3 0 0 := by
  refine ⟨by norm_num, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _ _; dsimp only [routP]; exact ⟨by decide, by decide⟩
  · intro i j _ hi _ hj hij; omega
  · intro i _ _
    dsimp only [routP]
    exact ⟨by decide, by decide, by decide, rfl, rfl, routS_wellLinked⟩
  · intro i j _ hi; omega
  · intro i _ hi; omega

/-- `D` has a `B(S_0)`-`A(S_0)`-linkage of order `3`: `(b_1, a_1)`, `(b_2, a_2)`, `(b_3, a_3)`. -/
theorem rout_back_linkage :
    ∃ R : Finset (List ℕ), IsXYLinkage routD (routP.B 0) (routP.A 0) R ∧ R.card = 3 := by
  refine ⟨({1, 2, 3} : Finset ℕ).image (fun i => [i + 3, i]), ?_, ?_⟩
  · refine isXYLinkage_pairs {1, 2, 3} (fun i => i + 3) (fun i => i)
      (fun a _ b _ h => by simpa using h) (fun a _ b _ h => h) ?_ ?_ ?_ ?_ <;> decide
  · rw [card_pairs _ _ _ (fun a _ b _ h => by simpa using h)]; rfl

/-- Every path of `D` from `b_2` to `{a_1, a_3}` passes through `b_1`. -/
theorem rout_mem_four {Q : List ℕ} (hQ : IsPath routD Q) (hs : StartsAt Q 5)
    (he : ∃ y ∈ ({1, 3} : Finset ℕ), EndsAt Q y) : 4 ∈ Q := by
  obtain ⟨y, hy, hye⟩ := he
  rcases Q with _ | ⟨a, _ | ⟨b, _ | ⟨c, Q⟩⟩⟩
  · exact absurd rfl hQ.1.1
  · rw [startsAt_cons] at hs; subst hs
    rw [endsAt_singleton] at hye; subst hye; simp at hy
  · rw [startsAt_cons] at hs; subst hs
    rw [isPath_pair] at hQ
    simp only [endsAt_cons_cons, endsAt_singleton] at hye; subst hye
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> revert hQ <;> decide
  · rw [startsAt_cons] at hs; subst hs
    rw [isPath_cons_cons, isPath_cons_cons] at hQ
    obtain ⟨h1, hn1, h2, hn2, -⟩ := hQ
    have hb : b = 2 := by
      simp only [routD, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1; omega
    subst hb
    have hc : c = 4 ∨ c = 5 := by
      simp only [routD, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h2; omega
    rcases hc with rfl | rfl
    · simp
    · simp at hn1

/-- The path is not good: `B(S_0)` is not well-linked to `A(S_0)` in `D`, since `{b_1, b_2}` cannot
be linked to `{a_1, a_3}`. -/
theorem rout_not_good : ¬ IsGoodWLPath routD routP 3 0 0 := by
  rintro ⟨-, h⟩
  obtain ⟨R, hR, hc⟩ := h {4, 5} (by decide) {1, 3} (by decide) rfl
  obtain ⟨Q, ⟨hQ, hQs⟩, -⟩ :=
    Paper.Checks.LibCopy.IsXYLinkage.existsUnique_startsAt hR hc (by simp : 5 ∈ ({4, 5} : Finset ℕ))
  obtain ⟨Q', ⟨hQ', hQ's⟩, -⟩ :=
    Paper.Checks.LibCopy.IsXYLinkage.existsUnique_startsAt hR hc (by simp : 4 ∈ ({4, 5} : Finset ℕ))
  have h4 : 4 ∈ Q := rout_mem_four (IsXYLinkage.isPath hR hQ) hQs (hR.2 Q hQ).2
  have hne : Q ≠ Q' := by
    rintro rfl
    exact absurd (StartsAt.unique hQs hQ's) (by decide)
  exact Finset.disjoint_left.1 (IsLinkage.disjoint hR.1 hQ hQ' hne) (by simpa using h4)
    (by simpa using StartsAt.mem hQ's)

/-- Summary of the counterexample: a path of well-linked sets of width `3` and length `0` in `D`, with
a `B(S_0)`-`A(S_0)`-linkage of order `3` in `D`, that is not good. -/
theorem good_routable_converse_fails :
    IsWLPath routD routP 3 0 0 ∧
    (∃ R : Finset (List ℕ), IsXYLinkage routD (routP.B 0) (routP.A 0) R ∧ R.card = 3) ∧
    ¬ IsGoodWLPath routD routP 3 0 0 :=
  ⟨rout_isWLPath, rout_back_linkage, rout_not_good⟩

end IntroAux

end Paper.Checks
