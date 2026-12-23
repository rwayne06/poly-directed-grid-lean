import Paper.Statements.Intro
import Paper.Statements.Main
import Paper.Statements.PrelimDigraphs
import Paper.Lib.PrelimGrid
import Paper.Lib.Linkages
import Paper.Lib.WebGrid61
import Paper.Lib.WebMinimal
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Fin.VecNotation

/-!
# Proofs of the claims of the introduction about Question 6.4 of [HKMM26b] (lines 328-330)

* `sec_intro.webs_questions.q64_remark`: the remark of [HKMM26b, Section 6] for Question 6.4,
  restricted to `c ≥ h` (line 328): a polynomial bound for the Directed Grid Theorem
  (`HasPolynomialDGT`) gives a polynomial `w` for Question 6.4 in the case `c ≥ h`. The proof follows
  the paper's argument of line 330: with the polynomial bound, `D` contains the cylindrical grid
  `G_{2k}`, `k = h + v + 1`, as a butterfly minor; in `G_{2k}`, `h` horizontal paths of the web of
  [HKMM26b, Observation 6.1] and its `k` vertical paths form a web whose horizontal paths are minimal
  with respect to the vertical paths (`sec_intro.webs_questions.grid_web_minimal`); and a minimal linkage
  is weakly `h`-minimal by [HKMM26b, Observation 2.6] (`sec_intro.webs_questions.obs26`). The step from
  the butterfly minor `G_{2k}` to `D`, which neither the paper nor [HKMM26b] argues, is supplied by the
  helper results of `Paper.Lib.WebMinimal` (the web, in the split form of
  `Paper.Lib.WebGrid61.obs61_isSplitWeb`, and the minimality of its horizontal paths lift through
  butterfly minors); Observation 2.6 is then applied in `D`. The comparison `dtwHKMM26b ≤ dtw` is the
  sentence of lines 10077-10078 (`dtwHKMM26b_le_dtw` below).
* `sec_intro.webs_questions.q64`: `thm:grid-main` answers Question 6.4 of [HKMM26b] positively in the
  case `c ≥ h`, by the polynomial form of `thm:grid-main` (`sec_intro.poly_dgt`) and the remark in the
  restricted form `sec_intro.webs_questions.q64_remark`.
-/

namespace Paper.Proofs

open Paper.Defs

namespace IntroQ64

variable {V : Type} [DecidableEq V]

/-- Every width (`decompWidth`, a natural number minus one) is at least `-1`. -/
theorem neg_one_le_decompWidth (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V) :
    -1 ≤ decompWidth Y Θ Ω := by
  unfold decompWidth
  omega

/-- The set of widths of the directed tree-decompositions of [HKMM26b] is bounded below by `-1`. -/
theorem bddBelow_widths (D : Digraph V) :
    BddBelow {k : ℤ | ∃ Y Θ Ω, IsDirTreeDecompHKMM26b D Y Θ Ω ∧ decompWidth Y Θ Ω = k} := by
  refine ⟨-1, ?_⟩
  rintro k ⟨Y, Θ, Ω, -, rfl⟩
  exact neg_one_le_decompWidth Y Θ Ω

/-- The digraph without vertices has the directed tree-decomposition of [HKMM26b] with one node and
empty bags. The one-node arborescence is `Paper.Lib.PrelimGrid.isArborescence_ptY`, which uses
`sec_prelim_digraphs.reach_self` (`hC`). -/
theorem isDirTreeDecompHKMM26b_ptY (hC : Paper.Statements.sec_prelim_digraphs.reach_self)
    (D : Digraph V) :
    IsDirTreeDecompHKMM26b D Paper.Lib.PrelimGrid.ptY (fun _ => ∅) (fun _ => D.verts) := by
  refine ⟨⟨0, Paper.Lib.PrelimGrid.isArborescence_ptY hC⟩, by simp [Paper.Lib.PrelimGrid.ptY],
    fun _ _ => subset_rfl, ?_, ?_, ?_⟩
  · intro y hy y' hy' hne
    simp only [Paper.Lib.PrelimGrid.ptY, Finset.mem_singleton] at hy hy'
    exact absurd (hy.trans hy'.symm) hne
  · intro v hv
    exact ⟨0, by simp [Paper.Lib.PrelimGrid.ptY], hv⟩
  · intro e he
    simp [Paper.Lib.PrelimGrid.ptY] at he

/-- The sentence of line 10078 ("Hence, the directed treewidth used in [AKKW16, HKMM26b] is at most
`dtw`"), for [HKMM26b], stated for every digraph: `dtwHKMM26b D ≤ dtw D`. It is derived from part (4) of
the claim `sec_main_patterns.decomp_compat` (`hD`), which covers the digraphs with a vertex, and from the
case of the digraph without vertices, which that claim does not cover.
* A digraph with a vertex: part (4) of `hD` gives a decomposition of [HKMM26b] (`IsHKMMDecomp`, whose
  body is that of `IsDirTreeDecompHKMM26b`) of width at most `dtw(D)`.
* The digraph without vertices: `dtw(D) = -1`, and the decomposition with one node and empty bags has
  width `0 - 1 = -1` (`isDirTreeDecompHKMM26b_ptY`, which uses `sec_prelim_digraphs.reach_self`, `hC`).
  The paper does not state this case (the docstring of `sec_main_patterns.decomp_compat` sets it aside);
  it is needed because `dtwHKMM26b` is an infimum in `ℤ`, so the bound `-1` requires a decomposition of
  width `-1`. -/
theorem dtwHKMM26b_le_dtw (hD : Paper.Statements.sec_main_patterns.decomp_compat)
    (hC : Paper.Statements.sec_prelim_digraphs.reach_self) (D : Digraph V) :
    dtwHKMM26b D ≤ dtw D := by
  by_cases hne : D.verts.Nonempty
  · obtain ⟨Y, Θ, Ω, hdec, hw⟩ := hD.2.2.2 V D hne
    exact (csInf_le (bddBelow_widths D) ⟨Y, Θ, Ω, hdec, rfl⟩).trans hw
  · have hemp : D.verts = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    have hdtw : dtw D = -1 := by simp [dtw, hemp]
    rw [hdtw]
    refine (csInf_le (bddBelow_widths D)
      ⟨_, _, _, isDirTreeDecompHKMM26b_ptY hC D, rfl⟩).trans (le_of_eq ?_)
    simp [decompWidth, Paper.Lib.PrelimGrid.ptY, hemp]


/-- Weak minimality ([HKMM26b, Definition 2.5]) is monotone in its parameter: a separator with at most
`c - 1` vertices has at most `c' - 1` vertices for `c ≤ c'`. -/
theorem isWeaklyMinimalHKMM26b_mono {𝓛 : Finset (List V)} {H : Digraph V} {c c' : ℕ}
    (h : IsWeaklyMinimalHKMM26b 𝓛 H c) (hc : c ≤ c') : IsWeaklyMinimalHKMM26b 𝓛 H c' := by
  intro P hP L₁ L₂ hPL u v hu hv he
  obtain ⟨X, hX, hXc, hsep⟩ := h P hP L₁ L₂ hPL u v hu hv he
  exact ⟨X, hX, by omega, hsep⟩

/-- A linkage `𝓡` of some digraph is a linkage of the union `D(𝓡 ∪ G)` of its paths and of any
digraph `G`. (The same helper as `Paper.Proofs.IntroGrid.isLinkage_linkUnion`.) -/
theorem isLinkage_linkUnion {D G : Digraph V} {R : Finset (List V)} (h : IsLinkage D R) :
    IsLinkage (linkUnion R G) R :=
  ⟨fun Q hQ => Paper.Lib.IsPath.mono (Paper.Lib.isSubgraph_union_left _ _)
    (Paper.Lib.isPath_linkGraph hQ (h.1 Q hQ)), h.2⟩

open MvPolynomial in
/-- The polynomial `w(h, v, c) := p(2h + 2v + 2)`, built from a polynomial `p` in one variable by
substituting `2 X₀ + 2 X₁ + 2`, takes the value `p(2(h + v + 1))` at `(h, v, c)`. -/
theorem eval_aeval_web (p : Polynomial ℝ) (h v c : ℕ) :
    MvPolynomial.eval ![(h : ℝ), (v : ℝ), (c : ℝ)]
      (Polynomial.aeval (2 * X 0 + 2 * X 1 + 2 : MvPolynomial (Fin 3) ℝ) p) =
      p.eval (((2 * (h + v + 1) : ℕ) : ℝ)) := by
  have hc := Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![(h : ℝ), (v : ℝ), (c : ℝ)])
    (2 * X 0 + 2 * X 1 + 2 : MvPolynomial (Fin 3) ℝ) p
  simp only [Polynomial.coe_aeval_eq_eval] at hc
  change MvPolynomial.aeval _ _ = _
  rw [← hc]
  congr 1
  simp
  ring

end IntroQ64

open IntroQ64 Paper.Lib Paper.Lib.WebGrid61 Paper.Lib.WebMinimal in
/-- Line 328, the remark of [HKMM26b, Section 6] for Question 6.4, restricted to `c ≥ h`
(`Paper.Statements.sec_intro.webs_questions.q64_remark`), by the paper's argument of line 330, with the
step from the butterfly minor to `D` supplied.

Let `p` be the polynomial of `HasPolynomialDGT`. The polynomial is `w(h, v, c) := p(2h + 2v + 2)`
(`eval_aeval_web`: the substitution `2 X₀ + 2 X₁ + 2` into `p`; no majorant is needed, since `p` is
evaluated exactly at the order of the grid used below). Let `h, v, c` with `c ≥ h`, and `D` with
`w(h, v, c) ≤ dtwHKMM26b(D)`, and put `k := h + v + 1 ≥ 1`.
1. `p(2k) ≤ dtwHKMM26b(D) ≤ dtw(D)` (`dtwHKMM26b_le_dtw`), so `D` contains `G_{2k}` as a butterfly
   minor (`2k ≥ 2`). The order of the grid is not stated at line 330: the web of [HKMM26b, Observation
   6.1] in `G_{2k}` has `k` horizontal and `k` vertical paths, so `k ≥ max(h, v)` is needed, and `k`
   linear in `h` and `v` keeps `w` a polynomial.
2. In `G_{2k}`, keep the `h` horizontal paths `𝓗₀ := {obs61Hor k t : t ∈ [h]} ⊆ obs61H k` of the web of
   [HKMM26b, Observation 6.1] and all its vertical paths `obs61V k`. By the first half of line 330
   (`sec_intro.webs_questions.grid_web_minimal`, `hM`), `𝓗₀` is minimal with respect to the vertical
   paths. The same paths form a split web of `G_{2k}` (`obs61_isSplitWeb`, a helper result about the
   construction: every path is the concatenation of two disjoint pieces with the meeting conditions of a
   `2`-horizontal web); this is the form in which the web lifts, so the `2`-horizontal part of `hM`,
   which it implies, is not used.
3. The step from the butterfly minor to `D`, which neither the paper nor [HKMM26b] argues: the split web
   together with the minimality of its horizontal paths lifts through isomorphisms, single butterfly
   contractions (with a lift of every arc that does not depend on the path) and subgraphs
   (`HasSplitWebMin.of_isButterflyMinor`). So `D` has a `2`-horizontal web `(𝓗, 𝓥)` with `|𝓗| = h`,
   `|𝓥| = k ≥ v` and `𝓗` minimal with respect to the vertical paths (`HasSplitWebMin.toHKMM`).
4. By [HKMM26b, Observation 2.6] (`sec_intro.webs_questions.obs26`, `h26`), `𝓗` is weakly
   `h`-minimal with respect to the vertical paths, hence weakly `c`-minimal since `c ≥ h`
   (`isWeaklyMinimalHKMM26b_mono`). Observation 2.6 is applied with the subgraph `D(𝓥)` and the ambient
   digraph `D(𝓗 ∪ 𝓥)` (`linkUnion 𝓗 (linkGraph 𝓥)`), of which `D(𝓥)` is a subgraph and `𝓗` a linkage;
   neither minimality nor weak minimality depends on the ambient digraph.
The case `h = 0` (in particular `c = h = 0`) needs no separate treatment: no horizontal path is kept,
`𝓗 = ∅`, and the conditions on `𝓗` hold vacuously.

The paper applies Observation 2.6 in the grid (the second half of line 330,
`sec_intro.webs_questions.grid_web_weakly_minimal`, proved separately from the first half and
Observation 2.6) and leaves the transfer to `D` implicit. Weak minimality, a condition on separators of
the union of the paths, has no direct lifting argument, while minimality lifts; so the proof lifts the
minimality of the first half and applies Observation 2.6 in `D`. Hence the second half of line 330 is not
a hypothesis; nor is [HKMM26b, Observation 6.1] (`sec_intro.webs_questions.obs61`), whose web is used
through the first half and whose numbers of paths in `D` come from the lifted split web.

Hypotheses (the claims of the paper that the proof uses):
* `hM`: `sec_intro.webs_questions.grid_web_minimal` (line 330, first half), for the minimality of the kept
  horizontal paths in `G_{2k}`;
* `h26`: `sec_intro.webs_questions.obs26` ([HKMM26b, Observation 2.6], cited at line 330), applied in `D`;
* `hD`: `sec_main_patterns.decomp_compat`, part (4) only (lines 10076-10078: every digraph with a vertex
  has a directed tree-decomposition of [HKMM26b] of width at most `dtw(D)`), for
  `dtwHKMM26b(D) ≤ dtw(D)`;
* `hC`: `sec_prelim_digraphs.reach_self` (line 3287), for the arborescence with one node in the
  decomposition with empty bags of the digraph without vertices (`dtwHKMM26b(D) ≤ -1 = dtw(D)`), through
  `Paper.Lib.PrelimGrid.isArborescence_ptY`.
The other ingredients are the helper results `Paper.Lib.WebGrid61.obs61_isSplitWeb`,
`Paper.Lib.WebMinimal.HasSplitWebMin.of_isButterflyMinor` and
`Paper.Lib.WebMinimal.HasSplitWebMin.toHKMM`, proved from the definitions alone; they state no claim of
the paper. -/
theorem sec_intro.webs_questions.q64_remark
    (hM : Paper.Statements.sec_intro.webs_questions.grid_web_minimal)
    (h26 : Paper.Statements.sec_intro.webs_questions.obs26)
    (hD : Paper.Statements.sec_main_patterns.decomp_compat)
    (hC : Paper.Statements.sec_prelim_digraphs.reach_self) :
    Paper.Statements.sec_intro.webs_questions.q64_remark := by
  rintro ⟨p, hp⟩
  refine ⟨Polynomial.aeval (2 * MvPolynomial.X 0 + 2 * MvPolynomial.X 1 + 2 :
    MvPolynomial (Fin 3) ℝ) p, ?_⟩
  intro h v c hhc V _ D hw
  rw [eval_aeval_web] at hw
  -- 1. the grid `G_{2k}`, `k = h + v + 1`, is a butterfly minor of `D`
  have hle : (dtwHKMM26b D : ℝ) ≤ (dtw D : ℝ) := by exact_mod_cast dtwHKMM26b_le_dtw hD hC D
  have hBM : IsButterflyMinor (cylGrid (2 * (h + v + 1))) D :=
    hp (2 * (h + v + 1)) (by omega) V D (hw.trans hle)
  -- 2. in the grid: `h` horizontal paths of the web of Observation 6.1, as a split web, minimal
  have hT : Finset.Icc 1 h ⊆ Finset.Icc 1 (h + v + 1) := Finset.Icc_subset_Icc le_rfl (by omega)
  obtain ⟨H1, H2, V1, V2, hsw, hHimg, hVimg⟩ := obs61_isSplitWeb (h + v + 1) (by omega) _ hT
  have hmin := (hM (h + v + 1) (by omega) _ (Finset.image_subset_image hT)).2
  have hG : HasSplitWebMin (cylGrid (2 * (h + v + 1))) (Finset.Icc 1 h).card (h + v + 1) :=
    ⟨H1, H2, V1, V2, hsw, by rw [hHimg, hVimg]; exact hmin⟩
  -- 3. lifted to `D`
  obtain ⟨𝓗, 𝓥, hweb, hmin', hcH, hcV⟩ := (HasSplitWebMin.of_isButterflyMinor hBM hG).toHKMM
  -- 4. Observation 2.6 in `D`, then `c ≥ h`
  have hwm := h26 V (linkUnion 𝓗 (linkGraph 𝓥)) (linkGraph 𝓥) 𝓗
    (isSubgraph_union_right _ _) (isLinkage_linkUnion hweb.1.1) hmin'
  have hcard : 𝓗.card = h := by rw [hcH]; simp
  exact ⟨𝓗, 𝓥, hweb, isWeaklyMinimalHKMM26b_mono hwm (by omega), by omega, by omega⟩

/-- Lines 328-330: the paper's justification is `thm:grid-main` in the form "`f` can be chosen to be a
polynomial" (`sec_intro.poly_dgt`, line 317) and the remark of [HKMM26b, Section 6], restricted to
`c ≥ h` (`sec_intro.webs_questions.q64_remark`, proved above as
`Paper.Proofs.sec_intro.webs_questions.q64_remark`); the claim follows by modus ponens, as for
`sec_intro.webs_questions.q62`. -/
theorem sec_intro.webs_questions.q64 (h₁ : Paper.Statements.sec_intro.poly_dgt)
    (h₂ : Paper.Statements.sec_intro.webs_questions.q64_remark) :
    Paper.Statements.sec_intro.webs_questions.q64 :=
  h₂ h₁

end Paper.Proofs
