# Changes to the frozen files since the original freeze (tag `frozen-r0`)

One table per file, in the order of the diff `git diff frozen-r0 frozen -- lean/Paper/Defs lean/Paper/Cited
lean/Paper/Statements`; the tag `frozen` marks the freeze of the statements of the current version of the
paper (after its second revision), and the working tree does not differ from it in these files. Names are relative to `Paper.Defs`, `Paper.Cited`
and `Paper.Statements`. The kind of each change is given by the first words of its change cell: "New
definition" or "New statement(s)" (declarations added after the original freeze), "Docstring(s) only"
(the Lean text is unchanged), or a change of the Lean text. The reason cell of a change made for a
revised paper starts with "Revision 1" or "Revision 2"; the other rows are the changes made before the first
revision. Line numbers are those of the current `paper/main.tex`. The last table covers the renumbering of
the references to lines of `paper/main.tex` that the two revisions made necessary.

## lean/Paper/Cited/CLNS26Sec1.lean

| declaration | change | reason |
|---|---|---|
| `HKMM26b_sec_6_remark`, module docstring | Docstrings only: the quotation of line 328 follows the revised wording; the half of the remark about Question 6.4, restricted to `c ≥ h`, is described as the claim `sec_intro.webs_questions.q64_remark` of the paper (proved in Lean), not as a cited result; the pointer to the claim `sec_intro.webs_questions.q64`, which is no longer the false form, is replaced by one to `HKMM26bQuestion64Yes`; the reference to the statement of the Directed Grid Theorem ("for every integer k ≥ 2") is corrected from line 304 to line 300. The Lean statement is unchanged. | Revision 1: revised line 328. The wrong line reference, older than the revision, was found by the review of the revision. |

## lean/Paper/Cited/Main.lean

| declaration | change | reason |
|---|---|---|
| `CLMS22_thm_2_19` | Restated with the notions of the source: the first alternative is a haven of order `k` in the sense of [CLMS22, Definition 2.9] (`CLMS22.IsHaven`) whose values on the sets of size at most `k - 1` are non-empty, the second an arboreal decomposition in the sense of [CLMS22] (`CLMS22.IsArborealDecomp`) whose width (`CLMS22.IsWidth`) is at most `3k - 2`; before, the paper's `HasHaven`, `IsArborealDecomp` and `decompWidth`. The hypothesis `V(D) ≠ ∅` is kept. Docstring rewritten: the two readings of the strong components of [CLMS22] and why the statement is not stronger than the source under either; a paragraph on guards and bags (Definitions 2.2 and 2.3 of [CLMS22] read as written; under the looser readings suggested by the example after Definition 2.3 the Lean statement would be stronger than the statement of Theorem 2.19, and the strict form is supported by its proof). | A cited result is stated with the definitions of its source and related to the paper's in Lean. The translation of line 10197 is now made by claims proved in Lean (`sec_algorithms.clms_havens`, `rem_clms.arboreal_iff`, `rem_clms.width_eq`), hypotheses of the proof of `prop_clms_width_test`. The questions on guards and bags were raised by the review. |
| `Johnson2001_4_8` | Docstring only: the remark of line 10384 ("the analysis of [Johnson2001] applies as written") concerns the correctness of (4.3) and (4.4) as described as well as the running time, and has no content in the output-only model; read literally, the itinerary recursion of (4.4), (4.6) and (4.7) needs a convention for the empty linkage (`f(0, ()) = 1`, and `l₁ = 0` allowed in the proof of (4.6)). The Lean statement is unchanged. | The description of the source was incomplete (review of the running times). |
| `AKKW16_lem_4_2`, `AKKW16_lem_4_2_bound` | Docstrings only: `AKKW16_lem_4_2` is recorded for comparison with the source and is a hypothesis of no proof; no source states `AKKW16_lem_4_2_bound` exactly (it is the bound of the proof of [AKKW16, Lemma 4.2], restated in [HKMM26b, Lemma 1.5] with a nonstandard butterfly contraction). The Lean statements are unchanged. | The status of the two declarations was not documented. |
| `AKKW16_lem_4_2`, `AKKW16_lem_4_2_bound` | Docstrings only: for `AKKW16_lem_4_2`, the paragraph on the definitions quotes [AKKW16, Definition 3.1] (p. 4) and compares it with `def:butterfly` clause by clause, citing line 10075; it notes that the digraphs of [AKKW16] have no loops (p. 3) and that [AKKW16] does not exclude parallel arcs in its input digraphs (the paper's digraphs have none). For `AKKW16_lem_4_2_bound`, the standard butterfly minors of [AKKW16] are identified with those of `def:butterfly`, citing line 10075. The Lean statements are unchanged. | Revision 1: new sentence at line 10075 (the butterfly minors of `def:butterfly` agree with [AKKW16, Definition 3.1]). |

## lean/Paper/Cited/Prelim.lean

| declaration | change | reason |
|---|---|---|
| `RST94_sec_1` | Docstring only: the reading of "at least proportional to" is described accurately (for all sufficiently large `g`, which the paper's remark at lines 4012-4014 assumes; weaker than "for every `g ≥ 2`"; the reading "for infinitely many `g`" would not give `prop:rst-lower`), and it is justified from the source's text (the sentence contrasts the lower bound with (1.6), "For g ≥ 1", and continues "We suspect that O(g² log g) is closer to the right answer"), not from what the paper needs. The Lean statement is unchanged. | The docstring called this reading the weakest one, but a weaker reading exists; readings are settled from the text. |

## lean/Paper/Cited/Textbook.lean

| declaration | change | reason |
|---|---|---|
| `BangJensenG02_prop_1_4_1` | Docstring only: this proposition is not an assumption of the validation; its first sentence, in the form the paper uses, is the claim `obs_walk_path.source` proved in Lean, which the proof of `obs_walk_path` takes instead of this statement; the two forms are shown equivalent in `Paper.Checks.BangJensenG02_prop_1_4_1_iff_source`. The Lean statement is unchanged. | `obs:walk-path` is now proved from the source's proposition stated as a claim of the paper, so that the cited form is no longer a hypothesis. |

## lean/Paper/Defs/Anchor.lean

| declaration | change | reason |
|---|---|---|
| `meetCount` | Docstring only: line 5355 removed from the list of uses (that line counts the paths that meet a vertex set, which is `meetSetCount`). The definition is unchanged. | Wrong line reference. |

## lean/Paper/Defs/Butterfly.lean

| declaration | change | reason |
|---|---|---|
| `IsCylGrid` | Docstring only: the sentence saying that the disjointness conditions are implied by the lists of vertices and arcs is replaced: these conditions are stated as in the paper and are not implied by the lists, which do not force the vertices `v_{i,j}` to be distinct; it is the disjointness that makes them pairwise distinct (line 3995). The definition is unchanged. | The removed sentence was false: the review gave a counterexample (`k = 2`, `v_{1,1} = v_{1,3}`). |

## lean/Paper/Defs/Density.lean

| declaration | change | reason |
|---|---|---|
| `thm_density.IsSlotSeq` | Docstring only: the reading of "below all times" as `τ₀ < t(v)` is justified by the wording ("below" means strictly less than) instead of by what the proof needs. The definition is unchanged. | Readings are fixed from the text of the paper, not from the proofs. |

## lean/Paper/Defs/Geo.lean

| declaration | change | reason |
|---|---|---|
| `paths_finite` | Docstring only: the proof of the claim `def_geo.paths_finite` is an application of this theorem (the well-definedness obligation of `pathsOf` is the claim), so no dependency is hidden; the other place where part of a claim is proved inside `Paper.Defs` is named: the field `loopless` of `H3` (`Defs/Embed.lean`), which proves the "no loops" half of the first sentence of the proof of `lem:subcubic` (line 6233). The theorem is unchanged. | Documentation of the places where the content of a claim is proved in `Paper.Defs` (an intermediate version of the sentence said that there was only one). |

## lean/Paper/Defs/Intro.lean

| declaration | change | reason |
|---|---|---|
| module docstring, section heading, `HasPolynomialDGT` | Docstrings only: line references 318 and 304 corrected to 317 and 300. | Wrong line references. |
| `HKMM26bQuestion62Yes` | Docstring only: "not vacuous for larger `c`" restricted to the satisfiability of the hypothesis on the web; new paragraph on the degenerate truth of the proposition (it holds vacuously with the polynomials `8c` and `2c`, by an argument checked in the validation and not formalized). The definition is unchanged. | The degenerate truth of the proposition was not mentioned. |
| `HKMM26bQuestion64YesRestricted` | New definition: Question 6.4 of [HKMM26b] has the answer "yes" in the case `c ≥ h`: `∃ pw : MvPolynomial (Fin 3) ℝ, ∀ h v c : ℕ, h ≤ c → ∀ V D, eval ![h, v, c] pw ≤ dtwHKMM26b D → ∃ 𝓗 𝓥, IsTwoHorizontalWebHKMM26b D 𝓗 𝓥 ∧ IsWeaklyMinimalHKMM26b 𝓗 (linkGraph 𝓥) c ∧ h ≤ 𝓗.card ∧ v ≤ 𝓥.card`, that is, `HKMM26bQuestion64Yes` with its hypothesis `c ≥ 1` replaced by `c ≥ h`. The docstring quotes lines 328-329 and the question, and states the readings: one polynomial for all triples with `c ≥ h`, `c = h = 0` included; the sentence of line 329 is an incomplete description of the same question. The first version of the definition kept the hypothesis `1 ≤ c`; the review of the revision noted that the paper's claim puts no lower bound on `c`, and the hypothesis was dropped. | Revision 1: the revised paper restricts its answer to Question 6.4 to the case `c ≥ h`. The range was corrected after the review of the revision. |
| `HKMM26bQuestion64Yes`, `HKMM26bQuestion62Yes`, module docstring (and the section heading of the webs) | Docstrings only: `HKMM26bQuestion64Yes` is no longer described as a claim of the paper, which claims the restricted form `HKMM26bQuestion64YesRestricted`; its refutation shows why a restriction is needed (the failing case `(h, v, c) = (2, 3, 1)` has `c < h`); "line 328" becomes "lines 328-329". For both questions, the reading `c ≥ 1` no longer says that weak `c`-minimality presupposes `c ≥ 1` (weak `0`-minimality is defined). The definitions are unchanged. | Revision 1: revised lines 328-329; consistency with the restricted claim (review of the revision). |
| `obs61Hor`, `obs61Ver`, `obs61H`, `obs61V` | New definitions: the web constructed in the proof of [HKMM26b, Observation 6.1] in the cylindrical grid `G_{2k}` (`cylGrid (2 * k)`, with `v_{i,j} = (i, j)` for the level `i` and the position `j`): `obs61Hor k t` is the `t`-th horizontal path, down the even column `2t` from level `2k` to level `1`; `obs61Ver k p` is the `p`-th vertical path, along the cycle `C_p` from position `2` to the odd position `j_p = 4k + 1 - 2p`, up the column `j_p` to level `k + p`, and along the cycle `C_{k+p}` through position `4k` to position `2k`; `obs61H k` and `obs61V k` are the sets of these paths for `t, p ∈ [k]`. The docstrings quote the observation and its proof (`journal-final.tex`, lines 3247-3267, p. 42) and state the readings: the grid is `G_{2k}` (Definition 2.11 of [HKMM26b] has the orientation of `def:cyl-grid`); the labels of the source's proof do not fit that orientation and are read with every path index shifted by one (the other repair, reversing the numbering of the cycles, gives the image of the same web under an automorphism of `G_{2k}`); the pairing of `C_p` with `C_{k+p}` through the column `j_p` is forced by disjointness. | Revision 2: the new sentence of line 330 refers to "the web that they construct in a cylindrical grid [HKMM26b, Observation 6.1]". |
| module docstring (and a section heading), `HKMM26bQuestion64YesRestricted`, `HKMM26bQuestion62Yes` | Docstrings only: the module docstring mentions the web of [HKMM26b, Observation 6.1] used at line 330 and says that the minimality of [HKMM26b, Definition 2.4] is the paper's `def:minimal` (`IsMinimalWrt`), and a section heading introduces the new definitions. For `HKMM26bQuestion64YesRestricted`, "The paper states this restricted answer (line 328) but gives no argument for it" is replaced by the statement that the paper argues for it in the cylindrical grid at line 330. For `HKMM26bQuestion62Yes`, the argument for the vacuity of the proposition is no longer said to be recorded with the findings. The definitions are unchanged. | Revision 2: new sentence of line 330; the findings were reconsidered after the revision. |

## lean/Paper/Defs/Main.lean

| declaration | change | reason |
|---|---|---|
| `arcDist` | New definition: the distance from `r` to `y` in a digraph `Y`, the least number of arcs of a path from `r` to `y` (junk value `0` when `y` is unreachable, never used, since every vertex of an arborescence is reachable from its root); the docstring quotes lines 9996-9997 and states the reading of "distance". | Needed to state `prop_cycle_packing.step_choose_y` as the paper does ("at maximum distance from r") and its justification `prop_cycle_packing.step_farther`. |
| `IsLinkageAnswer` | New definition: the output specification of the algorithm of `prop:jrst-linkage` for fixed `k` and `w`, an answer function `ans D Y Θ Ω x y` that is `true` exactly when the prescribed disjoint paths exist, for every arboreal decomposition of width at most `w` and all vertices `x_i`, `y_i` of `D`. `prop_jrst_linkage`, whose text is unchanged, is the existence of such a function. | The decision algorithm of `thm:long-cycle-algorithm` calls the linkage algorithm (line 10257); a cited algorithm enters through a specification of its output. |
| `IsWidthTestOutcome` | Signature and specification changed: new argument `decomp`, the decomposition that the width test produces (a function of the digraph and of `q`); when no haven is reported, `decomp D q` is an arboreal decomposition of width at most `3q - 2` (before: some decomposition of this width exists). Docstring rewritten: the "required property" of `par:jrst-correctness` is not part of the model; it is what makes the algorithm of [Johnson2001, (4.4)] correct and polynomial as written (lines 10313-10317, 10384); no statement relates this model to the construction `WidthTestBuilds`, for which the property is proved. | The long-cycle algorithm runs the linkage algorithm on the decomposition produced by the width test (lines 10256-10257), so the model must name it. The earlier explanation of the property ("used only for the running time") was corrected after the review. |
| `LongCycleDecision` | Signature and body changed: new arguments `decomp` and `ans`; the second alternative for an enumerated family is that `ans`, applied to `D'`, to the decomposition `decomp D' (b+1)` and to the terminals, answers `true` (before: the condition `HasPrescribedLinkage D' t s` itself). Docstring rewritten. | Line 10257: "We then run the algorithm of prop:jrst-linkage with this decomposition". With the change, `prop_jrst_linkage` and `thm_long_cycle_algorithm.step_decomp_width` enter the correctness proof, as in the paper. |
| `CLMS22.IsHaven` | New definition: haven of order `k` in the sense of [CLMS22, Definition 2.9] (sizes compared in `ℤ`, the strong components of [CLMS22] read literally, `CLMS22.IsStrongComponent`). | Needed to state `CLMS22_thm_2_19` with the notions of its source, and for the identity of line 10197 (`sec_algorithms.clms_havens`). |

## lean/Paper/Defs/Prep.lean

| declaration | change | reason |
|---|---|---|
| `PrepInput.Xi` | Docstring only: the sentence "The relation is symmetric, so `fromRel` adds nothing" is replaced by: the symmetrization in `fromRel` adds nothing, and `fromRel` contributes the condition `s ≠ t` (the paper's "distinct i, j"). The definition is unchanged. | Imprecise sentence. |

## lean/Paper/Defs/Stage2.lean

| declaration | change | reason |
|---|---|---|
| `stage2SOf` | New definition: `stage2SOf r ℓ = (2r+1)ℓ + 4`, the formula for `s` of `def:closing-params` (line 6571) as a function of `r` and `ℓ`. | So that the sample of `fig:stage2-splice` (`fig_stage2_splice.caption_sample`) evaluates the definition of `s` used in the setting, instead of integer literals. |
| `Stage2Setting.s` | Body changed to `stage2SOf σ.r σ.ℓ`, which is definitionally equal to the former body `(2 * σ.r + 1) * σ.ℓ + 4`; docstring updated. | As above. |

## lean/Paper/Defs/Stage2b.lean

| declaration | change | reason |
|---|---|---|
| `LayoutParams.block`, `LayoutParams.band` | Docstrings only: for `block`, the remark "For p = 0 the value is that of p = 1" was false (truncated subtraction gives the empty interval `(base+1, base)`) and is corrected; the remark is moved to `band`, where it holds. The definitions are unchanged. | Wrong remark in a docstring. |

## lean/Paper/Defs/Stage3.lean

| declaration | change | reason |
|---|---|---|
| `IsAcyclicGrid` | Docstring only: the sentence "'acyclic' is part of the name only" is replaced: the definition does not require the union of the grid to be acyclic, and line 8123 states that this acyclicity, required in [ReedRST96], follows from (W1)-(W3), which is the claim `def_s3_grid.union_acyclic` (proved). The definition is unchanged. | Revision 1: the revised paper states the acyclicity of the union as a claim (line 8123). |

## lean/Paper/Defs/Stage3b.lean

| declaration | change | reason |
|---|---|---|
| `IsSubdivisionOf` | New definition: `D` is itself a subdivision of `F` (the conditions of `HasSubdivision`, and the vertices and arcs of `D` are exactly the branch vertices and the vertices and arcs of the subdivided paths); the docstring quotes line 3290. | Needed to state line 9865 as the paper says it ("the union ... is a subdivision of G_k"), not only as a containment. |

## lean/Paper/Defs/Time.lean

| declaration | change | reason |
|---|---|---|
| `IsSimpleAt` | Docstring only: line reference 4207 corrected to 4208. | Wrong line reference. |

## lean/Paper/Statements/Algorithms.lean

| declaration | change | reason |
|---|---|---|
| module docstring | Docstring only: the linkage algorithm enters through `IsLinkageAnswer` (its answer function) and the width test through `IsWidthTestOutcome` (what it reports and the decomposition it produces). | Follows the change of the model of Section 15 (see `IsWidthTestOutcome`, `IsLinkageAnswer` and `LongCycleDecision` in `lean/Paper/Defs/Main.lean`). |
| `prop_clms_width_test` | Docstring only: the model of the width test is a pair of functions satisfying `IsWidthTestOutcome`; the source statement is stated with the notions of [CLMS22], and the translation of line 10197 is `sec_algorithms.clms_havens`, `rem_clms.arboreal_iff` and `rem_clms.width_eq`. The Lean statement is unchanged. | Follows the restatement of `CLMS22_thm_2_19` and the change of the model. |
| `sec_algorithms.clms_havens` | New statement (lines 10197-10198): a function is a haven of order `k` in the sense of [CLMS22, Definition 2.9] with non-empty values on the sets of size at most `k - 1` if and only if it is a haven of order `k` of Section 15 (`IsHaven`). | The identity of line 10197, a claim of the paper, was only described in a docstring; it is now a hypothesis of the proof of `prop_clms_width_test`. |
| `prop_jrst_linkage` | Docstring only: without its time bound the output specification is met by a non-constructive decision, so the statement has no content beyond its steps; it is the existence of an answer function satisfying `IsLinkageAnswer`, written out; new paragraph "The width test run first": the required property of `par:jrst-correctness` makes the algorithm of [Johnson2001, (4.4)] correct and polynomial as written, plays no role in the output-only model, is proved for the construction `WidthTestBuilds` and is not part of `IsWidthTestOutcome` (no statement relates the two), and the proof takes `par_jrst_correctness.width_test_property` as an unused hypothesis because line 10221 invokes it. The Lean statement is unchanged. | Documentation asked for by the review of the running times; an earlier sentence ("concerns only the running time") was inaccurate. |
| `prop_jrst_linkage.step_width` | Statement changed to the new model of the width test: for every width test `(reportsHaven, decomp)`, if `D` has a vertex and no haven of order `w + 2`, then the test reports none and `decomp D (w + 2)` is an arboreal decomposition of width at most `3w + 4` (before: such a decomposition exists). | Change of `IsWidthTestOutcome`. |
| `thm_long_cycle_algorithm` | Statement changed to the new model: part 1 also asserts that a linkage algorithm `ans` with `IsLinkageAnswer k (3p(r)+1)` exists; parts 2 and 3 quantify over every width test `(reportsHaven, decomp)` and every such `ans`, with the decision `LongCycleDecision reportsHaven decomp k ans ℓ (p r)`. Docstring updated, with a new paragraph quoting the sentence of the introduction at line 352, which this statement also formalizes, and its readings. | Line 10257: the decision runs the algorithm of `prop:jrst-linkage` on the decomposition produced by the width test. The readings of line 352 were recorded only in the docstring of another declaration. |
| `thm_long_cycle_algorithm.step_decision_correct` | Statement changed to the new model: for every width test satisfying `IsWidthTestOutcome` and every `ans` satisfying `IsLinkageAnswer k (3b+1)`, the decision answers yes exactly when `D` contains `k` disjoint cycles of length at least `ℓ`. Docstring updated. | As for `thm_long_cycle_algorithm`. |
| `thm_long_cycle_algorithm.step_decomp_width` | Statement changed to the new model: when the test reports no haven of order `b + 1`, `decomp D' (b + 1)` is an arboreal decomposition of width at most `3b + 1` (before: such a decomposition exists). | As for `thm_long_cycle_algorithm`. |
| `thm_long_cycle_algorithm.step_dtw_Dprime` | New statement (line 10252): if `D'` has a haven of order `p(r) + 1`, then `p(r) ≤ dtw(D')`. | A step that the paper's proof states and uses had no statement of its own (it was folded into `step_haven_branch`). |
| `thm_long_cycle_algorithm.step_minor_of_subgraph` | New statement (line 10253): `D'` is a subgraph of `D`, and if `G_r` is a butterfly minor of `D'`, it is one of `D`. | As for `step_dtw_Dprime`. |
| `thm_long_cycle_algorithm.step_haven_branch` | Docstring only: names the two new steps, and the correspondence between the quoted sentences and the steps is corrected (first clause: `step_dtw_Dprime`; second clause: `thm:grid-main`, as `sec_main.grid_main_p` with `step_b_pos`; second sentence: `step_minor_of_subgraph`; third sentence: `step_grid_cycles` with `lem:butterfly-cycles`). The Lean statement is unchanged. | New steps; the correspondence was wrong. |
| `thm_long_cycle_algorithm.step_remark_direct` | Docstring only: why the algorithm of [Johnson2001, (4.8)] may be run directly on this decomposition (the required property, `par_jrst_correctness.width_test_property`, which concerns the correctness and the running time of that algorithm as written); the proof takes it as an unused hypothesis. The Lean statement is unchanged. | The remark at line 10258 invokes "the end of this section". |
| `thm_long_cycle_algorithm.step_no_correct` | Docstring only: the parenthetical remark now says that the linkage algorithm answers yes for such a family, and that this is used in `step_decision_correct`. The Lean statement is unchanged. | Follows the change of the model. |
| `par_jrst_correctness.refinement_is_decomp` | Docstring only: the paper gives no argument for this claim (it attributes the construction to the proof of [CLMS22, Theorem 2.17]); the hypotheses of its Lean proof are an argument of the formalization, modelled on that proof, and not a dependency stated by the paper. The Lean statement is unchanged. | Documentation of a tacit claim. |
| `par_jrst_correctness.step_cover` | New statement (line 10308): when a leaf of an arboreal decomposition is refined, the new bags are pairwise disjoint and their union is `Ω_y \ X`. | A step of the paper's description that later steps use (`step_theta_y`, `step_later_iterations`, `refinement_is_decomp`) was only a helper lemma, and a helper lemma must not state a claim of the paper. |

## lean/Paper/Statements/Anchor.lean

| declaration | change | reason |
|---|---|---|
| `item_H1` | Docstring only: the paragraph on the formalization now says that `R` is a finite family (only `R'` is assumed to be a linkage) and that conjuncts (2) and (3) do not assume `R` anchored, a slight generalization of the paper's wording, which implies it. The Lean statement is unchanged. | The docstring did not describe the Lean statement. |
| `lem_return.step_2` | Docstring only: "The case s = 0 is immediate" (line 5365) is covered by this step (vacuous hypothesis of Menger's theorem, empty linkage). The Lean statement is unchanged. | A trivial case of the proof is now listed with the step that covers it. |
| `lem_dense_anchored.step_pairs` | New statement (line 5419, "by the choice of H, at least δc\|H\| pairs in R×H meet"): in the setting of the lemma, with `H` the set of paths `Q` with `δc ≤ meetCount Q R`, `δ·c·|H| ≤ |meetPairs R H|` (in `ℝ`). | A step that the paper's proof states and uses had no statement of its own. |
| `lem_dense_anchored.step_2` | Docstring only: points to the new step `lem_dense_anchored.step_pairs`. The Lean statement is unchanged. | As for `step_pairs`. |

## lean/Paper/Statements/Chains.lean

| declaration | change | reason |
|---|---|---|
| module docstring | Docstring only: a new paragraph: the summary of `lem:prune` in the introduction of Section 5 (revised lines 4496-4497: some lines are deleted for each crosser, and "few lines are deleted in total over all crossers of a window") restates both conjuncts of `lem_prune` and has no statement of its own. | Revision 1: the authors revised lines 4496-4497. |
| module docstring | Docstring only: the paragraph on the summary of `lem:prune` in the introduction of Section 5 quotes the revised sentence of line 4497 ("Moreover, the total number of lines deleted over all crossers of a window is bounded independently of the number of these crossers."), and says that the bound `(w₀-1)|𝒴|²` of `lem_prune` on the total over the crossers of a window depends on `w₀` and on the number of lines, but not on the number of crossers; reading: the total is counted with multiplicity over the crossers, as in `lem:prune` and in its two applications (the number of distinct deleted lines is bounded as well). No statement changes. | Revision 2: the authors reworded line 4497. |

## lean/Paper/Statements/Density.lean

| declaration | change | reason |
|---|---|---|
| `item_dense_extension.inter` | New statement (line 4892); its docstring reads "intersections" on vertex sets, since (D1)-(D3) depend on the intersections only through their vertices (the form with arcs also holds). | A step that the paper's proof states and uses had no statement of its own; the reading is stated in the docstring. |
| `thm_density.D1_inputs` | New statement (the inputs of (D1)); the first vertex of `x[k₁]` and the last vertex of `x[k_{L-1}]` are asserted to exist, as the paper's sentence presupposes; the docstring attributes their existence to line 4762 (`sec_chains_clusters.pieces_nonempty`). | As above; a form quantifying over `head?` and `getLast?` would hold vacuously for an empty piece and be weaker than the paper's sentence. |
| `thm_density.sublevel_nested`, `thm_density.windows_disjoint`, `thm_density.nested_diff_order`, `thm_density.O3_union`, `thm_density.range_nobreak`, `thm_density.chosen_top_mean`, `thm_density.slot_alpha_contrib`, `thm_density.slot_alpha_covered`, `thm_density.slot_alpha_uncovered`, `thm_density.gap_windows`, `thm_density.D3_pieces`, `thm_density.D3_meet`, `thm_density.D3_others_miss`, `thm_density.D3_count`, `obs_dens_rows.mean` | New statements, each with a docstring (lines, quotation, formalization); no existing statement changed. The proofs of the claims that use them (the parts (D1) and (D3), the bounds of the slots, (O1)-(O3), the counts of ranges, the chosen ranges, `windows_span`, `item_dense_extension`, `obs_dens_rows`) take them as hypotheses. | Steps that the paper's proofs state and then use, and computed values and inequalities between parameters, are claims with statements of their own. |

## lean/Paper/Statements/Embed.lean

| declaration | change | reason |
|---|---|---|
| `lem_subcubic.step_sv`, `lem_subcubic.step_handshake` | New statements (line 6235): `s_v ≤ 3 + d_v`, and `∑_v d_v = 2|E(H)|` (an equality, as in the paper). | Steps stated and used by the proof of `lem_subcubic.counts` had no statements of their own. |
| `lem_subcubic.counts` | Docstring only: names the two new steps. The Lean statement is unchanged. | As above. |

## lean/Paper/Statements/Geo.lean

| declaration | change | reason |
|---|---|---|
| `thm_gdl.rows` | Statement strengthened: the conclusion "for some choice `𝒯'` of `n = n_A` top rows, `θ n_A |𝒱| ≤ |meetPairs 𝒯' 𝒱|`" is replaced by "`n = n_A`, a choice of `n` top rows exists, and every such choice satisfies the bound". Docstring updated. | The former statement was weaker than the paper's step: `obs:dens-rows` gives the bound for every choice of the `n_A` top rows (ties broken arbitrarily). |

## lean/Paper/Statements/Intro.lean

| declaration | change | reason |
|---|---|---|
| imports, module docstring | `import Paper.Defs.Main` added (for `pk` and `longCycleR`); the module docstring points to `sec_intro.long_cycle_width` and to the docstring of `thm_long_cycle_algorithm`, which quotes line 352. | For the new statement `sec_intro.long_cycle_width`. |
| `sec_intro.poly_dgt` | Docstring only: line references 318 and 304 corrected to 317 and 300. The Lean statement is unchanged. | Wrong line references. |
| `sec_intro.webs_questions.q62` | Docstring only: line reference 318 corrected to 317; new paragraph on degenerate truth (as literally stated, the proposition holds vacuously with `h = 8c` and `v = 2c`, so its truth does not depend on `thm:grid-main`; the proof follows the paper's justification). The Lean statement is unchanged. | Wrong line reference; the degenerate truth was not mentioned. |
| `sec_intro.long_cycle_width` | New statement (line 356): the width `3p(r) + 1` of the decomposition produced by the width test is bounded by a polynomial in `k + ℓ` (there is a real polynomial `Q` with `3p(longCycleR k ℓ) + 1 ≤ Q(k + ℓ)` for `k ≥ 1`, `ℓ ≥ 2`); the docstring quotes lines 352-356 and states the readings of line 352. | A claim of the introduction that no later result states had no statement (review of the running times). |
| `sec_intro_stages.good_routable` | Docstring only: (a) one plausible reading of the sentence, under which the gloss after "That is" would be equivalent to the definition, is false and is not ruled out by the text; this is recorded as a minor finding, and the Lean statement keeps the implication, which holds under both readings; (b) the statement uses the formal `IsGoodWLPath` (`w ≥ 1`) in place of the introduction's `IsIntroGoodWLPath`: the two agree for `w ≥ 1` (`sec_intro_stages.formal_defs`), and the claim is trivial for `w = 0`. The Lean statement is unchanged. | When only some plausible readings are true, that is a finding; the use of the formal definition was not stated. |
| `sec_intro.webs_questions.q64` | Statement changed: `HKMM26bQuestion64Yes` is replaced by `HKMM26bQuestion64YesRestricted` (the answer "yes" in the case `c ≥ h`). Docstring rewritten: the revised wording of lines 328-329, the question and the remark, the readings by reference to the definition (`c ≥ h`, `c = h = 0` included, after the review of the revision), the justification by `sec_intro.poly_dgt` and the restricted remark `sec_intro.webs_questions.q64_remark`, and one sentence on the previous version. | Revision 1: the revised paper restricts the claim to `c ≥ h`. The unrestricted claim was false (`Paper.Checks.sec_intro_webs_q64_false`) and had no proof. |
| `sec_intro.webs_questions.q64_remark` | New statement: `HasPolynomialDGT → HKMM26bQuestion64YesRestricted`, the remark of [HKMM26b, Section 6] for Question 6.4, restricted as the paper restricts its answer (line 328). The docstring quotes the paper and the remark, formalizes the hypothesis as for `Paper.Cited.HKMM26b_sec_6_remark`, explains why this is a claim of the paper and not a cited result (the source states the remark only without the restriction, and in that form it is false for Question 6.4; the restricted form is stated and argued nowhere), and outlines the Lean argument: a web in a cylindrical grid with cuts of arcs, its lifting through butterfly minors, the comparison of the two directed treewidths of lines 10077-10078, and (added after the review of the revision) the case `c = h = 0`. | Revision 1: the paper's justification of the restricted claim, "by a remark of [HKMM26b, Section 6]", is a claim of the paper and needs a proof in Lean. |
| `sec_intro.poly_dgt`, `sec_intro.webs_questions.q62` | Docstrings only: the quotations of line 328 follow the revised wording; the part about Question 6.4 is described as restricted (with `sec_intro.webs_questions.q64_remark`) instead of false. The Lean statements are unchanged. | Revision 1: revised line 328. |
| imports | `import Paper.Defs.Time` added (for `IsMinimalWrt`, until then available only through other imports). | Revision 2: the new statements use `def:minimal`. |
| `sec_intro.webs_questions.obs61` | New statement ([HKMM26b, Observation 6.1], cited at line 330, proved in Lean): for every `k ≥ 1`, `(obs61H k, obs61V k)` is a 2-horizontal web of [HKMM26b] in `G_{2k}` (`IsTwoHorizontalWebHKMM26b`) whose horizontal linkage is minimal with respect to the vertical paths (`IsMinimalWrt (linkGraph (obs61V k)) (obs61H k)`), with `k` horizontal and `k` vertical paths. The docstring quotes the observation and [HKMM26b, Definition 2.4] and explains why that definition is `def:minimal`; readings: the observation is formalized for the construction of its proof, which implies the source's statement, and for `k ≥ 1`. | Revision 2: the paper cites the observation at line 330 for its web; a cited result proved in Lean is a claim of the paper. |
| `sec_intro.webs_questions.grid_web_minimal` | New statement (line 330, first half): for every `k ≥ 1` and every `𝓗 ⊆ obs61H k`, `(𝓗, obs61V k)` is a 2-horizontal web of [HKMM26b] in `G_{2k}`, and `𝓗` is minimal with respect to the vertical paths. Readings: "keep only h horizontal paths" is read for any `h` of the `k` paths (which implies the reading "some `h` of them"), all vertical paths are kept, the 2-horizontality of the reduced web is tacit in the sentence and part of the statement, and the order `2k` of the grid is arbitrary (the proof of `sec_intro.webs_questions.q64_remark` chooses it). | Revision 2: new claim of line 330. |
| `sec_intro.webs_questions.grid_web_weakly_minimal` | New statement (line 330, second half): for every `k ≥ 1` and every `𝓗 ⊆ obs61H k`, `𝓗` is weakly `𝓗.card`-minimal with respect to the vertical paths (`IsWeaklyMinimalHKMM26b 𝓗 (linkGraph (obs61V k)) 𝓗.card`, [HKMM26b, Definition 2.5]). | Revision 2: new claim of line 330. |
| `sec_intro.webs_questions.obs26` | New statement ([HKMM26b, Observation 2.6], cited at line 330, proved in Lean): for every digraph `D`, every subgraph `H` of `D` and every linkage `𝓛` of `D` that is `H`-minimal, `𝓛` is weakly `𝓛.card`-minimal with respect to `H`. The docstring quotes the source and notes that the source's Menger's Theorem (its Theorem 2.2) assumes `|A| = |B|`, which its proof of the observation does not check, whereas `prop:menger` has no such hypothesis. | Revision 2: the paper cites the observation at line 330. |
| `sec_intro.webs_questions.q64`, `sec_intro.webs_questions.q64_remark` | Docstrings only. For `q64`, the sentence saying that neither the paper nor the source gives an argument for the restricted remark is replaced by the argument of line 330, with the new claims, and a pointer to `q64_remark` for the step that the paper leaves implicit. For `q64_remark`, the outline of the earlier Lean argument (a web in a cylindrical grid with arc-cut certificates, and trivial vertical paths for `c = h = 0`) is replaced by the paper's argument of lines 329-330, the two steps that it leaves implicit (the order of the grid, `k = h + v + 1` in the proof, so that `w(h, v, c) = p(2h + 2v + 2)`; the transfer from the butterfly minor `G_{2k}` to `D`) and the outline of the new Lean proof (the split web and the minimality of its horizontal paths lifted through butterfly minors with a fixed preimage of each arc, Observation 2.6 applied in `D`, `dtwHKMM26b ≤ dtw`, the case `h = 0` vacuous). After the review of the revision, the transfer is described as left tacit by the paper and supplied by the Lean proof, and the change in the order of the two steps of line 330 is explained. The Lean statements are unchanged. | Revision 2: the paper argues for the restricted remark at line 330. |
| `sec_intro.webs_questions.q62` | Docstring only: the vacuity of `HKMM26bQuestion62Yes` (true with `h = 8c` and `v = 2c`) is no longer said to be recorded as a finding. The Lean statement is unchanged. | Revision 2: the findings were reconsidered after the revision; the claim is true, and its proof follows the paper's justification. |
| `sec_intro_stages.good_routable` | Docstring only: the reading of "routed back" (lines 383-384) as one linkage of order `w`, false as an equivalence, is no longer recorded as a minor finding: the sentence begins with "That is" and restates the definition given in the sentence before it, which settles "routed back" in the sense of that definition. The Lean statement is unchanged. | Revision 2: the findings were reconsidered after the revision; a reading that the text settles is not a finding. |

## lean/Paper/Statements/Main.lean

| declaration | change | reason |
|---|---|---|
| `sec_main_younger.nu_le_tau.step_meets` | New statement (line 9967): every feedback vertex set meets every cycle of every packing. | The justification of `sec_main_younger.nu_le_tau`, stated and used, had no statement of its own. |
| `prop_cycle_packing.step_gamma`, `prop_cycle_packing.step_claim_normal` | Docstrings only: part (1) of `step_gamma` is the first part of `def_dtw.wd`; part (2) of `step_claim_normal` is `fig_normal.cycle_in_normal`. The Lean statements are unchanged. | Documentation of the claims that the proofs use. |
| `prop_cycle_packing.step_farther` | New statement (line 9997, "since z is farther from r than y"): for an arborescence `Y` with root `r` and an arc `yz`, `arcDist Y r y < arcDist Y r z`. | The justification that the paper gives for the acyclicity of `D[S ∩ V_z]` had no statement; it is a hypothesis of the proof of `step_choose_y`. |
| `prop_cycle_packing.step_choose_y` | Statement strengthened: the root `r` of `Y` is quantified (hypothesis `IsArborescence Y r`, "let r be the root of Y", line 9994), and the conclusion gains the conjunct that `y` is at maximum distance (`arcDist`) from `r` among the vertices `y'` with a cycle in `D[S ∩ V_{y'}]`; the former conclusion follows. Docstring rewritten. | The former statement was weaker than the paper's step (it dropped "at maximum distance from r"); the proof now follows the paper's choice. |
| `lem_butterfly_cycles.step_lift_out` | Docstring only: the vertices lie in those of `c` together with `v`. The Lean statement is unchanged. | Imprecise sentence. |
| `cor_younger.step_nu_le` | New statement (line 10046): for `k ≥ 2`, if `D` does not contain `k` disjoint cycles, then `ν(D) ≤ k - 1` (in `ℤ`). | A step stated and used by the proof had been folded into `cor_younger.step_bound`. |
| `cor_younger.step_bound` | Docstring only: names `cor_younger.step_nu_le`. The Lean statement is unchanged. | As above. |
| `prop_akkw` | Docstring only: `AKKW16_lem_4_2` is recorded for comparison only; `AKKW16_lem_4_2_bound` is described as the bound of the proof of [AKKW16, Lemma 4.2] and as the statement of [HKMM26b, Lemma 1.5] read with the standard butterfly minors, in agreement with the docstrings of `Paper.Cited`. The Lean statement is unchanged. | The docstrings disagreed. |
| `prop_akkw` | Docstring only: a new paragraph quotes line 10075 ("Here, we use butterfly minors as in `def:butterfly`, which agrees with [AKKW16, Definition 3.1]"): the H-models are defined with `IsButterflyMinor` (`def:butterfly`) here and in both cited statements; the agreement is a statement about the literature, checked (the comparison is in the docstring of `Paper.Cited.AKKW16_lem_4_2`). The Lean statement is unchanged. | Revision 1: new sentence at line 10075. |

## lean/Paper/Statements/PrelimDigraphs.lean

| declaration | change | reason |
|---|---|---|
| `obs_walk_path` | Docstring only: the source form of the observation is derived from `obs_walk_path.source` (for `u ≠ v`) and from the trivial path (for `u = v`), so the cited proposition is not an assumption. The Lean statement is unchanged. | As for `obs_walk_path.source`. |
| `obs_walk_path.source` | New statement (lines 3277-3282): the first sentence of [BangJensenG02, Proposition 1.4.1] in the form that the paper's remark describes: for a walk of `F` from `u` to `v` with `u ≠ v`, there is a path of `F` from `u` to `v` whose arcs are arcs of the walk; the docstring relates it to `Paper.Cited.BangJensenG02_prop_1_4_1`. | A cited result proved in Lean is a claim of the paper in `Paper.Statements`; the paper's proof of `obs:walk-path` uses it, and the proof of `obs_walk_path` takes it as a hypothesis. |
| `sec_prelim_digraphs.union_arcs` | Docstring only: the claim holds by unfolding `Digraph.biUnion` (proof `rfl`), and the defining equations `biUnion_verts` and `biUnion_arcs` of the helper library are unfoldings, used without the claim as a hypothesis. The Lean statement is unchanged. | Documentation of a definitional claim. |

## lean/Paper/Statements/PrelimGrid.lean

| declaration | change | reason |
|---|---|---|
| `prop_grid_lower_bound.step_contract` | Lean text: a second conjunct states that the underlying graph of the butterfly contraction of `uv` is the edge contraction of the underlying graph of `F` (the vertices other than `v`, `u` standing for the merged vertex, the images of the other edges, without loops or parallel edges); the first conjunct, the minor relation, is kept; docstring rewritten accordingly | the statement of the step said less than line 4036 ("every butterfly contraction becomes an edge contraction") |

## lean/Paper/Statements/PrelimWL.lean

| declaration | change | reason |
|---|---|---|
| `rem_restrict.step_disjoint`, `lem_reverse.step_disjoint` | New statements: the justifications of `rem:restrict` (line 3538, "these choices retain the disjointness conditions") and of `lem:reverse` (line 3547, "reversal preserves disjointness"). | Justified steps had no statements of their own. |
| `sec_prelim_wl.cluster_count` | Statement changed: stated for the clusters themselves, `(p.S '' Set.Icc a b).ncard = b - a + 1` for a path of well-linked sets `IsWLPath D p w a b`, and `(p.S '' Set.Iio ℓ).ncard = ℓ` for a cycle `IsWLCycle D p w ℓ` (before: counting indices only, `(Finset.Icc 0 ℓ).card = ℓ + 1` and, for `1 ≤ ℓ`, `(Finset.Icc 0 (ℓ - 1)).card = ℓ`). Docstring rewritten. | The former statement mentioned neither paths nor cycles of well-linked sets, nor that distinct indices give distinct clusters; the computed value is now stated for the objects that the paper counts. |
| `lem_s3_parts.step_uv_on_pieces`, `lem_s3_parts.step_subpath_in_Q` | New statements (lines 3719-3720, proof of `lem:s3-parts` (iii)): a vertex of `Q` in `D_{α_μ,β_μ}` lies on `L_μ`; `u` precedes `v` on `Q`, and `Q[u,v]` is an infix of `Q_{μ,ν}`. | Steps stated and used by the proof had been folded into its conclusion. |
| `lem_consecutive.source_false_case.reach` | Statement strengthened: an existence conjunct is added (every `x ∈ B_i` reaches some `y ∈ A_{i+1}` in the part, and at most one, as before); the docstring reads "reaches only one vertex" as "exactly one". | The former statement (at most one) was weaker than the paper's step. |

## lean/Paper/Statements/Prep.lean

| declaration | change | reason |
|---|---|---|
| `lem_prep_open_system.step_3` | Statement strengthened, with the same hypotheses: the conclusion "some S-T-linkage of order `g` meets `𝕎(U)` only at its ends" is replaced by "there is an S-T-linkage `R` of order `g` in `D_U = D - (𝕎(U) \ (S ∪ T))`, `linkTrim R S T` is an S-T-linkage of order `g` in `D_U`, and its paths meet `S ∪ T` and `𝕎(U)` only at their ends". Docstring rewritten. | The former conclusion was weaker than the paper's step. |
| `lem_prep_open_system.step_5_meet_Y`, `lem_prep_open_system.step_5_bad_pairs` | New statements (lines 5666-5669): when `|Y| < g`, at most `|Y|` ears of `Ear_x` meet `Y`, and, for adjacent `x`, `y` of `Ξ'`, fewer than `2Fg` pairs of `Ear_x × Ear_y` contain an ear that meets `Y`. | Steps stated and used had been folded into `lem_prep_open_system.step_5`. |
| `lem_prep_open_system.step_5` | Docstring only: points to the two new steps. The Lean statement is unchanged. | As above. |
| `lem_prep_open_system.step_8_ears_subpaths` | New statement (lines 5684-5685): distinct ears of a segment are subpaths of distinct paths of its back-linkage, whose paths start and end in `A`. | A step stated and used had been folded into `lem_prep_open_system.step_8`. |
| `lem_prep_open_system.step_8` | Docstring only: points to the new step. The Lean statement is unchanged. | As above. |
| `lem_prep_closed.step_4_on_segment` | New statement (line 5742): `s_b` lies on `W_b^+` and on `W_b`, and so does `s_b^-`. | A step stated and used had been folded into `lem_prep_closed.step_4`. |
| `lem_prep_closed.step_4` | Docstring only: points to the new step. The Lean statement is unchanged. | As above. |

## lean/Paper/Statements/Stage1.lean

| declaration | change | reason |
|---|---|---|
| `thm_core.part_core_1.n_ge_two` | New statement: `2 ≤ stage1N k` for `k ≥ 1` (line 6397, "since also n ≥ 2"). | An inequality between parameters that the proof states and uses had no statement. |
| `thm_core.part_core_1.prep`, `thm_core.part_core_2.fact_a`, `thm_core.part_core_2.fact_b` | Docstrings only: each names the new steps that it uses. The Lean statements are unchanged. | As for the new steps. |
| `thm_core.part_core_2.fact_a.inner_outside`, `thm_core.part_core_2.fact_a.copies`, `thm_core.part_core_2.fact_b.ends` | New statements (lines 6416-6419): no arc of `D'` enters a start copy or leaves an end copy, so that the inner vertices of the paths are original vertices outside `𝕏`; `f` identifies only the two copies of one vertex on `V(𝓕)` (stated for any family of paths indexed by `J`, without `I₁` and `I₂`, which enter only in the second half of the sentence and would make the hypotheses unsatisfiable); `st(R) ∈ S⁺`, `en(R) ∈ S⁻`, and the inner vertices of `R` avoid `𝕏`. | Steps of the proofs of facts (a) and (b), stated and used, had no statements of their own. |

## lean/Paper/Statements/Stage2a.lean

| declaration | change | reason |
|---|---|---|
| module docstring | Docstring only: a paragraph on the remarks of lines 6863, 7109, 7110 and 7119. Line 6863 describes the construction; the possibility remarks of lines 7109, 7110 and of the second half of line 7119 are claims proved by explicit instances in `Paper.Checks` (`fig_stage2_close_rows_repeat`, `fig_stage2_close_rows_other`, `sec_stage2_cuts_not_separating`), outside `Paper.Statements`, since the instances live in an explicit Stage 2 setting that no proof may import; the first half of line 7119, like line 7135, restates `lem_order_at_cut.iii`. | The status of these remarks was not recorded. |
| `eq_stage2_reserves.h_le_wp` | Docstring only: line reference 8040 corrected to 8041. The Lean statement is unchanged. | Wrong line reference. |
| `lem_spaced_routing.step_X_induction` | Docstring only: the base case is an application of fact (a), and the inductive step is `lem_spaced_routing.step_X_succ` (lines 6896-6900). The Lean statement is unchanged. | As for `step_X_succ`. |
| `lem_spaced_routing.step_X_succ` | New statement: the inductive step from `X_k` to `X_{k+1}` of the proof of `lem:spaced-routing` (lines 6896-6900), for every path in normal form. | A step that the proof states and uses had been folded into `step_X_induction`. |
| `fig_stage2_splice.caption_arc` | New statement (caption of `fig:stage2-splice` (b), line 7311): a transition `u⁺, v⁻` of `Δ` with `u` low and `v` high comes from the arc `[u, v]` of `P_m`. | A general assertion of a caption had no statement. |
| `fig_stage2_splice.caption_sample` | New statement: the computed values of the sample of `fig:stage2-splice` (a) for `r = 1`, `ℓ = 2` (`s = 10`, `J = [q, q+9]`, `q' = q + 7`, the interval `[q+2, q']` has `(2r+1)ℓ` indices, `2r + 1 = 3`), from `stage2SOf` and `q' = q + s - 3` (lines 7299, 7303); before, the values were only evaluated in `Paper.Checks`. | Computed values of the paper are claims. |

## lean/Paper/Statements/Stage2b.lean

| declaration | change | reason |
|---|---|---|
| `fig_stage2_return.order`, `fig_stage2_hole_web.order`, `fig_stage2_hole_web.pieces`, `fig_stage2_hole_web.misses` | Docstrings only: the line references of the captions are corrected. The Lean statements are unchanged. | Wrong line references. |
| `thm_hole.step_sweep_exists` | New statement (line 7661, "This vertex exists, since Q_W meets the chosen h0 paths of L"): a list containing a vertex of each of `h₀` distinct paths of `L` meets at least `h₀` paths of `L`. | A justified step of the proof of `thm:hole` was derived inside the proof of the theorem. |
| `thm_hole.step_common_type` | New statement (lines 7705-7706): every sweep of the common type meets `h₀` paths of `L'` and fewer than `h₀` paths of `Z*`. | As for `step_sweep_exists`. |

## lean/Paper/Statements/Stage3a.lean

| declaration | change | reason |
|---|---|---|
| `par_s3_reverse_orders.step_char`, `par_s3_reverse_orders.step_reverse` | New statements (lines 8217-8219): a partial matching from `a` to `b` is increasing exactly when any two of its pairs compare in the same way in both entries, and reversing both orders preserves this condition. | The justification of `par:s3-reverse-orders` ("Indeed, ...") had no statement; the proof of `par_s3_reverse_orders` takes both steps as hypotheses. |
| `obs_s3_blocks.step_linkages_disjoint` | Docstring only: names the two new steps. The Lean statement is unchanged. | As for the new steps. |
| `obs_s3_blocks.step_joint_parts`, `obs_s3_blocks.step_meet_blocks` | New statements (lines 8548-8549): disjointness of the parts `D_{β_ν,α_{ν+1}}`, whose consecutive intersections lie in `D^{ν+1}`; a vertex of a path of a joint linkage from `X` to `Y` that lies in `D^{ν+1}` is in `Y`, and one in `D^ν` is in `X`. | Steps stated and used had been folded into `obs_s3_blocks.step_linkages_disjoint`. |
| `fig_s3_marks` | Docstring only: a paragraph on the sentences of the caption that are not formalized on the sample data (the tracks drawn; "T_i meets each of them in a path", which is the definition of a clean column; the sentence on the connections, which is `lem_s3_assembly.step_connections` with `par_s3_between`). The Lean statement is unchanged. | The parts of the caption without a statement on the sample data were not recorded. |
| `def_s3_grid.union_acyclic` | New statement (line 8123, "In [ReedRST96], the union of the grid is also required to be acyclic, which follows from conditions (W1)-(W3)"): for every acyclic grid (`IsAcyclicGrid F K U Z`), the union of its rows and columns is acyclic (`IsAcyclic (gridUnion K U Z)`). The docstring states the readings ("the grid" is an acyclic grid of `def:s3-grid`, and the hypothesis is the whole definition) and the check of the attribution against [ReedRST96, Section 4] (a grid is a web, and condition (iii) of a web is that the union of its paths has no directed circuits). | Revision 1: new claim of the revised paper. |

## lean/Paper/Statements/Stage3b.lean

| declaration | change | reason |
|---|---|---|
| `item_s3_join_size.step_linkage` | New statement (line 8893): by `lem:consecutive`, the part `D_{g,h}` contains a linkage of order `r` from `a_g(X)` to `b_h(Y)` that realizes a bijection from `X` to `Y`. | A step stated and used had been folded into its conclusion. |
| `lem_s3_growth` | Docstring only: a paragraph assigning the sentences of the caption of `fig:s3-growth` to the steps of the proof. The Lean statement is unchanged. | The figure had no counterpart. |
| `lem_close_grid.step_suppress` | Statement strengthened: the conclusion "the ordinary grid is a butterfly minor of the union" is replaced by "the digraph obtained by the contractions is, up to isomorphism, the ordinary grid" (`∃ G, ButterflyContracts (retUnion K U Z R) G ∧ IsIso G (ordGrid K q π)`). Docstring: the sentence on the departure is removed and the reading of the clause on degrees added. | The former statement was weaker than the paper's step. |
| `lem_close_grid.step_staircase_is_path`, `lem_close_grid.step_staircases_disjoint`, `lem_close_grid.step_P_disjoint`, `lem_close_grid.step_P_misses` | Docstrings only: each names the new steps that it uses; for `step_staircases_disjoint`, the last sentence of the paragraph is split into the intermediate claim `step_vertical_horizontal` and this claim. The Lean statements are unchanged. | As for the new steps. |
| `lem_close_grid.step_staircase_monotone` | New statement (line 9812): both coordinates are non-decreasing along a staircase, and every arc increases one of them. | The clause was stated as a helper lemma, and a helper lemma must not state a claim of the paper; it is now a hypothesis of `step_staircase_is_path` and `step_cycle_order`. |
| `lem_close_grid.step_rows_distinct`, `lem_close_grid.step_phase_order`, `lem_close_grid.step_jump_position`, `lem_close_grid.step_later_phases` | New statements for the sentences of lines 9827-9833: the rows and the jump columns are distinct; the order of the phases; the position of the other staircases at a jump; the staircases `Q_s` with `s > k` in the later phases. | Steps stated by the proof had been folded into their conclusion. |
| `lem_close_grid.step_vertical_horizontal` | New statement (line 9834, first half: "no vertical piece of a staircase meets a horizontal piece of another one"), proved from `step_phase_order`, `step_jump_position` and `step_later_phases`; the docstring discusses the corner where a jump starts, which belongs to a horizontal piece and is covered by `step_rows_distinct`. | An intermediate conclusion that the paper states had been folded into `step_staircases_disjoint`. |
| `lem_close_grid.step_P_rows`, `lem_close_grid.step_high_staircases` | New statements for lines 9842 and 9849: the rows of the odd paths, and the position of the staircases `Q_s` with `s > k` with respect to the odd paths. | Steps stated by the proof had been folded into their conclusions. |
| `lem_close_grid.step_subdivision` | Statement strengthened: the second conjunct `HasSubdivision (cylGrid k) (cgUnion …)` is replaced by `IsSubdivisionOf (cylGrid k) (cgUnion …)` (the union is a subdivision of `G_k`, instead of containing one). Docstring updated. | The former statement was weaker than the paper's step (line 9865). |

## lean/Paper/Statements/Time.lean

| declaration | change | reason |
|---|---|---|
| module docstring | Docstring only: a paragraph on the sentences after `fig:residual-cycle`: lines 4476-4477 restate [KawarabayashiK15, Lemma 2.15] (`sec_time_cuts.kk15_lemma_2_15`); line 4478 describes its proof (the separator of step 1 of `lem:chain-of-cuts`); lines 4480-4481 are discussed at `lem_chain_of_cuts` and `lem_chain_of_cuts.step_2_topological_chain`; lines 4479, 4484 and 4485-4486 attribute results to other works and are not formalized. | The status of these sentences was not recorded. |
| `fig_separator_cut.minimal`, `fig_separator_cut.separator`, `fig_separator_cut.Z`, `fig_separator_cut.leaving`, `fig_separator_cut.cut`, `fig_residual_cycle.residual_cycle`, `fig_residual_cycle.rerouted_linkage`, `fig_residual_cycle.G_paths_excluded` | Docstrings only: the line references of the captions are corrected (most of them by one line); the docstring of `residual_cycle` points to `other_row`. The Lean statements are unchanged. (For `fig_separator_cut.Z` the corrected reference, lines 4335-4336 of the first version, is lines 4337-4338 of the current version; the difference from the tag `frozen-r0` shows it as a change from lines 4336-4337, the wrong reference of the original freeze.) | Wrong line references. |
| `lem_chain_of_cuts` | Docstring only: the reading of line 4480 is rewritten with three readings: (1) the loose reading, the conclusion of the lemma, which is chosen; (2) the literal reading about the chain that the lemma or its proof gives, which is false (`𝓡 = {(a,b), (c,d)}` with `G` empty; refutation `Paper.Checks.lem_chain_of_cuts_literal_chain_fails`) and is recorded as a minor finding; (3) the literal existential reading, which the paper does not prove, true on the example (`Paper.Checks.lem_chain_of_cuts_literal_chain_exists`) and on random instances (`tools/time_chain_literal_4479.py`). The Lean statement is unchanged. (The revision of the paper rewords line 4480 and resolves this finding; see the row of revision 1 below.) | When only some plausible readings are true, that is a finding. |
| `fig_residual_cycle.other_row` | New statement (caption, lines 4466 and 4470): the arcs of `G` that the residual cycle follows forward, the arcs of the rows that it follows backward, and the fact that the residual path runs backward along a row other than the row of `e`. | These sentences of the caption had no counterpart. |
| `lem_chain_of_cuts` | Docstring only: line 4480 is quoted in its revised wording ("By `lem:chain-of-cuts`, one nested chain of cuts separates the tail of every arc of 𝓡 outside G from its head, so that a single clock serves all these arcs") and read as the conclusion of the lemma; the discussion of the three readings of the previous wording, and of the minor finding, is removed; one sentence records the revision and points to `Paper.Checks` (which keeps the readings of the previous wording) and to `tools/time_chain_literal_4479.py`. The Lean statement is unchanged. | Revision 1: the authors revised line 4480, which resolves the finding on it. |

## Line references renumbered (revisions 1 and 2)

| files | change | reason |
|---|---|---|
| `lean/Paper/Cited/*.lean` | Docstrings only: after each revision, every reference to a line of `paper/main.tex` was renumbered to the revised paper. Revision 1: lines 329-4494 of the first version move by +1, lines 4495-8119 by +2, lines 8120-10070 by +3, and lines from 10071 on by +4 (the replaced lines 328, 608, 1655, 2924, 4478, 4494, 5512 keep their position at the start of their replacement). Revision 2: lines from 330 on of the version of revision 1 move by +1. No Lean text changed. | The revisions changed the line numbers of the paper: the first added four lines (lines 328-329, 4496-4497, 8123 and 10075 of the current version), the second one line (line 330; the deletion of the footnote at line 607 and the rewording of line 4497 change no line count). |
| `lean/Paper/Defs/*.lean` | Docstrings only: the same two renumberings of the references to lines of `paper/main.tex`. No Lean text changed. | As above. |
| `lean/Paper/Statements/*.lean` | Docstrings only: the same two renumberings of the references to lines of `paper/main.tex`. No Lean text changed. | As above. |
