import Paper.Defs.Intro
import Paper.Defs.DTW
import Paper.Defs.Butterfly
import Paper.Defs.Packing
import Paper.Defs.Main
import Paper.Defs.Time
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Basic.Real.Basic

/-!
# Claims of the introduction (Section 1, lines 290-507)

The theorems `thm:grid-main`, `thm:intro-stage1`, `thm:intro-stage2`, `thm:intro-stage3`, and the
claims of the introduction that are not restatements of later results. The claims of the
introduction that restate later results (Younger's conjecture with a polynomial bound, the
packing-covering bounds, the algorithm for long cycles, the lower bound, the cited propositions
listed in `sec:intro-uses`) are formalized under the labels of those results; the bound on the width
in the sketch of the long-cycle algorithm (line 356), which no later result states, is
`sec_intro.long_cycle_width`, whose docstring also records the readings of line 352 (the sentence of
line 352 itself is formalized by `thm_long_cycle_algorithm`, whose docstring quotes it with the same
readings).

Notation used in the formalization of the `O(·)` bounds: an `O`-bound with an explicit range is the
existence of a constant `C` such that the bound holds with the factor `C` at every point of the
range (see the docstrings for why this is the reading of the text).
-/

namespace Paper.Statements

open Paper.Defs

/-- Line 314 (`sec:intro`, unlabelled claim): "Note that every digraph containing a cylindrical grid
of order `k` as a butterfly minor has a bramble of size `k` and congestion `2` (see [CLNS26,
Section 1])."

Formalization: for every integer `k ≥ 2` and every digraph `D` that contains `G_k` (`cylGrid k`) as a
butterfly minor, `D` has a bramble of size `k` and congestion `2` (`HasBramble D k 2`: `k` distinct
strongly connected subgraphs of `D`, any two of which meet or are joined by an arc of `D` in each
direction, such that every vertex lies in at most two of them; definition of line 312).

Readings: `k ≥ 2`, the range for which the paper defines the cylindrical grid of order `k`
(`def:cyl-grid`: "Let `k ≥ 2` be an integer"); "a cylindrical grid of order `k`" is `G_k`, since all
cylindrical grids of order `k` are isomorphic (l.3995-3997) and butterfly minors are taken up to
isomorphism (`def:butterfly`); the bramble lives in `D` itself ("has a bramble"). The paper gives no
proof and refers to [CLNS26, Section 1], which states the fact in one clause without proof
(`Paper.Cited.CLNS26_sec_1_grid_bramble`). -/
def sec_intro.bramble_from_grid : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V),
    IsButterflyMinor (cylGrid k) D → HasBramble D k 2

/-- `thm:grid-main` (lines 320-323, "A polynomial Directed Grid Theorem"): "There exists a function
`f : ℕ → ℕ` with `f(k) = O(k^{20 031 568})` such that, for every integer `k ≥ 2`, any digraph `D`
with `dtw(D) ≥ f(k)` contains the cylindrical grid of order `k` as a butterfly minor." (Line 322 is
a LaTeX comment and is not part of the paper.)

Formalization: there are a function `f : ℕ → ℕ` and a constant `C ∈ ℕ` with
`f(k) ≤ C · k^20031568` for every integer `k ≥ 2`, such that for every integer `k ≥ 2` and every
digraph `D` with `dtw(D) ≥ f(k)`, the cylindrical grid `G_k` (`cylGrid k`) is a butterfly minor of `D`.

Readings:
* `O(·)`: the text does not say whether `O` is meant as `k → ∞` or uniformly on `k ≥ 2`. For a
  function `ℕ → ℕ` the two readings are equivalent: if `f(k) ≤ C k^d` for all `k ≥ k₀`, then
  `f(k) ≤ C' k^d` for all `k ≥ 2` with `C' = max(C, f(2), …, f(k₀))`, since `k^d ≥ 1`. A real
  constant can be replaced by its ceiling, so a natural constant `C` is no restriction. The values
  `f(0)` and `f(1)` are not constrained, as the theorem concerns only `k ≥ 2`; whether `ℕ` contains
  `0` is irrelevant.
* `dtw` is integer-valued (`dtw(D) = -1` for the digraph without vertices, `def:dtw`), and
  `dtw(D) ≥ f(k)` is compared in `ℤ`.
* "the cylindrical grid of order `k`" is `G_k` (`def:cyl-grid`): the paper writes `G_k` for it after
  showing that any two cylindrical grids of order `k` are isomorphic (l.3995-3998), and butterfly
  minors are defined up to isomorphism (`def:butterfly`).
* "any digraph `D`": a digraph on an arbitrary vertex type `V` (with decidable equality).
The paper's proof (Section 14) shows the theorem with `f = p` on `k ≥ 2`, the polynomial of
`eq:pk`; that form, used by the later results, is the separate claim `sec_main.grid_main_p`. -/
def thm_grid_main : Prop :=
  ∃ f : ℕ → ℕ, (∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → f k ≤ C * k ^ 20031568) ∧
    ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V),
      (f k : ℤ) ≤ dtw D → IsButterflyMinor (cylGrid k) D

/-- Line 317 (`sec:intro`, unlabelled claim): "In this paper we show that `f` can be chosen to be a
polynomial, by proving the following result." Here `f` is the function of the Directed Grid Theorem
as stated at line 300 ("there is a function `f : ℕ → ℕ` such that, for every integer `k ≥ 2`, every
digraph of directed treewidth at least `f(k)` contains the cylindrical grid of order `k` as a butterfly
minor").

Formalization: `HasPolynomialDGT`: there is a polynomial `p` (real coefficients) such that, for every
integer `k ≥ 2`, every digraph `D` with `dtw(D) ≥ p(k)` contains `G_k` as a butterfly minor. The claim
is used at line 328 ("`thm:grid-main` also answers their questions 6.2 and 6.4 on webs positively"),
through the remark of [HKMM26b, Section 6] whose hypothesis is "a polynomial bound for the Directed Grid
Theorem" (`sec_intro.webs_questions.q62`, with the cited remark; `sec_intro.webs_questions.q64`, the
answer to Question 6.4 restricted to `c ≥ h`, with the remark in this restricted form,
`sec_intro.webs_questions.q64_remark`). The readings (coefficient ring, comparison in `ℝ`) are those of
`HasPolynomialDGT`. -/
def sec_intro.poly_dgt : Prop := HasPolynomialDGT

/-- Line 328 (`sec:intro`, unlabelled claim), the part about Question 6.2: "By a remark of [HKMM26b,
Section 6], `thm:grid-main` also answers their questions 6.2 and 6.4 on webs positively, where we
restrict the answer to Question 6.4 to the case `c ≥ h`."

The sentence asserts two answers; each is a claim of its own: this one (Question 6.2) and
`sec_intro.webs_questions.q64` (Question 6.4, restricted to `c ≥ h`), because the two parts rest on
different forms of the remark: the source's remark for Question 6.2, and for Question 6.4 a restricted
form that the source does not state (`sec_intro.webs_questions.q64_remark`).

The question, verbatim from the source (M. Hatzel, S. Kreutzer, M. G. Milani, I. Muzi, *Cycles of
Well-Linked Sets II: an Elementary Bound for the Directed Grid Theorem* [HKMM26b], copy consulted:
arXiv:2602.11716v1, Section 6 "Conclusion", printed page 43; LaTeX source
`journal-final.tex` l.3273-3275), Question 6.2: "Are there polynomials `h, v` such that every
2-horizontal web `(𝓗, 𝓥)` where `𝓗` is weakly `c`-minimal with respect to `𝓥` with `|𝓗| ≥ h(w, ℓ, c)`
and `|𝓥| ≥ v(w, ℓ, c)` contains a cycle of well-linked sets of length `ℓ` and width `w`?"
The remark (l.3308, p.43): "If there is a polynomial bound for the Directed Grid Theorem, the answer to
both questions above is “yes”."

Formalization of the claim: Question 6.2 has the answer "yes" (`HKMM26bQuestion62Yes`, with the
notions of [HKMM26b]: `2`-horizontal webs, weak `c`-minimality and its cycles of well-linked sets; all
readings are stated there, in particular `w, ℓ, c ≥ 1`). The attribution of the remark to [HKMM26b] is
a statement about the literature and is not formalized. The paper's justification is `thm:grid-main`
in the form "`f` can be chosen to be a polynomial" (`sec_intro.poly_dgt`, line 317) together with the
cited remark, of which only the half about Question 6.2 is kept as a cited result
(`Paper.Cited.HKMM26b_sec_6_remark`; the half about Question 6.4 is false as the source states it, see
`HKMM26bQuestion64Yes`, and the paper uses it only in the restricted form
`sec_intro.webs_questions.q64_remark`). Neither the paper nor [HKMM26b] gives an argument for the
remark; for Question 6.2 one is sketched in the docstring of `HKMM26bQuestion62Yes`.

Degenerate truth: as literally stated (the polynomials `h, v` may depend on `c`), the proposition
`HKMM26bQuestion62Yes` holds vacuously, with `h = 8c` and `v = 2c`, since no `2`-horizontal web with `𝓗`
weakly `c`-minimal has `|𝓥| ≥ 2c` and `|𝓗| ≥ 8c` (see `HKMM26bQuestion62Yes`). The claim is therefore true, but its truth does not depend on `thm:grid-main`; the Lean
proof follows the paper's justification (`sec_intro.poly_dgt` and the cited remark). -/
def sec_intro.webs_questions.q62 : Prop := HKMM26bQuestion62Yes

/-- Lines 328-329 (`sec:intro`, unlabelled claim), the part about Question 6.4: "By a remark of
[HKMM26b, Section 6], `thm:grid-main` also answers their questions 6.2 and 6.4 on webs positively, where
we restrict the answer to Question 6.4 to the case `c ≥ h`. This question asks for a web with at least
`h` horizontal paths, which form a weakly `c`-minimal linkage with respect to its vertical paths (see
[HKMM26b, Definition 2.5])."

The question, verbatim from the source ([HKMM26b], copy consulted: arXiv:2602.11716v1,
Section 6 "Conclusion", printed page 43; LaTeX source `journal-final.tex`
l.3304-3306), Question 6.4: "Is there a polynomial `w` such that every digraph `D` with
`dtw(D) ≥ w(h, v, c)` contains a 2-horizontal web `(𝓗, 𝓥)` where `𝓗` is weakly `c`-minimal with
respect to `𝓥` with `|𝓗| ≥ h` and `|𝓥| ≥ v`?" The remark (l.3308, p.43): "If there is a polynomial
bound for the Directed Grid Theorem, the answer to both questions above is “yes”."

Formalization of the claim: Question 6.4 has the answer "yes" in the case `c ≥ h`
(`HKMM26bQuestion64YesRestricted`, with the notions of [HKMM26b]: `2`-horizontal webs, weak
`c`-minimality and its directed treewidth `dtwHKMM26b`). The readings are stated there: one polynomial
for all triples `(h, v, c)` with `c ≥ h` (`c = h = 0` included), and the sentence of line 329 read as a
description of the question, which also asks that the web be `2`-horizontal and that `|𝓥| ≥ v`. The
attribution of the remark to [HKMM26b] is a statement about the literature and is not formalized.

The paper's justification is `thm:grid-main` in the form "`f` can be chosen to be a polynomial"
(`sec_intro.poly_dgt`, line 317) together with the remark of [HKMM26b, Section 6], restricted to
`c ≥ h` (`sec_intro.webs_questions.q64_remark`). As the source states it, the remark is false for
Question 6.4: `Paper.Checks.sec_intro_webs_q64_false` refutes the unrestricted answer
(`HKMM26bQuestion64Yes`) at `(h, v, c) = (2, 3, 1)`, a case with `c < h`. The restricted form is stated
nowhere in [HKMM26b]; it is the claim `sec_intro.webs_questions.q64_remark`, proved in Lean. The paper
argues for it at line 330, in the cylindrical grid: "If we keep only `h` horizontal paths of the web
that they construct in a cylindrical grid [HKMM26b, Observation 6.1], then these paths form a minimal
linkage with respect to the vertical paths, which is weakly `h`-minimal by [HKMM26b, Observation 2.6]"
(the claims `sec_intro.webs_questions.obs61`, `sec_intro.webs_questions.grid_web_minimal`,
`sec_intro.webs_questions.grid_web_weakly_minimal` and `sec_intro.webs_questions.obs26`). The step from
the cylindrical grid, a butterfly minor of `D`, to `D` itself is left implicit; see
`sec_intro.webs_questions.q64_remark`. (Earlier versions of the paper claimed the unrestricted answer,
which is false, and then the restricted answer without an argument.) -/
def sec_intro.webs_questions.q64 : Prop := HKMM26bQuestion64YesRestricted

/-- Line 328 (`sec:intro`, unlabelled claim), the justification of the part about Question 6.4: "By a
remark of [HKMM26b, Section 6], `thm:grid-main` also answers their questions 6.2 and 6.4 on webs
positively, where we restrict the answer to Question 6.4 to the case `c ≥ h`." The remark ([HKMM26b],
copy consulted: arXiv:2602.11716v1, Section 6 "Conclusion", printed page 43;
LaTeX source `journal-final.tex` l.3308), stated after Questions 6.2 and 6.4: "If there is a
polynomial bound for the Directed Grid Theorem, the answer to both questions above is “yes”."

Formalization: the remark for Question 6.4, restricted as the paper restricts it: if there is a
polynomial bound for the Directed Grid Theorem (`HasPolynomialDGT`), then Question 6.4 has the answer
"yes" in the case `c ≥ h` (`HKMM26bQuestion64YesRestricted`). The hypothesis is formalized as for the
cited half of the remark about Question 6.2 (`Paper.Cited.HKMM26b_sec_6_remark`, whose docstring
compares it with the notions of the source: the Directed Grid Theorem with the paper's `dtw`, the
range `k ≥ 2` and the butterfly minors of `def:butterfly`).

This is a claim of the paper, not a cited result. The source states the remark without the
restriction, and in that form it is false for Question 6.4: its conclusion `HKMM26bQuestion64Yes` is
refuted outright (`Paper.Checks.sec_intro_webs_q64_false`), so that together with `thm:grid-main` the
source's remark would be contradictory. The restricted form is stated nowhere in [HKMM26b].

The paper's argument (lines 329-330): Question 6.4 "asks for a web with at least `h` horizontal paths,
which form a weakly `c`-minimal linkage with respect to its vertical paths (see [HKMM26b, Definition
2.5]). If we keep only `h` horizontal paths of the web that they construct in a cylindrical grid
[HKMM26b, Observation 6.1], then these paths form a minimal linkage with respect to the vertical paths,
which is weakly `h`-minimal by [HKMM26b, Observation 2.6]." That is: with the polynomial bound, `D`
contains the cylindrical grid `G_{2k}` as a butterfly minor; in `G_{2k}`, `h` of the `k` horizontal
paths of the web of [HKMM26b, Observation 6.1] (`sec_intro.webs_questions.obs61`), with its `k`
vertical paths, form a `2`-horizontal web whose horizontal paths are minimal
(`sec_intro.webs_questions.grid_web_minimal`), hence weakly `h`-minimal
(`sec_intro.webs_questions.obs26`, `sec_intro.webs_questions.grid_web_weakly_minimal`), hence weakly
`c`-minimal for `c ≥ h` (a separator of size at most `h - 1` has size at most `c - 1`). Two steps are
left implicit:
* the order of the grid: `k ≥ max(h, v)` is needed (the web has `k` vertical paths and `k` horizontal
  paths, of which `h` are kept), and a polynomial `w` results if `k` is chosen linear in `h` and `v`
  (the proof takes `k = h + v + 1`, so that `w(h, v, c) = p(2h + 2v + 2)` for the polynomial `p` of the
  hypothesis);
* the step from the butterfly minor `G_{2k}` to `D`: that `D` itself contains a `2`-horizontal web with
  the same numbers of paths whose horizontal paths are weakly `c`-minimal with respect to its vertical
  paths. The paper (like [HKMM26b]) leaves this transfer tacit, as the usual use of a butterfly minor.
  The Lean proof supplies it (`Paper.Lib.WebMinimal`): the paths and the web structure lift through
  butterfly contractions as in `lem:butterfly-cycles`, and the minimality of the horizontal paths lifts
  when every path through a contracted vertex is lifted by a choice of the preimages of its arcs that
  does not depend on the path (every linkage of the union of the lifted paths then projects to a
  linkage of the union of the paths of the minor). The order of the two steps of line 330 is changed
  in the proof: minimality is lifted to `D` and [HKMM26b, Observation 2.6] is applied in `D`, since
  weak minimality has no direct lifting argument; `grid_web_weakly_minimal` (Observation 2.6 in the
  grid, as line 330 states it) is proved separately.
The Lean proof follows line 330 and supplies the second step: the web of the grid, in a form that
splits every path into two disjoint pieces, together with the minimality of its horizontal paths
(`sec_intro.webs_questions.grid_web_minimal`), is lifted to `D` through subgraphs, isomorphisms and
single butterfly contractions, with a fixed preimage of each arc; [HKMM26b, Observation 2.6]
(`sec_intro.webs_questions.obs26`) is then applied in `D` rather than in the grid (weak minimality has no
direct lifting argument); and `dtwHKMM26b ≤ dtw` is the comparison stated at lines 10077-10078. In the
case `h = 0` (in particular `c = h = 0`) no horizontal path is kept and the conditions on `𝓗` hold
vacuously. -/
def sec_intro.webs_questions.q64_remark : Prop := HasPolynomialDGT → HKMM26bQuestion64YesRestricted

/-- [HKMM26b, Observation 6.1] (arXiv:2602.11716v1, Section 6, printed page 42;
LaTeX source `journal-final.tex` l.3247-3250), cited at line 330 ("the web that they construct in a
cylindrical grid [HKMM26b, Observation 6.1]"). The source's statement, verbatim: "Every cylindrical
grid of order `2k` contains a 2-horizontal web `(𝓗, 𝓥)` where `𝓗` is minimal with respect to `𝓥` and
`|𝓗| = k = |𝓥|`." Its proof is quoted in the docstring of `Paper.Defs.obs61Hor`.

"Minimal" is [HKMM26b, Definition 2.4] (printed page 7; l.455-459): "Let `D` be a digraph, `H ⊆ D` be a
subgraph, and `𝓛` be a linkage of order `k`. `𝓛` is *minimal with respect to `H`*, or *`H`-minimal*,
if for all arcs `e ∈ ⋃_{L∈𝓛} E(L) ∖ E(H)` there is no `Start(𝓛)`-`End(𝓛)`-linkage of order `k` in the
graph `(𝓛 ∪ H) - e`." This is the paper's `def:minimal` (lines 4063-4067) in other words: `Start(𝓛)`,
`End(𝓛)` are the sets of first and last vertices, an `A`-`B`-linkage of [HKMM26b] (p.7) is a linkage
whose paths start in `A` and end in `B`, as in the paper, `⋃_{L∈𝓛} E(L)` is `E(𝓛)`, and "of order `k`"
with `k = |𝓛|` is "of order `|𝓡|`". So it is formalized by the paper's notion `IsMinimalWrt`, with
respect to the subgraph `D(𝓥)` formed by the vertical paths (`linkGraph 𝓥`; "with respect to `𝓥`" for
a linkage `𝓥` means with respect to this subgraph, as in the paper's `def:minimal`).

Formalization: for every `k ≥ 1`, the web constructed in the proof (`obs61H k`, `obs61V k`; readings
of the construction in the docstrings of `obs61Hor` and `obs61Ver`) is a `2`-horizontal web of
[HKMM26b] in `G_{2k}` (`cylGrid (2 * k)`, `IsTwoHorizontalWebHKMM26b`) whose horizontal linkage is
minimal with respect to its vertical paths, with `k` horizontal and `k` vertical paths.

Readings: the paper uses the construction ("the web that they construct"), so the observation is
formalized for the web of the proof; this implies the source's statement for `G_{2k}`, and for every
cylindrical grid of order `2k`, since all of them are isomorphic to `G_{2k}` (l.3995-3998). Order
`2k ≥ 2`, that is `k ≥ 1`, as `def:cyl-grid` requires order at least `2`. A cited result proved in Lean
is a claim of the paper (PROMPT, section 3); the source asserts the minimality with "Hence" and no
argument, and the Lean proof gives one (a cut argument: every arc of a horizontal path goes from a
level `l + 1` to the level `l`, while the arcs of the vertical paths never decrease the level). -/
def sec_intro.webs_questions.obs61 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    IsTwoHorizontalWebHKMM26b (cylGrid (2 * k)) (obs61H k) (obs61V k) ∧
      IsMinimalWrt (linkGraph (obs61V k)) (obs61H k) ∧ (obs61H k).card = k ∧ (obs61V k).card = k

/-- Line 330 (`sec:intro`, unlabelled claim), first half: "If we keep only `h` horizontal paths of the
web that they construct in a cylindrical grid [HKMM26b, Observation 6.1], then these paths form a minimal
linkage with respect to the vertical paths".

Formalization: for every `k ≥ 1` and every set `𝓗` of horizontal paths of the web of [HKMM26b,
Observation 6.1] in `G_{2k}` (`𝓗 ⊆ obs61H k`, so `h = |𝓗|`), the kept paths `𝓗` and all the vertical
paths `obs61V k` form a `2`-horizontal web of [HKMM26b] in `G_{2k}` (`IsTwoHorizontalWebHKMM26b`), and
`𝓗` is minimal with respect to the vertical paths ([HKMM26b, Definition 2.4], which is the paper's
`def:minimal`, `IsMinimalWrt`, with respect to `D(𝓥) = linkGraph (obs61V k)`; see
`sec_intro.webs_questions.obs61`).

Readings:
* "keep only `h` horizontal paths": any `h` of the `k` horizontal paths, `0 ≤ h ≤ k` (the universal
  reading; the reading "some `h` of them" is implied by it). The vertical paths are all kept: the
  sentence removes horizontal paths only.
* That the kept paths and the vertical paths still form a `2`-horizontal web is tacit in the sentence
  (it is what Question 6.4 asks for, line 329): the decompositions of the paths restrict. It is part of
  the formal statement.
* "a cylindrical grid" of [HKMM26b, Observation 6.1] has order `2k`; `G_{2k}` as in `obs61`. The order
  `2k` is not specified at line 330; here it is arbitrary (`k ≥ 1`), and `q64_remark` chooses it.
* "minimal" is not inherited by sublinkages in general, so the claim is about the construction, not a
  consequence of the statement of [HKMM26b, Observation 6.1]; the Lean proof uses the cut argument of
  `obs61` for every set of kept paths. -/
def sec_intro.webs_questions.grid_web_minimal : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ 𝓗 : Finset (List (ℕ × ℕ)), 𝓗 ⊆ obs61H k →
    IsTwoHorizontalWebHKMM26b (cylGrid (2 * k)) 𝓗 (obs61V k) ∧
      IsMinimalWrt (linkGraph (obs61V k)) 𝓗

/-- Line 330 (`sec:intro`, unlabelled claim), second half: "If we keep only `h` horizontal paths of the
web that they construct in a cylindrical grid [HKMM26b, Observation 6.1], then these paths form a
minimal linkage with respect to the vertical paths, which is weakly `h`-minimal by [HKMM26b,
Observation 2.6]."

Formalization: for every `k ≥ 1` and every set `𝓗 ⊆ obs61H k` of horizontal paths of the web of
[HKMM26b, Observation 6.1] in `G_{2k}`, `𝓗` is weakly `|𝓗|`-minimal with respect to the vertical paths
(`IsWeaklyMinimalHKMM26b 𝓗 (linkGraph (obs61V k)) 𝓗.card`, [HKMM26b, Definition 2.5]).

Readings: "which" refers to the minimal linkage formed by the `h` kept paths, and `h = |𝓗|`; the
readings of "keep only `h` horizontal paths" are those of `sec_intro.webs_questions.grid_web_minimal`.
The justification is the first half of the sentence and [HKMM26b, Observation 2.6]
(`sec_intro.webs_questions.obs26`). -/
def sec_intro.webs_questions.grid_web_weakly_minimal : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ 𝓗 : Finset (List (ℕ × ℕ)), 𝓗 ⊆ obs61H k →
    IsWeaklyMinimalHKMM26b 𝓗 (linkGraph (obs61V k)) 𝓗.card

/-- [HKMM26b, Observation 2.6] (arXiv:2602.11716v1, printed page 8; LaTeX source
`journal-final.tex` l.473-477), cited at line 330 ("which is weakly `h`-minimal by [HKMM26b,
Observation 2.6]"). Verbatim: "Let `H` be a subgraph of a digraph `D` and let `𝓛` be a linkage which is
`H`-minimal. Then `𝓛` is weakly `|𝓛|`-minimal with respect to `H`."

Formalization: for every digraph `D`, every subgraph `H` of `D` and every linkage `𝓛` of `D` that is
`H`-minimal ([HKMM26b, Definition 2.4], which is the paper's `def:minimal`, `IsMinimalWrt`; see
`sec_intro.webs_questions.obs61`), `𝓛` is weakly `|𝓛|`-minimal with respect to `H` ([HKMM26b,
Definition 2.5], `IsWeaklyMinimalHKMM26b`, whose readings are stated there).

Readings: "a linkage" is a linkage of `D`, as in the setting of Definitions 2.4 and 2.5 ("A linkage `𝓛`
in a digraph `D`"). The source proves the observation with its Menger's Theorem (Theorem 2.2, which
assumes `|A| = |B|`, a hypothesis that its application to `V(L_1)` and `V(L_2)` does not check; the
paper's `prop:menger` has no such hypothesis). A cited result proved in Lean is a claim of the paper
(PROMPT, section 3); its Lean proof follows the source's proof. -/
def sec_intro.webs_questions.obs26 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D H : Digraph V) (𝓛 : Finset (List V)),
    H.IsSubgraph D → IsLinkage D 𝓛 → IsMinimalWrt H 𝓛 → IsWeaklyMinimalHKMM26b 𝓛 H 𝓛.card

/-- Line 335 (`sec:intro`, unlabelled claim): "In [HKMM26a, Question 10.1], the authors asked
whether a polynomial bound exists. We answer this question affirmatively by showing that every
digraph `D` satisfies `τ(D) ≤ ν(D) f(ν(D)+1)`, where `f` is the polynomial that we construct in
`sec:main` to prove `thm:grid-main`."

The question, verbatim from the source (M. Hatzel, S. Kreutzer, M. Garlet Milani and I. Muzi,
*Cycles of Well-Linked Sets I: an Elementary Bound for Directed Cycle Packing* [HKMM26a], copy
consulted: arXiv:2404.19222v3, Question 10.1, printed page 61; LaTeX source
`journal-final.tex` l.4220-4222): "Is there a polynomial
`p` such that, for every digraph `D`, there are `k` pairwise vertex-disjoint cycles in `D` or there is
some `X ⊆ V(D)` of size at most `p(k)` such that `D − X` is acyclic?"

Formalization of the claim that the answer is "yes": there is a polynomial `p` with real
coefficients such that, for every `k ∈ ℕ` and every digraph `D`, either `D` has `k` pairwise disjoint
cycles (`IsCyclePacking` with `k` cycles), or `D` has a feedback vertex set `X` (`X ⊆ V(D)` and
`D − X` acyclic, `IsFeedbackVertexSet`) with `|X| ≤ p(k)`.

Readings: `k` ranges over all natural numbers (it is implicitly universally quantified in the
question; for `k = 0` the first alternative always holds). The existence of such a polynomial does
not depend on the coefficient ring (`ℕ`, `ℤ`, `ℚ` or `ℝ`): for `k ≥ 0`, `p(k) ≤ Σ_i |p_i| k^i`, and
rounding up the coefficients gives a polynomial with natural coefficients. Digraphs, cycles and
vertex-disjointness are those of the paper (Section 3.1); the source also excludes loops and
parallel arcs (`journal-final.tex` l.560: "by definition of digraphs, we remove duplicated arcs and
loops"). The inequality `τ(D) ≤ ν(D) p(ν(D)+1)` by which the paper answers the question is the
second assertion of `cor:younger` (`Paper.Statements.cor_younger`); this statement is the answer to
the question itself, in its own form. -/
def sec_intro.younger_answers_q10_1 : Prop :=
  ∃ p : Polynomial ℝ, ∀ k : ℕ, ∀ (V : Type) [DecidableEq V] (D : Digraph V),
    (∃ C : Finset (List V), IsCyclePacking D C ∧ C.card = k) ∨
      ∃ X : Finset V, IsFeedbackVertexSet D X ∧ (X.card : ℝ) ≤ p.eval (k : ℝ)

/-- Line 356 (`sec:intro`, unlabelled claim), in the sketch of the algorithm of
`thm:long-cycle-algorithm` (lines 352-356): "For instance, for fixed `k` and `ℓ`, we can find `k` disjoint
directed cycles of length at least `ℓ` in a digraph with `n` vertices, or decide that none exist, in time
`n^{O(kℓ+f(r))}`, where `r = max{2,k,⌈ℓ/2⌉}` and `f` is the polynomial above (see
`thm:long-cycle-algorithm`). Indeed, we try every family of `k` disjoint paths with `ℓ` vertices each, and
we delete their inner vertices. We then run the test for directed treewidth of [CLMS22, Theorem 2.19] on
the remaining digraph. ... Otherwise, the test gives an arboreal decomposition of the remaining digraph of
width bounded by a polynomial in `k+ℓ`, and we use it in a linkage algorithm ..."

Formalization of the claim of line 356: when the test does not report a haven of order `b+1`, with
`b = p(r)`, the decomposition it gives has width at most `3(b+1)-2 = 3b+1`; this is the step
`thm_long_cycle_algorithm.step_decomp_width` of Section 15 (line 10256). What the introduction adds, and
what no later statement says, is that this width is bounded by a polynomial in `k+ℓ`: there is a
polynomial `Q` with real coefficients such that `3p(r)+1 ≤ Q(k+ℓ)` for all integers `k ≥ 1`, `ℓ ≥ 2`, with
`r = longCycleR k ℓ = max{2, k, ⌈ℓ/2⌉}` and `p = pk` (`eq:pk`).

Readings of lines 352-356 (the sentence at line 352 is a restatement of `thm:long-cycle-algorithm`, and
its algorithm, output and correctness are formalized there; the docstring of `thm_long_cycle_algorithm`
quotes it and repeats these readings): "for fixed `k` and `ℓ`" is read on the
range `k ≥ 1`, `ℓ ≥ 2` of `thm:long-cycle-algorithm`, to which the sentence refers; `f` is the polynomial
`p` of `eq:pk` ("the polynomial that we construct in `sec:main`", line 339); the time bound
`n^{O(kℓ+f(r))}` is a running time and is not formalized (PROMPT section 7). The cases outside this range
reduce to it: for `k = 0` the empty family is a solution, and for `ℓ ≤ 1` the question is the one for
`ℓ = 2` with the same `r = max{2, k}` (every cycle has length at least `2`, Section 3.1, and
`⌈ℓ/2⌉ ≤ 1`): for every `ℓ ≤ 2` both ask for `k` pairwise disjoint cycles, which for `ℓ = 2` is the first
half of `sec_algorithms.cycle_packing_l2`. The "polynomial in `k+ℓ`" has real coefficients; the
coefficient ring does not matter, since the bound is monotone in the polynomial (as in
`HasPolynomialDGT`). -/
def sec_intro.long_cycle_width : Prop :=
  ∃ Q : Polynomial ℝ, ∀ k ℓ : ℕ, 1 ≤ k → 2 ≤ ℓ →
    3 * (pk (longCycleR k ℓ) : ℝ) + 1 ≤ Q.eval ((k + ℓ : ℕ) : ℝ)

/-- Lines 383-384 (`sec:intro-stages`, unlabelled claim): "The path is *good* if `B(S_ℓ)` is
well-linked to `A(S_0)` in the whole digraph. That is, the end of the path can be routed back to its
beginning, but the paths that do so may meet the clusters and the linkages arbitrarily."

Formalization: for every good path of well-linked sets of width `w` and length `ℓ` in `D` (clusters
`S_0, …, S_ℓ`; `IsGoodWLPath D p w 0 ℓ`), the digraph `D` has a `B(S_ℓ)`-`A(S_0)`-linkage of order
`w`. No condition relates this linkage to the clusters or the linkages of the path.

Readings: "the end of the path" is the outer interface `B(S_ℓ)` and "its beginning" is `A(S_0)`
(l.382). The sentence glosses the definition given just before it, which fixes the notion "good"; its
mathematical content is what it says about good paths. "Can be routed back" has two plausible senses:
(a) in the sense of the definition being glossed (every subset of `B(S_ℓ)` can be linked to every
subset of `A(S_0)` of the same size), under which "That is" is an exact reformulation and the claim is
the definition itself; (b) there is one linkage in `D` from all of `B(S_ℓ)` to `A(S_0)`, of order
`w = |B(S_ℓ)| = |A(S_0)|`. We formalize (b) as a consequence of goodness (the case `X' = B(S_ℓ)`,
`Y' = A(S_0)` of well-linkedness), which is the content common to both senses and is what the paper
uses (for example in `thm:closing`). Read as an equivalence, (b) would be false, even for the outer
interfaces of a path of well-linked sets. Counterexample with `ℓ = 0`, `w = 3`: the cluster `S_0` has
the vertices `A(S_0) = {a_1,a_2,a_3}`, `B(S_0) = {b_1,b_2,b_3}` and the arcs `a_2b_1`, `a_2b_2`,
`b_1b_3` and all arcs from `a_1` and from `a_3` to `B(S_0)`, and `D` is `S_0` with the further arcs
`b_1a_1`, `b_2a_2`, `b_3a_3`. Then `A(S_0)` is well-linked to `B(S_0)` in `S_0`, and `D` has a
`B(S_0)`-`A(S_0)`-linkage of order `3`, but `{b_1,b_2}` cannot be linked to `{a_1,a_3}` in `D` (every
path leaving `b_2` passes through `a_2` and then through `b_1`), so the path is not good
(`Paper.Checks.IntroAux.good_routable_converse_fails`). The text does not rule out this reading: "That
is" normally introduces a restatement, and the paper uses "route back" for a single linkage (line 1320,
"it remains to route back from its last cluster to its first one"). This reading is not taken: the sentence
begins with "That is" and restates the definition given in the sentence before it (`B(S_ℓ)` well-linked to
`A(S_0)`), which settles "routed back" in the sense of that definition. The Lean statement keeps the implication from goodness to one linkage,
which holds under both senses. The second half of the sentence says that no disjointness from the path
is required, which is reflected by the absence of such a condition.

The statement uses the formal notion `IsGoodWLPath` of `def:wl-path`, which requires `w ≥ 1`, in place of
the introduction's own notion `IsIntroGoodWLPath` (line 383), which states no range for `w`. The choice
does not change the truth value: for `w ≥ 1` the two notions agree (`sec_intro_stages.formal_defs`), and
for `w = 0` the claim for the introduction's notion holds trivially, with the empty linkage. -/
def sec_intro_stages.good_routable : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ : ℕ),
    IsGoodWLPath D p w 0 ℓ → ∃ R : Finset (List V), IsXYLinkage D (p.B ℓ) (p.A 0) R ∧ R.card = w

/-- Line 388 (`sec:intro-stages`, unlabelled claim): "We illustrate these three notions in
`fig:ov-paths` of `sec:overview`, and we give their formal definitions in `sec:prelim-wl`."

Formalization: the formal definitions of Section 3.3 (`def:wl-path`, `def:wl-cycle`: `IsWLPath`,
`IsGoodWLPath`, `IsWLCycle`) define the three notions described in lines 379-387 (paths, good paths
and cycles of well-linked sets, in the wording of the introduction: `IsIntroWLPath`,
`IsIntroGoodWLPath`, `IsIntroWLCycle`). For every width `w ≥ 1`, every length `ℓ`, and every choice of
clusters, interfaces and linkages `p` (clusters numbered from `0`, as in the introduction): `p` is a
path of well-linked sets of width `w` and length `ℓ` in `D` in the sense of the introduction if and
only if it is one in the sense of `def:wl-path`; likewise for good paths, and for cycles of
well-linked sets of width `w` and length `ℓ` (`def:wl-cycle`).

Readings: the "three notions" are those defined in the two preceding paragraphs (paths, good paths,
cycles of well-linked sets; the notions of linkage, well-linkedness and linked set of lines 375-377
have literally the formal wording and the same Lean definitions). The comparison is made on the
range of the formal definitions, `w ≥ 1` (`def:wl-path`, `def:wl-cycle`); the introduction states no
range. For cycles, both definitions require `ℓ ≥ 1` (the `ℓ` clusters `S_0, …, S_{ℓ-1}`), so at `ℓ = 0`
both sides of the third equivalence are false and no hypothesis on `ℓ` is needed. The illustration
in `fig:ov-paths` belongs to Section 2, which is not formalized (SCOPE). -/
def sec_intro_stages.formal_defs : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ : ℕ), 1 ≤ w →
    (IsIntroWLPath D p w ℓ ↔ IsWLPath D p w 0 ℓ) ∧
    (IsIntroGoodWLPath D p w ℓ ↔ IsGoodWLPath D p w 0 ℓ) ∧
    (IsIntroWLCycle D p w ℓ ↔ IsWLCycle D p w ℓ)

/-- `thm:intro-stage1` (lines 396-404, "Stage 1, simplified"): "There exists a function
`g : ℕ × ℕ → ℕ` with `g(w, ℓ) = O(w^{4512} ℓ^{5164})` such that, for all integers `w, ℓ ≥ 1`, any
digraph `D` with `dtw(D) ≥ g(w, ℓ)` contains a good path of well-linked sets of width `w` and length
`ℓ`." (Lines 398-403 are LaTeX comments and are not part of the paper.)

Formalization: there are a function `g` (curried, `ℕ → ℕ → ℕ`, for `ℕ × ℕ → ℕ`) and a constant
`C ∈ ℕ` with `g(w,ℓ) ≤ C · w^4512 · ℓ^5164` for all integers `w, ℓ ≥ 1`, such that for all integers
`w, ℓ ≥ 1`, every digraph `D` with `dtw(D) ≥ g(w,ℓ)` (compared in `ℤ`) contains a good path of
well-linked sets of width `w` and length `ℓ` (`HasGoodWLPath`, clusters `S_0, …, S_ℓ`).

Readings: the text does not specify the meaning of the two-variable `O`. We formalize the uniform
reading on the stated range `w, ℓ ≥ 1`, with one constant for all such `w, ℓ`. It implies the
asymptotic readings (as `w` and `ℓ` both tend to infinity, or as `max(w, ℓ)` tends to infinity, on
`w, ℓ ≥ 1`), and the readings that include `w = 0` or `ℓ = 0` only constrain the values of `g` there,
which the statement leaves free (they can be set to `0`). The full version `thm:stage1` gives the
uniform form (with `ℓ + 4 ≤ 5ℓ`, see `thm_intro_stage1.step_O_bound`). "Good path of well-linked
sets" is `def:wl-path` (the introduction's description agrees with it, `sec_intro_stages.formal_defs`);
`dtw` as in `thm_grid_main`. -/
def thm_intro_stage1 : Prop :=
  ∃ g : ℕ → ℕ → ℕ,
    (∃ C : ℕ, ∀ w ℓ : ℕ, 1 ≤ w → 1 ≤ ℓ → g w ℓ ≤ C * w ^ 4512 * ℓ ^ 5164) ∧
    ∀ w ℓ : ℕ, 1 ≤ w → 1 ≤ ℓ → ∀ (V : Type) [DecidableEq V] (D : Digraph V),
      (g w ℓ : ℤ) ≤ dtw D → HasGoodWLPath D w ℓ

/-- Tacit step of the proof of `thm:intro-stage1` (line 397, with the bound of `thm:stage1`,
lines 6325-6326, "`t_P(w,ℓ) ≤ 6·2^{54126} w^{4512} ℓ^{2100} (ℓ+4)^{3064}`"). The paper gives no
separate proof of the simplified Stage 1 (line 422 refers to the full version); the passage from the
bound of the full version to `O(w^{4512} ℓ^{5164})` is the inequality
`6·2^{54126} w^{4512} ℓ^{2100} (ℓ+4)^{3064} ≤ 6·2^{54126}·5^{3064} w^{4512} ℓ^{5164}` for all integers
`w, ℓ ≥ 1`, which follows from `ℓ + 4 ≤ 5ℓ` and `2100 + 3064 = 5164`. The constant `6·2^{54126}·5^{3064}`
is the one that this argument gives; the paper does not state it. -/
def thm_intro_stage1.step_O_bound : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 1 ≤ ℓ →
    6 * 2 ^ 54126 * w ^ 4512 * ℓ ^ 2100 * (ℓ + 4) ^ 3064 ≤
      6 * 2 ^ 54126 * 5 ^ 3064 * w ^ 4512 * ℓ ^ 5164

/-- `thm:intro-stage2` (lines 406-413, "Stage 2, simplified"): "There exist two functions
`w', ℓ' : ℕ × ℕ → ℕ` with `w'(w, ℓ) = O(w^{29} ℓ^{30})` and `ℓ'(w, ℓ) = O(w^{23} ℓ^{24})` such that the
following holds for all integers `w ≥ 1` and `ℓ ≥ 2`. Every digraph `D` containing a good path of
well-linked sets of width at least `w'(w, ℓ)` and length at least `ℓ'(w, ℓ)` contains a cycle of
well-linked sets of width `w` and length `ℓ`." (Lines 409-412 are LaTeX comments.)

Names: the paper's functions `w'` and `ℓ'` are called `wthr` and `ℓthr` here (thresholds), because
the paper also uses `w'`, `ℓ'` for other objects (the width and length of the given path in
`thm:closing`, and the one-variable polynomials of `eq:main-wl`); the width and the length of the
given good path, which the theorem does not name, are `w₁` and `ℓ₁`.

Formalization: there are functions `wthr, ℓthr : ℕ → ℕ → ℕ` (curried) and constants `C, C'` with
`wthr(w,ℓ) ≤ C · w^29 · ℓ^30` and `ℓthr(w,ℓ) ≤ C' · w^23 · ℓ^24` for all integers `w ≥ 1`, `ℓ ≥ 2`, such
that for all integers `w ≥ 1`, `ℓ ≥ 2`, every digraph `D` and all integers `w₁ ≥ wthr(w,ℓ)`,
`ℓ₁ ≥ ℓthr(w,ℓ)`: if `D` contains a good path of well-linked sets of width `w₁` and length `ℓ₁`, then `D`
contains a cycle of well-linked sets of width `w` and length `ℓ` (`HasWLCycle`, `def:wl-cycle`).

Readings: the `O`-bounds are read uniformly on the range `w ≥ 1`, `ℓ ≥ 2` of the theorem, as for
`thm_intro_stage1` (the full version `thm:closing` states its `Θ`-bounds "with absolute constants, for
all integers `w ≥ 1` and `ℓ ≥ 2`"); the values of the functions outside this range are left free.
"Width at least `w'(w,ℓ)` and length at least `ℓ'(w,ℓ)`": some width `w₁ ≥ w'(w,ℓ)` and some length
`ℓ₁ ≥ ℓ'(w,ℓ)` (a path of well-linked sets has width at least `1` by `def:wl-path`). -/
def thm_intro_stage2 : Prop :=
  ∃ wthr ℓthr : ℕ → ℕ → ℕ,
    (∃ C : ℕ, ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → wthr w ℓ ≤ C * w ^ 29 * ℓ ^ 30) ∧
    (∃ C : ℕ, ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → ℓthr w ℓ ≤ C * w ^ 23 * ℓ ^ 24) ∧
    ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → ∀ (V : Type) [DecidableEq V] (D : Digraph V) (w₁ ℓ₁ : ℕ),
      wthr w ℓ ≤ w₁ → ℓthr w ℓ ≤ ℓ₁ → HasGoodWLPath D w₁ ℓ₁ → HasWLCycle D w ℓ

/-- `thm:intro-stage3` (lines 415-420, "Stage 3, simplified"): "There exist two functions
`w : ℕ → ℕ` and `ℓ : ℕ → ℕ` with `w(k) = O(k^{20})` and `ℓ(k) = O(k^{58})` such that the following
holds for every integer `k ≥ 2`. Every digraph containing a cycle of well-linked sets of width at
least `w(k)` and length at least `ℓ(k)` contains the cylindrical grid of order `k` as a butterfly
minor." (Lines 418-419 are LaTeX comments.)

Names: the paper's functions `w` and `ℓ` are called `wthr` and `ℓthr` here, because `w` and `ℓ`
denote widths and lengths elsewhere in the introduction; the width and the length of the given cycle,
which the theorem does not name, are `w₁` and `ℓ₁`.

Formalization: there are functions `wthr, ℓthr : ℕ → ℕ` and constants `C, C'` with
`wthr(k) ≤ C · k^20` and `ℓthr(k) ≤ C' · k^58` for every integer `k ≥ 2`, such that for every integer
`k ≥ 2`, every digraph `D` and all integers `w₁ ≥ wthr(k)`, `ℓ₁ ≥ ℓthr(k)`: if `D` contains a cycle of
well-linked sets of width `w₁` and length `ℓ₁` (`HasWLCycle`), then `G_k` (`cylGrid k`) is a butterfly
minor of `D`.

Readings: `O` on `k ≥ 2`, which is equivalent to `O` as `k → ∞` (see `thm_grid_main`); the values at
`k ∈ {0, 1}` are left free. "The cylindrical grid of order `k`" is `G_k`, as in `thm_grid_main`. -/
def thm_intro_stage3 : Prop :=
  ∃ wthr ℓthr : ℕ → ℕ,
    (∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → wthr k ≤ C * k ^ 20) ∧
    (∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ℓthr k ≤ C * k ^ 58) ∧
    ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V) (w₁ ℓ₁ : ℕ),
      wthr k ≤ w₁ → ℓthr k ≤ ℓ₁ → HasWLCycle D w₁ ℓ₁ → IsButterflyMinor (cylGrid k) D

end Paper.Statements
