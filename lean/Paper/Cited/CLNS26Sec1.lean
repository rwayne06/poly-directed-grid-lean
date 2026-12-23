import Paper.Defs.Intro
import Paper.Defs.Butterfly

/-!
# Cited remarks of the introduction

* [CLNS26, Section 1]: a cylindrical grid as a butterfly minor yields a bramble of congestion two
  (used at line 314 of the paper).
* [HKMM26b, Section 6]: a polynomial bound for the Directed Grid Theorem answers the questions 6.2
  and 6.4 of [HKMM26b] (used at line 328 of the paper). Only the half about Question 6.2 is kept: the
  half about Question 6.4 is false (`Paper.Checks.sec_intro_webs_q64_false`). The paper uses that half
  only in the case `c ≥ h`; this restricted form, which the source does not state, is the claim
  `Paper.Statements.sec_intro.webs_questions.q64_remark`, proved in Lean.

Both are remarks of the cited works, stated there without proof.
-/

namespace Paper.Cited

open Paper.Defs

/-- **Campos, Lopes, Nogueira and Sau [CLNS26], Section 1** (remark in the introduction, without
proof), as the source states it. Work: V. A. Campos, R. Lopes, R. Nogueira and I. Sau, *Polynomial
directed treewidth forces a large bramble with congestion two* (2026). Copy consulted: the arXiv
preprint arXiv:2610.13270v1 (Section 1, printed page 2,
page 3 of the PDF) and its LaTeX source `ccb-arxiv.tex`, l.173. Verbatim:

"On the other hand, `f_c(k)` exists and is upper bounded by `f_DGT(k)` for every `c ≥ 2`, as a
cylindrical grid of order `k` as a butterfly minor implies a bramble of size `k` and congestion `2`
in the original digraph."

The paper uses this remark at line 314 ("Note that every digraph containing a cylindrical grid of
order `k` as a butterfly minor has a bramble of size `k` and congestion `2` (see [CLNS26, Section
1])"), the claim `Paper.Statements.sec_intro.bramble_from_grid`.

The notions are those of the source, as Section 1 of the source defines them just before the cited
sentence: its brambles in digraphs (l.164, printed page 2: "a collection of strongly connected
subgraphs such that, for any `B_1,B_2 ∈ 𝓑`, `B_1` and `B_2` intersect or `D` contains an arc from
`V(B_1)` to `V(B_2)` and an arc from `V(B_2)` to `V(B_1)`"), their size and congestion (l.165: "The
*size*, *order*, and *congestion* of a bramble are defined as in the undirected case", with l.144,
printed page 1: "The *size* of a bramble is its number of elements", and l.147, printed page 1: "The
*congestion* of a bramble is the maximum number of subgraphs in `𝓑` which contain some vertex of
`G`"), and its strongly connected digraphs. They are formalized, with all readings, in
`Paper.Defs.HasBrambleCLNS26` and `Paper.Defs.IsStrongCLNS26`; in particular the congestion counts
the bags (subgraphs) containing a vertex, as l.147 says. The formal Definitions 3.1 and 3.2 of
Section 3 (printed pages 13-14) repeat these notions; their literal wording, which takes the
congestion of the set of vertex sets of the bags, is discussed in `Paper.Defs.HasBrambleCLNS26`. The
source does not define cylindrical grids or butterfly minors; it refers to the Directed Grid Theorem
of Kawarabayashi and Kreutzer [KawarabayashiK15], whose cylindrical grid "consists of `k` concentric
directed cycles and `2k` paths connecting the cycles in alternating directions" ([KawarabayashiK15],
arXiv:1411.5681v3, Section 1); these are the notions of the paper (`def:cyl-grid`, `def:butterfly`),
formalized by `cylGrid` and `IsButterflyMinor`.

Formalization: for every integer `k ≥ 2` and every digraph `D` that contains `G_k` as a butterfly
minor, `D` ("the original digraph") has a bramble in the sense of [CLNS26] of size `k` and congestion
at most `2`. The source states no range of `k`; the restriction `k ≥ 2` (the range for which the
paper defines `G_k`) makes the statement weaker than the source, not stronger. "Congestion `2`" is
read as "congestion at most `2`" (see `HasBrambleCLNS26`), again the weaker reading. -/
def CLNS26_sec_1_grid_bramble : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V),
    IsButterflyMinor (cylGrid k) D → HasBrambleCLNS26 D k 2

/-- **Hatzel, Kreutzer, Milani and Muzi [HKMM26b], Section 6** (remark in the conclusion, without
proof), restricted to its true half. Work: M. Hatzel, S. Kreutzer, M. G. Milani and I. Muzi, *Cycles of
Well-Linked Sets II: an Elementary Bound for the Directed Grid Theorem*. Copy consulted: the arXiv
preprint arXiv:2602.11716v1 (Section 6 "Conclusion",
printed page 43, which is page 43 of the PDF) and its LaTeX source
`journal-final.tex`, l.3308. Verbatim, after Questions 6.2 and 6.4:

"If there is a polynomial bound for the Directed Grid Theorem, the answer to both questions above is
“yes”."

The paper uses this remark at line 328 ("By a remark of [HKMM26b, Section 6], `thm:grid-main` also
answers their questions 6.2 and 6.4 on webs positively, where we restrict the answer to Question 6.4 to
the case `c ≥ h`"), the claims `Paper.Statements.sec_intro.webs_questions.q62` and
`Paper.Statements.sec_intro.webs_questions.q64`.

Formalization: only the half about Question 6.2 is taken: if `HasPolynomialDGT` holds, then
Question 6.2 has the answer "yes" (`HKMM26bQuestion62Yes`, formalized with the notions of [HKMM26b]:
its `2`-horizontal webs, weak `c`-minimality and cycles of well-linked sets; see its docstring for the
readings, in particular `w, ℓ, c ≥ 1`, which restrict the range of the question and so make this
statement weaker). This is weaker than the source's remark. The half about Question 6.4 is not taken,
because it is false as stated: the conclusion `HKMM26bQuestion64Yes` is refuted outright, without any
hypothesis (`Paper.Checks.sec_intro_webs_q64_false`: for `(h, v, c) = (2, 3, 1)`, no `2`-horizontal web
with `|𝓗| ≥ 2`, `|𝓥| ≥ 3` has `𝓗` weakly `1`-minimal with respect to `𝓥`, while the bidirected complete
digraphs have unbounded directed treewidth), and with the paper's `thm:grid-main` (which gives
`HasPolynomialDGT`) the full remark would be contradictory; see `HKMM26bQuestion64Yes`. The paper
restricts its answer to Question 6.4 to the case `c ≥ h`. The remark in this restricted form is stated
nowhere in [HKMM26b]; it is not a cited result here but the claim
`Paper.Statements.sec_intro.webs_questions.q64_remark`, proved in Lean. The half that is kept is true:
by [HKMM26b, Observation 6.3] (p.43), a `2`-horizontal web has a haven of order `min(|𝓗|, |𝓥|)`, hence directed
treewidth at least `min(|𝓗|, |𝓥|) - 1`, and the paper's Stages 1 and 2 then give the cycle of
well-linked sets with polynomial bounds (`HKMM26bQuestion62Yes`).

Reading of the hypothesis: "the Directed Grid Theorem" is the theorem of Kawarabayashi and Kreutzer,
as [HKMM26b] describes it (abstract, l.144-145: "In 2015, Kawarabayashi and Kreutzer proved the
Directed Grid Theorem [...] The theorem states that there is a function `f` such that every digraph of
directed treewidth `f(k)` contains a cylindrical grid of order `k` as a butterfly minor."), and "a
polynomial bound" for it is a polynomial `f`. We formalize the hypothesis as the paper states the theorem
(line 300: for every integer `k ≥ 2`, with `dtw` of `def:dtw` and the butterfly minors of
`def:butterfly`): `HasPolynomialDGT`. Comparison with the source's notions:
* Directed treewidth: [HKMM26b] works with the variant of its Definition 2.10 (`dtwHKMM26b`), which is
  at most `dtw` (line 10077 of the paper: every arboreal decomposition is a directed
  tree-decomposition of the same width). So the hypothesis with `dtw` implies the hypothesis with
  `dtwHKMM26b`, and the formalized statement is weaker than the one with `dtwHKMM26b`.
* Range of `k`: the source states no range. Cylindrical grids of order `0` and `1` (the empty digraph
  and a cycle of length `2` with two trivial paths, by [HKMM26b, Definition 2.11]) are degenerate: the
  empty digraph is a butterfly minor of every digraph, and a cycle of length `2` is a butterfly minor
  of every digraph that has a cycle, hence of every digraph of positive directed treewidth. So a
  polynomial bound for `k ≥ 2` gives one for all `k` (take `p(k)^2 + 1`), and the restriction does not
  strengthen the statement.
* Butterfly minors: [HKMM26b] (p.8) describes the contraction of an arc `(u,v)` as adding the arcs from
  the in-neighbours of `u` and to the out-neighbours of `v`, which, read literally, drops the other
  arcs at `u` and `v`; the theorem it refers to (Kawarabayashi and Kreutzer) is stated with the
  standard butterfly minors of the paper's `def:butterfly`, which we use. -/
def HKMM26b_sec_6_remark : Prop :=
  HasPolynomialDGT → HKMM26bQuestion62Yes

end Paper.Cited
