import Paper.Defs.Main
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Claims of Section 15 (`sec:algorithms`, main.tex lines 10174-10390)

Havens and the width test, the linkage algorithm, the algorithm for packing long cycles
(`thm:long-cycle-algorithm`) and the paragraph on the correctness of [Johnson2001, (4.4)]
(`par:jrst-correctness`, `fig:jrst-example`).

Running times are not formalized (PROMPT section 7): for each algorithm, the statements below say what
it outputs and why the output is correct, and they formalize the counts of steps and the arithmetic of
the exponents that the paper states. A cited algorithm enters through a specification of its output:
the width test of `prop:clms-width-test` through `IsWidthTestOutcome` (what it reports and the
decomposition it produces), and the linkage algorithm of `prop:jrst-linkage` through `IsLinkageAnswer`
(its answer function).
-/

namespace Paper.Statements

open Paper.Defs Polynomial

/-! ### Havens and the width test -/

/-- `prop:haven-dtw` (lines 10188-10191; [Johnson2001, (3.1)]): "Let `q ≥ 0` be an integer. If a digraph
`D` has a haven of order `q`, then `dtw(D) ≥ q-1`." Formalization: `q ∈ ℕ`, the comparison in `ℤ`. The
source statement is `Paper.Cited.Johnson2001_3_1`. -/
def prop_haven_dtw : Prop :=
  ∀ (q : ℕ) (V : Type) [DecidableEq V] (D : Digraph V), HasHaven D q → (q : ℤ) - 1 ≤ dtw D

/-- `prop:clms-width-test` (lines 10193-10195; [CLMS22, Theorem 2.19]): "There is an algorithm that,
given a digraph `D` on `n ≥ 1` vertices and an integer `q ≥ 1`, runs in time `2^{O(q log q)} n^{O(1)}` and
either correctly reports that `D` has a haven of order `q` or produces an arboreal decomposition of `D` of
width at most `3q-2`."

Formalization of the output (the running time is not formalized): for every digraph `D` with at least
one vertex and every integer `q ≥ 1`, `D` has a haven of order `q` or an arboreal decomposition of width
at most `3q - 2` (in `ℤ`). An algorithm with this output is modelled in the later statements by any
pair of functions satisfying `IsWidthTestOutcome` (a predicate "reports a haven" and the decomposition
produced); such a pair exists by this statement. The source statement is `Paper.Cited.CLMS22_thm_2_19`,
stated with CLMS22's own notions; the translation is line 10197 (`sec_algorithms.clms_havens`,
`rem_clms.arboreal_iff`, `rem_clms.width_eq`). -/
def prop_clms_width_test : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), D.verts.Nonempty → ∀ q : ℕ, 1 ≤ q →
    HasHaven D q ∨ ∃ Y Θ Ω, IsArborealDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω ≤ 3 * (q : ℤ) - 2

/-- Lines 10197-10198: "The havens of [CLMS22, Definition 2.9] are those defined above, ... Here, as in our
definition, strong components are non-empty, as [CLMS22, Proposition 2.12], which is our `prop:haven-dtw`,
requires."

Formalization: for every digraph `D`, integer `k ≥ 0` and function `β`, `β` is a haven of order `k` in the
sense of [CLMS22, Definition 2.9] (`CLMS22.IsHaven`: `|Z| ≤ k - 1`, CLMS22's strong components) whose values
on the sets `Z` with `|Z| ≤ k - 1` are non-empty (strong components read as non-empty, line 10198) if and
only if `β` is a haven of order `k` in the sense of Section 15 (`IsHaven`). Reading: without the
non-emptiness the identity fails, since CLMS22's literal definition of strong components makes the empty
set the strong component of a digraph without vertices: on the digraph with one vertex `v`, `β(∅) = {v}`,
`β({v}) = ∅` is a haven of order `2` of [CLMS22, Definition 2.9] read literally, but not a haven (see also
`sec_algorithms.nonempty_components_required`). -/
def sec_algorithms.clms_havens : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (k : ℕ) (β : Finset V → Finset V),
    (CLMS22.IsHaven D k β ∧ ∀ Z, Z ⊆ D.verts → (Z.card : ℤ) ≤ (k : ℤ) - 1 → (β Z).Nonempty) ↔
      IsHaven D k β

/-- Line 10198: "Here, as in our definition, strong components are non-empty, as [CLMS22, Proposition
2.12], which is our `prop:haven-dtw`, requires."

Formalization of "requires": with the alternative convention, in which the vertexless digraph `D - V(D)`
would have the empty set as a strong component (`IsHavenEmptyAllowed`), `prop:haven-dtw` fails: some
digraph (on vertices in `ℕ`) has such a "haven" of order `2` but `dtw(D) < 2 - 1`. -/
def sec_algorithms.nonempty_components_required : Prop :=
  ∃ (D : Digraph ℕ) (β : Finset ℕ → Finset ℕ), IsHavenEmptyAllowed D 2 β ∧ dtw D < 2 - 1

/-- Lines 10203-10204: "In the proof of `thm:long-cycle-algorithm`, we run the width test of
`prop:clms-width-test` with `q = p(r)+1`, where `r ≥ 2` is the integer defined in the statement of that
theorem. If it reports a haven of order `p(r)+1`, then the input digraph contains `G_r` as a butterfly
minor by `prop:haven-dtw`, `thm:grid-main`." Formalization: for every integer `r ≥ 2`, a digraph with a
haven of order `p(r) + 1` contains `G_r` as a butterfly minor. -/
def sec_algorithms.haven_gives_grid : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ (V : Type) [DecidableEq V] (D : Digraph V), HasHaven D (pk r + 1) →
    IsButterflyMinor (cylGrid r) D

/-! ### The linkage algorithm (`prop:jrst-linkage`) -/

/-- `prop:jrst-linkage` (lines 10214-10218; "[Johnson2001, (4.8), with (4.4), (4.6), and (4.7)] and
[CLMS22, Theorem 2.19], adjusted running time"): "Let `k ≥ 1` and `w ≥ 0` be fixed integers. There is an
algorithm that, given a digraph `D` on `n` vertices, an arboreal decomposition of `D` of width at most
`w`, and vertices `x_1, y_1, …, x_k, y_k` of `D`, decides whether `D` has pairwise disjoint paths
`Q_1, …, Q_k`, where each `Q_i` is a path from `x_i` to `y_i`. Its running time is
`O(n^{4k+12w+23} + n^{c_0})`, where `c_0` is an absolute constant and the constant factor depends on `k`
and `w`."

Formalization of the output (the running time is not formalized): for all `k ≥ 1`, `w ≥ 0` and every
vertex type, there is an answer function, taking the digraph, the decomposition and the vertices, whose
answer is `true` exactly when the paths exist, for every input as in the statement (this is
`∃ ans, IsLinkageAnswer k w ans`, written out). Without its time bound this output specification is
satisfiable by a non-constructive decision (for instance `decide` of the condition), so the statement
carries no mathematical content beyond the definitions: all of the claim's content lies in the running time,
which is not formalized. The derivation of the paper is formalized in the steps `prop_jrst_linkage.step_*`
and followed by the proof.

The width test run first. The paper runs the width test before the algorithm of [Johnson2001, (4.8)]
(line 10221: "this analysis needs a property that the decompositions produced by the width test of
`prop:clms-width-test` have, and so our algorithm first replaces the given decomposition by such a
decomposition"). The "required property" of `par:jrst-correctness` is what makes the algorithm of
[Johnson2001, (4.4)] correct and polynomial as written (lines 10313-10317, 10384). In the output-only model
of PROMPT section 7, the linkage algorithm is any correct answer function (this statement, and
`Paper.Cited.Johnson2001_4_8`, which is stated for every decomposition, as in its source), so the property
plays no role in the formal statements. It is proved for the decompositions that the width test builds as
described in `par:jrst-correctness` (`par_jrst_correctness.width_test_property`, stated for the
construction `WidthTestBuilds`), and it is not part of the model of the width test (`IsWidthTestOutcome`):
no statement relates the two models, so `width_test_property` says nothing about the decomposition that a
width test satisfying `IsWidthTestOutcome` produces. The proof of this statement takes
`width_test_property` as a hypothesis, since line 10221 invokes it, and does not use it. -/
def prop_jrst_linkage : Prop :=
  ∀ k w : ℕ, 1 ≤ k → ∀ (V : Type) [DecidableEq V],
    ∃ ans : Digraph V → Digraph ℕ → (ℕ × ℕ → Finset V) → (ℕ → Finset V) → (Fin k → V) →
        (Fin k → V) → Bool,
      ∀ (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V) (x y : Fin k → V),
        IsArborealDecomp D Y Θ Ω → decompWidth Y Θ Ω ≤ (w : ℤ) → (∀ i, x i ∈ D.verts ∧ y i ∈ D.verts) →
        (ans D Y Θ Ω x y = true ↔ HasPrescribedLinkage D x y)

/-- Derivation of `prop:jrst-linkage` (line 10220): "In [Johnson2001], statement (4.8) provides, for fixed
`k` and `w`, an algorithm for a problem that includes this one".

Formalization: with `σ = (x_1, y_1, …, x_k, y_k)` and `M = {1, …, n}`, the question of (4.8) ("Does there
exist a `σ`-linkage `L` in `D` with `|V(L)| ∈ M`?", `IsSigmaLinkage`) has the same answer as the question
of `prop:jrst-linkage`, for `k ≥ 1`. -/
def prop_jrst_linkage.step_problem_inclusion : Prop :=
  ∀ (V : Type) [DecidableEq V] (k : ℕ) (D : Digraph V) (x y : Fin k → V), 1 ≤ k →
    (HasPrescribedLinkage D x y ↔
      ∃ L : Digraph V, IsSigmaLinkage D L x y ∧ L.verts.card ∈ Finset.Icc 1 D.verts.card)

/-- Derivation of `prop:jrst-linkage` (lines 10220-10221): "statements (4.4), (4.6), and (4.7) of that
article bound its running time by `O(n^{4k+4w'+3})` for a decomposition of width at most `w'-1`."

Formalization of the arithmetic of the exponents: (4.6) and (4.7) give the exponents `4(k+w')+2` and
`4(k+w')+1` for the two axioms, so the exponent `α` of (4.4) is `4(k+w')+2`, and (4.4) gives
`α + 1 = 4k + 4w' + 3`. -/
def prop_jrst_linkage.step_jrst_bound : Prop :=
  ∀ k w' : ℕ, 4 * (k + w') + 1 ≤ 4 * (k + w') + 2 ∧ 4 * (k + w') + 2 + 1 = 4 * k + 4 * w' + 3

/-- Derivation of `prop:jrst-linkage` (line 10222): "Since `D` contains `x_1`, it has at least one vertex,
and so we can run this width test with `q = w+2`". Formalization: if `k ≥ 1` and all `x_i` are vertices
of `D`, then `D` has a vertex (and `q = w + 2 ≥ 1`). -/
def prop_jrst_linkage.step_nonempty : Prop :=
  ∀ (V : Type) [DecidableEq V] (k w : ℕ) (D : Digraph V) (x : Fin k → V), 1 ≤ k →
    (∀ i, x i ∈ D.verts) → D.verts.Nonempty ∧ 1 ≤ w + 2

/-- Derivation of `prop:jrst-linkage` (line 10223): "By `prop:haven-dtw`, the digraph `D` has no haven of
order `w+2`, since `dtw(D) ≤ w`". Formalization: if `D` has an arboreal decomposition of width at most
`w` (the input), then `dtw(D) ≤ w` and `D` has no haven of order `w + 2`. -/
def prop_jrst_linkage.step_no_haven : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
    (Ω : ℕ → Finset V) (w : ℕ), IsArborealDecomp D Y Θ Ω → decompWidth Y Θ Ω ≤ (w : ℤ) →
      dtw D ≤ (w : ℤ) ∧ ¬ HasHaven D (w + 2)

/-- Derivation of `prop:jrst-linkage` (line 10223): "and so the width test produces an arboreal
decomposition of `D` of width at most `3(w+2)-2 = 3w+4`."

Formalization: for every width test (`IsWidthTestOutcome`), if `D` has a vertex and no haven of order
`w + 2`, then the test does not report a haven of order `w + 2`, and the decomposition it produces is an
arboreal decomposition of `D` of width at most `3(w+2) - 2 = 3w + 4`. -/
def prop_jrst_linkage.step_width : Prop :=
  ∀ (V : Type) [DecidableEq V] (reportsHaven : Digraph V → ℕ → Prop)
    (decomp : Digraph V → ℕ → Digraph ℕ × (ℕ × ℕ → Finset V) × (ℕ → Finset V)),
    IsWidthTestOutcome reportsHaven decomp →
    ∀ (D : Digraph V) (w : ℕ), D.verts.Nonempty → ¬ HasHaven D (w + 2) →
      ¬ reportsHaven D (w + 2) ∧
      IsArborealDecomp D (decomp D (w + 2)).1 (decomp D (w + 2)).2.1 (decomp D (w + 2)).2.2 ∧
      decompWidth (decomp D (w + 2)).1 (decomp D (w + 2)).2.1 (decomp D (w + 2)).2.2 ≤ 3 * (w : ℤ) + 4

/-- Derivation of `prop:jrst-linkage` (line 10224): "We then run the algorithm of [Johnson2001, (4.8)] on
this decomposition, and taking `w' = 3w+5` gives the running time stated above." Formalization of the
arithmetic: the width `3w + 4` is `w' - 1` for `w' = 3w + 5`, and `4k + 4w' + 3 = 4k + 12w + 23`. -/
def prop_jrst_linkage.step_exponent : Prop :=
  ∀ k w : ℕ, 3 * w + 4 + 1 = 3 * w + 5 ∧ 4 * k + 4 * (3 * w + 5) + 3 = 4 * k + 12 * w + 23

/-! ### The algorithm for packing long cycles (`thm:long-cycle-algorithm`) -/

/-- `thm:long-cycle-algorithm` (lines 10234-10242): "Let `k ≥ 1` and `ℓ ≥ 2` be fixed integers, and let
`r = max{2, k, ⌈ℓ/2⌉}`. There is an algorithm that, given a digraph `D` on `n` vertices, finds `k`
pairwise disjoint directed cycles, each of length at least `ℓ`, or correctly reports that no such family
exists, in time `O(n^{c(kℓ+p(r))})`, where `c` is an absolute constant and the constant factor depends on
`k` and `ℓ`. In particular, the exponent is bounded by a polynomial in `k+ℓ`."

This statement also formalizes the sentence of the introduction at line 352: "For instance, for fixed `k`
and `ℓ`, we can find `k` disjoint directed cycles of length at least `ℓ` in a digraph with `n` vertices, or
decide that none exist, in time `n^{O(kℓ+f(r))}`, where `r = max{2,k,⌈ℓ/2⌉}` and `f` is the polynomial
above (see `thm:long-cycle-algorithm`)." Readings of line 352: "for fixed `k` and `ℓ`" is read on the range
`k ≥ 1`, `ℓ ≥ 2` of the theorem, to which the sentence refers; `f` is the polynomial `p` of `eq:pk` ("the
polynomial that we construct in `sec:main`", line 339); the time bound is a running time and is not
formalized (PROMPT section 7). The cases outside this range reduce to it: for `k = 0` the empty family is a
solution, and for `ℓ ≤ 1` the question is the one for `ℓ = 2`, with the same `r = max{2, k}` (every cycle
has length at least `2`, Section 3.1). The bound on the width of the decomposition in the sketch that
follows (line 356) is `sec_intro.long_cycle_width`, whose docstring records the same readings.

Formalization (everything but the time bound, PROMPT section 7). The algorithm of the proof is the
decision algorithm `LongCycleDecision` with `b = p(r)` (`r = longCycleR k ℓ`), which uses a width test
(any pair `(reportsHaven, decomp)` satisfying `IsWidthTestOutcome`) and the linkage algorithm of
`prop:jrst-linkage` for `k` pairs and width `w = 3b + 1` (any answer function satisfying
`IsLinkageAnswer k (3b+1)`), run on the decomposition produced by the width test; it is followed by the
self-reduction `selfReduce`. For all `k ≥ 1`, `ℓ ≥ 2` and every vertex type:
1. a width test and a linkage algorithm exist (so the algorithm exists);
2. for every width test and every linkage algorithm, the decision algorithm answers yes on `D` if and only
   if `D` contains `k` pairwise disjoint cycles of length at least `ℓ` ("or correctly reports that no such
   family exists");
3. after a yes answer, for every list `es` of the arcs of `D` (each once), the final digraph `F` of the
   self-reduction is a subgraph of `D` whose arcs are exactly the arcs of a family `C` of `k` pairwise
   disjoint cycles of `D` of length at least `ℓ` (so `C` is read off `F`: "finds").
Moreover ("In particular"), for every constant `c ≥ 0` there is a polynomial `Q` with real coefficients
such that the exponent satisfies `c(kℓ + p(r)) ≤ Q(k+ℓ)` for all `k ≥ 1` and `ℓ ≥ 2`. -/
def thm_long_cycle_algorithm : Prop :=
  (∀ k ℓ : ℕ, 1 ≤ k → 2 ≤ ℓ → ∀ (V : Type) [DecidableEq V],
    (∃ (reportsHaven : Digraph V → ℕ → Prop)
        (decomp : Digraph V → ℕ → Digraph ℕ × (ℕ × ℕ → Finset V) × (ℕ → Finset V)),
      IsWidthTestOutcome reportsHaven decomp) ∧
    (∃ ans, IsLinkageAnswer (V := V) k (3 * pk (longCycleR k ℓ) + 1) ans) ∧
    ∀ (reportsHaven : Digraph V → ℕ → Prop)
      (decomp : Digraph V → ℕ → Digraph ℕ × (ℕ × ℕ → Finset V) × (ℕ → Finset V)),
      IsWidthTestOutcome reportsHaven decomp →
    ∀ ans, IsLinkageAnswer (V := V) k (3 * pk (longCycleR k ℓ) + 1) ans →
      (∀ D : Digraph V,
        LongCycleDecision reportsHaven decomp k ans ℓ (pk (longCycleR k ℓ)) D ↔
          HasLongCyclePacking D k ℓ) ∧
      ∀ (D : Digraph V) (es : List (V × V)), es.Nodup → es.toFinset = D.arcs →
        LongCycleDecision reportsHaven decomp k ans ℓ (pk (longCycleR k ℓ)) D →
        (selfReduce (LongCycleDecision reportsHaven decomp k ans ℓ (pk (longCycleR k ℓ))) D es).IsSubgraph
          D ∧
        ∃ C : Finset (List V), IsCyclePacking D C ∧ C.card = k ∧ (∀ c ∈ C, ℓ ≤ c.length) ∧
          (selfReduce (LongCycleDecision reportsHaven decomp k ans ℓ (pk (longCycleR k ℓ))) D es).arcs =
            C.biUnion (fun c => (cycleGraph c).arcs)) ∧
  ∀ c : ℝ, 0 ≤ c → ∃ Q : ℝ[X], ∀ k ℓ : ℕ, 1 ≤ k → 2 ≤ ℓ →
    c * (((k * ℓ : ℕ) : ℝ) + (pk (longCycleR k ℓ) : ℝ)) ≤ Q.eval ((k + ℓ : ℕ) : ℝ)

/-- Proof of `thm:long-cycle-algorithm` (lines 10245-10246): "Let `b = p(r)`, which depends only on `k` and
`ℓ`. Since `r ≥ 2`, the number `b` is a positive integer by `lem:pk-degree`." -/
def thm_long_cycle_algorithm.step_b_pos : Prop :=
  ∀ k ℓ : ℕ, 1 ≤ k → 2 ≤ ℓ → 2 ≤ longCycleR k ℓ ∧ 0 < pk (longCycleR k ℓ)

/-- Proof of `thm:long-cycle-algorithm` (lines 10252-10255): "If the width test reports a haven of order
`b+1` in `D'`, then `dtw(D') ≥ b` by `prop:haven-dtw`, and so `D'` contains `G_r` as a butterfly minor by
`thm:grid-main`. Hence, `G_r` is also a butterfly minor of `D`, since `D'` is a subgraph of `D`. As `r ≥ k`,
this grid has at least `k` disjoint cycles, each of length `2r ≥ ℓ`, and hence, by `lem:butterfly-cycles`,
`D` contains `k` pairwise disjoint cycles of length at least `ℓ`. In this case, we answer yes."

Formalization: for `k ≥ 1`, `ℓ ≥ 2`, an enumerated family `P` and `D' = familyResidual D P`, if `D'` has a
haven of order `p(r) + 1`, then `D` contains `k` pairwise disjoint cycles of length at least `ℓ` (so the
yes answer is correct). The first clause of the first sentence ("`dtw(D') ≥ b` by `prop:haven-dtw`") is the
step `thm_long_cycle_algorithm.step_dtw_Dprime`, and its second clause is `thm:grid-main` (as
`sec_main.grid_main_p`, which needs `r ≥ 2`, `thm_long_cycle_algorithm.step_b_pos`); the second sentence is
the step `thm_long_cycle_algorithm.step_minor_of_subgraph`; the cycles of the third sentence are the step
`thm_long_cycle_algorithm.step_grid_cycles`, lifted to `D` by `lem:butterfly-cycles`. -/
def thm_long_cycle_algorithm.step_haven_branch : Prop :=
  ∀ k ℓ : ℕ, 1 ≤ k → 2 ≤ ℓ → ∀ (V : Type) [DecidableEq V] (D : Digraph V) (P : Fin k → List V),
    IsPathFamily D ℓ P → HasHaven (familyResidual D P) (pk (longCycleR k ℓ) + 1) →
    HasLongCyclePacking D k ℓ

/-- Proof of `thm:long-cycle-algorithm` (line 10252): "If the width test reports a haven of order `b+1` in
`D'`, then `dtw(D') ≥ b` by `prop:haven-dtw`".

Formalization: for `k ≥ 1`, `ℓ ≥ 2`, an enumerated family `P` and `D' = familyResidual D P`, if `D'` has a
haven of order `b + 1` with `b = p(r)` (a correct report of the width test), then `dtw(D') ≥ b` (in `ℤ`). -/
def thm_long_cycle_algorithm.step_dtw_Dprime : Prop :=
  ∀ k ℓ : ℕ, 1 ≤ k → 2 ≤ ℓ → ∀ (V : Type) [DecidableEq V] (D : Digraph V) (P : Fin k → List V),
    IsPathFamily D ℓ P → HasHaven (familyResidual D P) (pk (longCycleR k ℓ) + 1) →
    (pk (longCycleR k ℓ) : ℤ) ≤ dtw (familyResidual D P)

/-- Proof of `thm:long-cycle-algorithm` (line 10253): "Hence, `G_r` is also a butterfly minor of `D`, since
`D'` is a subgraph of `D`."

Formalization: for every family `P` of lists and `D' = familyResidual D P`, (1) `D'` is a subgraph of `D`,
and (2) if `G_r` (`r = longCycleR k ℓ`) is a butterfly minor of `D'`, then it is a butterfly minor of
`D`. -/
def thm_long_cycle_algorithm.step_minor_of_subgraph : Prop :=
  ∀ (k ℓ : ℕ) (V : Type) [DecidableEq V] (D : Digraph V) (P : Fin k → List V),
    (familyResidual D P).IsSubgraph D ∧
    (IsButterflyMinor (cylGrid (longCycleR k ℓ)) (familyResidual D P) →
      IsButterflyMinor (cylGrid (longCycleR k ℓ)) D)

/-- Proof of `thm:long-cycle-algorithm` (lines 10247-10266): the correctness of the decision algorithm
("We first give a decision algorithm. ... In this case, we answer yes. ... If such paths exist, we answer
yes. ... If no family leads to a yes answer, we answer no. This answer is correct.").

Formalization: for `k ≥ 1`, `ℓ ≥ 2`, every width test (`IsWidthTestOutcome`) and every linkage algorithm
for `k` pairs and width `3b + 1` (`IsLinkageAnswer`, `b = p(r)`), the decision algorithm
(`LongCycleDecision`) answers yes on `D` if and only if `D` contains `k` pairwise disjoint cycles of length
at least `ℓ`. The linkage algorithm is run on the decomposition produced by the width test; its input meets
the hypotheses of `prop:jrst-linkage` by `thm_long_cycle_algorithm.step_decomp_width` and
`thm_long_cycle_algorithm.step_Dprime_verts`. -/
def thm_long_cycle_algorithm.step_decision_correct : Prop :=
  ∀ k ℓ : ℕ, 1 ≤ k → 2 ≤ ℓ → ∀ (V : Type) [DecidableEq V] (reportsHaven : Digraph V → ℕ → Prop)
    (decomp : Digraph V → ℕ → Digraph ℕ × (ℕ × ℕ → Finset V) × (ℕ → Finset V)),
    IsWidthTestOutcome reportsHaven decomp →
    ∀ ans, IsLinkageAnswer (V := V) k (3 * pk (longCycleR k ℓ) + 1) ans → ∀ D : Digraph V,
      LongCycleDecision reportsHaven decomp k ans ℓ (pk (longCycleR k ℓ)) D ↔ HasLongCyclePacking D k ℓ

/-- Proof of `thm:long-cycle-algorithm` (lines 10279-10281): "Finally, by `lem:pk-degree`, the polynomial
`p` has degree `d = 20 031 568`. Since `2 ≤ r ≤ k+ℓ`, we have `p(r) ≤ C r^d ≤ C (k+ℓ)^d`, where `C` is the
sum of the absolute values of the coefficients of `p`. As `kℓ ≤ (k+ℓ)^2`, we conclude that the exponent
`c(kℓ + p(r))` is bounded by a polynomial in `k+ℓ`, as desired."

Formalization: for `k ≥ 1` and `ℓ ≥ 2`, with `r = longCycleR k ℓ`: `2 ≤ r ≤ k + ℓ`, `kℓ ≤ (k+ℓ)^2`, and,
for every polynomial `P` over `ℚ` that agrees with `p` at every integer `≥ 2`, with `d` its degree and `C`
the sum of the absolute values of its coefficients, `p(r) ≤ C r^d ≤ C (k+ℓ)^d`. -/
def thm_long_cycle_algorithm.step_poly_exponent : Prop :=
  ∀ k ℓ : ℕ, 1 ≤ k → 2 ≤ ℓ →
    2 ≤ longCycleR k ℓ ∧ longCycleR k ℓ ≤ k + ℓ ∧ k * ℓ ≤ (k + ℓ) ^ 2 ∧
    ∀ P : ℚ[X], (∀ m : ℕ, 2 ≤ m → P.eval (m : ℚ) = (pk m : ℚ)) →
      (pk (longCycleR k ℓ) : ℚ) ≤
          (∑ i ∈ P.support, |P.coeff i|) * ((longCycleR k ℓ : ℕ) : ℚ) ^ P.natDegree ∧
        (∑ i ∈ P.support, |P.coeff i|) * ((longCycleR k ℓ : ℕ) : ℚ) ^ P.natDegree ≤
          (∑ i ∈ P.support, |P.coeff i|) * ((k + ℓ : ℕ) : ℚ) ^ P.natDegree

/-- Lines 10284-10285: "With `ℓ = 2`, we obtain an exact algorithm for directed cycle packing whose exponent
is bounded by a polynomial in `k`."

Formalization: (1) for `ℓ = 2` the problem of `thm:long-cycle-algorithm` is directed cycle packing: `D`
contains `k` pairwise disjoint cycles of length at least `2` if and only if it contains `k` pairwise
disjoint cycles (every cycle has length at least `2`, Section 3.1); (2) for every constant `c ≥ 0` the
exponent `c(2k + p(r))`, with `r = max{2, k, ⌈2/2⌉}`, is bounded by a polynomial in `k` (for `k ≥ 1`). -/
def sec_algorithms.cycle_packing_l2 : Prop :=
  (∀ (V : Type) [DecidableEq V] (D : Digraph V) (k : ℕ), HasLongCyclePacking D k 2 ↔ HasCyclePacking D k) ∧
  ∀ c : ℝ, 0 ≤ c → ∃ Q : ℝ[X], ∀ k : ℕ, 1 ≤ k →
    c * (((k * 2 : ℕ) : ℝ) + (pk (longCycleR k 2) : ℝ)) ≤ Q.eval (k : ℝ)

/-! ### Steps of the proof of `thm:long-cycle-algorithm` -/

/-- Proof of `thm:long-cycle-algorithm` (lines 10247-10249): "We enumerate all families of `k` pairwise
disjoint directed paths `P_1, …, P_k` in `D`, each with exactly `ℓ` vertices. There are at most `n^{kℓ}`
such families."

Formalization: the set of such families (`IsPathFamily`, indexed by `Fin k`) is finite and has at most
`n^{kℓ}` elements, where `n = |V(D)|`. -/
def thm_long_cycle_algorithm.step_enum_count : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (k ℓ : ℕ),
    {P : Fin k → List V | IsPathFamily D ℓ P}.Finite ∧
    {P : Fin k → List V | IsPathFamily D ℓ P}.ncard ≤ D.verts.card ^ (k * ℓ)

/-- Proof of `thm:long-cycle-algorithm` (line 10250): "For each family, let `s_i = st(P_i)` and
`t_i = en(P_i)`, which are distinct since `ℓ ≥ 2`". Formalization: a path with exactly `ℓ ≥ 2` vertices
has distinct first and last vertices. -/
def thm_long_cycle_algorithm.step_ends_distinct : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (ℓ : ℕ) (P : List V) (s t : V), 2 ≤ ℓ →
    IsPath D P → P.length = ℓ → StartsAt P s → EndsAt P t → s ≠ t

/-- Proof of `thm:long-cycle-algorithm` (line 10251): "The digraph `D'` contains `s_1`, so it has at least
one vertex". Formalization: for a family of `k ≥ 1` pairwise disjoint paths with `ℓ ≥ 2` vertices, every
end `s_i`, `t_i` of every path is a vertex of `D' = familyResidual D P` (in particular `D'` has a vertex;
the ends are the vertices given to the linkage algorithm at line 10257). -/
def thm_long_cycle_algorithm.step_Dprime_verts : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (k ℓ : ℕ) (P : Fin k → List V) (s t : Fin k → V),
    2 ≤ ℓ → IsPathFamily D ℓ P → (∀ i, StartsAt (P i) (s i) ∧ EndsAt (P i) (t i)) →
      ∀ i, s i ∈ (familyResidual D P).verts ∧ t i ∈ (familyResidual D P).verts

/-- Proof of `thm:long-cycle-algorithm` (line 10254): "As `r ≥ k`, this grid has at least `k` disjoint
cycles, each of length `2r ≥ ℓ`". Formalization: for `r ≥ 2`, `k ≤ r` and `ℓ ≤ 2r`, the cylindrical grid
`G_r` contains `k` pairwise disjoint cycles of length at least `ℓ`. -/
def thm_long_cycle_algorithm.step_grid_cycles : Prop :=
  ∀ r k ℓ : ℕ, 2 ≤ r → k ≤ r → ℓ ≤ 2 * r → HasLongCyclePacking (cylGrid r) k ℓ

/-- Proof of `thm:long-cycle-algorithm` (line 10256): "Otherwise, we obtain an arboreal decomposition of
`D'` of width at most `3(b+1)-2 = 3b+1`."

Formalization: for every width test (`IsWidthTestOutcome`) and every digraph `D'` with a vertex, if the
test does not report a haven of order `b + 1`, then the decomposition it produces is an arboreal
decomposition of `D'` of width at most `3b + 1`. -/
def thm_long_cycle_algorithm.step_decomp_width : Prop :=
  ∀ (V : Type) [DecidableEq V] (reportsHaven : Digraph V → ℕ → Prop)
    (decomp : Digraph V → ℕ → Digraph ℕ × (ℕ × ℕ → Finset V) × (ℕ → Finset V)),
    IsWidthTestOutcome reportsHaven decomp →
    ∀ (D' : Digraph V) (b : ℕ), D'.verts.Nonempty → ¬ reportsHaven D' (b + 1) →
      IsArborealDecomp D' (decomp D' (b + 1)).1 (decomp D' (b + 1)).2.1 (decomp D' (b + 1)).2.2 ∧
      decompWidth (decomp D' (b + 1)).1 (decomp D' (b + 1)).2.1 (decomp D' (b + 1)).2.2 ≤ 3 * (b : ℤ) + 1

/-- Proof of `thm:long-cycle-algorithm` (line 10258): "We remark that this decomposition is itself
produced by the width test, so we could also run the algorithm of [Johnson2001, (4.8)] on it directly
(see the end of this section), which would only improve the constant `c_2` below."

Formalization of the arithmetic: with width at most `3b + 1 = w' - 1` for `w' = 3b + 2`, the exponent
`4k + 4w' + 3` of [Johnson2001] is `4k + 12b + 11`, which is at most the exponent `4k + 36b + 35` of the
linkage test used in the proof. The reason why (4.8) may be run directly ("this decomposition is itself
produced by the width test ... (see the end of this section)": it has the required property,
`par_jrst_correctness.width_test_property`) concerns the correctness and the running time of the algorithm
of [Johnson2001] as written, which the output-only model does not formalize (see `prop_jrst_linkage`); the
proof takes `width_test_property` as a hypothesis, since the remark invokes it, and does not use it. -/
def thm_long_cycle_algorithm.step_remark_direct : Prop :=
  ∀ k b : ℕ, 4 * k + 4 * (3 * b + 2) + 3 = 4 * k + 12 * b + 11 ∧
    4 * k + 12 * b + 11 ≤ 4 * k + 36 * b + 35

/-- Proof of `thm:long-cycle-algorithm` (lines 10259-10262): "If such paths exist, we answer yes. Indeed,
the paths `Q_i` avoid the inner vertices of all paths `P_j`. Moreover, they are pairwise disjoint, and
each `Q_j` contains `s_j` and `t_j`, so each `Q_i` meets `P_1 ∪ ⋯ ∪ P_k` only in `s_i` and `t_i`. Hence,
the cycles `P_i ∪ Q_i` are pairwise disjoint, and each of them has length at least `ℓ`."

Formalization: for `k ≥ 1`, `ℓ ≥ 2`, a family `P` as enumerated, with ends `s_i`, `t_i`, and pairwise
disjoint paths `Q_i` of `D' = familyResidual D P` from `t_i` to `s_i`, the digraph `D` contains `k`
pairwise disjoint cycles of length at least `ℓ`. -/
def thm_long_cycle_algorithm.step_yes_correct : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (k ℓ : ℕ) (P : Fin k → List V) (s t : Fin k → V),
    1 ≤ k → 2 ≤ ℓ → IsPathFamily D ℓ P → (∀ i, StartsAt (P i) (s i) ∧ EndsAt (P i) (t i)) →
      HasPrescribedLinkage (familyResidual D P) t s → HasLongCyclePacking D k ℓ

/-- Proof of `thm:long-cycle-algorithm` (lines 10263-10266): "If no family leads to a yes answer, we answer
no. This answer is correct. Indeed, if `D` has `k` disjoint cycles of length at least `ℓ`, then, starting
from any vertex of each cycle, the first `ℓ` vertices of the cycle form a path, and these paths form one
of the enumerated families. The remaining segments of the cycles are paths `Q_i` of the required kind in
`D'`, so this family leads to a yes answer."

Formalization: for `ℓ ≥ 2`, if `D` contains `k` pairwise disjoint cycles of length at least `ℓ`, then
there are an enumerated family `P` with ends `s_i = st(P_i)`, `t_i = en(P_i)`, and pairwise disjoint paths
`Q_i` of `D' = familyResidual D P` from `t_i` to `s_i`. (Such a family leads to a yes answer: the linkage
algorithm answers yes when the width test reports no haven, and a reported haven gives a yes answer too;
this is used in `thm_long_cycle_algorithm.step_decision_correct`.)
-/
def thm_long_cycle_algorithm.step_no_correct : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (k ℓ : ℕ), 2 ≤ ℓ → HasLongCyclePacking D k ℓ →
    ∃ (P : Fin k → List V) (s t : Fin k → V), IsPathFamily D ℓ P ∧
      (∀ i, StartsAt (P i) (s i) ∧ EndsAt (P i) (t i)) ∧ HasPrescribedLinkage (familyResidual D P) t s

/-- Proof of `thm:long-cycle-algorithm` (line 10268): "the linkage test takes time
`O(n^{4k+12(3b+1)+23} + n^{c_0})`". Formalization of the arithmetic used in the next sentence:
`4k + 12(3b+1) + 23 = 4k + 36b + 35`. -/
def thm_long_cycle_algorithm.step_cost_per_family : Prop :=
  ∀ k b : ℕ, 4 * k + 12 * (3 * b + 1) + 23 = 4 * k + 36 * b + 35

/-- Proof of `thm:long-cycle-algorithm` (line 10269): "Since `kℓ ≥ 2` and `b ≥ 1`, the decision algorithm
runs in time `O(n^{kℓ+c_1+4k+36b+35}) ⊆ O(n^{c_2(kℓ+b)})` for an absolute constant `c_2`."

Formalization of the arithmetic (the exponents are real constants, `c_1 ≥ max{0, c_0}` as at line 10268):
(1) for every `n ≥ 1`, the bound `n^{kℓ}` on the number of families times the cost per family gives
`n^{kℓ}(n^{c_1} + n^{4k+36b+35} + n^{c_0}) ≤ 3 n^{kℓ+c_1+4k+36b+35}`; (2) for every `c_1 ≥ 0` there is a
constant `c_2` (depending only on `c_1`) with `kℓ + c_1 + 4k + 36b + 35 ≤ c_2(kℓ + b)` for all `k ≥ 1`,
`ℓ ≥ 2` and `b ≥ 1`. -/
def thm_long_cycle_algorithm.step_decision_time : Prop :=
  (∀ (n c₀ c₁ : ℝ) (k ℓ b : ℕ), 1 ≤ n → 0 ≤ c₁ → c₀ ≤ c₁ →
    n ^ ((k * ℓ : ℕ) : ℝ) * (n ^ c₁ + n ^ ((4 * k + 36 * b + 35 : ℕ) : ℝ) + n ^ c₀) ≤
      3 * n ^ ((k * ℓ : ℕ) + c₁ + (4 * k + 36 * b + 35 : ℕ))) ∧
  ∀ c₁ : ℝ, 0 ≤ c₁ → ∃ c₂ : ℝ, ∀ k ℓ b : ℕ, 1 ≤ k → 2 ≤ ℓ → 1 ≤ b →
    ((k * ℓ : ℕ) : ℝ) + c₁ + ((4 * k + 36 * b + 35 : ℕ) : ℝ) ≤ c₂ * ((k * ℓ + b : ℕ) : ℝ)

/-- Proof of `thm:long-cycle-algorithm` (lines 10271-10272): "The property of containing `k` disjoint
cycles of length at least `ℓ` is preserved by adding arcs, so an arc that cannot be deleted never becomes
deletable later."

Formalization: (1) if `F` is a subgraph of `F'` and `F` contains `k` pairwise disjoint cycles of length at
least `ℓ`, so does `F'`; (2) if `F'` is a subgraph of `F` and `F - e` does not contain them, then neither
does `F' - e`. -/
def thm_long_cycle_algorithm.step_monotone : Prop :=
  ∀ (V : Type) [DecidableEq V] (k ℓ : ℕ),
    (∀ F F' : Digraph V, F.IsSubgraph F' → HasLongCyclePacking F k ℓ → HasLongCyclePacking F' k ℓ) ∧
    ∀ (F F' : Digraph V) (e : V × V), F'.IsSubgraph F → ¬ HasLongCyclePacking (F.deleteArc e) k ℓ →
      ¬ HasLongCyclePacking (F'.deleteArc e) k ℓ

/-- Proof of `thm:long-cycle-algorithm` (lines 10273-10274): "Therefore, the final digraph is minimal
under arc deletion subject to a yes answer. In the final digraph, every family of cycles as in the
statement uses every remaining arc, since an unused arc would be deletable."

Formalization: let `dec` be an exact decision (`dec F` holds iff `F` contains `k` pairwise disjoint
cycles of length at least `ℓ`), `D` a digraph for which it holds, and `es` a list of the arcs of `D`, each
once. The final digraph `F = selfReduce dec D es` is a subgraph of `D` with the same vertices, it contains
such cycles, deleting any of its arcs destroys them, and every family `C` of `k` pairwise disjoint cycles
of length at least `ℓ` in `F` uses every arc of `F`. -/
def thm_long_cycle_algorithm.step_minimal : Prop :=
  ∀ (V : Type) [DecidableEq V] (k ℓ : ℕ) (dec : Digraph V → Prop) (D : Digraph V)
    (es : List (V × V)), (∀ F, dec F ↔ HasLongCyclePacking F k ℓ) → HasLongCyclePacking D k ℓ →
    es.Nodup → es.toFinset = D.arcs →
    (selfReduce dec D es).IsSubgraph D ∧ (selfReduce dec D es).verts = D.verts ∧
    HasLongCyclePacking (selfReduce dec D es) k ℓ ∧
    (∀ e ∈ (selfReduce dec D es).arcs, ¬ HasLongCyclePacking ((selfReduce dec D es).deleteArc e) k ℓ) ∧
    ∀ C : Finset (List V), IsCyclePacking (selfReduce dec D es) C → C.card = k →
      (∀ c ∈ C, ℓ ≤ c.length) → ∀ e ∈ (selfReduce dec D es).arcs, ∃ c ∈ C, e ∈ (cycleGraph c).arcs

/-- Proof of `thm:long-cycle-algorithm` (line 10275): "Consequently, the components of the final digraph
that are not isolated vertices are the required cycles, and we can read them directly from it."

Formalization: let `F` be a digraph that contains a family `C` of `k` pairwise disjoint cycles of length
at least `ℓ`, every such family of which uses every arc of `F`. Then the arcs of `F` are exactly the arcs
of the cycles of `C`; hence every vertex of `F` outside these cycles is isolated (no arc of `F` is incident
to it), and the vertex set of each cycle of `C` is a strong component of `F` that no arc of `F` joins to
another vertex. ("Components" is read as strong components, or weak components; both readings hold by
the last two properties.) -/
def thm_long_cycle_algorithm.step_read_cycles : Prop :=
  ∀ (V : Type) [DecidableEq V] (k ℓ : ℕ) (F : Digraph V) (C : Finset (List V)),
    IsCyclePacking F C → C.card = k → (∀ c ∈ C, ℓ ≤ c.length) →
    (∀ C' : Finset (List V), IsCyclePacking F C' → C'.card = k → (∀ c ∈ C', ℓ ≤ c.length) →
      ∀ e ∈ F.arcs, ∃ c ∈ C', e ∈ (cycleGraph c).arcs) →
    F.arcs = C.biUnion (fun c => (cycleGraph c).arcs) ∧
    (∀ v ∈ F.verts, (∀ c ∈ C, v ∉ c) → ∀ e ∈ F.arcs, e.1 ≠ v ∧ e.2 ≠ v) ∧
    ∀ c ∈ C, IsStrongComponent F c.toFinset ∧
      ∀ e ∈ F.arcs, (e.1 ∈ c ↔ e.2 ∈ c)

/-- Proof of `thm:long-cycle-algorithm` (line 10276): "Since `D` has no parallel arcs, there are at most
`n^2` calls of the decision algorithm in total".

Formalization: one call for the initial decision and one call for each arc; a digraph with `n ≥ 1`
vertices has at most `n(n-1)` arcs (no loops, no parallel arcs), so `|E(D)| + 1 ≤ n^2`. -/
def thm_long_cycle_algorithm.step_calls : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), 1 ≤ D.verts.card →
    D.arcs.card + 1 ≤ D.verts.card ^ 2

/-- Proof of `thm:long-cycle-algorithm` (line 10277): "As `kℓ + b ≥ 2`, we obtain the claimed bound with
`c = c_2 + 1`."

Formalization of the arithmetic: at most `n^2` calls of cost `O(n^{c_2(kℓ+b)})` and `O(n^2)` further
time. For real `c_2 ≥ 0`, an integer `m = kℓ + b ≥ 2` and real `n ≥ 1`:
`n^2 · n^{c_2 m} + n^2 ≤ 2 n^{(c_2+1) m}`. -/
def thm_long_cycle_algorithm.step_total : Prop :=
  ∀ (n c₂ : ℝ) (m : ℕ), 1 ≤ n → 0 ≤ c₂ → 2 ≤ m →
    n ^ (2 : ℝ) * n ^ (c₂ * m) + n ^ (2 : ℝ) ≤ 2 * n ^ ((c₂ + 1) * m)

/-! ### `par:jrst-correctness` (lines 10301-10387) and `fig:jrst-example` -/

/-- Line 10315: "Such a numbering exists if every `S_i` is a strongly connected `Θ^y`-normal set, that is,
the vertex set of a strong component of `D - Θ^y`, since we may then follow a topological order of these
strong components."

Formalization: for an arboreal decomposition and a vertex `y` of its arborescence, if the union `S_i`
below every arc `e_i` leaving `y` is the vertex set of a strong component of `D - Θ^y`, then the arcs
leaving `y` have a numbering as required (`HasOutArcNumbering`). -/
def par_jrst_correctness.numbering_exists : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
    (Ω : ℕ → Finset V) (y : ℕ), IsArborealDecomp D Y Θ Ω → y ∈ Y.verts →
    (∀ e ∈ Y.arcs, e.1 = y →
      IsStrongComponent (D.deleteVerts (incidentGuards Y Θ y)) ((subtreeBelow Y e).biUnion Ω)) →
    HasOutArcNumbering D Y Ω y

/-- Line 10315 (the "that is"): a strongly connected `Θ`-normal set is the same as the vertex set of a
strong component of `D - Θ`.

Formalization: for `S ⊆ V(D)`, `D[S]` is strongly connected and `S` is `Θ`-normal (which includes
`S ∩ Θ = ∅`) if and only if `S` is the vertex set of a strong component of `D - Θ`. -/
def par_jrst_correctness.sc_normal_iff_component : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Θ S : Finset V), S ⊆ D.verts →
    ((IsStronglyConnected (D.induce S) ∧ IsNormal D Θ S) ↔ IsStrongComponent (D.deleteVerts Θ) S)

/-- Line 10317: "However, the decompositions of [Johnson2001] need not satisfy these assumptions, since a
decomposition only requires `S_i` to be `Θ_{e_i}`-normal (see `def:dtw`), so `S_i` need not be strongly
connected and may contain vertices of a set `Θ_{e_j}` with `j ≠ i`."

Formalization: (1) some arboreal decomposition has an arc `e` of its arborescence such that the union `S`
of the bags below `e` does not induce a strongly connected digraph; (2) some arboreal decomposition has
two distinct arcs `e_i ≠ e_j` with the same tail such that the union below `e_i` meets `Θ_{e_j}`. The
digraphs have vertices in `ℕ`. -/
def par_jrst_correctness.general_fail : Prop :=
  (∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ),
    IsArborealDecomp D Y Θ Ω ∧
    ∃ e ∈ Y.arcs, ¬ IsStronglyConnected (D.induce ((subtreeBelow Y e).biUnion Ω))) ∧
  ∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ),
    IsArborealDecomp D Y Θ Ω ∧
    ∃ e ∈ Y.arcs, ∃ e' ∈ Y.arcs, e.1 = e'.1 ∧ e ≠ e' ∧
      ¬ Disjoint ((subtreeBelow Y e).biUnion Ω) (Θ e')

/-- Line 10323: "This still does not settle the numbering, since `S_i` may still contain vertices of a set
`Θ_{e_j}` with `j ≠ i`, as in the small example of `fig:jrst-example`." (The predecomposition of the
addendum, line 10322: "In this predecomposition, the union of the sets `Ω_z` below every arc `e` is the
vertex set of a strong component of `D - Θ_e`.")

Formalization: there is an arboreal predecomposition (`IsArborealPredecomp`) in which the union below
every arc `e` is the vertex set of a strong component of `D - Θ_e`, with a vertex `y` of its arborescence
and two distinct arcs `e ≠ e'` leaving `y` such that the union below `e` meets `Θ_{e'}`, and such that the
arcs leaving `y` have no numbering as required. -/
def par_jrst_correctness.predecomp_insufficient : Prop :=
  ∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ),
    IsArborealPredecomp D Y Θ Ω ∧
    (∀ e ∈ Y.arcs, IsStrongComponent (D.deleteVerts (Θ e)) ((subtreeBelow Y e).biUnion Ω)) ∧
    ∃ y ∈ Y.verts, (∃ e ∈ Y.arcs, ∃ e' ∈ Y.arcs, e.1 = y ∧ e'.1 = y ∧ e ≠ e' ∧
      ¬ Disjoint ((subtreeBelow Y e).biUnion Ω) (Θ e')) ∧ ¬ HasOutArcNumbering D Y Ω y

/-- `fig:jrst-example` (caption, lines 10368-10371): "(b) An arboreal decomposition of `D` of width `2`".
Formalization: the triple `(jrstExY, jrstExTheta, jrstExOmega)` is an arboreal decomposition of the
digraph `jrstExD` of the figure, of width `2`. -/
def fig_jrst_example.decomp : Prop :=
  IsArborealDecomp jrstExD jrstExY jrstExTheta jrstExOmega ∧
    decompWidth jrstExY jrstExTheta jrstExOmega = 2

/-- `fig:jrst-example` (caption, lines 10370-10371): "For every arc `e`, the union of the sets `Ω_z` below
`e` is the vertex set of a strong component of `D - Θ_e`, as required in [JRSTadd], and the decomposition
is also nice in the sense of [CLMS22, Definition 2.4]." -/
def fig_jrst_example.nice : Prop :=
  (∀ e ∈ jrstExY.arcs, IsStrongComponent (jrstExD.deleteVerts (jrstExTheta e))
      ((subtreeBelow jrstExY e).biUnion jrstExOmega)) ∧
    IsNiceDecomp jrstExD jrstExY jrstExTheta jrstExOmega

/-- `fig:jrst-example` (caption, lines 10368, 10371-10372): "An arboreal decomposition for which the
numbering required in [Johnson2001, (4.4)] does not exist. ... However, the sets `S_1 = {a, a'}` (blue)
and `S_2 = {b, b'}` (orange) below the two arcs leaving the root are joined by the arcs `ab` and `ba`, so
neither numbering of the arcs leaving the root is as required."

Formalization (encoding `a' = 0`, `a = 1`, `b = 2`, `b' = 3`, root `0`): the unions below the arcs `01`
and `03` are `{a', a}` and `{b, b'}`, the arcs `ab` and `ba` are arcs of `D`, and the arcs leaving the root
have no numbering as required (`HasOutArcNumbering`). -/
def fig_jrst_example.no_numbering : Prop :=
  (subtreeBelow jrstExY (0, 1)).biUnion jrstExOmega = {0, 1} ∧
    (subtreeBelow jrstExY (0, 3)).biUnion jrstExOmega = {2, 3} ∧
    (1, 2) ∈ jrstExD.arcs ∧ (2, 1) ∈ jrstExD.arcs ∧
    ¬ HasOutArcNumbering jrstExD jrstExY jrstExOmega 0

/-- Lines 10304-10309, tacit in the paper and taken from the proofs of [Johnson2001, (3.3)] and [CLMS22,
Theorem 2.17] ("We first recall how the width test builds its arboreal decomposition"): the width test
builds arboreal decompositions. (1) For a digraph with a vertex, the trivial decomposition is an
arboreal decomposition; (2) refining a leaf of an arboreal decomposition (`IsRefinement`) gives an
arboreal decomposition. The paper gives no argument for this claim (it attributes the construction to the
proof of [CLMS22, Theorem 2.17]); the hypotheses of its Lean proof are an argument of the formalization,
modelled on CLMS22's (src lines 1845-1891), not a dependency stated by the paper. -/
def par_jrst_correctness.refinement_is_decomp : Prop :=
  (∀ (V : Type) [DecidableEq V] (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
    (Ω : ℕ → Finset V), D.verts.Nonempty → IsTrivialDecomp D Y Ω → IsArborealDecomp D Y Θ Ω) ∧
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
    (Ω : ℕ → Finset V) (y : ℕ) (T X : Finset V) (z : Finset V → ℕ) (Y' : Digraph ℕ)
    (Θ' : ℕ × ℕ → Finset V) (Ω' : ℕ → Finset V),
    IsArborealDecomp D Y Θ Ω → IsRefinement D Y Θ Ω y T X z Y' Θ' Ω' → IsArborealDecomp D Y' Θ' Ω'

/-- Line 10376: "For our purposes, this gap is harmless, since the decompositions built by the width test
described above have the required property, as the proofs of [Johnson2001, (3.3)] and [CLMS22, Theorem
2.17] show." Line 10382: "... and so the final decomposition has the required property at every vertex."

Formalization: for a digraph `D` with a vertex and any threshold `m` for "too large", every triple that
the width test builds (`WidthTestBuilds`) and at which it stops (no leaf `y` with `|Ω_y ∪ ⋃_{e∼y} Θ_e| ≥ m`)
has the required property (`HasComponentProperty`). -/
def par_jrst_correctness.width_test_property : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (m : ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
    (Ω : ℕ → Finset V), D.verts.Nonempty → WidthTestBuilds D m Y Θ Ω →
    (∀ y ∈ Y.verts, (∀ e ∈ Y.arcs, e.1 ≠ y) → (nodeBag Y Θ Ω y).card < m) →
    HasComponentProperty D Y Θ Ω

/-- Lines 10377-10378: "Indeed, consider an iteration of the width test that refines a leaf `y`, with `T`,
`X`, `C`, and `B` as in its description above. Every new set `V(B)` is disjoint from `T ∪ X`, since `B`
is a subgraph of `C - T` and `C` is a subgraph of `D - X`." -/
def par_jrst_correctness.step_B_disjoint : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (X T C B : Finset V),
    IsStrongComponent (D.deleteVerts X) C →
    IsStrongComponent (((D.deleteVerts X).induce C).deleteVerts T) B → Disjoint B (T ∪ X)

/-- Line 10308 (description of the width test): the algorithm "keeps the non-empty set `Ω_y ∩ X` at `y`, and
breaks the rest of `Ω_y` into new leaves below `y`". The step formalized: when a leaf `y` of an arboreal
decomposition is refined, the new bags `V(B)` are pairwise disjoint and their union is `Ω_y ∖ X`. (The
paper gives no argument; the cover uses that `Ω_y` is `T`-normal, by the decomposition property of the arc
entering `y`, or that `y` is the only vertex of `Y` when no arc enters it.) Used for
`par_jrst_correctness.step_theta_y` (line 10380: "the vertex `y` receives at least one child"),
`par_jrst_correctness.step_later_iterations` and `par_jrst_correctness.refinement_is_decomp`. -/
def par_jrst_correctness.step_cover : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
    (Ω : ℕ → Finset V) (y : ℕ) (T X : Finset V) (z : Finset V → ℕ) (Y' : Digraph ℕ)
    (Θ' : ℕ × ℕ → Finset V) (Ω' : ℕ → Finset V),
    IsArborealDecomp D Y Θ Ω → IsRefinement D Y Θ Ω y T X z Y' Θ' Ω' →
      (∀ B ∈ refinementBags D T X (Ω y), ∀ B' ∈ refinementBags D T X (Ω y), B ≠ B' → Disjoint B B') ∧
      (refinementBags D T X (Ω y)).biUnion id = Ω y \ X

/-- Line 10380: "Since `|X| < |Ω_y|`, the vertex `y` receives at least one child, and so `T ∪ X = Θ^y`."

Formalization: when a leaf `y` of an arboreal decomposition is refined, the set of new bags is non-empty,
and in the refined triple the union of the sets `Θ'_e` over the arcs `e` incident to `y` is `T ∪ X`. -/
def par_jrst_correctness.step_theta_y : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
    (Ω : ℕ → Finset V) (y : ℕ) (T X : Finset V) (z : Finset V → ℕ) (Y' : Digraph ℕ)
    (Θ' : ℕ × ℕ → Finset V) (Ω' : ℕ → Finset V),
    IsArborealDecomp D Y Θ Ω → IsRefinement D Y Θ Ω y T X z Y' Θ' Ω' →
      (refinementBags D T X (Ω y)).Nonempty ∧ incidentGuards Y' Θ' y = T ∪ X

/-- Line 10381: "Moreover, every strongly connected subgraph of `D - Θ^y` that meets `B` lies in `C - T`,
and hence in `B`, so `V(B)` is the vertex set of a strong component of `D - Θ^y`."

Formalization: if `C` is (the vertex set of) a strong component of `D - X` and `B` one of `C - T`, then
`B` is the vertex set of a strong component of `D - (T ∪ X)` (`T ∪ X = Θ^y` by the previous step). -/
def par_jrst_correctness.step_B_component : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (X T C B : Finset V),
    IsStrongComponent (D.deleteVerts X) C →
    IsStrongComponent (((D.deleteVerts X).induce C).deleteVerts T) B →
    IsStrongComponent (D.deleteVerts (T ∪ X)) B

/-- Line 10382: "Later iterations change neither the sets `Θ_e` of the arcs incident to `y` nor the union of
the sets `Ω_z` below the arc `yz_B`".

Formalization: refining a leaf `y` of an arboreal decomposition changes neither `Θ^u` (the union of the
sets `Θ_e` over the arcs incident to `u`) for the other vertices `u` of the arborescence, nor the union of
the bags below any arc of the old arborescence. -/
def par_jrst_correctness.step_later_iterations : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
    (Ω : ℕ → Finset V) (y : ℕ) (T X : Finset V) (z : Finset V → ℕ) (Y' : Digraph ℕ)
    (Θ' : ℕ × ℕ → Finset V) (Ω' : ℕ → Finset V),
    IsArborealDecomp D Y Θ Ω → IsRefinement D Y Θ Ω y T X z Y' Θ' Ω' →
      (∀ u ∈ Y.verts, u ≠ y → incidentGuards Y' Θ' u = incidentGuards Y Θ u) ∧
      ∀ e ∈ Y.arcs, (subtreeBelow Y' e).biUnion Ω' = (subtreeBelow Y e).biUnion Ω

/-- Line 10383: "We remark that this property does not follow from the statement of [CLMS22, Theorem
2.17], which only guarantees a nice decomposition in the sense of [CLMS22, Definition 2.4], since the
decomposition of `fig:jrst-example` is nice."

Formalization: some digraph has a nice arboreal decomposition (`IsNiceDecomp`) of width `2` (at most
`3k - 2` for every `k ≥ 2`, as in [CLMS22, Theorem 2.17]) without the required property
(`HasComponentProperty`). -/
def par_jrst_correctness.not_from_nice : Prop :=
  ∃ (D : Digraph ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset ℕ) (Ω : ℕ → Finset ℕ),
    IsNiceDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω = 2 ∧ ¬ HasComponentProperty D Y Θ Ω

/-- Lines 10385-10386: "The only price is in the running time, since the width test may increase the width
from `w` to `3w+4`. Hence, the bound `O(n^{4k+4w+7})` that the analysis of [Johnson2001] gives for width `w`
becomes `O(n^{4k+12w+23} + n^{c_0})` in `prop:jrst-linkage`, whose exponent is still linear in `k+w`."

Formalization of the arithmetic: for width `w` (so `w' = w + 1` in `O(n^{4k+4w'+3})`) the exponent is
`4k + 4w + 7`; for width `3w + 4` it is `4k + 4(3w+4) + 7 = 4k + 12w + 23`; and this is at most
`23(k + w + 1)`. -/
def par_jrst_correctness.exponent : Prop :=
  ∀ k w : ℕ, 4 * k + 4 * (w + 1) + 3 = 4 * k + 4 * w + 7 ∧
    4 * k + 4 * (3 * w + 4) + 7 = 4 * k + 12 * w + 23 ∧ 4 * k + 12 * w + 23 ≤ 23 * (k + w + 1)

end Paper.Statements
