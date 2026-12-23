import Paper.Defs.Prelim
import Paper.Defs.Undirected
import Mathlib.Probability.Independence.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.EReal.Basic

/-!
# Cited textbook results of Sections 3.1 and 3.2, in the form of their sources

The paper takes these results from textbooks ("We state all of them without proof", line 3391). The
paper's restatements are claims in `Paper.Statements` (files `PrelimDigraphs.lean` and
`PrelimTextbook.lean`), to be proved in Lean; the statements below are the sources' statements, kept as
fallback assumptions. Each docstring quotes the source verbatim and names the copy
consulted. Where a source's digraphs or graphs are more general than the paper's, the statement is
made for the paper's (finite, loopless, without parallel arcs) digraphs, which is a special case and so
weaker than the source. Where a source's definitions differ from the paper's, the source's definition
is used, with the relation explained in the docstring.

Only works of which a copy was consulted appear here. The elementary facts of lines 3439-3442 cite
works of which no copy was available (MitzenmacherU05, MolloyR02, Steele04, GrahamKP94,
BjornerBrenti05); they have no source statement in `Paper.Cited` and are claims of the paper in
`Paper.Statements` (file `PrelimTextbook.lean`), to be proved directly.
-/

namespace Paper.Cited

open Paper.Defs MeasureTheory ProbabilityTheory Matrix

/-- Source of `obs:walk-path`. Bang-Jensen and Gutin, *Digraphs: Theory, Algorithms and Applications*,
Proposition 1.4.1. Copy consulted: the manuscript of the
2nd edition dated 15 August 2007 (the paper cites the 1st edition of 2002; the numbering of this
statement is the same), printed p. 13 (PDF p. 31):

"Proposition 1.4.1 Let D be a digraph and let x, y be a pair of distinct vertices in D. If D has an
(x, y)-walk W, then D contains an (x, y)-path P such that A(P) ⊆ A(W). If D has a closed (x, x)-walk W,
then D contains a cycle C through x such that A(C) ⊆ A(W)."

Formalization: only the first sentence (the part the paper uses), which is weaker than the source.
The source's digraphs ("a non-empty finite set V(D) of elements called vertices and a finite set A(D)
of ordered pairs of distinct vertices called arcs", p. 2) are the paper's digraphs, non-empty (here
automatic, as `x ∈ V(D)`). A walk of the source is an alternating sequence of vertices and arcs; without
parallel arcs it is determined by its vertex sequence, so it is a core `IsWalk`, and `A(W)` is the set of
the pairs of consecutive vertices (`listArcs W`). A path is a walk with distinct vertices (core
`IsPath`). This proposition is not an assumption of the validation: its first sentence, in the form
the paper uses (`u ≠ v`, a path whose arcs are arcs of `W`), is the claim
`Paper.Statements.obs_walk_path.source`, proved in Lean by the walk-to-path induction
(`Paper.Proofs.obs_walk_path.source`), and `Paper.Proofs.obs_walk_path` takes that claim, not this
statement, as a hypothesis. The statement below is equivalent to that claim
(`Paper.Checks.BangJensenG02_prop_1_4_1_iff_source`). -/
def BangJensenG02_prop_1_4_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (x y : V), x ∈ D.verts → y ∈ D.verts → x ≠ y →
    ∀ W, IsWalk D W → StartsAt W x → EndsAt W y →
      ∃ P, IsPath D P ∧ StartsAt P x ∧ EndsAt P y ∧ ∀ e ∈ listArcs P, e ∈ listArcs W

/-- Source of the topological order (Section 3.2, line 3443). Bang-Jensen and Gutin, *Digraphs*,
Proposition 1.4.3. Copy consulted: the 2007 manuscript of
the 2nd edition (same numbering as the cited 1st edition), printed p. 13 (PDF p. 31):

"Let D be a digraph and let x1, x2, . . . , xn be an ordering of its vertices. We call this ordering an
acyclic ordering if, for every arc xi xj in D, we have i < j. [...] Proposition 1.4.3 Every acyclic
digraph has an acyclic ordering of its vertices."

and, on the same page, "A digraph D is acyclic if it has no cycle."

Formalization: digraphs of the source are non-empty, hence `V(D) ≠ ∅`. An ordering of the vertices is
a list `xs` without repetitions whose entries are exactly the vertices of `D`. A cycle of the source
(p. 11: a closed walk `x₁x₂…x_k` with `x₁, …, x_{k-1}` distinct, `k ≥ 3` and `x₁ = x_k`) is exactly a
core `IsCycle` (the list `[x₁, …, x_{k-1}]` of at least two distinct vertices with the arcs between
consecutive entries and the arc `x_{k-1}x₁`), so "acyclic" is the core `IsAcyclic`. -/
def BangJensenG02_prop_1_4_3 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), D.verts.Nonempty → IsAcyclic D →
    ∃ xs : List V, xs.Nodup ∧ xs.toFinset = D.verts ∧
      ∀ (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length), (xs[i], xs[j]) ∈ D.arcs → i < j

/-- Source of the ordering of the strong components (Section 3.2, line 3444). Bang-Jensen and Gutin,
*Digraphs*, Section 1.5. Copy consulted: the 2007
manuscript of the 2nd edition, printed pp. 16-17 (PDF pp. 34-35):

"A digraph D is strongly connected (or, just, strong) if, for every pair x, y of distinct vertices in
D, there exists an (x, y)-walk and a (y, x)-walk. [...] We define a digraph with one vertex to be
strongly connected. [...] A strong component of a digraph D is a maximal induced subdigraph of D which
is strong. [...] By Proposition 1.4.3, the vertices of SC(D) have an acyclic ordering. This implies
that the strong components of D can be labeled D1, . . . , Dt such that there is no arc from Dj to Di
unless j < i."

Formalization: digraphs of the source are non-empty (`V(D) ≠ ∅`); strong and strong component are the
source's notions (`IsStrongBJG`, `IsStrongComponentBJG`, with walks); a labelling `D₁, …, D_t` is a list
without repetitions of the vertex sets of the strong components (indices from `0`). Reading: "there is
no arc from `D_j` to `D_i` unless `j < i`" is meant for distinct components `i ≠ j` (for `i = j` it
would forbid the arcs inside a component, which the source does not intend: it calls the result an
"acyclic ordering of the strong components"). -/
def BangJensenG02_sec_1_5 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), D.verts.Nonempty →
    ∃ Ds : List (Finset V), Ds.Nodup ∧ (∀ X, X ∈ Ds ↔ IsStrongComponentBJG D X) ∧
      ∀ (i j : ℕ) (hi : i < Ds.length) (hj : j < Ds.length), i ≠ j →
        (∃ e ∈ D.arcs, e.1 ∈ Ds[j] ∧ e.2 ∈ Ds[i]) → j < i

/-- Source of `prop:grv`. Bang-Jensen and Gutin, *Digraphs*, Theorem 8.4.1. Copy consulted:
the 2007 manuscript of the 2nd edition (same numbering as the
cited 1st edition), printed p. 435 (PDF p. 453):

"Theorem 8.4.1 (The Gallai-Roy-Vitaver theorem) [297, 646, 727] For every digraph D,
χ(D) ≤ lp(D) + 1."

with, on the same page: "the chromatic number of an undirected graph G = (V, E), denoted χ(G) is the
smallest natural number k for which V can be partitioned into disjoint independent sets V1, V2, . . . ,
Vk. [...] For convenience we also define χ(D) for every digraph as χ(D) = χ(UG(D)). For an arbitrary
digraph lp(D) denotes the length of a longest path in D."

Formalization: digraphs of the source are non-empty (`V(D) ≠ ∅`). `lp(D) = ℓ` is stated as: some path
of `D` has `ℓ` arcs (`ℓ + 1` vertices) and no path has more (length of a walk = number of arcs, p. 11).
`UG(D)` ("the unique graph G such that D is a biorientation of G", p. 18) is the core `underlying D`
(on the vertex set `V(D)`, with an edge between distinct `u, v` if `uv` or `vu` is an arc), and `χ` is
Mathlib's `chromaticNumber` (the least `k` with a proper colouring by `k` colours, in `ℕ∞`). -/
def BangJensenG02_thm_8_4_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), D.verts.Nonempty →
    ∀ ℓ : ℕ, (∃ P, IsPath D P ∧ P.length = ℓ + 1) → (∀ P, IsPath D P → P.length ≤ ℓ + 1) →
      (underlying D).chromaticNumber ≤ ((ℓ + 1 : ℕ) : ℕ∞)

/-- Source of `prop:menger`. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*
(Springer 2003), Theorem 9.1. Copy consulted: the cited book,
printed p. 131 (PDF p. 169):

"Recall that a path is an S − T path if it runs from a vertex in S to a vertex in T. A set C of vertices
is called S − T disconnecting if C intersects each S − T path (C may intersect S ∪ T).

Theorem 9.1 (Menger's theorem (directed vertex-disjoint version)). Let D = (V, A) be a digraph and let
S, T ⊆ V. Then the maximum number of vertex-disjoint S − T paths is equal to the minimum size of an
S − T disconnecting vertex set."

Formalization: for the paper's digraphs, a special case of Schrijver's (finite digraphs with possible
loops and parallel arcs, p. 28), which makes the statement weaker. Schrijver's paths (p. 31: walks
`(v₀, a₁, v₁, …, a_k, v_k)`, `k ≥ 0`, with distinct `v₀, …, v_k`) are the core `IsPath`; an `S − T` path
is an `IsXYPath`; a family of vertex-disjoint `S − T` paths is an `S`-`T`-linkage (`IsXYLinkage`). A
disconnecting vertex set is a set `C ⊆ V(D)` meeting every `S`-`T`-path. "The maximum equals the
minimum" is stated as: there are a linkage `R` of maximum order and a disconnecting set `C` of minimum
size with `|R| = |C|`. -/
def Schrijver03_thm_9_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (S T : Finset V), S ⊆ D.verts → T ⊆ D.verts →
    ∃ (R : Finset (List V)) (C : Finset V),
      IsXYLinkage D S T R ∧ (∀ R', IsXYLinkage D S T R' → R'.card ≤ R.card) ∧
      C ⊆ D.verts ∧ (∀ P, IsPath D P → IsXYPath S T P → ∃ v ∈ P, v ∈ C) ∧
      (∀ C' : Finset V, C' ⊆ D.verts → (∀ P, IsPath D P → IsXYPath S T P → ∃ v ∈ P, v ∈ C') →
        C.card ≤ C'.card) ∧
      R.card = C.card

/-- Source of `prop:pym`. Schrijver, *Combinatorial Optimization*, Section 9.6c, Corollary 9.12a.
Copy consulted: the cited book, printed pp. 140-141 (PDF pp. 178-179):

"Let D = (V, A) be a directed graph and let X, Y ⊆ V. Call X linked to Y if |X| = |Y| and D has |X|
vertex-disjoint X − Y paths."

"Corollary 9.12a. Let D = (V, A) be a digraph, let X′ be linked to Y′, and let X′′ be linked to Y′′.
Then there exist X and Y with X′ ⊆ X ⊆ X′ ∪ X′′ and Y′′ ⊆ Y ⊆ Y′ ∪ Y′′ such that X is linked to Y."

Formalization: for the paper's digraphs (a special case of Schrijver's, so weaker); the sets are
subsets of `V(D)` (as in the definition of "linked"); "linked to" is `IsLinkedTo` (Schrijver's `X − Y`
paths are the paper's `X`-`Y`-paths, and `|X|` vertex-disjoint ones form an `X`-`Y`-linkage of order
`|X|`). -/
def Schrijver03_cor_9_12a : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (X' Y' X'' Y'' : Finset V),
    X' ⊆ D.verts → Y' ⊆ D.verts → X'' ⊆ D.verts → Y'' ⊆ D.verts →
    IsLinkedTo D X' Y' → IsLinkedTo D X'' Y'' →
    ∃ X Y : Finset V, X' ⊆ X ∧ X ⊆ X' ∪ X'' ∧ Y'' ⊆ Y ∧ Y ⊆ Y' ∪ Y'' ∧ IsLinkedTo D X Y

/-- Source of `prop:lp` (strong duality and dual attainment). Boyd and Vandenberghe, *Convex
Optimization* (Cambridge University Press 2004), Section 5.2.3. Copy consulted:
the seventh printing with corrections (2009, same pagination as the
print edition), printed pp. 226-227 (PDF pp. 240-241):

"If the equality d⋆ = p⋆ (5.24) holds, i.e., the optimal duality gap is zero, then we say that strong
duality holds. [...] if the primal problem (5.1) is convex, i.e., of the form minimize f0(x) subject to
fi(x) ≤ 0, i = 1, . . . , m, Ax = b, (5.25) with f0, . . . , fm convex, we usually (but not always) have
strong duality. [...] Slater's condition can be refined when some of the inequality constraint
functions fi are affine. If the first k constraint functions f1, . . . , fk are affine, then strong
duality holds provided the following weaker condition holds: There exists an x ∈ relint D with
fi(x) ≤ 0, i = 1, . . . , k, fi(x) < 0, i = k + 1, . . . , m, Ax = b. (5.27) In other words, the affine
inequalities do not need to hold with strict inequality. Note that the refined Slater condition (5.27)
reduces to feasibility when the constraints are all linear equalities and inequalities, and dom f0 is
open.

Slater's condition (and the refinement (5.27)) not only implies strong duality for convex problems. It
also implies that the dual optimal value is attained when d⋆ > −∞, i.e., there exists a dual feasible
(λ⋆, ν⋆) with g(λ⋆, ν⋆) = d⋆ = p⋆."

with the definitions of Section 5.1 (pp. 215-216): the Lagrangian "L(x, λ, ν) = f0(x) + Σ_{i=1}^m λi fi(x)
+ Σ_{i=1}^p νi hi(x)", the dual function "g(λ, ν) = inf_{x∈D} L(x, λ, ν)" (which may be −∞), `p⋆` the
optimal value of the problem, and (Section 5.2, p. 223) the dual problem "maximize g(λ, ν) subject to
λ ⪰ 0" with optimal value `d⋆`.

Formalization: the case of affine data, which is weaker than the source: `x ∈ ℝⁿ`, `f₀(x) = cᵀx` (so
`D = ℝⁿ`, which is open), `fᵢ(x) = (Fx - e)ᵢ` for `i ∈ [m]` (all affine, `k = m`), and the equality
constraints `Ax = b` (`hᵢ(x) = (Ax - b)ᵢ`). Then (5.27) is feasibility, as the source remarks. `p⋆` and
`d⋆` are extended reals (`EReal`; `p⋆ = +∞` if infeasible, `g` may be `-∞`). The conclusion is strong
duality `d⋆ = p⋆` and, if `d⋆ > -∞`, a dual feasible `(λ, ν)` (`λ ≥ 0`) with `g(λ, ν) = d⋆`.
Complementary slackness (Section 5.5.2, also cited by the paper) is an elementary consequence in the
linear case and is not stated here. -/
def BoydVandenberghe04_sec_5_2_3 : Prop :=
  ∀ (n m p : ℕ) (c : Fin n → ℝ) (F : Matrix (Fin m) (Fin n) ℝ) (e : Fin m → ℝ)
    (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ),
    (∃ x : Fin n → ℝ, F *ᵥ x - e ≤ 0 ∧ A *ᵥ x = b) →
    let pstar : EReal :=
      ⨅ (x : Fin n → ℝ) (_ : F *ᵥ x - e ≤ 0 ∧ A *ᵥ x = b), ((c ⬝ᵥ x : ℝ) : EReal)
    let g : (Fin m → ℝ) → (Fin p → ℝ) → EReal := fun lam nu =>
      ⨅ x : Fin n → ℝ, ((c ⬝ᵥ x + lam ⬝ᵥ (F *ᵥ x - e) + nu ⬝ᵥ (A *ᵥ x - b) : ℝ) : EReal)
    let dstar : EReal := ⨆ (lam : Fin m → ℝ) (_ : 0 ≤ lam) (nu : Fin p → ℝ), g lam nu
    dstar = pstar ∧ (⊥ < dstar → ∃ (lam : Fin m → ℝ) (nu : Fin p → ℝ), 0 ≤ lam ∧ g lam nu = dstar)

/-- Source of `prop:lll`. Alon and Spencer, *The Probabilistic Method*, 3rd edition (Wiley 2008),
Corollary 5.1.2. Copy consulted: the cited edition, printed p. 69
(PDF p. 88), transcribed from the page image:

"Corollary 5.1.2 [The Local Lemma; Symmetric Case] Let A1, A2, . . . , An be events in an arbitrary
probability space. Suppose that each event Ai is mutually independent of a set of all the other events
Aj but at most d, and that Pr[Ai] ≤ p for all 1 ≤ i ≤ n. If ep(d + 1) ≤ 1 (5.5) then
Pr[⋀_{i=1}^n Āi] > 0."

and, for the meaning of "mutually independent of a set of events" (Section 8.1, printed p. 120, PDF
p. 139): "then Bi is mutually independent of {Bj}j∈J, that is, independent of any Boolean function of
those Bj."

Formalization: events are measurable sets `A i`, `i ∈ [n]`, of a probability space; "mutually
independent of a set of all the other events `A_j` but at most `d`": there is `Γ ⊆ [n] ∖ {i}` with
`|Γ| ≤ d` such that the σ-algebra generated by `A_i` is independent of the σ-algebra generated by the
`A_j`, `j ∈ [n] ∖ (Γ ∪ {i})` (the sets of that σ-algebra are the Boolean functions of these finitely
many events); `d` is a natural number; `e = Real.exp 1`; `Pr` is `μ.real`. -/
def AlonSpencer08_cor_5_1_2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n d : ℕ) (p : ℝ)
    (A : ℕ → Set Ω),
    (∀ i ∈ Finset.Icc 1 n, MeasurableSet (A i)) →
    (∀ i ∈ Finset.Icc 1 n, ∃ Γ : Finset ℕ, Γ ⊆ Finset.Icc 1 n \ {i} ∧ Γ.card ≤ d ∧
      Indep (MeasurableSpace.generateFrom {A i})
        (MeasurableSpace.generateFrom {s | ∃ j ∈ Finset.Icc 1 n, j ∉ Γ ∧ j ≠ i ∧ s = A j}) μ) →
    (∀ i ∈ Finset.Icc 1 n, μ.real (A i) ≤ p) →
    Real.exp 1 * p * (d + 1) ≤ 1 →
    0 < μ (⋂ i ∈ Finset.Icc 1 n, (A i)ᶜ)

/-- Source of `obs:greedy`. Diestel, *Graph Theory*, 5th edition (Springer 2017), Proposition 5.2.2.
Copy consulted: the cited edition, printed p. 123 (PDF p. 142):

"Proposition 5.2.2. Every graph G satisfies χ(G) ⩽ col(G) = max { δ(H) | H ⊆ G } + 1."

with (Section 5.0, p. 119) "the smallest integer k such that G has a k-colouring, a vertex colouring
c: V → {1, . . . , k}. This k is the (vertex-) chromatic number of G; it is denoted by χ(G)", (p. 122)
the colouring number `col(G)`, and (Section 1.2) `δ(G)`, the minimum degree.

Formalization: only the consequence `χ(G) ≤ max {δ(H) | H ⊆ G} + 1` (the colouring number dropped),
which is weaker than the source. Graphs are finite simple graphs (Diestel's convention): Mathlib
`SimpleGraph` on a finite type `W`, non-empty (reading: `δ(H)` is defined for non-empty `H`, so the
maximum is over the non-empty subgraphs `H ⊆ G`, which exist when `G` is non-empty). Subgraphs are
Mathlib `Subgraph`s, the degree of `v` in `H` is the number of its neighbours in `H`, and
"`max {δ(H)} = k`" is: some non-empty `H` has minimum degree `k`, and every non-empty `H` has a vertex
of degree at most `k`. `χ` is Mathlib's `chromaticNumber`. -/
def Diestel17_prop_5_2_2 : Prop :=
  ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W) (k : ℕ),
    (∃ H : G.Subgraph, H.verts.Nonempty ∧ (∃ v ∈ H.verts, (H.neighborSet v).ncard = k) ∧
      ∀ v ∈ H.verts, k ≤ (H.neighborSet v).ncard) →
    (∀ H : G.Subgraph, H.verts.Nonempty → ∃ v ∈ H.verts, (H.neighborSet v).ncard ≤ k) →
    G.chromaticNumber ≤ ((k + 1 : ℕ) : ℕ∞)

end Paper.Cited
