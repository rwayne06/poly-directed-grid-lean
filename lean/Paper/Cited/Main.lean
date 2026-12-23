import Paper.Defs.Main

/-!
# Cited results of Sections 14 and 15

The results that Sections 14 and 15 take from [Johnson2001], [CLMS22] and [AKKW16], stated as their
sources state them (each one never stronger than its source). They are hypotheses of the proofs that use
them, never axioms. Running times are not formalized (PROMPT section 7): a cited algorithm enters through
a specification of its output.
-/

namespace Paper.Cited

open Paper.Defs

/-- [Johnson2001, (3.1)]: T. Johnson, N. Robertson, P. D. Seymour, R. Thomas, "Directed Tree-Width",
J. Combin. Theory Ser. B 82 (2001) 138-154, published version,
statement (3.1), p. 143: "(3.1) Let `D` be a digraph, and let `w` be an integer. If `D` has a haven of
order `w`, then its tree-width is at least `w-1`." With (p. 143) "Let `D` be a digraph, and let `w ≥ 0` be
an integer. A *haven of order `w`* in `D` is a function `β` assigning to every set `Z ⊆ V(D)` with
`|Z| < w` the vertex-set of a strong component of `D∖Z` in such a way that if `Z' ⊆ Z ⊆ V(D)` with
`|Z| < w`, then `β(Z) ⊆ β(Z')`", and (p. 140) "The *tree-width* of `D` is the least integer `w` such that
`D` has an arboreal decomposition of width `w`."

Formalization: havens are `IsHaven` (the source's definition, with `w ≥ 0`); arboreal decompositions are
the source's (`IsJRSTDecomp`, with the source's arborescences) and their width is `decompWidth`. "Its
tree-width is at least `w - 1`" is read as: every arboreal decomposition of `D` has width at least
`w - 1` (in `ℤ`). This is equivalent to the source's statement for every digraph that has an arboreal
decomposition, and it says nothing about the digraph without vertices, which has none (its tree-width is
not defined in the source). Used for `prop:haven-dtw`. -/
def Johnson2001_3_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (w : ℕ), HasHaven D w →
    ∀ (R : Digraph ℕ) (X : ℕ × ℕ → Finset V) (W : ℕ → Finset V), IsJRSTDecomp D R X W →
      (w : ℤ) - 1 ≤ decompWidth R X W

/-- [CLMS22, Theorem 2.19]: V. Campos, R. Lopes, A. K. Maia, I. Sau, "Adapting the Directed Grid Theorem
into an FPT Algorithm", arXiv 2007.07738v2, Theorem 2.19
("First main contribution"), p. 14: "Let `D` be a digraph and `k` be a non-negative integer. There is an
algorithm running in time `2^{O(k log k)} · n^{O(1)}` that correctly states that `D` admits a haven of order
`k` or produces an arboreal decomposition of `D` of width at most `3k - 2`." With [CLMS22, Definition 2.9],
p. 11: "A *haven of order `k`* in `D` is a function `β` assigning to every set `Z ⊆ V(D)`, with
`|Z| ≤ k - 1`, the vertex set of a strong component of `D ∖ Z` in such way that if `Z' ⊆ Z ⊆ V(D)` then
`β(Z) ⊆ β(Z')`", [CLMS22, Definition 2.3] (arboreal decompositions, p. 8) and [CLMS22, Definition 2.5]
(width, p. 10: "the least integer `k` such that, for all `r ∈ V(R)`, `width(r) ≤ k + 1`").

Formalization of the output only (the running time is not formalized), with CLMS22's own notions: for
every digraph `D` with at least one vertex and every integer `k ≥ 0`, `D` has a haven of order `k` in the
sense of [CLMS22, Definition 2.9] (`CLMS22.IsHaven`, whose values are non-empty, see below) or an arboreal
decomposition in the sense of [CLMS22, Definition 2.3] (`CLMS22.IsArborealDecomp`) whose width in the sense
of [CLMS22, Definition 2.5] (`CLMS22.IsWidth`, the least integer `k₀` with `width(r) ≤ k₀ + 1` at every node)
is at most `3k - 2` (in `ℤ`). The relation to the paper's notions (line 10197: "The havens of [CLMS22,
Definition 2.9] are those defined above, and the arboreal decompositions and width of that article are those
of `def:dtw` (see `rem:clms`)") is made in the proof of `prop:clms-width-test`, with the claims
`sec_algorithms.clms_havens`, `rem_clms.arboreal_iff` and `rem_clms.width_eq`.

Strong components. CLMS22, Section 2.1 (p. 7), defines: "A digraph `D` is strongly connected if, for
every pair of vertices `u, v ∈ V(D)`, there is a walk from `u` to `v` and a walk from `v` to `u` in `D`",
and "A strong component of `D` is a maximal induced subdigraph of `D` that is strongly connected". Read
literally (`CLMS22.IsStrongComponent`), the digraph without vertices is strongly connected, so a digraph
`D - Z` without vertices has the empty set as its (only) strong component, while a digraph with a vertex has
only non-empty strong components. (a) The paper reads CLMS22's strong components as non-empty (line 10198,
"Here, as in our definition, strong components are non-empty, as [CLMS22, Proposition 2.12] ...
requires"); with this reading a haven of [CLMS22, Definition 2.9] is a `CLMS22.IsHaven` whose values on the
sets `Z` with `|Z| ≤ k - 1` are non-empty, which is how the first alternative is stated here. (b) Under the
literal reading, the values may be empty.

Departure from the source (not stronger than the source's statement under both readings of strong
components, with CLMS22's Definitions 2.2 and 2.3 read as written, see the next paragraph): the hypothesis
`V(D) ≠ ∅` is added (the paper keeps it, `n ≥ 1`); under reading (a) the source's statement would be false
for the digraph without vertices (no haven of order `k ≥ 1`, no arboreal decomposition). For `V(D) ≠ ∅`
the Lean statement is the source's statement under reading (a), and it also follows from the source under
reading (b): if `k ≤ |V(D)|`, every set `Z` with `|Z| ≤ k - 1` leaves a vertex, so `D - Z` has only
non-empty strong components and both notions of haven of order `k` coincide; if `k > |V(D)|`, the
decomposition with one node whose bag is `V(D)` has width `|V(D)| - 1 ≤ 3k - 2`, so the second alternative
holds anyway. The source allows loops and parallel arcs; the statement is used here only for the paper's
digraphs. Used for `prop:clms-width-test`.

Guards and bags (two further reading questions, on the notion of arboreal decomposition). (1) CLMS22's
Definition 2.2 (p. 8) begins "Let `D` be a digraph, `Z ⊆ V(D)`, and `S ⊆ V(D) \ Z`", so a `Z`-guarded
set is disjoint from its guard, and `CLMS22.IsGuarded` follows this wording (as does the paper, `rem:clms`,
line 3902: "the `Z`-normal sets (required to be disjoint from `Z`)"; Johnson2001, p. 140: "a set
`S ⊆ V(D) - Z` is `Z`-normal"). CLMS22's own worked example after Definition 2.3 (p. 9, Figure 4: "A
digraph `D` and an arboreal decomposition of `D` of width two") uses a looser notion: for the arc `e` with
`X_e = {b, c}`, "`⋃{W_r : r ∈ V(R) and r > e}` = `V(D) \ {a}` and, by item (ii) described above, this set
must be `{b,c}`-guarded", although it contains `b` and `c`; that triple is not a `CLMS22.IsArborealDecomp`.
(2) CLMS22 writes `𝒲 = {W_r : r ∈ V(R)}` and asks that "`𝒲` is a partition of `V(D)` into non-empty
sets"; `CLMS22.IsArborealDecomp` reads `𝒲` as an indexed family (distinct nodes have disjoint bags), while
read as a set of bags it would also allow `W_r = W_{r'}` for distinct nodes `r, r'`. Under the looser
readings of (1) or (2), the statement of Theorem 2.19 promises only a looser decomposition, and the Lean
statement, which asks for a decomposition with guards disjoint from the unions below their arcs and with
pairwise disjoint bags, is stronger than that statement (no width-preserving conversion from the looser
to the strict notion is known to us). The strict form is supported by the source's proof of Theorem 2.19
(p. 24): "Applying Theorem 2.17 with input `D`, we either produce an arboreal decomposition of `D` of
width at most `3k - 2` or find a set `T` ..., by Lemma 2.18 ... `D` admits a haven of order `k`".
Theorem 2.17 (p. 13) produces a nice arboreal decomposition, and by Definition 2.4 (iii) (p. 9) in a nice
decomposition "`⋃{W_r : r ∈ V(R), r > e}` induces a strong component of `D \ X_e`", hence is disjoint from
`X_e`; the decomposition built in the proof of Theorem 2.17 (pp. 22-24) spreads the bag of a leaf "into
non-empty sets" that partition it, so distinct nodes get disjoint bags. Under the readings of (1) and (2)
that follow Definitions 2.2 and 2.3 as written, the Lean statement is not stronger than the statement of
Theorem 2.19. -/
def CLMS22_thm_2_19 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), D.verts.Nonempty → ∀ k : ℕ,
    (∃ β, CLMS22.IsHaven D k β ∧ ∀ Z, Z ⊆ D.verts → (Z.card : ℤ) ≤ (k : ℤ) - 1 → (β Z).Nonempty) ∨
      ∃ R X W, CLMS22.IsArborealDecomp D R X W ∧
        ∃ k₀ : ℤ, CLMS22.IsWidth R X W k₀ ∧ k₀ ≤ 3 * (k : ℤ) - 2

/-- [Johnson2001, (4.8), with (4.4), (4.6), (4.7)], published version,
p. 151: "(4.8) For all fixed integers `k, w ≥ 0` there exists a
polynomial-time algorithm to solve the following problem. Instance: A directed graph `D` on `n` vertices,
an arboreal decomposition `(R, X, W)` of `D` of width at most `w - 1`, a sequence `σ` of `2k` vertices of
`D`, and a set `M ⊆ {1, 2, ..., n}`. Question: Does there exist a `σ`-linkage `L` in `D` with
`|V(L)| ∈ M`?" The running-time bounds are (4.4) (p. 148): "Running time: `O(n^{α+1})`, assuming Axioms 1
and 2 are satisfied", (4.6) (p. 150): "in time `O((|A| + |B|)^{4(k+w)+2})`", and (4.7) (p. 150): "in time
`O((|A| + 1)^{4(k+w)+1})`"; `σ`-linkages are defined on p. 149 (`IsSigmaLinkage`).

Formalization of the output only (the running time is not formalized): for all `k, w ≥ 0` and every
vertex type there is an answer function on the instances (the digraph, the decomposition, `σ` given as the
two maps `s, t : Fin k → V`, and `M`) that answers `true` exactly when the question has a positive answer,
for every instance as in the statement (an arboreal decomposition of width at most `w - 1`, in `ℤ`, with
the source's arborescences, `IsJRSTDecomp`; vertices of `D`; `M ⊆ {1, …, n}`). Without its time bound this
specification is satisfiable by a non-constructive decision, so as a hypothesis it carries no content
beyond the problem's definition; it is stated for the dependency structure of `prop:jrst-linkage`. The
paper's remark that "the analysis of [Johnson2001] applies as written" to decompositions with the required
property (line 10384) concerns the correctness of (4.3) and (4.4) as described (the numbering of the arcs
leaving a vertex, and the disjointness of the sets `S_i` from `Θ^y`, lines 10313-10317) as well as the
running time; in this output-only model it has no content, since the specification above is met by a
correct answer on every decomposition. Read literally, the itinerary recursion ((4.4) with (4.6) and
(4.7)) also needs itineraries at `l = 0`, which the definition of a `(k, w)`-itinerary (p. 149: "Let `l` be
an integer with `1 ≤ l ≤ |S|`") excludes: with `f(0, ()) = 1` and `f(0, σ) = 0` for `σ` non-empty, and
with `l₁ = 0` allowed in the proof of (4.6) (p. 150: "we select an integer `l₁` with `1 ≤ l₁ ≤ |A|`
arbitrarily", which leaves out the linkages that avoid `A`, while `l - l₁ = 0` covers those that avoid
`B`). This does not affect the statement above, which concerns only the output of (4.8). -/
def Johnson2001_4_8 : Prop :=
  ∀ k w : ℕ, ∀ (V : Type) [DecidableEq V],
    ∃ ans : Digraph V → Digraph ℕ → (ℕ × ℕ → Finset V) → (ℕ → Finset V) → (Fin k → V) →
        (Fin k → V) → Finset ℕ → Bool,
      ∀ (D : Digraph V) (R : Digraph ℕ) (X : ℕ × ℕ → Finset V) (W : ℕ → Finset V) (s t : Fin k → V)
        (M : Finset ℕ), IsJRSTDecomp D R X W → decompWidth R X W ≤ (w : ℤ) - 1 →
        (∀ i, s i ∈ D.verts ∧ t i ∈ D.verts) → M ⊆ Finset.Icc 1 D.verts.card →
        (ans D R X W s t M = true ↔ ∃ L : Digraph V, IsSigmaLinkage D L s t ∧ L.verts.card ∈ M)

/-- [AKKW16, Lemma 4.2]: S. A. Amiri, K. Kawarabayashi, S. Kreutzer, P. Wollan, "The Erdős–Pósa Property
for Directed Graphs", arXiv 1603.02504v3, Lemma 4.2, p. 9:
"Let `𝒞` be a class of digraphs of bounded directed tree width. Then every strongly connected digraph has
the Erdős-Pósa-property within `𝒞` with respect to butterfly and topological minors." With p. 9: "a digraph
`H` has the Erdős-Pósa-property within a class `𝒞` of digraphs if the condition of Definition 1.1 is
satisfied for every `G ∈ 𝒞`", and Definition 1.1, p. 2: "A digraph `H` has the Erdős-Pósa property for
topological minors if there is a function `f : ℕ → ℕ` such that for all `k ≥ 0`, every digraph `G` either
contains `k` disjoint subgraphs each containing `H` as a topological minor or there is a set `S ⊆ V(G)` of at
most `f(k)` vertices such that `G - S` does not contain `H` as a topological minor. The definition for
butterfly minors is analogous."

Formalization (butterfly minors only, which is what the paper uses): for every strongly connected `H` and
every bound `w` (the class of the digraphs with an arboreal decomposition of [Johnson2001] of width at most
`w`), there is `f : ℕ → ℕ` such that for all `k` every such `G` contains `k` pairwise disjoint subgraphs
each containing `H` as a butterfly minor (`HasDisjointModels`), or a set `S ⊆ V(G)` with `|S| ≤ f(k)` such
that `H` is not a butterfly minor of `G - S`. "Disjoint" is vertex-disjoint.

Definitions. AKKW16's butterfly minors (Definition 3.1, p. 4: "Let `G` be a digraph. An edge
`e = (u, v) ∈ E(G)` is butterfly-contractible if `e` is the only outgoing edge of `u` or the only incoming
edge of `v`. In this case the graph `G'` obtained from `G` by butterfly-contracting `e` is the graph with
vertex set `(V(G) - {u, v}) ∪ {x_{u,v}}`, where `x_{u,v}` is a fresh vertex. The edges of `G'` are the same
as the edges of `G` except for the edges incident with `u` or `v`. Instead, the new vertex `x_{u,v}` has
the same neighbours as `u` and `v`, eliminating parallel edges. A digraph `H` is a butterfly-minor of `G`,
denoted `H ⪯_b G`, if it can be obtained from a subgraph of `G` by butterfly contraction.") are those of
`def:butterfly` (`IsButterflyMinor`), as the paper says at line 10075: "Here, we use butterfly minors as in
`def:butterfly`, which agrees with [AKKW16, Definition 3.1]." The condition on the contracted arc, the new
vertex, the arcs not incident with `u` or `v`, the removal of parallel arcs, and "obtained from a subgraph"
by contractions (each checked in the digraph at hand, up to the names of the new vertices) coincide; "the
same neighbours" is read with directions (in- and out-neighbours), the only meaningful reading for
digraphs. AKKW16's digraphs have no loops (p. 3: "All graphs and digraphs in this paper are finite without
loops"), which matches the deletion of loops in `def:butterfly`. AKKW16 does not exclude parallel edges
in its input digraphs; the paper's digraphs have none, and on them the two relations coincide. AKKW16's
directed
tree decompositions (Definition 3.5, p. 6, introduced by "We briefly recall the definition of directed tree
width from [4]", [4] = Johnson2001) are read, as the paper reads them at line 10076, as the arboreal
decompositions of [Johnson2001], with Johnson2001's own arborescences (`IsJRSTDecomp`); the width is
`decompWidth` (AKKW16: "the least integer `w` such that `|Γ(t)| ≤ w + 1` for all `t ∈ V(T)`"). AKKW16's
literal Definition 3.5 differs from Johnson2001's in two places, both of which allow more decompositions:
its arborescence (p. 6) has "a unique directed path from `r0` to `r`" (Johnson2001: a unique directed
walk; a unique walk gives a unique path, but not conversely), and its bags form "a partition of `V(G)`"
(Johnson2001: "into nonempty sets"). Hence every decomposition of Johnson2001 of width at most `w` is one of
AKKW16, every digraph of the class above has AKKW16 directed tree width at most `w`, and the statement is
the source's statement for a subclass of a class of bounded directed tree width: it is weaker than the
source (it says nothing about the digraphs that have only AKKW16 decompositions of width at most `w`). The
passage to the decompositions of `def:dtw` is `sec_main_patterns.decomp_compat`.

This qualitative statement is recorded for comparison with the source only: it is not a hypothesis of any
proof (`prop:akkw` is derived from the bound of the proof, `AKKW16_lem_4_2_bound`). -/
def AKKW16_lem_4_2 : Prop :=
  ∀ (U : Type) [DecidableEq U] (H : Digraph U), IsStronglyConnected H → ∀ w : ℕ,
    ∃ f : ℕ → ℕ, ∀ k : ℕ, ∀ (V : Type) [DecidableEq V] (G : Digraph V),
      (∃ R X W, IsJRSTDecomp G R X W ∧ decompWidth R X W ≤ (w : ℤ)) →
      HasDisjointModels H G k ∨
        ∃ S : Finset V, S ⊆ G.verts ∧ S.card ≤ f k ∧ ¬ IsButterflyMinor H (G.deleteVerts S)

/-- The bound of [AKKW16, Lemma 4.2] given in its proof (arXiv 1603.02504v3, p. 9): "Let `w` be an
upper bound of the directed tree width of all `G ∈ 𝒞`. We claim that we can take `f(k) = k · (w + 1)` as
function witnessing the Erdős-Pósa-property. ... As `|S'| ≤ w + 1 + f(k-1) ≤ k · (w+1) = f(k)` the claim
follows." The same bound is stated in [HKMM26b, Lemma 1.5] (arXiv 2602.11716v1, p. 5): "Let `G` be a
directed graph with `dtw(G) ≤ w`. For each strongly connected directed graph `H`, the graph `G` has either
`k` disjoint copies of `H` as a topological (butterfly) minor, or contains a set `T` of at most `k·(w+1)`
vertices such that `H` is not a topological (butterfly) minor of `G - T`."

Formalization: as `AKKW16_lem_4_2` with `f(k) = k(w+1)`, for the digraphs with an arboreal decomposition
of [Johnson2001] (`IsJRSTDecomp`) of width at most `w`. As there, AKKW16's literal Definition 3.5 (an
arborescence with "a unique directed path from `r0` to `r`", bags forming "a partition of `V(G)`" without
"nonempty") allows more decompositions than Johnson2001's, so restricting to Johnson2001's decompositions
gives a weaker statement than the source's. The definitions are AKKW16's (see `AKKW16_lem_4_2`), not
HKMM26b's: HKMM26b's literal definition of butterfly contraction (p. 8) keeps only
the arcs entering `u` and leaving `v`, which gives a different, weaker minor relation, under which HKMM26b's
statement would not give `prop:akkw`. This statement is the claim of AKKW16's proof (not of its statement,
which is qualitative, as the paper says at line 10073), and the statement of HKMM26b Lemma 1.5 read with
the standard butterfly minors that it cites from AKKW16, which are those of `def:butterfly` (line 10075:
"Here, we use butterfly minors as in `def:butterfly`, which agrees with [AKKW16, Definition 3.1]"; see
`AKKW16_lem_4_2`). No source states exactly this proposition: it is
the bound from the proof of [AKKW16, Lemma 4.2] (checked against that proof), restated in [HKMM26b, Lemma
1.5] with HKMM26b's nonstandard butterfly contraction. Used for `prop:akkw`. -/
def AKKW16_lem_4_2_bound : Prop :=
  ∀ (U : Type) [DecidableEq U] (H : Digraph U), IsStronglyConnected H → ∀ w k : ℕ,
    ∀ (V : Type) [DecidableEq V] (G : Digraph V),
      (∃ R X W, IsJRSTDecomp G R X W ∧ decompWidth R X W ≤ (w : ℤ)) →
      HasDisjointModels H G k ∨
        ∃ S : Finset V, S ⊆ G.verts ∧ S.card ≤ k * (w + 1) ∧ ¬ IsButterflyMinor H (G.deleteVerts S)

end Paper.Cited
