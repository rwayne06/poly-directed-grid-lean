import Paper.Defs.Time
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Group.Int

/-!
# Claims of Section 4 (`sec:time`, lines 4045-4491): minimal linkages and time

One `def … : Prop` for each claim of the section: the numbered lemmas `lem:reroute-exists`,
`lem:order-at-cut` (items (i)-(iii)) and `lem:chain-of-cuts`, the steps of their proofs, the claims of
the text, and the claims of the captions of `fig:minimal`, `fig:residual`, `fig:simple-row`,
`fig:separator-cut` and `fig:residual-cycle` (stated about the explicit digraphs of `Paper.Defs.Time`).

Standing setting ("the setting of `def:residual`"): `G` is a subgraph of `D` and `𝓡` is a linkage of
`D`; `Γ = D(𝓡 ∪ G) = linkUnion 𝓡 G` and `𝓝 = residual 𝓡 G`. Every statement quantifies over
`V : Type` with decidable equality, `D`, `G`, `𝓡` and assumes `G.IsSubgraph D` and `IsLinkage D 𝓡`.

The paragraphs after `fig:residual-cycle` relate the section to the literature. The restatement of
[KawarabayashiK15, Lemma 2.15] (lines 4476-4477) is the claim `sec_time_cuts.kk15_lemma_2_15`. Line 4478
describes the proof of that lemma (a `st(𝓡)`-`en(𝓡)`-separator of `D(𝓡 ∪ G) - e` with one vertex on each
path of `𝓡` other than `R`); it is not formalized as a claim of its own, and the same separator is the one
taken in step 1 of the proof of `lem:chain-of-cuts` (`lem_chain_of_cuts.step_1b_separator` and
`lem_chain_of_cuts.step_1c_one_per_row`). The two
sentences about `lem:chain-of-cuts` (lines 4480-4481) are discussed in the docstrings of
`lem_chain_of_cuts` and `lem_chain_of_cuts.step_2_topological_chain`. The other sentences attribute
results to other works and are not formalized: that every minimal linkage has the weak minimality of
[HKMM26a, Definition 2.4] ([HKMM26a, Observation 2.5], line 4479), the nested sequence of separations of
[LeafS15, (3.2)] (line 4484), and the vertex order for a unique linkage that covers all vertices
(lines 4485-4486, attributed by [CT21, Lemma 4.6] to Robertson and Seymour). They are treated as
statements about the literature (SCOPE.md), and no later part of the paper uses them.
-/

namespace Paper.Statements

open Paper.Defs

/-! ### Section introduction -/

/-- Lines 4051-4052 (introduction of Section 4): "Each cut determines a set of vertices that lie before
it. By `lem:order-at-cut`, along every path of `𝓡`, these vertices form a prefix, and along every path
of `G` that avoids a small exceptional set, they form a suffix."

Readings: "the set of vertices that lie before" the cut `Ω` is `Bef(Ω)`; "a small exceptional set" is
`X(Ω)`, small because `|X(Ω)| ≤ |𝓡|` (`lem:order-at-cut` (iii)); "avoids" is `V(Q) ∩ X(Ω) = ∅`; "each
cut" is every cut of `𝓝` (the sentence speaks of the cuts of the chain, and `lem:order-at-cut`, which
it invokes, holds for every cut). -/
def sec_time.intro_summary : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)),
    G.IsSubgraph D → IsLinkage D R → ∀ Ω : Finset (V × Bool), IsCut R G Ω →
      (∀ Q ∈ R, IsPrefixSet Q (Q.toFinset ∩ befSet R G Ω)) ∧
      (xSet R G Ω).card ≤ R.card ∧
      ∀ Q, IsPath G Q → Q.toFinset ∩ xSet R G Ω = ∅ → IsSuffixSet Q (Q.toFinset ∩ befSet R G Ω)

/-! ### Minimal linkages (`sec:time-minimal`) -/

/-- Line 4069: "In other words, `𝓡` is `G`-minimal if and only if no linkage in `D(𝓡 ∪ G)` with the
same order and terminal sets as `𝓡` avoids an arc of `𝓡` outside `G`."

Readings: "a linkage in `D(𝓡 ∪ G)`" is a linkage of the digraph `D(𝓡 ∪ G)`; "the same order and
terminal sets" is `SameOrderTerminals` (order, set of starts, set of ends); "avoids an arc `e`" is: `e`
is not an arc of `D(𝓛)`. In the setting of `def:minimal` (`G ⊆ D`, `𝓡` a linkage of `D`). -/
def sec_time_minimal.in_other_words : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)),
    G.IsSubgraph D → IsLinkage D R →
      (IsMinimalWrt G R ↔ ¬ ∃ L, IsLinkage (linkUnion R G) L ∧ SameOrderTerminals R L ∧
        ∃ e ∈ (linkGraph R).arcs, e ∉ G.arcs ∧ e ∉ (linkGraph L).arcs)

/-- `fig:minimal`, caption (lines 4094-4095), the description of the example: "A linkage `𝓡 = {R}` of
order one, where `R` is the path `s,u,v,t` (black and red), and a subgraph `G` that is a `u`-`v`-path
(blue) internally disjoint from `R`. The arc `e = (u,v)` of `R` (red) is not an arc of `G`, …".
Colours are not formalized.

Formalization with the explicit data `fig_minimal.row` (`s,u,v,t = 0,1,2,3`) and `fig_minimal.G` (the
path `u, g₁, g₂, v = 1, 4, 5, 2`), in the digraph `D = D(𝓡 ∪ G)` (the figure shows this digraph). -/
def fig_minimal.setup : Prop :=
  IsLinkage (linkUnion {fig_minimal.row} fig_minimal.G) {fig_minimal.row} ∧
  ({fig_minimal.row} : Finset (List ℕ)).card = 1 ∧
  fig_minimal.G.IsSubgraph (linkUnion {fig_minimal.row} fig_minimal.G) ∧
  IsPath fig_minimal.G [1, 4, 5, 2] ∧ StartsAt [1, 4, 5, 2] 1 ∧ EndsAt [1, 4, 5, 2] 2 ∧
  InternallyDisjoint [1, 4, 5, 2] (listGraph fig_minimal.row) ∧
  (1, 2) ∈ (linkGraph {fig_minimal.row}).arcs ∧ (1, 2) ∉ fig_minimal.G.arcs

/-- `fig:minimal`, caption (line 4095): "`D(𝓡 ∪ G) - e` still contains an `s`-`t`-path: it follows `R`
to `u`, then `G` to `v`, then `R` to `t`." Formalization: the list `fig_minimal.newRow`
`= s, u, g₁, g₂, v, t = 0, 1, 4, 5, 2, 3` is a path of `D(𝓡 ∪ G) - (1,2)` from `0` to `3`. -/
def fig_minimal.detour : Prop :=
  IsPath ((linkUnion {fig_minimal.row} fig_minimal.G).deleteArc (1, 2)) fig_minimal.newRow ∧
  StartsAt fig_minimal.newRow 0 ∧ EndsAt fig_minimal.newRow 3

/-- `fig:minimal`, caption (line 4096): "Hence, `𝓡` is not `G`-minimal". -/
def fig_minimal.not_minimal : Prop := ¬ IsMinimalWrt fig_minimal.G {fig_minimal.row}

/-- `fig:minimal`, caption (line 4096): "while the linkage consisting of this new path is `G`-minimal."
Formalization: `{fig_minimal.newRow}` is a linkage of `D(𝓡 ∪ G)` and is `G`-minimal (for the same `G`). -/
def fig_minimal.new_path_minimal : Prop :=
  IsLinkage (linkUnion {fig_minimal.row} fig_minimal.G) {fig_minimal.newRow} ∧
  IsMinimalWrt fig_minimal.G {fig_minimal.newRow}

/-- `lem:reroute-exists` (lines 4104-4108): "Let `𝓡` be a linkage, and let `G` be a subgraph of `D`.
Then there is a `G`-minimal linkage `𝓡'` in `D(𝓡 ∪ G)` with the same order and terminal sets as `𝓡`.
Moreover, if a subgraph `G₀ ⊆ G` is also specified, then `𝓡'` can be chosen to be `G₀`-minimal as
well."

Formalization: the first sentence is `∃ 𝓡', IsRerouting 𝓡 G 𝓡'` (a linkage of `D(𝓡 ∪ G)`, same order,
same set of starts and same set of ends, `G`-minimal); the second is: for every subgraph `G₀` of `G`
there is one `𝓡'` that is such a rerouting and is also `G₀`-minimal. Reading: "a linkage" is a linkage
of `D`. -/
def lem_reroute_exists : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)),
    G.IsSubgraph D → IsLinkage D R →
      (∃ R', IsRerouting R G R') ∧
      ∀ G₀ : Digraph V, G₀.IsSubgraph G → ∃ R', IsRerouting R G R' ∧ IsMinimalWrt G₀ R'

/-- Proof of `lem:reroute-exists` (lines 4111-4112): "Among all linkages of order `|𝓡|` in `D(𝓡 ∪ G)`
with the same terminal sets as `𝓡`, we choose a linkage `𝓡'` that minimizes `|E(𝓡') ∖ E(G)|` and,
subject to this, minimizes `|E(𝓡') ∖ E(G₀)|` if `G₀` is specified. Such a linkage exists, since `𝓡`
itself is a candidate."

Formalization: for every subgraph `G₀ ⊆ G` there is a candidate `𝓡'` (a linkage of `D(𝓡 ∪ G)` with
`SameOrderTerminals 𝓡 𝓡'`) whose number `a(𝓡') = |E(𝓡') ∖ E(G)|` is at most that of every candidate, and
whose number `b(𝓡') = |E(𝓡') ∖ E(G₀)|` is at most that of every candidate `𝓛` with `a(𝓛) = a(𝓡')`
(lexicographic minimization). The case where no `G₀` is specified is the case `G₀ = G`, where the
second minimization changes nothing. -/
def lem_reroute_exists.step_choice : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G G₀ : Digraph V) (R : Finset (List V)),
    G.IsSubgraph D → G₀.IsSubgraph G → IsLinkage D R →
      ∃ R', IsLinkage (linkUnion R G) R' ∧ SameOrderTerminals R R' ∧
        (∀ L, IsLinkage (linkUnion R G) L → SameOrderTerminals R L →
          ((linkGraph R').arcs \ G.arcs).card ≤ ((linkGraph L).arcs \ G.arcs).card) ∧
        (∀ L, IsLinkage (linkUnion R G) L → SameOrderTerminals R L →
          ((linkGraph L).arcs \ G.arcs).card = ((linkGraph R').arcs \ G.arcs).card →
          ((linkGraph R').arcs \ G₀.arcs).card ≤ ((linkGraph L).arcs \ G₀.arcs).card)

/-- Proof of `lem:reroute-exists` (line 4113): "If `𝓡'` were not `G`-minimal, then `D(𝓡' ∪ G)` would
contain a linkage with the same order and terminal sets that avoids an arc of `𝓡'` outside `G`, and
replacing `𝓡'` with this linkage would strictly decrease the first quantity."

Formalization: for every candidate `𝓡'` (a linkage of `D(𝓡 ∪ G)` with the same order and terminal sets
as `𝓡`) that is not `G`-minimal there is a candidate `𝓛` with `|E(𝓛) ∖ E(G)| < |E(𝓡') ∖ E(G)|`. (That
the replacement is again a candidate, that is, lies in `D(𝓡 ∪ G)`, is part of "replacing".) -/
def lem_reroute_exists.step_G : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R R' : Finset (List V)),
    G.IsSubgraph D → IsLinkage D R → IsLinkage (linkUnion R G) R' → SameOrderTerminals R R' →
      ¬ IsMinimalWrt G R' →
      ∃ L, IsLinkage (linkUnion R G) L ∧ SameOrderTerminals R L ∧
        ((linkGraph L).arcs \ G.arcs).card < ((linkGraph R').arcs \ G.arcs).card

/-- Proof of `lem:reroute-exists` (lines 4114-4115): "Similarly, if `G₀` is specified and `𝓡'` is not
`G₀`-minimal, then we could replace `𝓡'` with a linkage in `D(𝓡' ∪ G₀)` with the same order and
terminal sets that avoids an arc of `𝓡'` outside `G₀`. Since `G₀` is a subgraph of `G`, this
replacement would not increase the first quantity, and it would strictly decrease the second one."

Formalization: for `G₀ ⊆ G` and every candidate `𝓡'` that is not `G₀`-minimal there is a candidate
`𝓛` with `|E(𝓛) ∖ E(G)| ≤ |E(𝓡') ∖ E(G)|` and `|E(𝓛) ∖ E(G₀)| < |E(𝓡') ∖ E(G₀)|`. -/
def lem_reroute_exists.step_G0 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G G₀ : Digraph V) (R R' : Finset (List V)),
    G.IsSubgraph D → G₀.IsSubgraph G → IsLinkage D R → IsLinkage (linkUnion R G) R' →
      SameOrderTerminals R R' → ¬ IsMinimalWrt G₀ R' →
      ∃ L, IsLinkage (linkUnion R G) L ∧ SameOrderTerminals R L ∧
        ((linkGraph L).arcs \ G.arcs).card ≤ ((linkGraph R').arcs \ G.arcs).card ∧
        ((linkGraph L).arcs \ G₀.arcs).card < ((linkGraph R').arcs \ G₀.arcs).card

/-- Line 4121: "Note that rerouting keeps the order, the set of starts, and the set of ends of a
linkage". Formalization: a rerouting `𝓡'` of `𝓡` against `G` (`IsRerouting`) has `|𝓡'| = |𝓡|`,
`st(𝓡') = st(𝓡)` and `en(𝓡') = en(𝓡)`. -/
def sec_time_minimal.rerouting_keeps : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R R' : Finset (List V)),
    G.IsSubgraph D → IsLinkage D R → IsRerouting R G R' →
      R'.card = R.card ∧ starts R' = starts R ∧ ends R' = ends R

/-- Line 4121: "but it may change which start is joined to which end." Reading: there are a digraph
`D`, a subgraph `G`, a linkage `𝓡` of `D` and a rerouting `𝓡'` of `𝓡` against `G` such that some path
of `𝓡'` starts at the start of a path of `𝓡` but ends elsewhere. (The digraphs are taken on `ℕ`; any
example can be relabelled so.) -/
def sec_time_minimal.rerouting_may_change : Prop :=
  ∃ (D G : Digraph ℕ) (R R' : Finset (List ℕ)), G.IsSubgraph D ∧ IsLinkage D R ∧ IsRerouting R G R' ∧
    ∃ P ∈ R, ∃ P' ∈ R', P.head? = P'.head? ∧ P.getLast? ≠ P'.getLast?

/-! ### The residual digraph (`sec:time-cuts`) -/

/-- Line 4146: "Note that every arc of `𝓝` joins a negative and a positive copy." Formalization: the two
ends of every arc of `𝓝` have different signs (`Bool` components). -/
def sec_time_cuts.arcs_bipartite : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)),
    G.IsSubgraph D → IsLinkage D R → ∀ a ∈ (residual R G).arcs, a.1.2 ≠ a.2.2

/-- Line 4147: "In particular, `𝓝` has no loops." -/
def sec_time_cuts.no_loops : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)),
    G.IsSubgraph D → IsLinkage D R → ∀ a ∈ (residual R G).arcs, a.1 ≠ a.2

/-- Line 4148: "For every row `R`, the entries of `seq(R)` are pairwise distinct, since the vertices of
`R` are distinct." -/
def sec_time_cuts.seq_distinct : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)),
    G.IsSubgraph D → IsLinkage D R → ∀ Q ∈ R, (auxSeq Q).Nodup

/-- Lines 4153-4154: "Let `Γ'` be the network obtained from `Γ` by splitting every vertex `v` into an arc
`(v^-,v^+)` of capacity one and by replacing every arc `(u,v)` of `Γ` by the arc `(u^+,v^-)`, of
capacity two if `(u,v) ∈ E(G)` and of capacity one otherwise. Consider the flow in `Γ'` that sends one
unit along each row, from the negative copy of its start to the positive copy of its end."

The claim implicit in "the flow": the function `rowFlow 𝓡` is a feasible flow of `Γ'` (arc set
`splitArcs Γ`, capacities `splitCap G`) whose sources are the negative copies of the starts and whose
sinks are the positive copies of the ends, one unit each. Formalization: it vanishes outside the arcs
of `Γ'`, it is at most the capacity on every arc, and at every vertex `w` of `Γ'` the outflow minus the
inflow (in `ℤ`) is `1` if `w = st(R)^-` for a row `R`, `-1` if `w = en(R)^+` for a row `R`, and `0`
otherwise ([BangJensenG02, Section 3.1.1]: the balance vector of the flow of a path is `1` at its
start and `-1` at its end; for a trivial row `v` the source `v^-` and the sink `v^+` are distinct). -/
def sec_time_cuts.row_flow : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)),
    G.IsSubgraph D → IsLinkage D R →
      (∀ a, rowFlow R a ≠ 0 → a ∈ splitArcs (linkUnion R G)) ∧
      (∀ a ∈ splitArcs (linkUnion R G), rowFlow R a ≤ splitCap G a) ∧
      ∀ w ∈ (linkUnion R G).verts ×ˢ (Finset.univ : Finset Bool),
        (∑ a ∈ (splitArcs (linkUnion R G)).filter (fun a => a.1 = w), (rowFlow R a : ℤ)) -
          (∑ a ∈ (splitArcs (linkUnion R G)).filter (fun a => a.2 = w), (rowFlow R a : ℤ)) =
        (if w ∈ (starts R).image auxNeg then 1 else 0) - (if w ∈ (ends R).image auxPos then 1 else 0)

/-- Lines 4155-4156: "Then `𝓝` is the residual network of this flow (see e.g. [BangJensenG02, sections
3.1.2 and 3.2.4] for residual networks and for vertex splitting). However, we do not use this
interpretation."

Formalization: `𝓝` has the vertex set `V(Γ) × {-,+}` of `Γ'`, and its arc set is the residual arc set
`A(x) = {ij : r_ij > 0}` of [BangJensenG02, (3.7)] for the network `Γ'` (arcs `splitArcs Γ`,
capacities `splitCap G`, lower bounds `0`) and the flow `x = rowFlow 𝓡` (`residualArcsOf`). The
identification is as sets of ordered pairs. -/
def sec_time_cuts.flow_residual : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)),
    G.IsSubgraph D → IsLinkage D R →
      (residual R G).verts = (linkUnion R G).verts ×ˢ Finset.univ ∧
      (residual R G).arcs = residualArcsOf (splitArcs (linkUnion R G)) (splitCap G) (rowFlow R)

/-- `fig:residual`, caption (lines 4191-4192): "A row `R = (a,b,c)` and an arc `(c,w)` of `G` with
`w ∉ V(𝓡)` (top), and the corresponding arcs of the residual digraph `𝓝` (bottom)."

Formalization with `a, b, c, w = 0, 1, 2, 3`, `𝓡 = {fig_residual.row}`, `G = fig_residual.G` (the arc
`(2,3)` and its ends), `D = D(𝓡 ∪ G)`: the setting holds, `w ∉ V(𝓡)`, and the arcs of `𝓝` are exactly
the seven drawn arcs: (N1) `(a^+,a^-)`, `(b^+,b^-)`, `(c^+,c^-)`; (N2) `(b^-,a^+)`, `(c^-,b^+)`; (N4)
`(c^+,w^-)`; (N3) `(w^-,w^+)`. Reading: `G` is read as the drawn arc `(c,w)` and its ends
(`fig_residual.G`). The caption says only that the drawing shows "the corresponding arcs" of `𝓝`, and
does not exclude further arcs of `G`; for every `G` containing `(c,w)` (with `w ∉ V(𝓡)`) the arcs of `𝓝`
that correspond to `R` and `(c,w)` are the seven drawn ones, and with the chosen `G` they are all the
arcs of `𝓝`, which is the equality stated here. -/
def fig_residual.residual_arcs : Prop :=
  IsLinkage (linkUnion {fig_residual.row} fig_residual.G) {fig_residual.row} ∧
  fig_residual.G.IsSubgraph (linkUnion {fig_residual.row} fig_residual.G) ∧
  (2, 3) ∈ fig_residual.G.arcs ∧ 3 ∉ linkVerts {fig_residual.row} ∧
  (residual {fig_residual.row} fig_residual.G).arcs =
    {(auxPos 0, auxNeg 0), (auxPos 1, auxNeg 1), (auxPos 2, auxNeg 2),
     (auxNeg 1, auxPos 0), (auxNeg 2, auxPos 1),
     (auxPos 2, auxNeg 3), (auxNeg 3, auxPos 3)}

/-- `fig:residual`, caption (lines 4193-4194): "The auxiliary sequence `seq(R)` is read from left to
right. The arcs of types (N1) and (N2) that come from `R` are black, point backward, and form the
reverse of `seq(R)`. The arcs of types (N3) and (N4) are blue, like the arc of `G`, and point forward."

Formalization (same data as `fig_residual.residual_arcs`): the reverse of `seq(R)` is a path of `𝓝`
whose arcs are exactly the arcs of types (N1) and (N2) (this is "point backward" and "form the reverse
of `seq(R)`"); the arcs of types (N3) and (N4) are exactly `(w^-,w^+)` and `(c^+,w^-)`. "Point forward"
is not a separate conjunct: it is read off these explicit pairs (each goes from a copy to a later copy
in the left-to-right order `a^-, a^+, b^-, b^+, c^-, c^+, w^-, w^+` of the drawing). Colours are not
formalized. -/
def fig_residual.backward_rows : Prop :=
  IsPath (residual {fig_residual.row} fig_residual.G) (auxSeq fig_residual.row).reverse ∧
  resN1 {fig_residual.row} ∪ resN2 {fig_residual.row} =
    (listArcs (auxSeq fig_residual.row).reverse).toFinset ∧
  resN3 {fig_residual.row} fig_residual.G ∪ resN4 fig_residual.G =
    {(auxPos 2, auxNeg 3), (auxNeg 3, auxPos 3)}

/-- `def:cuts` (line 4201): "The set `Ω` is closed if no arc of type (N4) leaves `Ω`, that is, if
`v^- ∈ Ω` for every arc `(u,v) ∈ E(G)` with `u^+ ∈ Ω`." The equivalence of the two formulations, for
`Ω ⊆ V(𝓝)`. -/
def def_cuts.closed_iff : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (Ω : Finset (V × Bool)),
    G.IsSubgraph D → IsLinkage D R → Ω ⊆ (residual R G).verts →
      ((∀ a ∈ resN4 G, ¬ Leaves Ω a) ↔ ∀ e ∈ G.arcs, auxPos e.1 ∈ Ω → auxNeg e.2 ∈ Ω)

/-- Line 4211: "Note that every cut is closed." -/
def sec_time_cuts.cut_closed : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (Ω : Finset (V × Bool)),
    G.IsSubgraph D → IsLinkage D R → IsCut R G Ω → IsClosedSet R G Ω

/-- Line 4212: "Moreover, since no arc of `𝓝` leaves a cut, every vertex of `𝓝` that is reachable from a
vertex of a cut lies in that cut." Reachability is by a path of `𝓝` (Section 3.1). -/
def sec_time_cuts.cut_reach_closed : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (Ω : Finset (V × Bool)),
    G.IsSubgraph D → IsLinkage D R → IsCut R G Ω →
      ∀ a ∈ Ω, ∀ b, Reachable (residual R G) a b → b ∈ Ω

/-- `fig:simple-row`, caption (lines 4240-4242): "A row `R = (v₁,v₂,v₃)` that is simple at a set `Ω`.
The entries of `seq(R)` in `Ω` (shaded in light blue) form an initial segment, which here ends between
the two copies of `v₂` (dashed red line). Hence, `V(R) ∩ Bef(Ω) = {v₁}` and `V(R) ∩ X(Ω) = {v₂}`, as in
`lem:order-at-cut` (ii)."

Formalization with `v₁, v₂, v₃ = 1, 2, 3`: in any setting (`G ⊆ D`, `𝓡` a linkage of `D`) in which
`R = fig_simple_row.row` is a row, for every `Ω ⊆ V(𝓝)` whose entries from `seq(R)` are the shaded ones,
`v₁^-, v₁^+, v₂^-`, the row is simple at `Ω`, `V(R) ∩ Bef(Ω) = {v₁}` and `V(R) ∩ X(Ω) = {v₂}`. -/
def fig_simple_row.example : Prop :=
  ∀ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
    G.IsSubgraph D → IsLinkage D R → fig_simple_row.row ∈ R → Ω ⊆ (residual R G).verts →
      Ω ∩ (auxSeq fig_simple_row.row).toFinset = {auxNeg 1, auxPos 1, auxNeg 2} →
      IsSimpleAt fig_simple_row.row Ω ∧
      fig_simple_row.row.toFinset ∩ befSet R G Ω = {1} ∧
      fig_simple_row.row.toFinset ∩ xSet R G Ω = {2}

/-- `fig:simple-row`, caption (line 4243): "If the segment ended with a positive copy, then `R` would
contain no vertex of `X(Ω)`."

Formalization for the row `R = fig_simple_row.row` of the figure, in any setting in which it is a row:
for every `Ω ⊆ V(𝓝)` at which `R` is simple and such that the segment (the entries of `seq(R)` in `Ω`,
in their order) is non-empty and its last entry is a positive copy `y^+`, no vertex of `R` lies in
`X(Ω)`. -/
def fig_simple_row.positive_end : Prop :=
  ∀ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
    G.IsSubgraph D → IsLinkage D R → fig_simple_row.row ∈ R → Ω ⊆ (residual R G).verts →
      IsSimpleAt fig_simple_row.row Ω →
      (∃ y, ((auxSeq fig_simple_row.row).filter (fun a => a ∈ Ω)).getLast? = some (auxPos y)) →
      fig_simple_row.row.toFinset ∩ xSet R G Ω = ∅

/-! ### `lem:order-at-cut` -/

/-- `lem:order-at-cut` (i) (`item:oc-suffix`, lines 4249-4252): "In the setting of `def:residual`, let
`r = |𝓡|` and let `Ω ⊆ V(𝓝)`. (i) If `Ω` is closed, then `V(Q) ∩ Bef(Ω)` is a suffix of `Q` for every
path `Q` of `G` with `V(Q) ∩ X(Ω) = ∅`."

Readings: "a path `Q` of `G`" is a path of the digraph `G` (trivial paths allowed); suffixes include the
empty set (Section 3.1, `IsSuffixSet`). -/
def lem_order_at_cut.i : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (Ω : Finset (V × Bool)),
    G.IsSubgraph D → IsLinkage D R → Ω ⊆ (residual R G).verts → IsClosedSet R G Ω →
      ∀ Q, IsPath G Q → Q.toFinset ∩ xSet R G Ω = ∅ →
        IsSuffixSet Q (Q.toFinset ∩ befSet R G Ω)

/-- `lem:order-at-cut` (ii) (`item:oc-row`, line 4253): "If a row `R` is simple at `Ω`, then
`V(R) ∩ Bef(Ω)` is a prefix of `R`, and `R` contains at most one vertex of `X(Ω)`, namely, if any, the
first vertex of `R` outside `Bef(Ω)`."

Formalization: for a row `R ∈ 𝓡` simple at `Ω ⊆ V(𝓝)`: `V(R) ∩ Bef(Ω)` is a prefix (`IsPrefixSet`,
possibly empty), `|V(R) ∩ X(Ω)| ≤ 1`, and every vertex `x` of `R` in `X(Ω)` is the first vertex of `R`
outside `Bef(Ω)`: `x ∉ Bef(Ω)` and every vertex preceding `x` on `R` lies in `Bef(Ω)`. -/
def lem_order_at_cut.ii : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (Ω : Finset (V × Bool)),
    G.IsSubgraph D → IsLinkage D R → Ω ⊆ (residual R G).verts →
      ∀ Q ∈ R, IsSimpleAt Q Ω →
        IsPrefixSet Q (Q.toFinset ∩ befSet R G Ω) ∧
        (Q.toFinset ∩ xSet R G Ω).card ≤ 1 ∧
        ∀ x ∈ Q, x ∈ xSet R G Ω → x ∉ befSet R G Ω ∧ ∀ y, Precedes Q y x → y ∈ befSet R G Ω

/-- `lem:order-at-cut` (iii) (`item:oc-cut`, line 4254): "If `Ω` is a cut, then every row is simple at
`Ω`, `X(Ω) ⊆ V(𝓡)`, and `|X(Ω)| ≤ r`", where `r = |𝓡|`. -/
def lem_order_at_cut.iii : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (Ω : Finset (V × Bool)),
    G.IsSubgraph D → IsLinkage D R → Ω ⊆ (residual R G).verts → IsCut R G Ω →
      (∀ Q ∈ R, IsSimpleAt Q Ω) ∧ xSet R G Ω ⊆ linkVerts R ∧ (xSet R G Ω).card ≤ R.card

/-- Proof of `lem:order-at-cut` (i) (lines 4260-4262): "Let `Q` be a path of `G` with
`V(Q) ∩ X(Ω) = ∅`, and let `(x,y)` be an arc of `Q` with `x ∈ Bef(Ω)`. Since `x^+ ∈ Ω` and `Ω` is
closed, the arc `(x^+,y^-)` of type (N4) does not leave `Ω`, and so we have `y^- ∈ Ω`. Since
`y ∉ X(Ω)`, we also have `y^+ ∈ Ω`, and hence `y ∈ Bef(Ω)`." -/
def lem_order_at_cut.step_i_arc : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (Ω : Finset (V × Bool)),
    G.IsSubgraph D → IsLinkage D R → IsClosedSet R G Ω →
      ∀ Q, IsPath G Q → Q.toFinset ∩ xSet R G Ω = ∅ →
        ∀ x y, (x, y) ∈ listArcs Q → x ∈ befSet R G Ω → y ∈ befSet R G Ω

/-- Proof of `lem:order-at-cut` (i) (line 4263): "Thus, every vertex of `Q` that follows a vertex in
`Bef(Ω)` also lies in `Bef(Ω)`, that is, `V(Q) ∩ Bef(Ω)` is a suffix of `Q`."

Formalization of the first half: if `x` precedes `y` on `Q` ("follows" = comes later, not only the next
vertex) and `x ∈ Bef(Ω)`, then `y ∈ Bef(Ω)`. The "that is" (a set of vertices of `Q` closed under
taking later vertices is a suffix) is `obs:prefix` (i), used by the proof of `lem_order_at_cut.i`. -/
def lem_order_at_cut.step_i_suffix : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (Ω : Finset (V × Bool)),
    G.IsSubgraph D → IsLinkage D R → IsClosedSet R G Ω →
      ∀ Q, IsPath G Q → Q.toFinset ∩ xSet R G Ω = ∅ →
        ∀ x y, Precedes Q x y → x ∈ befSet R G Ω → y ∈ befSet R G Ω

/-- Proof of `lem:order-at-cut` (ii) (lines 4266-4267): "Since `R` is simple at `Ω`, the entries of
`seq(R)` in `Ω` form an initial segment of `seq(R)`. Such a segment consists of both copies of each
vertex in an initial part of `R`, possibly followed by the negative copy of the next vertex."

Formalization: for a row `R = v₁, …, v_p` (list indices `0, …, p-1`) simple at `Ω`, there are `k ≤ p`
and a flag `b` (true when the segment ends with the negative copy of the next vertex, which then
exists: `k < p`) such that, for every index `i`, `v_i^+ ∈ Ω` iff `i < k`, and `v_i^- ∈ Ω` iff `i < k`
or (`b` and `i = k`). -/
def lem_order_at_cut.step_ii_segment : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (Ω : Finset (V × Bool)),
    G.IsSubgraph D → IsLinkage D R → Ω ⊆ (residual R G).verts →
      ∀ Q ∈ R, IsSimpleAt Q Ω →
        ∃ k ≤ Q.length, ∃ b : Bool, (b = true → k < Q.length) ∧
          ∀ (i : ℕ) (h : i < Q.length),
            (auxNeg Q[i] ∈ Ω ↔ (i < k ∨ (b = true ∧ i = k))) ∧ (auxPos Q[i] ∈ Ω ↔ i < k)

/-- Proof of `lem:order-at-cut` (ii) (line 4268): "The vertices of `R` with both copies in `Ω` are
exactly those in `Bef(Ω)`, and so `V(R) ∩ Bef(Ω)` is a prefix of `R`." -/
def lem_order_at_cut.step_ii_prefix : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (Ω : Finset (V × Bool)),
    G.IsSubgraph D → IsLinkage D R → Ω ⊆ (residual R G).verts →
      ∀ Q ∈ R, IsSimpleAt Q Ω →
        (∀ x ∈ Q, x ∈ befSet R G Ω ↔ (auxNeg x ∈ Ω ∧ auxPos x ∈ Ω)) ∧
        IsPrefixSet Q (Q.toFinset ∩ befSet R G Ω)

/-- Proof of `lem:order-at-cut` (ii) (line 4269): "Moreover, a vertex of `R` lies in `X(Ω)` only if its
negative copy is the last entry of this segment." The segment is the list of the entries of `seq(R)`
that lie in `Ω`, in their order. (The conclusion drawn from it, line 4270, is the second half of
`lem_order_at_cut.ii`.) -/
def lem_order_at_cut.step_ii_X : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (Ω : Finset (V × Bool)),
    G.IsSubgraph D → IsLinkage D R → Ω ⊆ (residual R G).verts →
      ∀ Q ∈ R, IsSimpleAt Q Ω →
        ∀ x ∈ Q, x ∈ xSet R G Ω → ((auxSeq Q).filter (fun a => a ∈ Ω)).getLast? = some (auxNeg x)

/-- Proof of `lem:order-at-cut` (iii) (line 4273): "Let `R` be a row, and note that the arcs of types
(N1) and (N2) that come from `R` form a path in `𝓝` that traverses `seq(R)` backward."

Formalization: the reverse of `seq(R)` is a path of `𝓝`, and its arcs are exactly the arcs
`(v^+,v^-)` for the vertices `v` of `R` (type (N1)) and `(v^-,u^+)` for the arcs `(u,v)` of `R` (type
(N2)). This is also the general content of the caption of `fig:residual` ("The arcs of types (N1) and
(N2) that come from `R` ... form the reverse of `seq(R)`"). -/
def lem_order_at_cut.step_iii_backpath : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)),
    G.IsSubgraph D → IsLinkage D R → ∀ Q ∈ R,
      IsPath (residual R G) (auxSeq Q).reverse ∧
      (listArcs (auxSeq Q).reverse).toFinset =
        Q.toFinset.image (fun v => (auxPos v, auxNeg v)) ∪
          (listArcs Q).toFinset.image (fun e => (auxNeg e.2, auxPos e.1))

/-- Proof of `lem:order-at-cut` (iii) (line 4274): "Since no arc leaves the cut `Ω`, every entry of
`seq(R)` that comes before an entry in `Ω` also lies in `Ω`, that is, `R` is simple at `Ω`." -/
def lem_order_at_cut.step_iii_simple : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (Ω : Finset (V × Bool)),
    G.IsSubgraph D → IsLinkage D R → IsCut R G Ω → ∀ Q ∈ R,
      (∀ a b, ComesBefore Q a b → b ∈ Ω → a ∈ Ω) ∧ IsSimpleAt Q Ω

/-- Proof of `lem:order-at-cut` (iii) (lines 4275-4276): "If `X(Ω)` contained a vertex outside the rows,
then the arc of type (N3) from its negative copy to its positive copy would leave `Ω`. Hence,
`X(Ω) ⊆ V(𝓡)`". -/
def lem_order_at_cut.step_iii_X_rows : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (Ω : Finset (V × Bool)),
    G.IsSubgraph D → IsLinkage D R → IsCut R G Ω → xSet R G Ω ⊆ linkVerts R

/-- Proof of `lem:order-at-cut` (iii) (line 4276): "and, since each of the `r` rows contains at most one
vertex of `X(Ω)` by (ii), we have `|X(Ω)| ≤ r`." -/
def lem_order_at_cut.step_iii_card : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (Ω : Finset (V × Bool)),
    G.IsSubgraph D → IsLinkage D R → IsCut R G Ω → (xSet R G Ω).card ≤ R.card

/-! ### `fig:separator-cut` -/

/-- `fig:separator-cut`, caption (lines 4334-4335): "a small example of a `G`-minimal linkage
`𝓡 = {R₁,R₂,R₃}` (black and red) and a subgraph `G` with four arcs (blue). The rows are
`R₁ = (s₁,y₁,u,v,y₂,t₁)`, `R₂ = (s₂,c,x_{R₂},d,t₂)`, and `R₃ = (s₃,g,x_{R₃},h,t₃)`." and (line 4341)
"All of `Γ` is drawn".

Formalization with the data of `Paper.Defs` (`fig_separator_cut.*`, vertices `0, …, 15`), in
`D = Γ = D(𝓡 ∪ G)`: `𝓡` is a linkage of `D`, `G ⊆ D`, `G` has four arcs, and `𝓡` is `G`-minimal. -/
def fig_separator_cut.minimal : Prop :=
  IsLinkage (linkUnion fig_separator_cut.linkage fig_separator_cut.G) fig_separator_cut.linkage ∧
  fig_separator_cut.G.IsSubgraph (linkUnion fig_separator_cut.linkage fig_separator_cut.G) ∧
  fig_separator_cut.G.arcs.card = 4 ∧
  IsMinimalWrt fig_separator_cut.G fig_separator_cut.linkage

/-- `fig:separator-cut`, caption (line 4336): "For the arc `e = (u,v)` (red) of the row
`R_e = R₁`, the set `S = {x_{R₂}, x_{R₃}}` (orange squares) is a `st(𝓡)`-`en(𝓡)`-separator in `Γ - e`
with one vertex on each row other than `R_e`." With (line 4339) "`e`, which is not an arc of `G`". -/
def fig_separator_cut.separator : Prop :=
  fig_separator_cut.e ∈ (listGraph fig_separator_cut.R1).arcs ∧
  fig_separator_cut.e ∉ fig_separator_cut.G.arcs ∧
  IsSeparator ((linkUnion fig_separator_cut.linkage fig_separator_cut.G).deleteArc
    fig_separator_cut.e) (starts fig_separator_cut.linkage) (ends fig_separator_cut.linkage)
    fig_separator_cut.S ∧
  fig_separator_cut.R1.toFinset ∩ fig_separator_cut.S = ∅ ∧
  fig_separator_cut.R2.toFinset ∩ fig_separator_cut.S = {8} ∧
  fig_separator_cut.R3.toFinset ∩ fig_separator_cut.S = {13}

/-- `fig:separator-cut`, caption (lines 4337-4338): "The vertices that are reachable from `st(𝓡) ∖ S`
in `Γ - e - S` form the set `Z` (shaded in light blue). Every row `R` meets `Z` in the vertices that
precede `x_R`, where `x_{R₁} = v`."

Formalization: the set `Z` of the proof of `lem:chain-of-cuts` (`lem_chain_of_cuts.Z`) is the shaded
set `{s₁, y₁, u, s₂, c, s₃, g} = {0, 1, 2, 6, 7, 11, 12}` read from the drawing, and for every row `R`
and its vertex `x_R` (`lem_chain_of_cuts.IsXR` with `R_e = R₁` and `v = 3`), the vertices of `R` in `Z`
are those preceding `x_R`. -/
def fig_separator_cut.Z : Prop :=
  lem_chain_of_cuts.Z fig_separator_cut.linkage fig_separator_cut.G fig_separator_cut.e
      fig_separator_cut.S = fig_separator_cut.Zdrawn ∧
  ∀ Q ∈ fig_separator_cut.linkage, ∀ x,
    lem_chain_of_cuts.IsXR fig_separator_cut.R1 3 fig_separator_cut.S Q x →
    ∀ p ∈ Q, (p ∈ lem_chain_of_cuts.Z fig_separator_cut.linkage fig_separator_cut.G
      fig_separator_cut.e fig_separator_cut.S ↔ Precedes Q p x)

/-- `fig:separator-cut`, caption (line 4339): "Apart from `e`, which is not an arc of `G`, every
arc of `Γ` that leaves `Z` ends in `S`, while an arc of `G` may enter `Z`, as `(h,g)` does."

Formalization: `e` leaves `Z`; every other arc of `Γ` with tail in `Z` and head outside `Z` has its head
in `S`; and `(h,g) = (14,12)` is an arc of `G` with `h ∉ Z` and `g ∈ Z`. -/
def fig_separator_cut.leaving : Prop :=
  fig_separator_cut.e.1 ∈ lem_chain_of_cuts.Z fig_separator_cut.linkage fig_separator_cut.G
    fig_separator_cut.e fig_separator_cut.S ∧
  fig_separator_cut.e.2 ∉ lem_chain_of_cuts.Z fig_separator_cut.linkage fig_separator_cut.G
    fig_separator_cut.e fig_separator_cut.S ∧
  (∀ a ∈ (linkUnion fig_separator_cut.linkage fig_separator_cut.G).arcs, a ≠ fig_separator_cut.e →
    a.1 ∈ lem_chain_of_cuts.Z fig_separator_cut.linkage fig_separator_cut.G fig_separator_cut.e
      fig_separator_cut.S →
    a.2 ∉ lem_chain_of_cuts.Z fig_separator_cut.linkage fig_separator_cut.G fig_separator_cut.e
      fig_separator_cut.S →
    a.2 ∈ fig_separator_cut.S) ∧
  (14, 12) ∈ fig_separator_cut.G.arcs ∧
  14 ∉ lem_chain_of_cuts.Z fig_separator_cut.linkage fig_separator_cut.G fig_separator_cut.e
    fig_separator_cut.S ∧
  12 ∈ lem_chain_of_cuts.Z fig_separator_cut.linkage fig_separator_cut.G fig_separator_cut.e
    fig_separator_cut.S

/-- `fig:separator-cut`, caption (line 4340): "The cut `Ω = {p^-,p^+ | p ∈ Z} ∪ {p^- | p ∈ S}`
satisfies `Bef(Ω) = Z` and `X(Ω) = S`, and it contains `u^+` but not `v^-`."

Formalization: `Ω = lem_chain_of_cuts.Omega Z S` for the set `Z` of the proof of `lem:chain-of-cuts`;
`Ω` is a cut of the residual digraph of `𝓡` and `G`, `Bef(Ω) = Z`, `X(Ω) = S`, `u^+ = (2,+) ∈ Ω` and
`v^- = (3,-) ∉ Ω`. -/
def fig_separator_cut.cut : Prop :=
  IsCut fig_separator_cut.linkage fig_separator_cut.G
    (lem_chain_of_cuts.Omega (lem_chain_of_cuts.Z fig_separator_cut.linkage fig_separator_cut.G
      fig_separator_cut.e fig_separator_cut.S) fig_separator_cut.S) ∧
  befSet fig_separator_cut.linkage fig_separator_cut.G
    (lem_chain_of_cuts.Omega (lem_chain_of_cuts.Z fig_separator_cut.linkage fig_separator_cut.G
      fig_separator_cut.e fig_separator_cut.S) fig_separator_cut.S) =
    lem_chain_of_cuts.Z fig_separator_cut.linkage fig_separator_cut.G fig_separator_cut.e
      fig_separator_cut.S ∧
  xSet fig_separator_cut.linkage fig_separator_cut.G
    (lem_chain_of_cuts.Omega (lem_chain_of_cuts.Z fig_separator_cut.linkage fig_separator_cut.G
      fig_separator_cut.e fig_separator_cut.S) fig_separator_cut.S) = fig_separator_cut.S ∧
  auxPos 2 ∈ lem_chain_of_cuts.Omega (lem_chain_of_cuts.Z fig_separator_cut.linkage
    fig_separator_cut.G fig_separator_cut.e fig_separator_cut.S) fig_separator_cut.S ∧
  auxNeg 3 ∉ lem_chain_of_cuts.Omega (lem_chain_of_cuts.Z fig_separator_cut.linkage
    fig_separator_cut.G fig_separator_cut.e fig_separator_cut.S) fig_separator_cut.S

/-! ### `lem:chain-of-cuts` -/

/-- `lem:chain-of-cuts` (lines 4345-4348): "In the setting of `def:residual`, let `𝓡` be `G`-minimal.
Then there are an integer `M ≥ 0` and cuts `∅ = Ω₀ ⊆ Ω₁ ⊆ ⋯ ⊆ Ω_M = V(𝓝)` of `𝓝` such that, for every
arc `(u,v) ∈ E(𝓡) ∖ E(G)`, there is an index `i ∈ [M]` with `u^+ ∈ Ω_i` and `v^- ∉ Ω_i`."

Formalization: `M : ℕ` and `Ω : ℕ → Finset (V × Bool)` with `IsCutChain 𝓡 G M Ω` (the nested chain of
cuts from `∅` to `V(𝓝)`; inclusions need not be strict) and `SeparatesRowArcs 𝓡 G M Ω` (the index lies
in `[M] = [1, M]`, empty for `M = 0`).

The same claim is announced at line 4126 ("We then show that, if `𝓡` is `G`-minimal, the residual
digraph has a nested chain of cuts that separates the tail of every arc of `𝓡` outside `G` from its
head (`lem:chain-of-cuts`).", read as: for every such arc `(u,v)`, some cut of the chain contains `u^+`
but not `v^-`) and restated at line 4480 ("By `lem:chain-of-cuts`, one nested chain of cuts separates
the tail of every arc of `𝓡` outside `G` from its head, so that a single clock serves all these
arcs."), with the same reading: the sentence is the conclusion of the lemma. The previous version of
the paper said here that the lemma "arranges the separators of all arcs of `𝓡` outside `G` in one
nested chain of cuts", which admits readings stronger than the lemma; they are evaluated in
`Paper.Checks.lem_chain_of_cuts_literal_chain_fails`, `Paper.Checks.lem_chain_of_cuts_literal_chain_exists`
and `tools/time_chain_literal_4479.py`. -/
def lem_chain_of_cuts : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)),
    G.IsSubgraph D → IsLinkage D R → IsMinimalWrt G R →
      ∃ (M : ℕ) (Ω : ℕ → Finset (V × Bool)), IsCutChain R G M Ω ∧ SeparatesRowArcs R G M Ω

/-- Proof of `lem:chain-of-cuts` (line 4352): "We first show that, for every arc
`e = (u,v) ∈ E(𝓡) ∖ E(G)`, the vertex `v^-` is not reachable from `u^+` in `𝓝`." -/
def lem_chain_of_cuts.step_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)),
    G.IsSubgraph D → IsLinkage D R → IsMinimalWrt G R →
      ∀ e ∈ (linkGraph R).arcs, e ∉ G.arcs → ¬ Reachable (residual R G) (auxPos e.1) (auxNeg e.2)

/-- Proof of `lem:chain-of-cuts` (lines 4353-4354): "Let `R_e` be the row that contains `e`. Since `𝓡`
is `G`-minimal, `Γ - e` contains no `st(𝓡)`-`en(𝓡)`-linkage of order `r`." Here `r = |𝓡|` and
`Γ = D(𝓡 ∪ G)`. (The row `R_e` is used from step 1c on; see the hypotheses there.) -/
def lem_chain_of_cuts.step_1a_no_linkage : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)),
    G.IsSubgraph D → IsLinkage D R → IsMinimalWrt G R →
      ∀ e ∈ (linkGraph R).arcs, e ∉ G.arcs →
        ¬ ∃ L, IsXYLinkage ((linkUnion R G).deleteArc e) (starts R) (ends R) L ∧ L.card = R.card

/-- Proof of `lem:chain-of-cuts` (line 4355): "Hence, by Menger's Theorem (`prop:menger`), `Γ - e` has a
`st(𝓡)`-`en(𝓡)`-separator `S` with at most `r - 1` vertices."

Formalization: "at most `r - 1`" is written `|S| + 1 ≤ r` (here `r ≥ 1`, since `e` is an arc of a
row). -/
def lem_chain_of_cuts.step_1b_separator : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (e : V × V),
    G.IsSubgraph D → IsLinkage D R → e ∈ (linkGraph R).arcs → e ∉ G.arcs →
      (¬ ∃ L, IsXYLinkage ((linkUnion R G).deleteArc e) (starts R) (ends R) L ∧ L.card = R.card) →
      ∃ S, IsSeparator ((linkUnion R G).deleteArc e) (starts R) (ends R) S ∧ S.card + 1 ≤ R.card

/-- Proof of `lem:chain-of-cuts` (lines 4356-4358): "The `r - 1` rows other than `R_e` are pairwise
disjoint `st(𝓡)`-`en(𝓡)`-paths in `Γ - e`, and each of them meets `S`. Since `|S| ≤ r - 1`, the set `S`
consists of exactly one vertex of each of them. In particular, we have `S ⊆ V(𝓡) ∖ V(R_e)`."

Formalization: for a row `R_e` containing the arc `e ∉ E(G)` and an `st(𝓡)`-`en(𝓡)`-separator `S` of
`Γ - e` with `|S| + 1 ≤ r`: every row `R ≠ R_e` has exactly one vertex in `S`, and
`S ⊆ V(𝓡) ∖ V(R_e)`. -/
def lem_chain_of_cuts.step_1c_one_per_row : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (e : V × V) (Re : List V)
    (S : Finset V),
    G.IsSubgraph D → IsLinkage D R → Re ∈ R → e ∈ (listGraph Re).arcs → e ∉ G.arcs →
      IsSeparator ((linkUnion R G).deleteArc e) (starts R) (ends R) S → S.card + 1 ≤ R.card →
      (∀ Q ∈ R, Q ≠ Re → (Q.toFinset ∩ S).card = 1) ∧ S ⊆ linkVerts R \ Re.toFinset

/-- Proof of `lem:chain-of-cuts` (lines 4360-4361): "Let `Z` be the set of vertices that are reachable
from `st(𝓡) ∖ S` in `Γ - e - S`. Since `S` is a separator, `Z` contains no end of a row." Here `Z` is
`lem_chain_of_cuts.Z 𝓡 G e S`. -/
def lem_chain_of_cuts.step_1d_Z_no_end : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (e : V × V) (S : Finset V),
    G.IsSubgraph D → IsLinkage D R → e ∈ (linkGraph R).arcs → e ∉ G.arcs →
      IsSeparator ((linkUnion R G).deleteArc e) (starts R) (ends R) S →
      Disjoint (lem_chain_of_cuts.Z R G e S) (ends R)

/-- Proof of `lem:chain-of-cuts` (lines 4364-4369), the claim: "We claim that, for every row `R`, the
vertices of `R` in `Z` are exactly those that precede `x_R` on `R`. Indeed, if a vertex `p` precedes
`x_R`, then `R[st(R),p]` contains neither a vertex of `S` nor the arc `e`, and so `p ∈ Z`. Conversely,
let `p` be `x_R` or a vertex after `x_R` on `R`. If `p ∈ S`, then `p ∉ Z`. Otherwise, `R[p,en(R)]`
contains neither a vertex of `S` nor the arc `e`. Since `en(R) ∉ Z`, we deduce that `p ∉ Z`, and the
claim follows."

Formalization: in the situation of steps 1b-1d (a row `R_e` containing `e = (u,v) ∉ E(G)`, a separator
`S` of `Γ - e` with exactly one vertex on each other row and `S ⊆ V(𝓡) ∖ V(R_e)`, and `Z` containing no
end of a row), for every row `R` and its vertex `x_R` (`IsXR R_e v S R x`, with `x_{R_e} = v = e.2`), a
vertex `p` of `R` lies in `Z` iff `p` precedes `x_R` on `R` ("precede" is strict, Section 3.1). -/
def lem_chain_of_cuts.step_1e_rows_in_Z : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (e : V × V) (Re : List V)
    (S : Finset V),
    G.IsSubgraph D → IsLinkage D R → Re ∈ R → e ∈ (listGraph Re).arcs → e ∉ G.arcs →
      IsSeparator ((linkUnion R G).deleteArc e) (starts R) (ends R) S →
      (∀ Q ∈ R, Q ≠ Re → (Q.toFinset ∩ S).card = 1) → S ⊆ linkVerts R \ Re.toFinset →
      Disjoint (lem_chain_of_cuts.Z R G e S) (ends R) →
      ∀ Q ∈ R, ∀ x, lem_chain_of_cuts.IsXR Re e.2 S Q x →
        ∀ p ∈ Q, (p ∈ lem_chain_of_cuts.Z R G e S ↔ Precedes Q p x)

/-- Proof of `lem:chain-of-cuts` (lines 4371-4381): "Let `Ω = {p^-,p^+ | p ∈ Z} ∪ {p^- | p ∈ S}`. We show
that no arc of `𝓝` leaves `Ω` by considering the four types of arcs. First, an arc `(p^+,p^-)` of type
(N1) does not leave `Ω`, since `p^+ ∈ Ω` implies `p ∈ Z`. Second, for an arc `(p^-,p^+)` of type (N3),
we have `p ∉ V(𝓡)`, and so `p ∉ S`. Hence, `p^- ∈ Ω` implies `p ∈ Z`, and this arc does not leave `Ω`
either. Third, let `(p^+,q^-)` be an arc of type (N4) with `p^+ ∈ Ω`, that is, `p ∈ Z`. Since
`e ∉ E(G)`, the arc `(p,q)` of `G` is an arc of `Γ - e`, and so `q ∈ Z ∪ S`, that is, `q^- ∈ Ω`.
Finally, let `(q^-,p^+)` be an arc of type (N2) with `q^- ∈ Ω`, where `(p,q)` is an arc of a row `R`.
Then `q ∈ Z ∪ S`, and so either `q ∈ Z` and `q` precedes `x_R` by the claim, or `q ∈ S` and `q = x_R` by
the choice of `x_R`. In both cases, `p` precedes `x_R`, and so `p ∈ Z` by the claim, that is,
`p^+ ∈ Ω`. Thus, `Ω` is a cut."

Formalization: in the situation of step 1e and with the claim of step 1e as a hypothesis,
`Ω = lem_chain_of_cuts.Omega Z S` is a cut (`IsCut`, which includes `Ω ⊆ V(𝓝)`). -/
def lem_chain_of_cuts.step_1f_cut : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (e : V × V) (Re : List V)
    (S : Finset V),
    G.IsSubgraph D → IsLinkage D R → Re ∈ R → e ∈ (listGraph Re).arcs → e ∉ G.arcs →
      IsSeparator ((linkUnion R G).deleteArc e) (starts R) (ends R) S →
      (∀ Q ∈ R, Q ≠ Re → (Q.toFinset ∩ S).card = 1) → S ⊆ linkVerts R \ Re.toFinset →
      (∀ Q ∈ R, ∀ x, lem_chain_of_cuts.IsXR Re e.2 S Q x →
        ∀ p ∈ Q, (p ∈ lem_chain_of_cuts.Z R G e S ↔ Precedes Q p x)) →
      IsCut R G (lem_chain_of_cuts.Omega (lem_chain_of_cuts.Z R G e S) S)

/-- Proof of `lem:chain-of-cuts` (lines 4382-4383): "It contains `u^+`, since `u` precedes `x_{R_e} = v`
on `R_e`, and it does not contain `v^-`, since `v ∉ Z ∪ S`. Since no arc of `𝓝` leaves `Ω`, the vertex
`v^-` is not reachable from `u^+` in `𝓝`." Here `e = (u,v)`. -/
def lem_chain_of_cuts.step_1g_separates : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (e : V × V) (Re : List V)
    (S : Finset V),
    G.IsSubgraph D → IsLinkage D R → Re ∈ R → e ∈ (listGraph Re).arcs → e ∉ G.arcs →
      S ⊆ linkVerts R \ Re.toFinset →
      (∀ Q ∈ R, ∀ x, lem_chain_of_cuts.IsXR Re e.2 S Q x →
        ∀ p ∈ Q, (p ∈ lem_chain_of_cuts.Z R G e S ↔ Precedes Q p x)) →
      IsCut R G (lem_chain_of_cuts.Omega (lem_chain_of_cuts.Z R G e S) S) →
      auxPos e.1 ∈ lem_chain_of_cuts.Omega (lem_chain_of_cuts.Z R G e S) S ∧
      auxNeg e.2 ∉ lem_chain_of_cuts.Omega (lem_chain_of_cuts.Z R G e S) S ∧
      ¬ Reachable (residual R G) (auxPos e.1) (auxNeg e.2)

/-- Proof of `lem:chain-of-cuts` (lines 4385-4386): "Next, we order the strong components
`K₁, …, K_M` of `𝓝` so that every arc between distinct components goes from a higher index to a lower
one, and we let `Ω_i = K₁ ∪ ⋯ ∪ K_i`. By the choice of this order, no arc leaves any of these sets, and
so they are nested cuts with `Ω₀ = ∅` and `Ω_M = V(𝓝)`."

Formalization: for every such order (`lem_chain_of_cuts.IsComponentOrder 𝓝 M K`; its existence is the
elementary fact of Section 3.2, line 3444, on ordering strong components), the sets
`Ω_i = lem_chain_of_cuts.unionUpTo K i` form a chain of cuts (`IsCutChain`).

The mathematical part of line 4481 is this construction: "The cuts are the unions of final segments
of a topological order of the strong components of the residual digraph, as in the description of all
minimum cuts by [PicardQ80]." Reading: a topological order has all arcs between distinct components
from earlier to later, so it is `K_M, …, K_1`; its final segments are `K_i, …, K_1`, whose unions are
the sets `Ω_i = K_1 ∪ ⋯ ∪ K_i`. The attribution is a statement about the literature and is not
formalized. -/
def lem_chain_of_cuts.step_2_topological_chain : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (M : ℕ)
    (K : ℕ → Finset (V × Bool)),
    G.IsSubgraph D → IsLinkage D R → lem_chain_of_cuts.IsComponentOrder (residual R G) M K →
      IsCutChain R G M (lem_chain_of_cuts.unionUpTo K)

/-- Proof of `lem:chain-of-cuts` (lines 4387-4390): "Now let `e = (u,v) ∈ E(𝓡) ∖ E(G)`, and let `a` and
`b` be the indices with `u^+ ∈ K_a` and `v^- ∈ K_b`. Since `v^-` is not reachable from `u^+`, these two
vertices lie in distinct strong components, that is, `a ≠ b`. As `(v^-,u^+)` is an arc of `𝓝`, we then
have `a < b`. Hence, `u^+ ∈ Ω_a` and `v^- ∉ Ω_a`, as required."

Formalization: for an order of the strong components as in step 2 and an arc `e = (u,v) ∈ E(𝓡) ∖ E(G)`
with `v^-` not reachable from `u^+` (step 1), there is `i ∈ [1, M]` with `u^+ ∈ Ω_i` and `v^- ∉ Ω_i`. -/
def lem_chain_of_cuts.step_3_index : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)) (M : ℕ)
    (K : ℕ → Finset (V × Bool)),
    G.IsSubgraph D → IsLinkage D R → lem_chain_of_cuts.IsComponentOrder (residual R G) M K →
      ∀ e ∈ (linkGraph R).arcs, e ∉ G.arcs →
        ¬ Reachable (residual R G) (auxPos e.1) (auxNeg e.2) →
        ∃ i ∈ Finset.Icc 1 M, auxPos e.1 ∈ lem_chain_of_cuts.unionUpTo K i ∧
          auxNeg e.2 ∉ lem_chain_of_cuts.unionUpTo K i

/-- Line 4393: "Since no arc of `𝓝` leaves a cut, `lem:chain-of-cuts` implies that, if `𝓡` is
`G`-minimal, then `𝓝` contains no path from `u^+` to `v^-` for any arc `(u,v) ∈ E(𝓡) ∖ E(G)`."
(The same conclusion as step 1 of the proof of `lem:chain-of-cuts`; here derived from the lemma.) -/
def sec_time_cuts.no_residual_path : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)),
    G.IsSubgraph D → IsLinkage D R → IsMinimalWrt G R →
      ∀ e ∈ (linkGraph R).arcs, e ∉ G.arcs → ¬ Reachable (residual R G) (auxPos e.1) (auxNeg e.2)

/-! ### `fig:residual-cycle` -/

/-- `fig:residual-cycle`, caption (lines 4463-4464): "(a) A linkage `𝓡 = {R₁,R₂}` with rows
`R₁ = (s₁,u,v,t₁)` and `R₂ = (s₂,x,y,z,t₂)` (black and red), and a subgraph `G` consisting of the arcs
`(u,z)` and `(x,v)` (blue). The arc `e = (u,v)` (red) is not an arc of `G`, and `Γ - e` contains no
`u`-`v`-path." and (line 4472) "All of `Γ` is drawn".

Formalization with `s₁,u,v,t₁ = 0,1,2,3`, `s₂,x,y,z,t₂ = 4,5,6,7,8` (`fig_residual_cycle.*`) in
`D = Γ = D(𝓡 ∪ G)`: the setting holds, `e = (1,2) ∈ E(𝓡) ∖ E(G)`, and `2` is not reachable from `1` in
`Γ - e`. -/
def fig_residual_cycle.no_uv_path : Prop :=
  IsLinkage (linkUnion fig_residual_cycle.linkage fig_residual_cycle.G) fig_residual_cycle.linkage ∧
  fig_residual_cycle.G.IsSubgraph (linkUnion fig_residual_cycle.linkage fig_residual_cycle.G) ∧
  (1, 2) ∈ (linkGraph fig_residual_cycle.linkage).arcs ∧ (1, 2) ∉ fig_residual_cycle.G.arcs ∧
  ¬ Reachable ((linkUnion fig_residual_cycle.linkage fig_residual_cycle.G).deleteArc (1, 2)) 1 2

/-- `fig:residual-cycle`, caption (line 4465): "In `𝓝`, the path `u^+,z^-,y^+,y^-,x^+,v^-`, whose
arcs have types (N4), (N2), (N1), (N2), and (N4), forms a cycle together with the arc `(v^-,u^+)` of
type (N2)."

Formalization: the list `[(1,+), (7,-), (6,+), (6,-), (5,+), (2,-)]` is a path of `𝓝`, its five arcs
lie in `resN4`, `resN2`, `resN1`, `resN2`, `resN4` respectively, `(v^-,u^+) = ((2,-),(1,+))` lies in
`resN2`, and the list is a cycle of `𝓝` (`IsCycle`: the path plus the arc from its last to its first
vertex). This is also the instance of line 4394 ("such a path, closed into a cycle by the arc
`(v^-,u^+)`"); see the docstring of `fig_residual_cycle.rerouted_linkage` for the reading of that
sentence. Which arcs of `Γ` the cycle follows (line 4466) and that the path runs backward along a row
other than `R_e` (line 4470) is `fig_residual_cycle.other_row`. -/
def fig_residual_cycle.residual_cycle : Prop :=
  IsPath (residual fig_residual_cycle.linkage fig_residual_cycle.G)
    [auxPos 1, auxNeg 7, auxPos 6, auxNeg 6, auxPos 5, auxNeg 2] ∧
  (auxPos 1, auxNeg 7) ∈ resN4 fig_residual_cycle.G ∧
  (auxNeg 7, auxPos 6) ∈ resN2 fig_residual_cycle.linkage ∧
  (auxPos 6, auxNeg 6) ∈ resN1 fig_residual_cycle.linkage ∧
  (auxNeg 6, auxPos 5) ∈ resN2 fig_residual_cycle.linkage ∧
  (auxPos 5, auxNeg 2) ∈ resN4 fig_residual_cycle.G ∧
  (auxNeg 2, auxPos 1) ∈ resN2 fig_residual_cycle.linkage ∧
  IsCycle (residual fig_residual_cycle.linkage fig_residual_cycle.G)
    [auxPos 1, auxNeg 7, auxPos 6, auxNeg 6, auxPos 5, auxNeg 2]

/-- `fig:residual-cycle`, caption (line 4466): "The orange band marks the arcs of `Γ` that this cycle
follows, forward along `G` and backward along the rows (orange arrows)." and (line 4470): "Unlike the
path of `G` in `fig:minimal`, this residual path also runs backward along another row."

Formalization (same data as `fig_residual_cycle.residual_cycle`, `u, v, x, y, z = 1, 2, 5, 6, 7`; the
cycle is the list `u^+, z^-, y^+, y^-, x^+, v^-` closed by the arc `(v^-, u^+)`, that is, the arcs of the
list `u^+, z^-, y^+, y^-, x^+, v^-, u^+`): an arc `(p^+, q^-)` of the cycle follows the arc `(p,q)` of `G`
forward, and an arc `(q^-, p^+)` follows the arc `(p,q)` of a row backward. The conjuncts: (a) the arcs of
`G` that the cycle follows forward are `(u,z)` and `(x,v)`; (b) the arcs of the rows that it follows
backward are `e = (u,v)`, `(y,z)` and `(x,y)`; (c) every arc of the cycle follows an arc of `G` forward,
an arc of a row backward, or is an arc `(w^+, w^-)` of type (N1) (here `(y^+, y^-)`), so the band marks
all the arcs of `Γ` that the cycle follows; (d) "another row": the arcs of the rows that the residual
path itself (without the closing arc `(v^-,u^+)`) follows backward are `(y,z)` and `(x,y)`, which lie on
the row `R₂`, a row of `𝓡` other than the row `R_e = R₁` that contains `e`. "Unlike the path of `G` in
`fig:minimal`": that path is a path of `G` internally disjoint from the row (`fig_minimal.setup`), so it
follows no row; this contrast is not a separate conjunct. Colours are not formalized. -/
def fig_residual_cycle.other_row : Prop :=
  fig_residual_cycle.G.arcs.filter (fun f => (auxPos f.1, auxNeg f.2) ∈
      listArcs [auxPos 1, auxNeg 7, auxPos 6, auxNeg 6, auxPos 5, auxNeg 2, auxPos 1]) =
    {(1, 7), (5, 2)} ∧
  (linkGraph fig_residual_cycle.linkage).arcs.filter (fun f => (auxNeg f.2, auxPos f.1) ∈
      listArcs [auxPos 1, auxNeg 7, auxPos 6, auxNeg 6, auxPos 5, auxNeg 2, auxPos 1]) =
    {(1, 2), (6, 7), (5, 6)} ∧
  (∀ a ∈ listArcs [auxPos 1, auxNeg 7, auxPos 6, auxNeg 6, auxPos 5, auxNeg 2, auxPos 1],
    (∃ f ∈ fig_residual_cycle.G.arcs, a = (auxPos f.1, auxNeg f.2)) ∨
    (∃ f ∈ (linkGraph fig_residual_cycle.linkage).arcs, a = (auxNeg f.2, auxPos f.1)) ∨
    ∃ w, a = (auxPos w, auxNeg w)) ∧
  (linkGraph fig_residual_cycle.linkage).arcs.filter (fun f => (auxNeg f.2, auxPos f.1) ∈
      listArcs [auxPos 1, auxNeg 7, auxPos 6, auxNeg 6, auxPos 5, auxNeg 2]) = {(6, 7), (5, 6)} ∧
  (6, 7) ∈ (listGraph fig_residual_cycle.R2).arcs ∧ (5, 6) ∈ (listGraph fig_residual_cycle.R2).arcs ∧
  fig_residual_cycle.R2 ∈ fig_residual_cycle.linkage ∧ (1, 2) ∈ (listGraph fig_residual_cycle.R1).arcs ∧
  fig_residual_cycle.R2 ≠ fig_residual_cycle.R1

/-- `fig:residual-cycle`, caption (lines 4467-4468): "(b) Exchanging the arcs of the rows that this cycle
follows backward for the arcs of `G` that it follows forward removes `e`, `(x,y)`, and `(y,z)` from the
linkage (gray, dashed), frees `y` (gray), and adds `(u,z)` and `(x,v)`. The result is the linkage
`{(s₁,u,z,t₂),(s₂,x,v,t₁)}` in `Γ - e`, with the same sets of starts and ends as `𝓡` but with the ends
exchanged."

Formalization: `𝓡' = fig_residual_cycle.rerouted` is a linkage of `Γ - e`; `E(𝓡') = (E(𝓡) ∖ {e, (x,y),
(y,z)}) ∪ {(u,z), (x,v)}`; `V(𝓡') = V(𝓡) ∖ {y}`; `𝓡'` has the same order, starts and ends as `𝓡`; and the
path of `𝓡'` starting at `s₁` ends at `t₂`, the one starting at `s₂` ends at `t₁`.

Reading of line 4394, which refers to this figure: "For a linkage that is not `G`-minimal,
`fig:residual-cycle` shows how such a path, closed into a cycle by the arc `(v^-,u^+)`, describes a
linkage that has the same order and terminal sets as `𝓡` and avoids `(u,v)`." The sentence is read as a
description of the figure: its content is the instance formalized here and in
`fig_residual_cycle.residual_cycle` (the `u^+`-`v^-` path of `𝓝`, closed into a cycle by `(v^-,u^+)`,
and the linkage of `Γ - e` with the same order and terminal sets that the exchange of arcs along the
cycle gives). The general principle that the sentence suggests (for every linkage `𝓡` and every arc
`e = (u,v) ∈ E(𝓡) ∖ E(G)` such that `𝓝` has a `u^+`-`v^-` path, the cycle formed with `(v^-,u^+)`
yields a linkage of `Γ - e` with the same order and terminal sets as `𝓡`) is not stated as a claim:
the paper gives only this example for it and never uses it. It is true, so this choice of reading
hides no false claim: the existence of such a linkage is the contrapositive of the argument of step 1
of the proof of `lem:chain-of-cuts` for the single arc `e` (if `Γ - e` had no
`st(𝓡)`-`en(𝓡)`-linkage of order `|𝓡|`, the separator given by Menger's Theorem would yield a cut that
contains `u^+` but not `v^-`). The linkage is obtained by augmenting the row flow of lines 4153-4154
along the cycle and keeping the paths of a decomposition of the new flow: exchanging the arcs along the
cycle may leave cycles besides the paths, which are discarded (for instance, the row `s,a,b,c,t`, `G`
with the arcs `(b,x)`, `(x,a)`, `(s,c)` for a vertex `x` off the row, and `e = (b,c)`: the residual path
`b^+, x^-, x^+, a^-, s^+, c^-` closed by `(c^-,b^+)` gives the path `s,c,t` and the cycle `a,b,x`). So the
general sentence holds only up to discarding such cycles, which is a further reason to read it as a
description of the figure. -/
def fig_residual_cycle.rerouted_linkage : Prop :=
  IsLinkage ((linkUnion fig_residual_cycle.linkage fig_residual_cycle.G).deleteArc (1, 2))
    fig_residual_cycle.rerouted ∧
  (linkGraph fig_residual_cycle.rerouted).arcs =
    ((linkGraph fig_residual_cycle.linkage).arcs \ {(1, 2), (5, 6), (6, 7)}) ∪ {(1, 7), (5, 2)} ∧
  linkVerts fig_residual_cycle.rerouted = linkVerts fig_residual_cycle.linkage \ {6} ∧
  SameOrderTerminals fig_residual_cycle.linkage fig_residual_cycle.rerouted ∧
  (∀ P ∈ fig_residual_cycle.rerouted, StartsAt P 0 → EndsAt P 8) ∧
  (∀ P ∈ fig_residual_cycle.rerouted, StartsAt P 4 → EndsAt P 3)

/-- `fig:residual-cycle`, caption (line 4469): "Hence, `𝓡` is not `G`-minimal." -/
def fig_residual_cycle.not_minimal : Prop :=
  ¬ IsMinimalWrt fig_residual_cycle.G fig_residual_cycle.linkage

/-- `fig:residual-cycle`, caption (line 4471): "By `lem:chain-of-cuts`, `G`-minimality excludes
every path from `u^+` to `v^-` in `𝓝`, not only the `u`-`v`-paths of `G` that are internally disjoint
from the rows."

The first half is `sec_time_cuts.no_residual_path`. Formalization of the second half ("not only ...":
these `u`-`v`-paths of `G` are excluded as well): if `𝓡` is `G`-minimal and `(u,v) ∈ E(𝓡) ∖ E(G)`, then
`G` has no path from `u` to `v` that is internally disjoint from `D(𝓡)` (no inner vertex in `V(𝓡)`). -/
def fig_residual_cycle.G_paths_excluded : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)),
    G.IsSubgraph D → IsLinkage D R → IsMinimalWrt G R →
      ∀ e ∈ (linkGraph R).arcs, e ∉ G.arcs →
        ¬ ∃ P, IsPath G P ∧ StartsAt P e.1 ∧ EndsAt P e.2 ∧ InternallyDisjoint P (linkGraph R)

/-! ### Remarks after `lem:chain-of-cuts` -/

/-- Lines 4476-4477: "The separators underlying `lem:chain-of-cuts` were observed by
[KawarabayashiK15, Lemma 2.15]. Namely, if `𝓡` is `G`-minimal and `e ∉ E(G)` is an arc of a path
`R ∈ 𝓡`, then `D(𝓡 ∪ G)` contains at most `|𝓡|` pairwise disjoint paths from the part of `R` before `e`
to the part of `R` after `e`."

Formalization (the mathematical content; the attribution is a statement about the literature, checked
against the source and recorded in `Paper.Cited.KawarabayashiK15_lem_2_15`): for `e = (u,v)` an arc of
the row `R`, "the part of `R` before `e`" is the vertex set of `R[st(R), u]` (the list `R` up to `u`)
and "the part of `R` after `e`" that of `R[v, en(R)]` (from `v` on); "at most `|𝓡|` pairwise disjoint
paths from `A` to `B`" is: every `A`-`B`-linkage of `D(𝓡 ∪ G)` has at most `|𝓡|` paths. -/
def sec_time_cuts.kk15_lemma_2_15 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D G : Digraph V) (R : Finset (List V)),
    G.IsSubgraph D → IsLinkage D R → IsMinimalWrt G R →
      ∀ Q ∈ R, ∀ e ∈ (listGraph Q).arcs, e ∉ G.arcs →
        ∀ L, IsXYLinkage (linkUnion R G) (Q.take (Q.idxOf e.1 + 1)).toFinset
            (Q.drop (Q.idxOf e.2)).toFinset L →
          L.card ≤ R.card

end Paper.Statements
