import Paper.Defs.Prelim

/-!
# Claims of Section 3.1 (`sec:prelim-digraphs`, lines 3204-3387)

One `def … : Prop` per claim of the subsection: the text claims that come with a justification, the
well-definedness of the notions it introduces, `obs:subpath`, `obs:prefix`, `obs:walk-path`,
`obs:full-linkage`, the claims about the trim (`def:trim`, `fig:trim`), Menger's Theorem
(`prop:menger`) and `obs:concat` with the steps of its proof.

Paths, walks and cycles are lists of vertices (core `IsWalk`, `IsPath`, `IsCycle`); "a path" without a
digraph is a path of some digraph `D`, which every statement quantifies.
-/

namespace Paper.Statements

open Paper.Defs

/-! ### Subgraphs, intersections, paths and cycles -/

/-- Section 3.1, line 3217: "For subgraphs `F₁` and `F₂` of a digraph, `F₁ ∩ F₂` denotes the subgraph
with vertex set `V(F₁) ∩ V(F₂)` and arc set `E(F₁) ∩ E(F₂)` (an arc of both has its ends in both)."

Formalization: for subgraphs `F₁, F₂` of `D`, the intersection (core `Digraph.inter`) is a subgraph of
`D`, and every arc of both has its two ends in `V(F₁) ∩ V(F₂)` (the justification that `F₁ ∩ F₂` is a
digraph). -/
def sec_prelim_digraphs.inter_is_subgraph : Prop :=
  ∀ (V : Type) [DecidableEq V] (D F₁ F₂ : Digraph V), F₁.IsSubgraph D → F₂.IsSubgraph D →
    (F₁.inter F₂).IsSubgraph D ∧
    ∀ e ∈ F₁.arcs ∩ F₂.arcs, e.1 ∈ F₁.verts ∩ F₂.verts ∧ e.2 ∈ F₁.verts ∩ F₂.verts

/-- Section 3.1, line 3218: "Hence, `F₁` and `F₂` meet if and only if `F₁ ∩ F₂` has a vertex."
("meet": have a common vertex, `Meets`.) -/
def sec_prelim_digraphs.meet_iff_inter : Prop :=
  ∀ (V : Type) [DecidableEq V] (D F₁ F₂ : Digraph V), F₁.IsSubgraph D → F₂.IsSubgraph D →
    (Meets F₁ F₂ ↔ (F₁.inter F₂).verts.Nonempty)

/-- Section 3.1, line 3225: "In particular, paths are directed, and a single vertex is a path, which
we call *trivial*." The claim formalized: for every vertex `v` of `D`, the one-entry list `[v]` is a
path of `D`. ("Paths are directed" is a convention without further content.) -/
def sec_prelim_digraphs.trivial_path : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (v : V), v ∈ D.verts → IsPath D [v]

/-- Section 3.1, line 3226: "We also regard a path as the subgraph formed by its vertices and arcs."
Well-definedness: for a path `Q` of `D`, the digraph `listGraph Q` formed by the vertices of `Q` and
its arcs `v_{i-1}v_i` is a subgraph of `D`. -/
def sec_prelim_digraphs.path_subgraph : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V), IsPath D Q → (listGraph Q).IsSubgraph D

/-- Section 3.1, line 3227: "A *cycle* is a subgraph with distinct vertices `v₁, …, vₙ`, where
`n ≥ 2`, and the arcs `v₁v₂, …, v_{n-1}vₙ, vₙv₁`." Well-definedness: for a cycle of `D` given by the
list `C = [v₁, …, vₙ]` (core `IsCycle`), the digraph `cycleGraph C` with these vertices and arcs is a
subgraph of `D`. -/
def sec_prelim_digraphs.cycle_subgraph : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (C : List V), IsCycle D C →
    (cycleGraph C).IsSubgraph D

/-- Section 3.1, line 3228: "Its *length* is `n`, the number of its arcs." The claim formalized: the
cycle `C = [v₁, …, vₙ]` has exactly `n` arcs (also for `n = 2`, where the arcs are `v₁v₂` and
`v₂v₁`). -/
def sec_prelim_digraphs.cycle_length : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (C : List V), IsCycle D C →
    (cycleGraph C).arcs.card = C.length

/-- Section 3.1, line 3236 (the justification in `sec_prelim_digraphs.cycle_segment`): "every vertex
of `Z` has out-degree `1` in `Z`." -/
def sec_prelim_digraphs.cycle_outdeg : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Z : List V), IsCycle D Z →
    ∀ v ∈ Z, (cycleGraph Z).outDeg v = 1

/-- Section 3.1, lines 3235-3236: "For vertices `u, v` of a cycle `Z`, we denote by `Z[u,v]` the path
in `Z` from `u` to `v`: it starts at `u` and follows the arcs of `Z` until it reaches `v`, and it is
the trivial path `u` if `u = v`. This is the only path in `Z` from `u` to `v`, since every vertex of `Z`
has out-degree `1` in `Z`."

Formalization: for a cycle `Z` of `D` (a list, `IsCycle`) and vertices `u, v` of `Z`, the list
`cycleSeg Z u v` (rotate `Z` to start at `u`, cut after `v`) is a path of the cycle (the digraph
`cycleGraph Z`) from `u` to `v`, it is `[u]` if `u = v`, and every path of `cycleGraph Z` from `u` to
`v` equals it. -/
def sec_prelim_digraphs.cycle_segment : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Z : List V), IsCycle D Z → ∀ u ∈ Z, ∀ v ∈ Z,
    IsPath (cycleGraph Z) (cycleSeg Z u v) ∧ StartsAt (cycleSeg Z u v) u ∧
    EndsAt (cycleSeg Z u v) v ∧ (u = v → cycleSeg Z u v = [u]) ∧
    ∀ P, IsPath (cycleGraph Z) P → StartsAt P u → EndsAt P v → P = cycleSeg Z u v

/-- Section 3.1, line 3234: "If `u = v` or `u` precedes `v`, then `Q[u,v]` denotes the subpath of `Q`
from `u` to `v`." Well-definedness: for a path `Q` of `D` and a vertex `u` of `Q` with `u = v` or `u`
preceding `v` on `Q`, the list `subpath Q u v` is a path of `D` from `u` to `v` whose vertices and
arcs are vertices and arcs of `Q` (it is a subgraph of `Q`). -/
def sec_prelim_digraphs.subpath_wd : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V) (u v : V), IsPath D Q → u ∈ Q →
    (u = v ∨ Precedes Q u v) →
    IsPath D (subpath Q u v) ∧ StartsAt (subpath Q u v) u ∧ EndsAt (subpath Q u v) v ∧
      (listGraph (subpath Q u v)).IsSubgraph (listGraph Q)

/-- Section 3.1, line 3237: "For walks `Q₁, Q₂` with `en(Q₁) = st(Q₂)`, we denote by `Q₁ · Q₂` the walk
that traverses `Q₁` and then `Q₂`, with the common vertex taken once." Well-definedness: `concat Q₁ Q₂`
(`= Q₁ ++ tail Q₂`) is a walk of `D` from `st(Q₁)` to `en(Q₂)`. -/
def sec_prelim_digraphs.concat_wd : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q₁ Q₂ : List V) (x : V), IsWalk D Q₁ → IsWalk D Q₂ →
    EndsAt Q₁ x → StartsAt Q₂ x →
    IsWalk D (concat Q₁ Q₂) ∧ (∀ a, StartsAt Q₁ a → StartsAt (concat Q₁ Q₂) a) ∧
      ∀ b, EndsAt Q₂ b → EndsAt (concat Q₁ Q₂) b

/-! ### `obs:subpath` -/

/-- `obs:subpath` (i), first sentence (line 3242): "If a path `Y` is a subgraph of a path `Q`, then
`Y = Q[st(Y), en(Y)]`."

Formalization: `Q` and `Y` are paths of a digraph `D`, and `Y`, regarded as a subgraph
(`listGraph Y`), is a subgraph of `Q` (`listGraph Q`). Then, for `a = st(Y)` and `b = en(Y)`, the
subpath `Q[a,b]` is defined (`a = b` or `a` precedes `b` on `Q`) and equals `Y` (as lists, that is, as
sequences of vertices, hence also as subgraphs). -/
def obs_subpath.i : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q Y : List V), IsPath D Q → IsPath D Y →
    (listGraph Y).IsSubgraph (listGraph Q) →
    ∀ a b, StartsAt Y a → EndsAt Y b → (a = b ∨ Precedes Q a b) ∧ Y = subpath Q a b

/-- `obs:subpath` (i), second sentence, first half (line 3243): "In particular, the vertices of `Y`
have the same order on `Y` and on `Q`". Formalization: for vertices `x, y` of `Y`, `x` precedes `y` on
`Y` if and only if `x` precedes `y` on `Q` (same hypotheses as `obs_subpath.i`). -/
def obs_subpath.i_order : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q Y : List V), IsPath D Q → IsPath D Y →
    (listGraph Y).IsSubgraph (listGraph Q) →
    ∀ x ∈ Y, ∀ y ∈ Y, (Precedes Y x y ↔ Precedes Q x y)

/-- `obs:subpath` (i), second sentence, second half (line 3243): "and every arc of `Q` with both ends
in `V(Y)` is an arc of `Y`." The remark after the observation (line 3249), "a subpath contains every
arc of the ambient path between its vertices", is this claim (by the first sentence of (i), every path
that is a subgraph of `Q` is a subpath). Same hypotheses as `obs_subpath.i`. -/
def obs_subpath.i_arcs : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q Y : List V), IsPath D Q → IsPath D Y →
    (listGraph Y).IsSubgraph (listGraph Q) →
    ∀ e ∈ (listGraph Q).arcs, e.1 ∈ Y → e.2 ∈ Y → e ∈ (listGraph Y).arcs

/-- `obs:subpath` (i), third sentence (line 3244): "Consequently, `Q ∩ F = Y ∩ F` for every subgraph
`F` with `V(Q) ∩ V(F) ⊆ V(Y)`, and `Q ∩ F = Y` if moreover `Y ⊆ F`." With the remark (line 3249): "the
equalities in (i) hold for arcs as well as for vertices".

Formalization: same hypotheses as `obs_subpath.i`; `F` is a subgraph of `D`; `∩` is the core
`Digraph.inter`, and the equalities are equalities of digraphs (vertex sets and arc sets); `Y ⊆ F` is
`listGraph Y` being a subgraph of `F`. -/
def obs_subpath.i_inter : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q Y : List V), IsPath D Q → IsPath D Y →
    (listGraph Y).IsSubgraph (listGraph Q) →
    ∀ F : Digraph V, F.IsSubgraph D → Q.toFinset ∩ F.verts ⊆ Y.toFinset →
      (listGraph Q).inter F = (listGraph Y).inter F ∧
      ((listGraph Y).IsSubgraph F → (listGraph Q).inter F = listGraph Y)

/-- `obs:subpath` (ii) (line 3245): "Two disjoint subpaths of a path `Q` are *ordered* on `Q`: every
vertex of one of them precedes every vertex of the other on `Q`."

Formalization: subpaths are the lists `Q[u,v]` (`IsSubpath`); disjoint means without a common
vertex. -/
def obs_subpath.ii : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q Y₁ Y₂ : List V), IsPath D Q →
    IsSubpath Q Y₁ → IsSubpath Q Y₂ → Disjoint Y₁.toFinset Y₂.toFinset →
    (∀ x ∈ Y₁, ∀ y ∈ Y₂, Precedes Q x y) ∨ (∀ x ∈ Y₁, ∀ y ∈ Y₂, Precedes Q y x)

/-! ### Reversal, prefixes and suffixes -/

/-- Section 3.1, line 3252: "The digraph `D^rev` arises from `D` by reversing all arcs, and similarly
`F^rev ⊆ D^rev` arises from a subgraph `F` of `D`." Well-definedness: `F^rev` is a subgraph of
`D^rev`. -/
def sec_prelim_digraphs.rev_subgraph : Prop :=
  ∀ (V : Type) [DecidableEq V] (D F : Digraph V), F.IsSubgraph D → F.rev.IsSubgraph D.rev

/-- Section 3.1, line 3253: "For a walk `Q` of `D`, we denote by `Q^rev` the walk of `D^rev` that
traverses the vertices of `Q` in the reverse order." Well-definedness: the reversed list is a walk of
`D^rev`. -/
def sec_prelim_digraphs.rev_walk : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V), IsWalk D Q → IsWalk D.rev (walkRev Q)

/-- Section 3.1, line 3254: "If `Q` is a path, then `Q^rev` is a path from `en(Q)` to `st(Q)` with the
same vertices and the same inner vertices." (A path of `D^rev`, by line 3253.) -/
def sec_prelim_digraphs.rev_path : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V), IsPath D Q →
    IsPath D.rev (walkRev Q) ∧ (∀ x, StartsAt (walkRev Q) x ↔ EndsAt Q x) ∧
    (∀ y, EndsAt (walkRev Q) y ↔ StartsAt Q y) ∧ (walkRev Q).toFinset = Q.toFinset ∧
    innerVerts (walkRev Q) = innerVerts Q

/-- Section 3.1, line 3258: "Thus, the suffixes of `Q` are the prefixes of `Q^rev`." For a path `Q` of
`D` and every vertex set `X`: `X` is a suffix of `Q` if and only if it is a prefix of `Q^rev` (core
`IsSuffixSet`, `IsPrefixSet`). -/
def sec_prelim_digraphs.suffix_eq_prefix_rev : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V), IsPath D Q →
    ∀ X : Finset V, IsSuffixSet Q X ↔ IsPrefixSet (walkRev Q) X

/-- Section 3.1, line 3261: "By transitivity, it suffices to check these conditions for the two ends
of every arc of `Q`." (The conditions: `t` non-decreasing, respectively non-increasing, along `Q`.)

Formalization: `t` takes values in a linearly ordered type `α` (line 3259: "takes values in a linearly
ordered set"); the arcs of `Q` are the pairs `(v_{i-1}, v_i)` of consecutive vertices (`listArcs Q`).
If `t(u) ≤ t(v)` for every arc `uv` of `Q`, then `t` is non-decreasing along `Q`; if `t(u) ≥ t(v)` for
every arc `uv` of `Q`, then `t` is non-increasing along `Q`. -/
def sec_prelim_digraphs.monotone_on_arcs : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V) (α : Type) [LinearOrder α] (t : V → α),
    IsPath D Q →
    ((∀ e ∈ listArcs Q, t e.1 ≤ t e.2) → NondecAlong t Q) ∧
    ((∀ e ∈ listArcs Q, t e.2 ≤ t e.1) → NonincAlong t Q)

/-- Section 3.1, line 3262: "Note that `t` is non-increasing along `Q` if and only if it is
non-decreasing along `Q^rev`." (`Q` a path, `t` with values in a linearly ordered type.) -/
def sec_prelim_digraphs.nonincr_iff_rev : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V) (α : Type) [LinearOrder α] (t : V → α),
    IsPath D Q → (NonincAlong t Q ↔ NondecAlong t (walkRev Q))

/-- `obs:prefix` (i) (line 3268): "In the vertex order of a path `Q`: prefixes are exactly the sets
closed under taking earlier vertices, and suffixes are those closed under taking later vertices".

Formalization: "sets" are sets of vertices of `Q` (prefixes and suffixes are such sets). A vertex set
`X` is a prefix of `Q` if and only if `X ⊆ V(Q)` and every vertex of `Q` that precedes a vertex of `X`
lies in `X`; it is a suffix if and only if `X ⊆ V(Q)` and every vertex that comes after a vertex of `X`
lies in `X`. -/
def obs_prefix.i : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V), IsPath D Q → ∀ X : Finset V,
    (IsPrefixSet Q X ↔ X ⊆ Q.toFinset ∧ ∀ x ∈ X, ∀ y, Precedes Q y x → y ∈ X) ∧
    (IsSuffixSet Q X ↔ X ⊆ Q.toFinset ∧ ∀ x ∈ X, ∀ y, Precedes Q x y → y ∈ X)

/-- `obs:prefix` (ii) (line 3269): "prefixes are nested, as are suffixes, and the difference of two
nested prefixes, or of two nested suffixes, is empty or the vertex set of a subpath".

Formalization: any two prefixes `X, X'` of the path `Q` satisfy `X ⊆ X'` or `X' ⊆ X`, and the same for
suffixes; if `X ⊆ X'` are prefixes (or suffixes), then `X' ∖ X` is empty or the vertex set of a subpath
of `Q` (`IsEmptyOrSubpath`). -/
def obs_prefix.ii : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V), IsPath D Q →
    (∀ X X' : Finset V, IsPrefixSet Q X → IsPrefixSet Q X' → X ⊆ X' ∨ X' ⊆ X) ∧
    (∀ X X' : Finset V, IsSuffixSet Q X → IsSuffixSet Q X' → X ⊆ X' ∨ X' ⊆ X) ∧
    (∀ X X' : Finset V, IsPrefixSet Q X → IsPrefixSet Q X' → X ⊆ X' → IsEmptyOrSubpath Q (X' \ X)) ∧
    (∀ X X' : Finset V, IsSuffixSet Q X → IsSuffixSet Q X' → X ⊆ X' → IsEmptyOrSubpath Q (X' \ X))

/-- `obs:prefix` (iii), first clause (lines 3270-3271): "for a function `t` that is non-decreasing
along `Q`, the sets `{t < τ}` and `{t ≤ τ}` are prefixes ... For a function that is non-increasing
along `Q`, the same holds with suffixes."

Formalization: `t` takes values in a linearly ordered type `α`, `τ ∈ α`; `{t < τ}` is the set of the
vertices `x` of `Q` with `t(x) < τ`, and similarly for `{t ≤ τ}`. -/
def obs_prefix.iii : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V) (α : Type) [LinearOrder α] (t : V → α)
    (τ : α), IsPath D Q →
    (NondecAlong t Q → IsPrefixSet Q (Q.toFinset.filter (fun x => t x < τ)) ∧
      IsPrefixSet Q (Q.toFinset.filter (fun x => t x ≤ τ))) ∧
    (NonincAlong t Q → IsSuffixSet Q (Q.toFinset.filter (fun x => t x < τ)) ∧
      IsSuffixSet Q (Q.toFinset.filter (fun x => t x ≤ τ)))

/-- `obs:prefix` (iii), second clause (lines 3270-3271): "so every level `{t = τ}` and every set
`{τ < t ≤ τ'}` is empty or the vertex set of a subpath. For a function that is non-increasing along
`Q`, the same holds with suffixes."

Formalization: for `t` non-decreasing or non-increasing along the path `Q`, and all `τ, τ' ∈ α`, the
sets `{x ∈ V(Q) | t(x) = τ}` and `{x ∈ V(Q) | τ < t(x) ≤ τ'}` are empty or the vertex set of a subpath of
`Q` (for non-increasing `t` this is the conclusion "with suffixes": the differences of nested suffixes
are again empty or vertex sets of subpaths). -/
def obs_prefix.iii_levels : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V) (α : Type) [LinearOrder α] (t : V → α)
    (τ τ' : α), IsPath D Q → (NondecAlong t Q ∨ NonincAlong t Q) →
    IsEmptyOrSubpath Q (Q.toFinset.filter (fun x => t x = τ)) ∧
    IsEmptyOrSubpath Q (Q.toFinset.filter (fun x => τ < t x ∧ t x ≤ τ'))

/-! ### Walks and reachability -/

/-- `obs:walk-path` (lines 3277-3280; cited: "See e.g. [BangJensenG02, Proposition 1.4.1]"): "Let `W`
be a walk from a vertex `u` to a vertex `v` in a digraph `F`. Then `F` contains a path from `u` to `v`
all of whose vertices and arcs are vertices and arcs of `W`."

Formalization: the arcs of a walk or path given as a list are the pairs of consecutive entries
(`listArcs`). The paper's remark (lines 3282-3284) derives this form from the cited proposition: the
first sentence of [BangJensenG02, Proposition 1.4.1], in the form the remark describes (`u ≠ v`, a
path whose arcs are arcs of `W`), is the claim `obs_walk_path.source`; for `u ≠ v` the vertices of that
path are vertices of `W` by the step `obs_walk_path.step_vertices`, and for `u = v` the trivial path
`u` (`sec_prelim_digraphs.trivial_path`) is the required path. The cited proposition is proved in Lean
(`obs_walk_path.source`, by the walk-to-path induction), so its source statement
`Paper.Cited.BangJensenG02_prop_1_4_1` is not an assumption of the validation. -/
def obs_walk_path : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (W : List V) (u v : V),
    IsWalk F W → StartsAt W u → EndsAt W v →
    ∃ Q, IsPath F Q ∧ StartsAt Q u ∧ EndsAt Q v ∧ (∀ x ∈ Q, x ∈ W) ∧
      ∀ e ∈ listArcs Q, e ∈ listArcs W

/-- The cited result of `obs:walk-path` in the form the paper's remark describes (lines 3277-3282).
The proposition is cited as "See e.g. [BangJensenG02, Proposition 1.4.1]", and the remark says: "We
remark that the statement of [BangJensenG02, Proposition 1.4.1] assumes `u ≠ v` and gives a path whose
arcs are arcs of `W`."

Formalization: for a walk `W` of `F` from `u` to `v` with `u ≠ v`, there is a path of `F` from `u` to
`v` all of whose arcs (`listArcs`) are arcs of `W`. This is the first sentence of the source's
statement (quoted verbatim in the docstring of `Paper.Cited.BangJensenG02_prop_1_4_1`), stated for
the walks of the paper: the source's hypothesis that `x` and `y` are vertices of `D` is omitted, since
the ends of a walk are vertices of the digraph, so the two statements are equivalent. As a textbook
result proved in Lean (PROMPT, section 3), it is a claim in `Paper.Statements`; its proof is the
walk-to-path induction, and `obs_walk_path` takes it as a hypothesis. -/
def obs_walk_path.source : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (W : List V) (u v : V), u ≠ v →
    IsWalk F W → StartsAt W u → EndsAt W v →
    ∃ P, IsPath F P ∧ StartsAt P u ∧ EndsAt P v ∧ ∀ e ∈ listArcs P, e ∈ listArcs W

/-- Remark after `obs:walk-path` (lines 3282-3283): "the statement of [BangJensenG02, Proposition
1.4.1] assumes `u ≠ v` and gives a path whose arcs are arcs of `W`. This path has distinct ends, so each
of its vertices is an end of one of its arcs, and hence a vertex of `W`." The step formalized: a path
`P` from `u` to `v ≠ u` all of whose arcs are arcs of the walk `W` has all its vertices in `W`. -/
def obs_walk_path.step_vertices : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (W P : List V) (u v : V), u ≠ v →
    IsPath F P → StartsAt P u → EndsAt P v → (∀ e ∈ listArcs P, e ∈ listArcs W) →
    ∀ x ∈ P, x ∈ W

/-- Section 3.1, line 3287: "In particular, every vertex is reachable from itself." (Every vertex of
`D` is reachable from itself in `D`, by the trivial path.) -/
def sec_prelim_digraphs.reach_self : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (u : V), u ∈ D.verts → Reachable D u u

/-- Section 3.1, line 3288: "By `obs:walk-path`, `v` is reachable from `u` if and only if the digraph
contains a walk from `u` to `v`." -/
def sec_prelim_digraphs.reach_iff_walk : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (u v : V),
    Reachable D u v ↔ ∃ W, IsWalk D W ∧ StartsAt W u ∧ EndsAt W v

/-! ### Linkages -/

/-- Section 3.1, line 3296, first half: "Since distinct paths of `𝓡` are disjoint, they have distinct
starts and distinct ends" (used again in the proof of `obs:concat`). -/
def sec_prelim_digraphs.linkage_distinct_ends : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (R : Finset (List V)), IsLinkage D R →
    ∀ Q ∈ R, ∀ Q' ∈ R, Q ≠ Q' →
      (∀ x, StartsAt Q x → ¬ StartsAt Q' x) ∧ (∀ y, EndsAt Q y → ¬ EndsAt Q' y)

/-- Section 3.1, line 3296, second half: "and hence `|st(𝓡)| = |en(𝓡)| = |𝓡|`." -/
def sec_prelim_digraphs.linkage_card : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (R : Finset (List V)), IsLinkage D R →
    (starts R).card = R.card ∧ (ends R).card = R.card

/-- Section 3.1, line 3298: "If `𝓡` is an `X`-`Y`-linkage of `D`, then `𝓡^rev = {Q^rev | Q ∈ 𝓡}` is a
`Y`-`X`-linkage of `D^rev` of the same order, with `V(𝓡^rev) = V(𝓡)`." -/
def sec_prelim_digraphs.linkage_rev : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (X Y : Finset V) (R : Finset (List V)),
    IsXYLinkage D X Y R →
    IsXYLinkage D.rev Y X (linkRev R) ∧ (linkRev R).card = R.card ∧ linkVerts (linkRev R) = linkVerts R

/-- `obs:full-linkage` (lines 3301-3305), first sentence: "Let `X, Y` be vertex sets with
`|X| = |Y| = s`. Then every `X`-`Y`-linkage `𝓡` of order `s` has `st(𝓡) = X` and `en(𝓡) = Y`."
(Linkages of a digraph `D`; `X, Y` are sets of vertices of the ambient type.) -/
def obs_full_linkage : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (X Y : Finset V) (s : ℕ) (R : Finset (List V)),
    X.card = s → Y.card = s → IsXYLinkage D X Y R → R.card = s → starts R = X ∧ ends R = Y

/-- `obs:full-linkage`, second sentence (line 3304): "In particular, every vertex of `X` is the start
of exactly one path of `𝓡`, and every vertex of `Y` is the end of exactly one path of `𝓡`." (Same
hypotheses as `obs_full_linkage`.) -/
def obs_full_linkage.unique : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (X Y : Finset V) (s : ℕ) (R : Finset (List V)),
    X.card = s → Y.card = s → IsXYLinkage D X Y R → R.card = s →
    (∀ x ∈ X, ∃! Q, Q ∈ R ∧ StartsAt Q x) ∧ (∀ y ∈ Y, ∃! Q, Q ∈ R ∧ EndsAt Q y)

/-- Section 3.1, lines 3307-3308: "For a family `𝓕` of subgraphs (for instance, paths) of a digraph, we
denote by `D(𝓕)` their union, with vertex set `V(𝓕) = ⋃_{F ∈ 𝓕} V(F)` and arc set
`E(𝓕) = ⋃_{F ∈ 𝓕} E(F)`. Note that this union has no other arcs, even if the digraph has further arcs
between these vertices." The claim formalized: the union (core `Digraph.biUnion`) of the digraphs
`f i`, `i ∈ s`, has exactly the arcs of the `f i` and exactly their vertices.

This claim holds by unfolding the definition of `Digraph.biUnion` (its proof is `rfl`). The defining
equations `Paper.Lib.Digraph.biUnion_verts` and `Paper.Lib.Digraph.biUnion_arcs` are used by many
proofs as unfoldings of the definition, without this claim as a hypothesis: the paper's notation
`D(𝓕)` is defined by these two equations, and no proof uses more than the definition. -/
def sec_prelim_digraphs.union_arcs : Prop :=
  ∀ (V : Type) [DecidableEq V] (ι : Type) (s : Finset ι) (f : ι → Digraph V),
    (Digraph.biUnion s f).arcs = s.biUnion (fun i => (f i).arcs) ∧
    (Digraph.biUnion s f).verts = s.biUnion (fun i => (f i).verts)

/-! ### The trim (`def:trim`) -/

/-- `def:trim`, line 3316: "This holds, for instance, if `Q` starts in `S` and meets `T`." The
hypotheses of the definition (`TrimHyp`: `S, T` disjoint, `Q` meets `T`, and `Q[st(Q),y]` has a vertex
in `S` for the first vertex `y` of `Q` in `T`) hold for a path `Q` that starts in `S` and meets `T`,
when `S` and `T` are disjoint. -/
def def_trim.starts_in : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V) (S T : Finset V),
    IsPath D Q → Disjoint S T → (∃ s ∈ S, StartsAt Q s) → (∃ v ∈ Q, v ∈ T) → TrimHyp Q S T

/-- `def:trim` (lines 3314-3319), well-definedness: "Let `S` and `T` be disjoint vertex sets, and let
`Q` be a path that meets `T` such that, for the first vertex `y` of `Q` in `T`, the subpath `Q[st(Q),y]`
has a vertex in `S`. ... Let `x` be the last vertex of `Q[st(Q),y]` in `S`. The trim of `Q` from `S`
to `T` is the subpath `Q[x,y]`."

The claim formalized: under these hypotheses (`TrimHyp`, `Q` a path of `D`, `a = st(Q)`), there is
exactly one first vertex `y` of `Q` in `T` and exactly one last vertex `x` of `Q[a,y]` in `S`; `x`
precedes `y` on `Q` (so that `Q[x,y]` is defined; `x ≠ y` since `S ∩ T = ∅`); and the computed `trim`
is `Q[x,y]`. -/
def def_trim.wd : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V) (S T : Finset V) (a : V),
    IsPath D Q → TrimHyp Q S T → StartsAt Q a →
    ∃ x y, IsFirstIn Q T y ∧ (∀ y', IsFirstIn Q T y' → y' = y) ∧
      IsLastIn (subpath Q a y) S x ∧ (∀ x', IsLastIn (subpath Q a y) S x' → x' = x) ∧
      Precedes Q x y ∧ trim Q S T = subpath Q x y

/-- Section 3.1, lines 3322-3323: "Note that the trim meets `S` only in its start `x` and `T` only in
its end `y`. Indeed, its vertices other than `y` precede `y` on `Q`, so they are not in `T` by the
choice of `y`, and its vertices other than `x` lie after `x` on `Q[st(Q),y]`, so they are not in `S` by
the choice of `x`."

Formalization: under the hypotheses of `def:trim` (`TrimHyp`, `Q` a path of `D`), the trim starts at
a vertex `x ∈ S` and ends at a vertex `y ∈ T`, its only vertex in `S` is `x`, and its only vertex in
`T` is `y`. -/
def sec_prelim_digraphs.trim_meets : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V) (S T : Finset V),
    IsPath D Q → TrimHyp Q S T →
    (∃ x ∈ S, StartsAt (trim Q S T) x ∧ ∀ v ∈ trim Q S T, v ∈ S → v = x) ∧
    (∃ y ∈ T, EndsAt (trim Q S T) y ∧ ∀ v ∈ trim Q S T, v ∈ T → v = y)

/-- Section 3.1, lines 3324-3325: "Consequently, for an `S`-`T`-linkage `𝓡`, the trims from `S` to `T`
of its paths form an `S`-`T`-linkage of order `|𝓡|` whose paths meet `S ∪ T` only in their end
vertices."

Formalization: `S` and `T` are disjoint (standing hypothesis of `def:trim`); `R` is an `S`-`T`-linkage
of `D`; the trims form the set `linkTrim R S T`; "meet `S ∪ T` only in their end vertices": every
vertex of such a path in `S ∪ T` is its first or its last vertex. -/
def sec_prelim_digraphs.trim_linkage : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (S T : Finset V) (R : Finset (List V)),
    Disjoint S T → IsXYLinkage D S T R →
    IsXYLinkage D S T (linkTrim R S T) ∧ (linkTrim R S T).card = R.card ∧
    ∀ P ∈ linkTrim R S T, ∀ v ∈ P, v ∈ S ∪ T → StartsAt P v ∨ EndsAt P v

/-- Section 3.1, line 3325 (the justification in `sec_prelim_digraphs.trim_linkage`): "Indeed, these
trims are pairwise disjoint, as subpaths of distinct paths of `𝓡`." The step formalized: the trims of
two paths without a common vertex have no common vertex (the trim of `Q` consists of vertices of
`Q`). -/
def sec_prelim_digraphs.trim_linkage.step_disjoint : Prop :=
  ∀ (V : Type) [DecidableEq V] (Q Q' : List V) (S T : Finset V),
    Disjoint Q.toFinset Q'.toFinset → Disjoint (trim Q S T).toFinset (trim Q' S T).toFinset

/-- `fig:trim` (lines 3327-3357), caption: "The trim `Q[x,y]` from `S` to `T` (thick black arcs) of a
path `Q`. The vertices of `Q` in `S` are blue disks, those in `T` are orange squares, and the other
vertices and arcs are gray. The vertex `y` is the first vertex of `Q` in `T`, and `x` is the last
vertex of `Q[st(Q),y]` in `S`, so the trim meets `S` only in `x` and `T` only in `y`. Note that `x` is
neither the first nor the last vertex of `Q` in `S`. The path and the positions of its vertices in `S`
and `T` are sample data."

Formalization of the drawn sample: `Q = v₁ ⋯ v₈` is the list `[1, …, 8]` (a path of its own digraph
`listGraph Q`), the blue disks are `v₂, v₄ = x, v₇` (`S = {2, 4, 7}`), the orange squares are
`v₆ = y, v₈` (`T = {6, 8}`), and the thick arcs are `v₄v₅, v₅v₆`. The claims: `S ∩ T = ∅`; `y = 6` is
the first vertex of `Q` in `T`; `x = 4` is the last vertex of `Q[st(Q),y] = Q[1,6]` in `S`; the trim is
`[4, 5, 6]`; it meets `S` only in `4` and `T` only in `6`; `4` is neither the first nor the last vertex
of `Q` in `S`. -/
def fig_trim : Prop :=
  IsPath (listGraph [1, 2, 3, 4, 5, 6, 7, 8]) [1, 2, 3, 4, 5, 6, 7, 8] ∧
  Disjoint ({2, 4, 7} : Finset ℕ) {6, 8} ∧
  IsFirstIn [1, 2, 3, 4, 5, 6, 7, 8] {6, 8} 6 ∧
  IsLastIn (subpath [1, 2, 3, 4, 5, 6, 7, 8] 1 6) {2, 4, 7} 4 ∧
  trim [1, 2, 3, 4, 5, 6, 7, 8] {2, 4, 7} {6, 8} = [4, 5, 6] ∧
  (∀ v ∈ trim [1, 2, 3, 4, 5, 6, 7, 8] {2, 4, 7} {6, 8}, v ∈ ({2, 4, 7} : Finset ℕ) → v = 4) ∧
  (∀ v ∈ trim [1, 2, 3, 4, 5, 6, 7, 8] {2, 4, 7} {6, 8}, v ∈ ({6, 8} : Finset ℕ) → v = 6) ∧
  ¬ IsFirstIn [1, 2, 3, 4, 5, 6, 7, 8] {2, 4, 7} 4 ∧
  ¬ IsLastIn [1, 2, 3, 4, 5, 6, 7, 8] {2, 4, 7} 4

/-! ### Separators and Menger's Theorem -/

/-- Section 3.1, line 3360: "Such a separator contains `X ∩ Y`, since every vertex of `X ∩ Y` is a
trivial `X`-`Y`-path." Here `X, Y` are vertex sets of the digraph `D` (line 3359: "For vertex sets
`X, Y` of a digraph"), so `X, Y ⊆ V(D)`; `Z` is an `X`-`Y`-separator in `D` (core `IsSeparator`). -/
def sec_prelim_digraphs.separator_contains_inter : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (X Y Z : Finset V), X ⊆ D.verts → Y ⊆ D.verts →
    IsSeparator D X Y Z → X ∩ Y ⊆ Z

/-- `prop:menger` (lines 3363-3366; "Menger's Theorem [Menger27]; see e.g. [Schrijver03, Theorem
9.1]"): "Let `X` and `Y` be vertex sets of a digraph `F`, and let `s ≥ 0` be an integer. Then `F` has an
`X`-`Y`-linkage of order `s` if and only if every `X`-`Y`-separator in `F` has at least `s` vertices."

Formalization: `X, Y ⊆ V(F)`, `s ∈ ℕ`; an `X`-`Y`-separator in `F` is a set `Z ⊆ V(F)` with
`IsSeparator F X Y Z` (reading of "a vertex set ... in this digraph", line 3359). Quantifying over all
finite sets `Z` of the ambient type instead gives an equivalent statement, since `Z ∩ V(F)` is a
separator whenever `Z` is and has at most `|Z|` vertices. The source form is
`Paper.Cited.Schrijver03_thm_9_1`. -/
def prop_menger : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (X Y : Finset V) (s : ℕ), X ⊆ F.verts → Y ⊆ F.verts →
    ((∃ R, IsXYLinkage F X Y R ∧ R.card = s) ↔
      ∀ Z : Finset V, Z ⊆ F.verts → IsSeparator F X Y Z → s ≤ Z.card)

/-! ### Concatenation of linkages (`obs:concat`) -/

/-- `obs:concat` (lines 3370-3375): "Let `𝓠₁, …, 𝓠_r` be linkages of the same order such that
`en(𝓠_c) = st(𝓠_{c+1})` and `V(𝓠_c) ∩ V(𝓠_{c+1}) = en(𝓠_c)` for `1 ≤ c < r`, and
`V(𝓠_c) ∩ V(𝓠_{c'}) = ∅` whenever `|c - c'| ≥ 2`. For `Q ∈ 𝓠₁`, let `Q₁ = Q`, and for `1 ≤ c < r`, let
`Q_{c+1}` be the path of `𝓠_{c+1}` that starts at `en(Q_c)`. Then the paths `Q₁ ⋯ Q_r` with `Q ∈ 𝓠₁`
form a linkage of the same order with the set of starts `st(𝓠₁)` and the set of ends `en(𝓠_r)`, and
for every `c ∈ [r]`, every path of `𝓠_c` is the piece `Q_c` of exactly one of these paths. We call this
linkage the *concatenation* of `𝓠₁, …, 𝓠_r`."

Formalization: the hypotheses are `IsConcatenable D L r` (the linkages `L 1, …, L r` of `D`, `r ≥ 1`).
`K` is the set of the paths `Q₁ ⋯ Q_r` (`concatPieces q r`) for the sequences of pieces `q`
(`IsPieceSeq`: `q 1 ∈ L 1` and `q (c+1)` is a path of `L (c+1)` starting at `en(q c)`); the statement
is made for every finite set `K` with exactly these elements (under these hypotheses the definition
`linkConcat L r` is such a set, see its docstring). "Of the same order" is `|K| = |L 1|`; "`R` is the
piece `Q_c` of `P`" is
`IsPieceOf L r c R P`. -/
def obs_concat : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (L : ℕ → Finset (List V)) (r : ℕ)
    (K : Finset (List V)), IsConcatenable D L r →
    (∀ P, P ∈ K ↔ ∃ q, IsPieceSeq L r q ∧ P = concatPieces q r) →
    IsLinkage D K ∧ K.card = (L 1).card ∧ starts K = starts (L 1) ∧ ends K = ends (L r) ∧
    ∀ c, 1 ≤ c → c ≤ r → ∀ R ∈ L c, ∃! P, P ∈ K ∧ IsPieceOf L r c R P

/-- Proof of `obs:concat`, line 3378: "For `1 ≤ c < r`, mapping each path of `𝓠_c` to the path of
`𝓠_{c+1}` that starts at its end is a bijection, since `en(𝓠_c) = st(𝓠_{c+1})` and distinct paths of a
linkage have distinct starts and distinct ends."

Formalization, for two linkages `A = 𝓠_c` and `B = 𝓠_{c+1}` of `D` with `en(A) = st(B)`: every path of
`A` has exactly one path of `B` starting at its end, and every path of `B` starts at the end of exactly
one path of `A`. -/
def obs_concat.step_bijection : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A B : Finset (List V)),
    IsLinkage D A → IsLinkage D B → ends A = starts B →
    (∀ P ∈ A, ∃! R, R ∈ B ∧ ∃ v, EndsAt P v ∧ StartsAt R v) ∧
    (∀ R ∈ B, ∃! P, P ∈ A ∧ ∃ v, EndsAt P v ∧ StartsAt R v)

/-- Proof of `obs:concat`, line 3379: "Hence, the pieces, that is, the pairs of an index `c` and a path
of `𝓠_c`, are partitioned into the sequences `Q₁, …, Q_r` of the statement, one for each `Q ∈ 𝓠₁`."

Formalization (under the hypotheses of `obs:concat`): every `Q ∈ L 1` starts a sequence of pieces; a
sequence of pieces is determined (on `[r]`) by its first piece; every path `R ∈ L c` (`c ∈ [r]`) is
the `c`-th piece of some sequence; and two sequences with the same `c`-th piece have the same first
piece. -/
def obs_concat.step_partition : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (L : ℕ → Finset (List V)) (r : ℕ),
    IsConcatenable D L r →
    (∀ Q ∈ L 1, ∃ q, IsPieceSeq L r q ∧ q 1 = Q) ∧
    (∀ q q', IsPieceSeq L r q → IsPieceSeq L r q' → q 1 = q' 1 → ∀ c, 1 ≤ c → c ≤ r → q c = q' c) ∧
    (∀ c, 1 ≤ c → c ≤ r → ∀ R ∈ L c, ∃ q, IsPieceSeq L r q ∧ q c = R) ∧
    (∀ q q' c, IsPieceSeq L r q → IsPieceSeq L r q' → 1 ≤ c → c ≤ r → q c = q' c → q 1 = q' 1)

/-- Proof of `obs:concat`, lines 3380-3383: "Now let `R ∈ 𝓠_c` and `R' ∈ 𝓠_{c'}`, where `c ≤ c'`, be two
distinct pieces with a common vertex `x`. Then `c' = c + 1`, since distinct paths of a linkage are
disjoint and `V(𝓠_c) ∩ V(𝓠_{c'}) = ∅` if `c' ≥ c + 2`, and so `x` lies in
`V(𝓠_c) ∩ V(𝓠_{c+1}) = en(𝓠_c) = st(𝓠_{c+1})`. Since the paths of `𝓠_c` are pairwise disjoint, and so
are those of `𝓠_{c+1}`, we obtain `x = en(R) = st(R')`. Hence, `R'` is the piece that follows `R` in its
sequence."

Formalization: "distinct pieces" are pairs `(c, R) ≠ (c', R')`; the conclusion is `c' = c + 1`,
`x = en(R) = st(R')`, and `R'` is the `(c+1)`-th piece of every sequence of pieces whose `c`-th piece
is `R`. -/
def obs_concat.step_meet_consecutive : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (L : ℕ → Finset (List V)) (r : ℕ),
    IsConcatenable D L r →
    ∀ (c c' : ℕ) (R R' : List V) (x : V), 1 ≤ c → c ≤ c' → c' ≤ r → R ∈ L c → R' ∈ L c' →
      (c ≠ c' ∨ R ≠ R') → x ∈ R → x ∈ R' →
      c' = c + 1 ∧ EndsAt R x ∧ StartsAt R' x ∧ ∀ q, IsPieceSeq L r q → q c = R → q (c + 1) = R'

/-- Proof of `obs:concat`, line 3384: "Moreover, since `x` was an arbitrary common vertex of `R` and
`R'`, these two pieces have no other common vertex, and the walk `Q₁ ⋯ Q_r` of this sequence traverses
`x` once."

Formalization: for a sequence of pieces `q` and `1 ≤ c < r`, the only common vertex of the consecutive
pieces `q c` and `q (c+1)` is `en(q c)`. (That the walk traverses it once is part of the next step,
`obs_concat.step_paths`: the walk is a path.) -/
def obs_concat.step_unique_common : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (L : ℕ → Finset (List V)) (r : ℕ),
    IsConcatenable D L r → ∀ q, IsPieceSeq L r q → ∀ c, 1 ≤ c → c < r →
      (q c).toFinset ∩ (q (c + 1)).toFinset = (q c).getLast?.toFinset

/-- Proof of `obs:concat`, lines 3385-3386: "Therefore, each walk `Q₁ ⋯ Q_r` is a path, and the paths
obtained from distinct sequences are disjoint."

Formalization: for every sequence of pieces `q`, the walk `Q₁ ⋯ Q_r` is a path of `D` from `st(q 1)`
to `en(q r)`; the walks of two sequences with distinct first pieces have no common vertex. (The
endpoints are used in the last sentence of the proof: "with the set of starts `st(𝓠₁)` and the set of
ends `en(𝓠_r)`".) -/
def obs_concat.step_paths : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (L : ℕ → Finset (List V)) (r : ℕ),
    IsConcatenable D L r →
    (∀ q, IsPieceSeq L r q → IsPath D (concatPieces q r) ∧
      (∀ a, StartsAt (q 1) a → StartsAt (concatPieces q r) a) ∧
      (∀ b, EndsAt (q r) b → EndsAt (concatPieces q r) b)) ∧
    (∀ q q', IsPieceSeq L r q → IsPieceSeq L r q' → q 1 ≠ q' 1 →
      Disjoint (concatPieces q r).toFinset (concatPieces q' r).toFinset)

end Paper.Statements
