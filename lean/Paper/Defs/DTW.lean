import Paper.Defs.Digraph
import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Directed treewidth (Section 3.6, `def:dtw`)
-/

namespace Paper.Defs

variable {V : Type} [DecidableEq V]

/-- `def:dtw`: "Let `Θ ⊆ V(D)` and `Ω ⊆ V(D) ∖ Θ`. The set `Ω` is `Θ`-normal if no walk in `D - Θ`
has its first and last vertices in `Ω` and uses a vertex outside `Θ ∪ Ω`."

Formalization: the condition `Ω ∩ Θ = ∅` (from `Ω ⊆ V(D) ∖ Θ`) is part of the definition, as in the
paper's use "(in particular, this union is disjoint from `Θ_e`)"; the inclusion in `V(D)` is required
where the notion is used (`IsArborealDecomp`). -/
def IsNormal (D : Digraph V) (Θ Ω : Finset V) : Prop :=
  Disjoint Ω Θ ∧
  ∀ W, IsWalk (D.deleteVerts Θ) W → (∃ x ∈ Ω, StartsAt W x) → (∃ y ∈ Ω, EndsAt W y) →
    ∀ v ∈ W, v ∈ Θ ∪ Ω

/-- The underlying simple graph of a digraph `Y`, on the vertex set `V(Y)`: two distinct vertices are
adjacent if there is an arc between them in either direction (Mathlib's `SimpleGraph.fromRel`:
`a ≠ b ∧ (r a b ∨ r b a)`). -/
def underlyingGraph {T : Type} (Y : Digraph T) : SimpleGraph Y.verts :=
  SimpleGraph.fromRel (fun a b => (a.1, b.1) ∈ Y.arcs)

/-- `def:dtw`: "An arborescence is a digraph `Y` whose underlying multigraph, with one edge for each
arc, is a tree, and which has a vertex, its root, from which every vertex of `Y` is reachable."

Formalization: `IsArborescence Y r` says that `r` is a root. The underlying multigraph with one edge
per arc is a tree if and only if no two arcs join the same two vertices in opposite directions (which
would be two parallel edges) and the underlying simple graph is a tree (Mathlib's
`SimpleGraph.IsTree`: connected, hence non-empty, and acyclic). -/
def IsArborescence {T : Type} (Y : Digraph T) (r : T) : Prop :=
  (∀ e ∈ Y.arcs, (e.2, e.1) ∉ Y.arcs) ∧ (underlyingGraph Y).IsTree ∧ r ∈ Y.verts ∧
    ∀ y ∈ Y.verts, Reachable Y r y

open scoped Classical in
/-- `def:dtw`: "For an arc `e` of an arborescence `Y`, the subtree below `e` consists of the vertices
of `Y` that are reachable in `Y` from the head of `e`." Here: for `e = (e.1, e.2)` with head `e.2`. -/
noncomputable def subtreeBelow {T : Type} (Y : Digraph T) (e : T × T) : Finset T :=
  Y.verts.filter (fun y => Reachable Y e.2 y)

/-- `def:dtw`: "An arboreal decomposition of `D` is a triple `(Y, (Θ_e)_{e ∈ E(Y)}, (Ω_y)_{y ∈ V(Y)})`,
where `Y` is an arborescence and the `Θ_e` and `Ω_y` are sets of vertices of `D`, such that the
following two properties hold. First, the sets `Ω_y` are non-empty and partition `V(D)`. Second, for
every arc `e` of `Y`, the union of the sets `Ω_y` over the vertices `y` of the subtree below `e` is
`Θ_e`-normal (in particular, this union is disjoint from `Θ_e`)."

Formalization: the arborescence `Y` has vertices in `ℕ` (every finite arborescence is isomorphic to
one on a subset of `ℕ`, and the width below is invariant under isomorphism, so this does not change
`dtw`); `Θ` and `Ω` are functions whose values on arcs, respectively vertices, of `Y` are used. -/
def IsArborealDecomp (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V) :
    Prop :=
  (∃ r, IsArborescence Y r) ∧
  (∀ e ∈ Y.arcs, Θ e ⊆ D.verts) ∧
  (∀ y ∈ Y.verts, (Ω y).Nonempty ∧ Ω y ⊆ D.verts) ∧
  (∀ y ∈ Y.verts, ∀ y' ∈ Y.verts, y ≠ y' → Disjoint (Ω y) (Ω y')) ∧
  (∀ v ∈ D.verts, ∃ y ∈ Y.verts, v ∈ Ω y) ∧
  (∀ e ∈ Y.arcs, IsNormal D (Θ e) ((subtreeBelow Y e).biUnion Ω))

/-- `def:dtw`: "The width of such a decomposition is `max_{y ∈ V(Y)} |Ω_y ∪ ⋃_{e ∼ y} Θ_e| - 1`, where
`e ∼ y` means that the arc `e` is incident to `y`, that is, `y` is its head or its tail."
Formalization: an integer, so that `- 1` is not truncated (for an arboreal decomposition the
maximum is at least `1`, as the sets `Ω_y` are non-empty and `Y` has a vertex). -/
def decompWidth (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V) : ℤ :=
  ((Y.verts.sup (fun y => (Ω y ∪ (Y.arcs.filter (fun e => e.1 = y ∨ e.2 = y)).biUnion Θ).card) : ℕ)
    : ℤ) - 1

/-- `def:dtw`: "The directed treewidth `dtw(D)` is the minimum width of an arboreal decomposition of
`D`. We let `dtw(D) = -1` if `D` has no vertices."

Formalization: for `D` with a vertex, the infimum (in `ℤ`) of the widths of the arboreal
decompositions of `D`. Every digraph with a vertex has an arboreal decomposition (one node), and all
widths are at least `0`, so this infimum is a minimum; these two facts are proved in
`Paper.Checks.Core` (they are not used by any statement, only to confirm that `sInf` is not taken of an
empty or unbounded set). A digraph without vertices has no arboreal decomposition (the sets `Ω_y` are
non-empty and an arborescence has a vertex) and gets `-1`, as in the paper. -/
noncomputable def dtw (D : Digraph V) : ℤ :=
  if D.verts = ∅ then -1 else
    sInf {k : ℤ | ∃ Y Θ Ω, IsArborealDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω = k}

end Paper.Defs
