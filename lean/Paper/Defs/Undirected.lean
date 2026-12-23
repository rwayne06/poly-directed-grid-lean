import Paper.Defs.Digraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Undirected graphs: treewidth, minors, grids (Section 3.7, before `prop:rst-lower`)

"We use the minors of undirected graphs as in [Diestel17, Section 1.7], and the treewidth `tw(U)` of an
undirected graph `U` as in [Diestel17, Chapter 12]." Undirected graphs are Mathlib's `SimpleGraph`s on a
finite type.
-/

namespace Paper.Defs

/-- [Diestel17, 5th edition, Section 12.3] (the source of the paper's `tw`): "Let `G` be a graph, `T` a
tree, and let `𝒱 = (V_t)_{t ∈ T}` be a family of vertex sets `V_t ⊆ V(G)` indexed by the nodes `t` of `T`. The pair
`(T, 𝒱)` is called a tree-decomposition of `G` if it satisfies the following three conditions:
(T1) `V(G) = ⋃_{t ∈ T} V_t`; (T2) for every edge `e ∈ G` there exists a `t ∈ T` such that both ends of
`e` lie in `V_t`; (T3) `V_{t₁} ∩ V_{t₃} ⊆ V_{t₂}` whenever `t₁, t₂, t₃ ∈ T` satisfy `t₂ ∈ t₁Tt₃`."

Formalization: the tree has vertex type `Fin n` (every finite tree is isomorphic to one of these);
"`t₂ ∈ t₁Tt₃`" (the node `t₂` lies on the path of `T` from `t₁` to `t₃`) is: `t₂` lies on every path
of `T` from `t₁` to `t₃` (in a tree there is exactly one). -/
def IsTreeDecomp {W : Type} [DecidableEq W] (G : SimpleGraph W) {n : ℕ} (T : SimpleGraph (Fin n))
    (bag : Fin n → Finset W) : Prop :=
  T.IsTree ∧ (∀ v : W, ∃ t, v ∈ bag t) ∧ (∀ u v : W, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
  ∀ t₁ t₂ t₃ : Fin n, (∀ p : T.Walk t₁ t₃, p.IsPath → t₂ ∈ p.support) →
    bag t₁ ∩ bag t₃ ⊆ bag t₂

/-- [Diestel17, 5th edition, Section 12.4, p. 355]: "The width of `(T, 𝒱)` is the number
`max {|V_t| - 1 : t ∈ T}`, and the tree-width `tw(G)` of `G` is the least width of any
tree-decomposition of `G`."
Formalization: integer-valued; `tw G ≤ k` iff some tree-decomposition has all bags of size at most
`k + 1`. Defined as an infimum in `ℤ`: every finite graph has the one-bag decomposition, and widths are
at least `-1`, so the infimum is a minimum (checked in `Paper.Checks.Core`). -/
noncomputable def tw {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) : ℤ :=
  sInf {k : ℤ | ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Finset W),
    IsTreeDecomp G T bag ∧ ∀ t, ((bag t).card : ℤ) - 1 ≤ k}

/-- [Diestel17, 5th edition, Section 1.7, p. 19]: "a graph `G` is an `IX` if its vertex set admits a
partition `{ V_x | x ∈ V(X) }` into connected subsets `V_x` such that distinct vertices `x, y ∈ X` are
adjacent in `X` if and only if `G` contains a `V_x`–`V_y` edge. ... If a graph `Y` contains an `IX` as a
subgraph, then `X` is a minor of `Y`". (Diestel also notes, p. 20: "`X` is a minor of `Y` if and only if
there is a map `ϕ` from a subset of `V(Y)` onto `V(X)` such that for every vertex `x ∈ X` its inverse
image `ϕ⁻¹(x)` is connected in `Y` and for every edge `xx' ∈ X` there is an edge in `Y` between the
branch sets `ϕ⁻¹(x)` and `ϕ⁻¹(x')` of its ends.")

Formalization (equivalent branch-set form): there are pairwise disjoint non-empty vertex sets `V_x` of
`Y`, one for each vertex `x` of `X`, each inducing a connected subgraph of `Y`, such that `Y` has an
edge between `V_x` and `V_y` for every edge `xy` of `X` (this is Diestel's map-`ϕ` form quoted above; the
subgraph `IX` of `Y` keeps exactly these edges, so no condition on non-edges of `X` is needed). -/
def IsMinor {W W' : Type} (X : SimpleGraph W) (Y : SimpleGraph W') : Prop :=
  ∃ branch : W → Set W',
    (∀ x, (branch x).Nonempty) ∧ (∀ x y, x ≠ y → Disjoint (branch x) (branch y)) ∧
    (∀ x, (Y.induce (branch x)).Connected) ∧
    ∀ x y, X.Adj x y → ∃ a ∈ branch x, ∃ b ∈ branch y, Y.Adj a b

/-- The `k × k` grid ([Diestel17, Section 12.4]; in the paper's proof of `prop:grid-lower-bound`: "the
vertices `v_{i,j}` with `i, j ∈ [k]` and the edges between two of them whose indices differ by one in
one coordinate and agree in the other"): the box product of two paths on `k` vertices. -/
def gridGraph (k : ℕ) : SimpleGraph (Fin k × Fin k) :=
  (SimpleGraph.pathGraph k).boxProd (SimpleGraph.pathGraph k)

open scoped Classical in
/-- `prop:dtw-bidirected`: "let `↔U` be the digraph obtained from `U` by replacing each edge `uv` by
the two arcs `uv` and `vu`". Vertex set: all vertices of `U` (a finite type). -/
noncomputable def bidirected {W : Type} [Fintype W] (U : SimpleGraph W) : Digraph W where
  verts := Finset.univ
  arcs := (Finset.univ : Finset (W × W)).filter (fun e => U.Adj e.1 e.2)
  arcs_sub := fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  loopless := fun _ he => U.ne_of_adj (Finset.mem_filter.1 he).2

/-- Section 3.7: "The underlying graph of a digraph is the simple undirected graph obtained from it
by forgetting the directions of the arcs and merging parallel edges." On the vertex set `V(D)`. -/
def underlying {V : Type} (D : Digraph V) : SimpleGraph D.verts :=
  SimpleGraph.fromRel (fun a b => (a.1, b.1) ∈ D.arcs)

end Paper.Defs
