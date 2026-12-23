import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Chain
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Digraphs, walks, paths, cycles and linkages (Section 3.1, `sec:prelim-digraphs`)

All digraphs of the paper are finite, loopless and without parallel arcs (Section 3.1). We model a
digraph as a finite set of vertices of an ambient type `V` together with a finite set of ordered
pairs of vertices (its arcs). A subgraph of `D` is a digraph whose vertices and arcs are vertices and
arcs of `D`. Walks, paths and cycles are lists of vertices.
-/

namespace Paper.Defs

/-- Section 3.1 (`sec:prelim-digraphs`): "Our digraphs are finite and have no loops and no parallel
arcs, but two arcs between the same two vertices in opposite directions are allowed. We write an arc
from `u` to `v` as `(u,v)` or `uv`, and we call `u` its tail and `v` its head."

Formalization: a digraph on the ambient vertex type `V` is a finite vertex set `verts` and a finite
set `arcs` of ordered pairs `(u, v)` (tail, head), with both ends in `verts` and `u ≠ v` (no loops).
Since the arcs form a set of ordered pairs, there are no parallel arcs, while `(u,v)` and `(v,u)`
may both be arcs. Different digraphs of the paper that live inside one digraph `D` share the
ambient type `V`. -/
structure Digraph (V : Type) where
  /-- The vertex set `V(D)`. -/
  verts : Finset V
  /-- The arc set `E(D)`; the arc `(u, v)` has tail `u` and head `v`. -/
  arcs : Finset (V × V)
  /-- Both ends of an arc are vertices. -/
  arcs_sub : ∀ e ∈ arcs, e.1 ∈ verts ∧ e.2 ∈ verts
  /-- No loops. -/
  loopless : ∀ e ∈ arcs, e.1 ≠ e.2

variable {V : Type}

namespace Digraph

/-- Section 3.1: "A subgraph of `D` is a digraph `F` with `V(F) ⊆ V(D)` and `E(F) ⊆ E(D)`." -/
def IsSubgraph (F D : Digraph V) : Prop := F.verts ⊆ D.verts ∧ F.arcs ⊆ D.arcs

variable [DecidableEq V]

/-- Section 3.1: "For `X ⊆ V(D)`, we denote by `D[X]` the subgraph of `D` induced by `X`."
Formalization: the vertex set is `V(D) ∩ X` (so `X` need not be a subset of `V(D)`; for
`X ⊆ V(D)` this is `X`), and the arcs are the arcs of `D` with both ends in `X`. -/
def induce (D : Digraph V) (X : Finset V) : Digraph V where
  verts := D.verts ∩ X
  arcs := D.arcs.filter (fun e => e.1 ∈ X ∧ e.2 ∈ X)
  arcs_sub := by
    intro e he
    simp only [Finset.mem_filter] at he
    exact ⟨Finset.mem_inter.2 ⟨(D.arcs_sub e he.1).1, he.2.1⟩,
      Finset.mem_inter.2 ⟨(D.arcs_sub e he.1).2, he.2.2⟩⟩
  loopless := fun e he => D.loopless e (Finset.mem_filter.1 he).1

/-- Section 3.1: "the digraph `D - X` arises from `D` by deleting `X` (together with the arcs
incident to its vertices)". -/
def deleteVerts (D : Digraph V) (X : Finset V) : Digraph V := D.induce (D.verts \ X)

/-- Section 3.1: "the digraph `D - e` arises from `D` by deleting `e`". -/
def deleteArc (D : Digraph V) (e : V × V) : Digraph V where
  verts := D.verts
  arcs := D.arcs.erase e
  arcs_sub := fun f hf => D.arcs_sub f (Finset.mem_of_mem_erase hf)
  loopless := fun f hf => D.loopless f (Finset.mem_of_mem_erase hf)

/-- Section 3.1: "The digraph `D^rev` arises from `D` by reversing all arcs". -/
def rev (D : Digraph V) : Digraph V where
  verts := D.verts
  arcs := D.arcs.image Prod.swap
  arcs_sub := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    exact ⟨(D.arcs_sub f hf).2, (D.arcs_sub f hf).1⟩
  loopless := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    exact fun h => D.loopless f hf h.symm

/-- Section 3.1: "For subgraphs `F₁` and `F₂` of a digraph, `F₁ ∩ F₂` denotes the subgraph with
vertex set `V(F₁) ∩ V(F₂)` and arc set `E(F₁) ∩ E(F₂)`." -/
def inter (F₁ F₂ : Digraph V) : Digraph V where
  verts := F₁.verts ∩ F₂.verts
  arcs := F₁.arcs ∩ F₂.arcs
  arcs_sub := fun e he => ⟨Finset.mem_inter.2 ⟨(F₁.arcs_sub e (Finset.mem_inter.1 he).1).1,
      (F₂.arcs_sub e (Finset.mem_inter.1 he).2).1⟩,
    Finset.mem_inter.2 ⟨(F₁.arcs_sub e (Finset.mem_inter.1 he).1).2,
      (F₂.arcs_sub e (Finset.mem_inter.1 he).2).2⟩⟩
  loopless := fun e he => F₁.loopless e (Finset.mem_inter.1 he).1

/-- The union of two digraphs: vertex set `V(F₁) ∪ V(F₂)` and arc set `E(F₁) ∪ E(F₂)` (Section 3.1,
"`D(𝓕)` ... with vertex set `⋃ V(F)` and arc set `⋃ E(F)`. Note that this union has no other arcs"). -/
def union (F₁ F₂ : Digraph V) : Digraph V where
  verts := F₁.verts ∪ F₂.verts
  arcs := F₁.arcs ∪ F₂.arcs
  arcs_sub := by
    intro e he
    rcases Finset.mem_union.1 he with h | h
    · exact ⟨Finset.mem_union_left _ (F₁.arcs_sub e h).1, Finset.mem_union_left _ (F₁.arcs_sub e h).2⟩
    · exact ⟨Finset.mem_union_right _ (F₂.arcs_sub e h).1,
        Finset.mem_union_right _ (F₂.arcs_sub e h).2⟩
  loopless := by
    intro e he
    rcases Finset.mem_union.1 he with h | h
    · exact F₁.loopless e h
    · exact F₂.loopless e h

/-- The digraph with no vertices and no arcs. -/
def empty : Digraph V := ⟨∅, ∅, by simp, by simp⟩

/-- Section 3.1: "For a family `𝓕` of subgraphs (for instance, paths) of a digraph, we denote by
`D(𝓕)` their union, with vertex set `V(𝓕) = ⋃_{F ∈ 𝓕} V(F)` and arc set `E(𝓕) = ⋃_{F ∈ 𝓕} E(F)`.
Note that this union has no other arcs." Formalization: the union of the digraphs `f i` over a
finite index set `s`. -/
def biUnion {ι : Type} (s : Finset ι) (f : ι → Digraph V) : Digraph V where
  verts := s.biUnion (fun i => (f i).verts)
  arcs := s.biUnion (fun i => (f i).arcs)
  arcs_sub := by
    intro e he
    obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.1 he
    exact ⟨Finset.mem_biUnion.2 ⟨i, hi, ((f i).arcs_sub e he).1⟩,
      Finset.mem_biUnion.2 ⟨i, hi, ((f i).arcs_sub e he).2⟩⟩
  loopless := by
    intro e he
    obtain ⟨i, _, he⟩ := Finset.mem_biUnion.1 he
    exact (f i).loopless e he

/-- Section 3.1: "The in-degree and the out-degree of a vertex are the numbers of arcs entering and
leaving it, respectively." -/
def inDeg (D : Digraph V) (v : V) : ℕ := (D.arcs.filter (fun e => e.2 = v)).card

/-- See `inDeg`. -/
def outDeg (D : Digraph V) (v : V) : ℕ := (D.arcs.filter (fun e => e.1 = v)).card

end Digraph

/-- Section 3.1: "Two subgraphs are disjoint if they have no common vertex, so disjointness always
means vertex-disjointness." -/
def VDisjoint [DecidableEq V] (F₁ F₂ : Digraph V) : Prop := Disjoint F₁.verts F₂.verts

/-! ### Walks, paths and cycles -/

/-- The arcs traversed by a list of vertices `v₀, …, vₙ`: the pairs `(v_{i-1}, v_i)`. -/
def listArcs (W : List V) : List (V × V) := W.zip W.tail

/-- Section 3.1: "A walk is a sequence `v₀, …, vₙ` of vertices, with `n ≥ 0`, such that there is an
arc `v_{i-1} v_i` for `1 ≤ i ≤ n`. ... `n` is its length."

Formalization: a non-empty list of vertices of `D` in which consecutive entries form arcs of `D`.
Its length `n` is `W.length - 1` (the number of arcs traversed). -/
def IsWalk (D : Digraph V) (W : List V) : Prop :=
  W ≠ [] ∧ (∀ v ∈ W, v ∈ D.verts) ∧ W.IsChain (fun u v => (u, v) ∈ D.arcs)

/-- Section 3.1: "A path is a walk with distinct vertices. In particular, paths are directed, and a
single vertex is a path, which we call trivial." -/
def IsPath (D : Digraph V) (Q : List V) : Prop := IsWalk D Q ∧ Q.Nodup

/-- Section 3.1: "For a walk `Q`, we denote by `st(Q)` and `en(Q)` its first and last vertices".
`StartsAt Q x` says that `st(Q) = x`. -/
def StartsAt (Q : List V) (x : V) : Prop := Q.head? = some x

/-- `EndsAt Q y` says that `en(Q) = y` (see `StartsAt`). -/
def EndsAt (Q : List V) (y : V) : Prop := Q.getLast? = some y

/-- Section 3.1: "A vertex `v` is reachable from a vertex `u` in a digraph if the digraph contains a
path from `u` to `v`". -/
def Reachable (D : Digraph V) (u v : V) : Prop := ∃ Q, IsPath D Q ∧ StartsAt Q u ∧ EndsAt Q v

variable [DecidableEq V]

/-- Section 3.1: "We also regard a path as the subgraph formed by its vertices and arcs."
The digraph formed by the vertices of a list and the pairs of consecutive entries. For a path (a
list without repetitions) the filter `e.1 ≠ e.2` removes nothing; it only makes the definition total. -/
def listGraph (W : List V) : Digraph V where
  verts := W.toFinset
  arcs := ((listArcs W).filter (fun e => e.1 ≠ e.2)).toFinset
  arcs_sub := by
    intro e he
    simp only [List.mem_toFinset, List.mem_filter, listArcs] at he
    exact ⟨List.mem_toFinset.2 (List.of_mem_zip he.1).1,
      List.mem_toFinset.2 (List.mem_of_mem_tail (List.of_mem_zip he.1).2)⟩
  loopless := by
    intro e he
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
    exact he.2

/-- Section 3.1: "A cycle is a subgraph with distinct vertices `v₁, …, vₙ`, where `n ≥ 2`, and the
arcs `v₁v₂, …, v_{n-1}vₙ, vₙv₁`. Its length is `n`, the number of its arcs."

Formalization: `IsCycle D C` says that the list `C = [v₁, …, vₙ]` has `n ≥ 2` distinct entries, is
a walk of `D`, and `(vₙ, v₁)` is an arc of `D`; the cycle (as a subgraph of `D`) is `cycleGraph C`. -/
def IsCycle (D : Digraph V) (C : List V) : Prop :=
  2 ≤ C.length ∧ IsPath D C ∧ ∃ a b, C.getLast? = some a ∧ C.head? = some b ∧ (a, b) ∈ D.arcs

/-- The subgraph formed by a cycle `C = [v₁, …, vₙ]`: its vertices and the arcs
`v₁v₂, …, v_{n-1}vₙ, vₙv₁` (see `IsCycle`). -/
def cycleGraph (C : List V) : Digraph V := listGraph (C ++ C.take 1)

/-- Section 3.1: "A digraph is acyclic if it contains no cycle." -/
def IsAcyclic (D : Digraph V) : Prop := ∀ C, ¬ IsCycle D C

/-- Section 3.1: "A digraph is strongly connected if it has at least one vertex and contains a path
from `u` to `v` for every ordered pair `(u,v)` of its vertices". -/
def IsStronglyConnected (D : Digraph V) : Prop :=
  D.verts.Nonempty ∧ ∀ u ∈ D.verts, ∀ v ∈ D.verts, Reachable D u v

/-- Section 3.1: "The other vertices of a path are its inner vertices": the vertices of `Q` other
than its first and last vertex. -/
def innerVerts (Q : List V) : Finset V := (Q.drop 1).dropLast.toFinset

/-- Section 3.1: "a path is internally disjoint from a subgraph if none of its inner vertices lies
in that subgraph." -/
def InternallyDisjoint (Q : List V) (F : Digraph V) : Prop := Disjoint (innerVerts Q) F.verts

/-! ### Linkages -/

/-- Section 3.1: "A linkage is a set of pairwise vertex-disjoint paths. The order of a linkage `𝓡`
is the number `|𝓡|` of its paths." Formalization: a finite set of paths of `D` (lists), any two
distinct of which have no common vertex; the order is `R.card`. -/
def IsLinkage (D : Digraph V) (R : Finset (List V)) : Prop :=
  (∀ Q ∈ R, IsPath D Q) ∧ (R : Set (List V)).Pairwise (fun Q Q' => Disjoint Q.toFinset Q'.toFinset)

/-- Section 3.1: "`st(𝓡) = {st(Q) | Q ∈ 𝓡}`". -/
def starts (R : Finset (List V)) : Finset V := R.biUnion (fun Q => Q.head?.toFinset)

/-- Section 3.1: "`en(𝓡) = {en(Q) | Q ∈ 𝓡}`". -/
def ends (R : Finset (List V)) : Finset V := R.biUnion (fun Q => Q.getLast?.toFinset)

/-- Section 3.1: "we denote by `V(𝓡)` ... the union of the vertex sets ... of its paths". -/
def linkVerts (R : Finset (List V)) : Finset V := R.biUnion List.toFinset

/-- Section 3.1: the digraph `D(𝓡)`, the union of the paths of a linkage (or of any finite family of
lists regarded as paths). -/
def linkGraph (R : Finset (List V)) : Digraph V := Digraph.biUnion R listGraph

/-- Section 3.1: "For vertex sets `X, Y`, an `X`-`Y`-path is a path that starts in `X` and ends in
`Y`". Here only the condition on the ends; being a path of a digraph is stated separately. -/
def IsXYPath (X Y : Finset V) (Q : List V) : Prop :=
  (∃ x ∈ X, StartsAt Q x) ∧ ∃ y ∈ Y, EndsAt Q y

/-- Section 3.1: "an `X`-`Y`-linkage is a linkage of `X`-`Y`-paths." -/
def IsXYLinkage (D : Digraph V) (X Y : Finset V) (R : Finset (List V)) : Prop :=
  IsLinkage D R ∧ ∀ Q ∈ R, IsXYPath X Y Q

/-- Section 3.1: "an `X`-`Y`-separator in this digraph is a vertex set whose deletion leaves no
`X`-`Y`-path." Formalization: `S` is a finite set of vertices (of the ambient type) such that
`D - S` has no path starting in `X` and ending in `Y`. Neither `S` nor `X, Y` is required to lie in
`V(D)` (the paper's "vertex sets of a digraph"); statements that need these inclusions (for instance the
claim that a separator contains `X ∩ Y`, or Menger's Theorem with separators inside `V(F)`) state them. -/
def IsSeparator (D : Digraph V) (X Y S : Finset V) : Prop :=
  ∀ Q, IsPath (D.deleteVerts S) Q → ¬ IsXYPath X Y Q

/-! ### Subpaths, prefixes, concatenation, reversal (Section 3.1) -/

/-- Section 3.1: "For vertices `u, v` of a path `Q`, we say that `u` precedes `v` on `Q` if `u ≠ v`
and `u` comes before `v`." Formalization: `u ≠ v` and `u` occurs at a smaller index of the list
than `v`. -/
def Precedes (Q : List V) (u v : V) : Prop :=
  u ≠ v ∧ ∃ i j : ℕ, i < j ∧ Q[i]? = some u ∧ Q[j]? = some v

/-- Section 3.1: "If `u = v` or `u` precedes `v`, then `Q[u,v]` denotes the subpath of `Q` from `u`
to `v`." Formalization: the contiguous sublist of `Q` from the (first) occurrence of `u` to the
(first) occurrence of `v`; for a path (no repeated vertex) with `u = v` or `u` preceding `v` this is
the subpath `Q[u,v]`. Outside that case the value is not used. -/
def subpath (Q : List V) (u v : V) : List V :=
  (Q.drop (Q.idxOf u)).take (Q.idxOf v + 1 - Q.idxOf u)

/-- Section 3.1: "A prefix of a path `Q` is the vertex set of a subpath `Q[st(Q), v]` with
`v ∈ V(Q)`, or the empty set." Formalization: the vertex set of an initial segment `Q.take i`
(`i = 0` gives the empty set). -/
def IsPrefixSet (Q : List V) (X : Finset V) : Prop := ∃ i ≤ Q.length, X = (Q.take i).toFinset

/-- Section 3.1: "A suffix of `Q` is the vertex set of a subpath `Q[v, en(Q)]` with `v ∈ V(Q)`, or
the empty set." Formalization: the vertex set of a final segment `Q.drop i` (`i = |Q|` gives the
empty set). -/
def IsSuffixSet (Q : List V) (X : Finset V) : Prop := ∃ i ≤ Q.length, X = (Q.drop i).toFinset

/-- Section 3.1: "We say that `t` is non-decreasing along `Q` if `t(x) ≤ t(y)` whenever `x` precedes
`y` on `Q`". The values lie in a linearly ordered type `α` (such as `ℤ`, or `WithTop ℝ` for
`ℝ ∪ {∞}`). -/
def NondecAlong {α : Type} [LinearOrder α] (t : V → α) (Q : List V) : Prop :=
  ∀ x y, Precedes Q x y → t x ≤ t y

/-- Section 3.1: "... and non-increasing along `Q` if `t(x) ≥ t(y)` whenever `x` precedes `y` on
`Q`." -/
def NonincAlong {α : Type} [LinearOrder α] (t : V → α) (Q : List V) : Prop :=
  ∀ x y, Precedes Q x y → t y ≤ t x

/-- Section 3.1: "For walks `Q₁, Q₂` with `en(Q₁) = st(Q₂)`, we denote by `Q₁ · Q₂` the walk that
traverses `Q₁` and then `Q₂`, with the common vertex taken once." Formalization: `Q₁ ++ Q₂.tail`
(meaningful when the last entry of `Q₁` is the first entry of `Q₂`). -/
def concat (Q₁ Q₂ : List V) : List V := Q₁ ++ Q₂.tail

/-- Section 3.1: "For a walk `Q` of `D`, we denote by `Q^rev` the walk of `D^rev` that traverses the
vertices of `Q` in the reverse order." -/
def walkRev (Q : List V) : List V := Q.reverse

/-- Section 3.1: "If `𝓡` is an `X`-`Y`-linkage of `D`, then `𝓡^rev = {Q^rev | Q ∈ 𝓡}`". -/
def linkRev (R : Finset (List V)) : Finset (List V) := R.image List.reverse

/-- Section 3.1: "its strong components are its maximal strongly connected induced subgraphs."
`IsStrongComponent D X` says that `D[X]` is a strong component of `D` (with `X ⊆ V(D)`). -/
def IsStrongComponent (D : Digraph V) (X : Finset V) : Prop :=
  X ⊆ D.verts ∧ IsStronglyConnected (D.induce X) ∧
    ∀ Y, X ⊂ Y → Y ⊆ D.verts → ¬ IsStronglyConnected (D.induce Y)

/-- Section 3.1: "A subdivision of a digraph `F` arises from `F` by replacing every arc `uv` by a path
from `u` to `v`, where these paths have pairwise disjoint sets of inner vertices and no inner vertex
in `V(F)`. A subdivision of `F` in a digraph is a subgraph of that digraph that is isomorphic to a
subdivision of `F`."

Formalization: `F` (on a type `W`) has a subdivision in `D` if there are an injective map `φ` from
`V(F)` to `V(D)` (the images of the vertices of `F`) and, for each arc `uv` of `F`, a path `P uv` of
`D` from `φ u` to `φ v`, such that the sets of inner vertices of these paths are pairwise disjoint and
contain no vertex `φ x`. The union of `φ(V(F))` and of these paths is then the subgraph isomorphic
to a subdivision of `F`. -/
def HasSubdivision {W : Type} [DecidableEq W] (F : Digraph W) (D : Digraph V) : Prop :=
  ∃ (φ : W → V) (P : W × W → List V),
    Set.InjOn φ F.verts ∧ (∀ x ∈ F.verts, φ x ∈ D.verts) ∧
    (∀ e ∈ F.arcs, IsPath D (P e) ∧ StartsAt (P e) (φ e.1) ∧ EndsAt (P e) (φ e.2)) ∧
    (∀ e ∈ F.arcs, ∀ f ∈ F.arcs, e ≠ f → Disjoint (innerVerts (P e)) (innerVerts (P f))) ∧
    (∀ e ∈ F.arcs, ∀ x ∈ F.verts, φ x ∉ innerVerts (P e))

end Paper.Defs
