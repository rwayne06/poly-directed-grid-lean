import Paper.Defs.Geo
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Fin.VecNotation

/-!
# Statements of Section 9 (`sec:geo`, Co-geodesic linkages, lines 5907-6199)

Standing conventions of the section (line 5919): "`G` denotes an arbitrary digraph ... and `S` and `T`
(and `S_κ` and `T_κ` in `sec:system`) denote sets of vertices of `G`. We call a function
`ω : V(G) → (0,∞)` a vertex length, and the letter `ω` always denotes a vertex length." Every
statement below therefore assumes `IsVertexLength G ω` and `S, T ⊆ V(G)` where `ω`, `S`, `T` occur
(in `sec_geo.gdl_applies_cogeodesic`, through `AreCoGeodesic`).
From line 5948 on, `φ = d_ω(S,·)` is `distFrom G ω S` and `ψ = d_ω(·,T)` is `fun v => distTo G ω v T`;
`Φ = φ + ψ` is `distSum G ω S T`. Distances lie in `WithTop ℝ` (the paper's `ℝ ∪ {∞}`).
-/

namespace Paper.Statements

open Paper.Defs

/-! ### `sec:geo-tight`: distances and tight arcs -/

/-- `def:geo`, line 5927: "If `Q` is a path, then this sum equals `∑_{v ∈ V(Q)} ω(v)`."

Formalization: for a path `Q` of `G` (a list without repetition), `omegaLength ω Q` equals the sum of
`ω` over the vertex set `Q.toFinset`. The standing hypothesis that `ω` is a vertex length is included
(it is not needed). -/
def def_geo.path_sum : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (Q : List V),
    IsVertexLength G ω → IsPath G Q → omegaLength ω Q = ∑ v ∈ Q.toFinset, ω v

/-- `def:geo`, line 5932: "`d_ω(v,T)` is the minimum of `ω(Q) - ω(v) = ∑_{u ∈ V(Q) ∖ {v}} ω(u)` over all
paths `Q` of `G` from `v` to a vertex of `T`".

Formalization of the identity asserted inside this definition: for a path `Q` of `G` from `v` to a
vertex of `T`, the real number `ω(Q) - ω(v)` equals the sum of `ω` over `V(Q) ∖ {v}`
(`Q.toFinset.erase v`). The standing hypotheses (`ω` a vertex length, `T ⊆ V(G)`) are included; they
are not needed. -/
def def_geo.dist_to_sum : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (T : Finset V) (Q : List V) (v : V),
    IsVertexLength G ω → T ⊆ G.verts → IsPath G Q → StartsAt Q v → (∃ t ∈ T, EndsAt Q t) →
    omegaLength ω Q - ω v = ∑ u ∈ Q.toFinset.erase v, ω u

/-- `def:geo`, line 5936: "Otherwise, the minimum exists, since `G` is finite and hence has finitely
many paths."

Formalization of the justification "`G` is finite and hence has finitely many paths": the set of the
paths of `G` is finite. (The same fact is the well-definedness obligation of the finite set
`Paper.Defs.pathsOf G` of all paths, over which the distances are minima; the existence of the minima
is `def_geo.min_exists`.) -/
def def_geo.paths_finite : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V), {Q : List V | IsPath G Q}.Finite

/-- `def:geo`, lines 5935-5936: "In each case, the value is `∞` if there is no such path. Otherwise,
the minimum exists, since `G` is finite and hence has finitely many paths."

Formalization: for each of the three distances `d_ω(S,v)`, `d_ω(v,T)`, `d_ω(S,T)`: if there is no
admissible path, the distance is `⊤`; if there is one, some admissible path attains the distance
(its `ω`-length, resp. `ω(Q) - ω(v)`, equals the distance). The standing hypotheses
(`ω` a vertex length, `S, T ⊆ V(G)`, `v ∈ V(G)`: "For `S,T ⊆ V(G)` and `v ∈ V(G)`", line 5929) are
included. -/
def def_geo.min_exists : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V) (v : V),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts → v ∈ G.verts →
    ((¬ ∃ Q, IsPath G Q ∧ (∃ s ∈ S, StartsAt Q s) ∧ EndsAt Q v) → distFrom G ω S v = ⊤) ∧
    ((∃ Q, IsPath G Q ∧ (∃ s ∈ S, StartsAt Q s) ∧ EndsAt Q v) →
      ∃ Q, IsPath G Q ∧ (∃ s ∈ S, StartsAt Q s) ∧ EndsAt Q v ∧
        ((omegaLength ω Q : ℝ) : WithTop ℝ) = distFrom G ω S v) ∧
    ((¬ ∃ Q, IsPath G Q ∧ StartsAt Q v ∧ ∃ t ∈ T, EndsAt Q t) → distTo G ω v T = ⊤) ∧
    ((∃ Q, IsPath G Q ∧ StartsAt Q v ∧ ∃ t ∈ T, EndsAt Q t) →
      ∃ Q, IsPath G Q ∧ StartsAt Q v ∧ (∃ t ∈ T, EndsAt Q t) ∧
        ((omegaLength ω Q - ω v : ℝ) : WithTop ℝ) = distTo G ω v T) ∧
    ((¬ ∃ Q, IsPath G Q ∧ IsXYPath S T Q) → distST G ω S T = ⊤) ∧
    ((∃ Q, IsPath G Q ∧ IsXYPath S T Q) →
      ∃ Q, IsPath G Q ∧ IsXYPath S T Q ∧ ((omegaLength ω Q : ℝ) : WithTop ℝ) = distST G ω S T)

/-- `def:geo`, line 5940: "For every `s ∈ S`, we have `d_ω(S,s) = ω(s)`, since the trivial path `s`
has `ω`-length `ω(s)` and every path ending at `s` contains `s`."

Formalization: with the standing hypotheses (`ω` a vertex length, `S ⊆ V(G)`). The justification
tacitly uses `ω ≥ 0` on the other vertices of a path ending at `s`, which the vertex length
provides. -/
def def_geo.dist_at_source : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S : Finset V),
    IsVertexLength G ω → S ⊆ G.verts → ∀ s ∈ S, distFrom G ω S s = ((ω s : ℝ) : WithTop ℝ)

/-- Section `sec:geo-tight`, lines 5943-5944: "By `obs:walk-path`, every walk `W` from a vertex `x` to
a vertex `y` contains a path from `x` to `y` whose vertices are vertices of `W`. Since `ω > 0`, the
`ω`-length of this path is at most `ω(W)`."

Formalization: for a walk `W` of `G` from `x` to `y`, there is a path `P` of `G` from `x` to `y` all
of whose vertices are entries of `W`, with `ω(P) ≤ ω(W)` (real numbers). -/
def sec_geo_tight.walk_path_le : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (W : List V) (x y : V),
    IsVertexLength G ω → IsWalk G W → StartsAt W x → EndsAt W y →
    ∃ P, IsPath G P ∧ StartsAt P x ∧ EndsAt P y ∧ (∀ u ∈ P, u ∈ W) ∧
      omegaLength ω P ≤ omegaLength ω W

/-- Section `sec:geo-tight`, lines 5945-5946: "Hence, walks may replace paths in upper bounds on
distances. Namely, we have `d_ω(S,y) ≤ ω(W)` if `x ∈ S`, `d_ω(x,T) ≤ ω(W) - ω(x)` if `y ∈ T`, and
`d_ω(S,T) ≤ ω(W)` if both hold."

Formalization: `W` is a walk of `G` from `x` to `y`; the bounds are inequalities in `WithTop ℝ`
between a distance and a real number. Standing hypotheses included. -/
def sec_geo_tight.walk_bound : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V) (W : List V) (x y : V),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts → IsWalk G W → StartsAt W x → EndsAt W y →
    (x ∈ S → distFrom G ω S y ≤ ((omegaLength ω W : ℝ) : WithTop ℝ)) ∧
    (y ∈ T → distTo G ω x T ≤ ((omegaLength ω W - ω x : ℝ) : WithTop ℝ)) ∧
    (x ∈ S → y ∈ T → distST G ω S T ≤ ((omegaLength ω W : ℝ) : WithTop ℝ))

/-- `eq:geo-triangle`, lines 5948-5957: "Let `(u,v)` be an arc of `G`. By appending `(u,v)` to a
shortest path from `S` to `u`, we obtain a walk from `S` to `v`, and by prepending `(u,v)` to a
shortest path from `v` to `T`, we obtain a walk from `u` to `T`. Since walks may replace paths in
upper bounds on distances, we have `φ(v) ≤ φ(u) + ω(v)` and `ψ(u) ≤ ω(v) + ψ(v)`. If a right-hand
side is infinite, then the corresponding inequality holds trivially."

Formalization: `S, T` arbitrary subsets of `V(G)` ("From now on, `S` and `T` denote arbitrary subsets
of `V(G)`"), `φ = distFrom G ω S`, `ψ = distTo G ω · T`; inequalities in `WithTop ℝ`. -/
def eq_geo_triangle : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts → ∀ u v, (u, v) ∈ G.arcs →
    distFrom G ω S v ≤ distFrom G ω S u + ((ω v : ℝ) : WithTop ℝ) ∧
    distTo G ω u T ≤ ((ω v : ℝ) : WithTop ℝ) + distTo G ω v T

/-- `lem:shortest` (i) (`item:shortest-tight`), lines 5967-5972: "Let `U` be a union of shortest
`S`-`T`-paths. Then ... every arc of `U` is `φ`-tight and `ψ`-tight".

Formalization: `U = D(𝒬) = linkGraph 𝒬` for a finite family `𝒬` of shortest `S`-`T`-paths of `G`
(every family of paths of `G` is finite; the empty family is allowed). Standing hypotheses
included. -/
def lem_shortest.i : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V) (𝒬 : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts → (∀ Q ∈ 𝒬, IsShortestST G ω S T Q) →
    ∀ e ∈ (linkGraph 𝒬).arcs, IsPhiTight G ω S e ∧ IsPsiTight G ω T e

/-- `lem:shortest` (ii) (`item:shortest-union`), lines 5967-5973: "Let `U` be a union of shortest
`S`-`T`-paths. Then ... every `S`-`T`-path in `U` is shortest."

Formalization: `U = linkGraph 𝒬` as in `lem_shortest.i`; "an `S`-`T`-path in `U`" is a path of the
digraph `U` that starts in `S` and ends in `T`; "shortest" is `IsShortestST` in `G` (distances in
`G`, as in `def:geo`). -/
def lem_shortest.ii : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V) (𝒬 : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts → (∀ Q ∈ 𝒬, IsShortestST G ω S T Q) →
    ∀ R, IsPath (linkGraph 𝒬) R → IsXYPath S T R → IsShortestST G ω S T R

/-- Proof of `lem:shortest`, lines 5977-5978: "Let `Q` be a shortest `S`-`T`-path, and let
`x ∈ V(Q)`. Note that `φ(x)` and `ψ(x)` are finite, since `Q[st(Q),x]` is a path from `S` to `x` and
`Q[x,en(Q)]` is a path from `x` to `T`." -/
def lem_shortest.finite : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V) (Q : List V) (x : V),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts → IsShortestST G ω S T Q → x ∈ Q →
    distFrom G ω S x ≠ ⊤ ∧ distTo G ω x T ≠ ⊤

/-- Proof of `lem:shortest`, lines 5979-5985: "By concatenating a shortest path from `S` to `x` and a
shortest path from `x` to `T`, we obtain an `S`-`T`-walk of `ω`-length `φ(x) + ψ(x)`. Since walks may
replace paths in upper bounds on distances, this walk and the two subpaths of `Q` that meet at `x`
show that `d_ω(S,T) ≤ φ(x) + ψ(x) ≤ ω(Q[st(Q),x]) + ω(Q[x,en(Q)]) - ω(x) = d_ω(S,T)`."

Formalization: `Q` a shortest `S`-`T`-path with `st(Q) = a`, `en(Q) = b`, and `x ∈ V(Q)`; the
subpaths are `subpath Q a x` and `subpath Q x b`; the three relations of the display are stated
separately, in `WithTop ℝ`. -/
def lem_shortest.chain : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V) (Q : List V) (a b x : V),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts → IsShortestST G ω S T Q →
    StartsAt Q a → EndsAt Q b → x ∈ Q →
    distST G ω S T ≤ distFrom G ω S x + distTo G ω x T ∧
    distFrom G ω S x + distTo G ω x T ≤
      ((omegaLength ω (subpath Q a x) + omegaLength ω (subpath Q x b) - ω x : ℝ) : WithTop ℝ) ∧
    ((omegaLength ω (subpath Q a x) + omegaLength ω (subpath Q x b) - ω x : ℝ) : WithTop ℝ) =
      distST G ω S T

/-- Proof of `lem:shortest`, lines 5986-5992: "Thus, equality holds throughout, and hence both bounds
obtained from the subpaths of `Q` are equalities, that is, `φ(x) = ω(Q[st(Q),x])` and
`ψ(x) = ω(Q[x,en(Q)]) - ω(x)`. These equalities hold at every vertex of `Q`, since `x` was
arbitrary." -/
def lem_shortest.prefix_suffix_eq : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V) (Q : List V) (a b : V),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts → IsShortestST G ω S T Q →
    StartsAt Q a → EndsAt Q b → ∀ x ∈ Q,
    distFrom G ω S x = ((omegaLength ω (subpath Q a x) : ℝ) : WithTop ℝ) ∧
    distTo G ω x T = ((omegaLength ω (subpath Q x b) - ω x : ℝ) : WithTop ℝ)

/-- Proof of `lem:shortest`, lines 5993-5994: "By taking their differences at the two ends of each arc
of `Q`, we see that every arc of `Q` is `φ`-tight and `ψ`-tight."

Formalization: every consecutive pair of the shortest `S`-`T`-path `Q` is `φ`-tight and `ψ`-tight.
(The rest of the sentence, "Since every arc of `U` lies on a shortest `S`-`T`-path, this proves (i)",
is the deduction of `lem_shortest.i` from this step.) -/
def lem_shortest.arcs_tight : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V) (Q : List V),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts → IsShortestST G ω S T Q →
    ∀ e ∈ listArcs Q, IsPhiTight G ω S e ∧ IsPsiTight G ω T e

/-- Proof of `lem:shortest`, lines 5996-5997: "Now let `R ⊆ U` be an `S`-`T`-path ending at `t`. Since
`R` starts in `S`, we have `φ(st(R)) = ω(st(R))`, and by telescoping along `R` the `φ`-tightness
equalities of (i), we obtain `ω(R) = φ(t)`."

Formalization: `U = linkGraph 𝒬` for a family `𝒬` of shortest `S`-`T`-paths; `R` is a path of `U`
that starts in `S`, ends in `T` and ends at `t`. -/
def lem_shortest.telescope : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V) (𝒬 : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts → (∀ Q ∈ 𝒬, IsShortestST G ω S T Q) →
    ∀ (R : List V) (t : V), IsPath (linkGraph 𝒬) R → IsXYPath S T R → EndsAt R t →
      ((omegaLength ω R : ℝ) : WithTop ℝ) = distFrom G ω S t

/-- Proof of `lem:shortest`, lines 5998-5999: "Moreover, `t` is a vertex of `U`, so it lies on a
shortest `S`-`T`-path `P`. Since `P[st(P),t]` is a path from `S` to `t`, we have
`φ(t) ≤ ω(P[st(P),t]) ≤ ω(P) = d_ω(S,T)`."

Formalization: for every vertex `t` of `U = linkGraph 𝒬`, `φ(t) ≤ d_ω(S,T)` (the intermediate terms
of the chain are part of the proof). -/
def lem_shortest.upper : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V) (𝒬 : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts → (∀ Q ∈ 𝒬, IsShortestST G ω S T Q) →
    ∀ t ∈ (linkGraph 𝒬).verts, distFrom G ω S t ≤ distST G ω S T

/-- Proof of `lem:shortest`, lines 6000-6001: "The reverse inequality `φ(t) ≥ d_ω(S,T)` holds since
`t ∈ T`. Hence, `ω(R) = d_ω(S,T)`, so every `S`-`T`-path in `U` is shortest, which proves (ii)."

Formalization: the first sentence, for every `t ∈ T`. (The second sentence combines this step with
`lem_shortest.telescope` and `lem_shortest.upper` into `lem_shortest.ii`.) -/
def lem_shortest.lower : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    ∀ t ∈ T, distST G ω S T ≤ distFrom G ω S t

/-- Section `sec:geo-tight`, line 6004: "We remark that the last display of the proof above shows that
the two subpaths of `Q` that meet at `x` are shortest in the sense of `def:geo`."

Formalization: for a shortest `S`-`T`-path `Q` with `st(Q) = a`, `en(Q) = b` and `x ∈ V(Q)`, the
subpath `Q[st(Q),x]` is a shortest path from `S` to `x` and `Q[x,en(Q)]` is a shortest path from `x`
to `T` (`IsShortestFrom`, `IsShortestTo`). -/
def sec_geo_tight.subpaths_shortest : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V) (Q : List V) (a b : V),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts → IsShortestST G ω S T Q →
    StartsAt Q a → EndsAt Q b → ∀ x ∈ Q,
    IsShortestFrom G ω S x (subpath Q a x) ∧ IsShortestTo G ω x T (subpath Q x b)

/-! ### `sec:system`: a common geodesic system -/

/-- `lem:geosystem`, lines 6018-6022: "Let `G` be a digraph, let `𝒦` be a finite set of `q ≥ 1`
commodities, and let `g ≥ 1` be an integer. For every `κ ∈ 𝒦`, let `S_κ, T_κ ⊆ V(G)`. If `G` has an
`S_κ`-`T_κ`-linkage of order `g` for every `κ ∈ 𝒦`, then there is a vertex length
`ω : V(G) → (0,∞)` such that every commodity `κ ∈ 𝒦` has a linkage of order at least `⌈g/q⌉`
consisting of shortest `S_κ`-`T_κ`-paths for `ω` (see `def:geo`)."

Formalization: the commodities form a finite type `K` with `q = |K| ≥ 1`; `⌈g/q⌉` is the ceiling of
the real number `g/q` (`Nat.ceil`, `q ≥ 1` so there is no division by zero); "a linkage of order at
least `⌈g/q⌉` consisting of shortest `S_κ`-`T_κ`-paths" is a linkage `𝓡` of `G` with
`⌈g/q⌉ ≤ |𝓡|` all of whose paths are shortest `S_κ`-`T_κ`-paths of `G` for `ω` (distances in `G`).
The terminal sets of distinct commodities may coincide or overlap. -/
def lem_geosystem : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (K : Type) [Fintype K] (g : ℕ)
    (S T : K → Finset V),
    1 ≤ Fintype.card K → 1 ≤ g → (∀ κ, S κ ⊆ G.verts ∧ T κ ⊆ G.verts) →
    (∀ κ, ∃ 𝓡, IsXYLinkage G (S κ) (T κ) 𝓡 ∧ 𝓡.card = g) →
    ∃ ω : V → ℝ, IsVertexLength G ω ∧
      ∀ κ, ∃ 𝓡, IsLinkage G 𝓡 ∧ ⌈(g : ℝ) / (Fintype.card K : ℝ)⌉₊ ≤ 𝓡.card ∧
        ∀ Q ∈ 𝓡, IsShortestST G ω (S κ) (T κ) Q

/-- Proof of `lem:geosystem`, lines 6042-6044: "The program is feasible. Indeed, we may give weight
`1/g` to each path of the given linkage of each commodity and weight `0` to all other paths. Then the
weights of each commodity sum to `1`, and every vertex lies on at most one path of positive weight for
each commodity, so its total load is at most `q/g = β`."

Formalization: in the setting of `lem_geosystem`, the linear program (`geoLPFeasible`) with
`β = q/g` (line 6025, "let `β = q/g`") has a feasible solution. -/
def lem_geosystem.feasible : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (K : Type) [Fintype K] (g : ℕ)
    (S T : K → Finset V),
    1 ≤ Fintype.card K → 1 ≤ g → (∀ κ, S κ ⊆ G.verts ∧ T κ ⊆ G.verts) →
    (∀ κ, ∃ 𝓡, IsXYLinkage G (S κ) (T κ) 𝓡 ∧ 𝓡.card = g) →
    ∃ f : K → List V → ℝ, geoLPFeasible G S T ((Fintype.card K : ℝ) / g) f

/-- Proof of `lem:geosystem`, line 6045: "Since the feasible set is a closed subset of a finite product
of simplices, it is a compact polytope, and so the program has an optimal solution `f`."

Formalization: in the setting of `lem_geosystem`, if the program with `β = q/g` is feasible, then it
has an optimal solution (`geoLPOptimal`). Only the values `f κ R` with `R ∈ 𝒬_κ` enter the program,
so the compactness argument takes place in the finite-dimensional space of these values. -/
def lem_geosystem.optimal_exists : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (K : Type) [Fintype K] (g : ℕ)
    (S T : K → Finset V),
    1 ≤ Fintype.card K → 1 ≤ g → (∀ κ, S κ ⊆ G.verts ∧ T κ ⊆ G.verts) →
    (∀ κ, ∃ 𝓡, IsXYLinkage G (S κ) (T κ) 𝓡 ∧ 𝓡.card = g) →
    (∃ f, geoLPFeasible G S T ((Fintype.card K : ℝ) / g) f) →
    ∃ f, geoLPOptimal G S T ((Fintype.card K : ℝ) / g) f

/-- Proof of `lem:geosystem`, lines 6047-6054: "The dual of this program maximizes
`∑_κ π_κ - β ∑_v λ_v` over all `π_κ ∈ ℝ` and `λ_v ≥ 0` such that
`π_κ ≤ ∑_{v ∈ V(R)} (1 + λ_v)` (`κ ∈ 𝒦`, `R ∈ 𝒬_κ`) (`eq:sys-dual`). By `prop:lp`, the dual program
also has an optimal solution `(π, λ)`. ... By the last assertion of `prop:lp` (complementary
slackness), (`eq:sys-dual`) holds with equality whenever `f_{κ,R} > 0`."

Formalization: the three sentences together (the identification of the dual, the existence of a dual
optimum, and complementary slackness): in the setting of `lem_geosystem`, for an optimal solution `f`
of the program with `β = q/g`, there are `π : K → ℝ` and `lam : V → ℝ` (the paper's `λ`) that are
optimal for the dual program (`geoDualOptimal`, whose constraints are `eq:sys-dual` and `λ ≥ 0`, and
whose objective is `∑_κ π_κ - β ∑_v λ_v`), and such that `π_κ = ∑_{v ∈ V(R)} (1 + λ_v)` for every `κ`
and every `R ∈ 𝒬_κ` with `f_{κ,R} > 0`. The equality of the optimal values, which `prop:lp` also
provides, is not stated here, as the paper does not state or use it at this point. The proof writes
the program in the form of `prop:lp` (one variable per pair `(κ,R)` with `R ∈ 𝒬_κ`) and checks that
the dual of `prop:lp` is the program displayed in the paper. -/
def lem_geosystem.dual : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (K : Type) [Fintype K] (g : ℕ)
    (S T : K → Finset V) (f : K → List V → ℝ),
    1 ≤ Fintype.card K → 1 ≤ g → (∀ κ, S κ ⊆ G.verts ∧ T κ ⊆ G.verts) →
    (∀ κ, ∃ 𝓡, IsXYLinkage G (S κ) (T κ) 𝓡 ∧ 𝓡.card = g) →
    geoLPOptimal G S T ((Fintype.card K : ℝ) / g) f →
    ∃ (π : K → ℝ) (lam : V → ℝ), geoDualOptimal G S T ((Fintype.card K : ℝ) / g) π lam ∧
      ∀ κ, ∀ R ∈ stPaths G (S κ) (T κ), 0 < f κ R → π κ = ∑ v ∈ R.toFinset, (1 + lam v)

/-- Proof of `lem:geosystem`, lines 6053-6056: "Let `ω(v) = 1 + λ_v` for every vertex `v`, so that
`ω > 0`. ... Since the right-hand side of this inequality is the `ω`-length of `R`, we deduce that
`π_κ` is at most the `ω`-length of every path in `𝒬_κ`, with equality for the paths of positive weight
for `κ`. Hence, every path of positive weight for a commodity `κ` is a shortest `S_κ`-`T_κ`-path for
`ω`, which is the same vertex length for all commodities."

Formalization: in the setting of `lem_geosystem`, for path weights `f` and a dual feasible `(π, λ)`
satisfying complementary slackness, `ω = 1 + λ` is a vertex length of `G` and every `R ∈ 𝒬_κ` with
`f_{κ,R} > 0` is a shortest `S_κ`-`T_κ`-path for `ω`. -/
def lem_geosystem.positive_shortest : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (K : Type) [Fintype K] (g : ℕ)
    (S T : K → Finset V) (f : K → List V → ℝ) (π : K → ℝ) (lam : V → ℝ),
    1 ≤ Fintype.card K → 1 ≤ g → (∀ κ, S κ ⊆ G.verts ∧ T κ ⊆ G.verts) →
    (∀ κ, ∃ 𝓡, IsXYLinkage G (S κ) (T κ) 𝓡 ∧ 𝓡.card = g) →
    geoDualFeasible G S T π lam →
    (∀ κ, ∀ R ∈ stPaths G (S κ) (T κ), 0 < f κ R → π κ = ∑ v ∈ R.toFinset, (1 + lam v)) →
    IsVertexLength G (fun v => 1 + lam v) ∧
      ∀ κ, ∀ R ∈ stPaths G (S κ) (T κ), 0 < f κ R →
        IsShortestST G (fun v => 1 + lam v) (S κ) (T κ) R

/-- Proof of `lem:geosystem`, lines 6058-6066: "We now fix a commodity `κ` and let `G_κ` be the union of
its paths of positive weight. Let `Z ⊆ V(G_κ)` be a separator between `S_κ ∩ V(G_κ)` and
`T_κ ∩ V(G_κ)` in `G_κ`. Then `Z` meets each path of positive weight for `κ`, and so we have
`1 = ∑_{R ∈ 𝒬_κ} f_{κ,R} ≤ ∑_{z ∈ Z} ∑_{R ∈ 𝒬_κ, z ∈ V(R)} f_{κ,R} ≤ ∑_{z ∈ Z} load_f(z) ≤ β|Z|`."

Formalization: in the setting of `lem_geosystem`, for a feasible solution `f` of the program with
`β = q/g`, every `(S_κ ∩ V(G_κ))`-`(T_κ ∩ V(G_κ))`-separator `Z ⊆ V(G_κ)` of
`G_κ = geoPositiveUnion G S T f κ` satisfies `1 ≤ β|Z|` (the conclusion of the display). -/
def lem_geosystem.separator_bound : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (K : Type) [Fintype K] (g : ℕ)
    (S T : K → Finset V) (f : K → List V → ℝ),
    1 ≤ Fintype.card K → 1 ≤ g → (∀ κ, S κ ⊆ G.verts ∧ T κ ⊆ G.verts) →
    (∀ κ, ∃ 𝓡, IsXYLinkage G (S κ) (T κ) 𝓡 ∧ 𝓡.card = g) →
    geoLPFeasible G S T ((Fintype.card K : ℝ) / g) f →
    ∀ (κ : K) (Z : Finset V), Z ⊆ (geoPositiveUnion G S T f κ).verts →
      IsSeparator (geoPositiveUnion G S T f κ) (S κ ∩ (geoPositiveUnion G S T f κ).verts)
        (T κ ∩ (geoPositiveUnion G S T f κ).verts) Z →
      (1 : ℝ) ≤ (Fintype.card K : ℝ) / g * Z.card

/-- Proof of `lem:geosystem`, line 6067: "As `Z` was an arbitrary such separator and `|Z|` is an
integer, we conclude by `prop:menger` that `G_κ` has an `S_κ`-`T_κ`-linkage of order at least
`⌈1/β⌉ = ⌈g/q⌉`."

Formalization: in the setting of `lem_geosystem`, for a feasible solution `f` with `β = q/g` and
every commodity `κ`, the digraph `G_κ = geoPositiveUnion G S T f κ` has an `S_κ`-`T_κ`-linkage `𝓛`
with `⌈g/q⌉ ≤ |𝓛|`. (`prop:menger` is applied in `G_κ` to `S_κ ∩ V(G_κ)` and `T_κ ∩ V(G_κ)`; a
separator of `G_κ` not contained in `V(G_κ)` can be intersected with `V(G_κ)`.) -/
def lem_geosystem.menger : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (K : Type) [Fintype K] (g : ℕ)
    (S T : K → Finset V) (f : K → List V → ℝ),
    1 ≤ Fintype.card K → 1 ≤ g → (∀ κ, S κ ⊆ G.verts ∧ T κ ⊆ G.verts) →
    (∀ κ, ∃ 𝓡, IsXYLinkage G (S κ) (T κ) 𝓡 ∧ 𝓡.card = g) →
    geoLPFeasible G S T ((Fintype.card K : ℝ) / g) f →
    ∀ κ : K, ∃ 𝓛, IsXYLinkage (geoPositiveUnion G S T f κ) (S κ) (T κ) 𝓛 ∧
      ⌈(g : ℝ) / (Fintype.card K : ℝ)⌉₊ ≤ 𝓛.card

/-- Proof of `lem:geosystem`, lines 6068-6069: "By `lem:shortest` (ii), applied to the union `G_κ` of
shortest `S_κ`-`T_κ`-paths, the paths of this linkage are shortest as well. Since `κ` was arbitrary
and `ω` does not depend on it, every commodity `κ ∈ 𝒦` has a linkage of order at least `⌈g/q⌉`
consisting of shortest `S_κ`-`T_κ`-paths for `ω`, as required."

Formalization of the first sentence: in the setting of `lem_geosystem`, if `ω` is a vertex length for
which every path `R ∈ 𝒬_κ` with `f_{κ,R} > 0` is a shortest `S_κ`-`T_κ`-path, then every
`S_κ`-`T_κ`-linkage of `G_κ` is a linkage of `G` consisting of shortest `S_κ`-`T_κ`-paths for `ω`.
(The second sentence is the conclusion of `lem_geosystem`.) -/
def lem_geosystem.shortest : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (K : Type) [Fintype K] (g : ℕ)
    (S T : K → Finset V) (f : K → List V → ℝ) (ω : V → ℝ),
    1 ≤ Fintype.card K → 1 ≤ g → (∀ κ, S κ ⊆ G.verts ∧ T κ ⊆ G.verts) →
    (∀ κ, ∃ 𝓡, IsXYLinkage G (S κ) (T κ) 𝓡 ∧ 𝓡.card = g) →
    IsVertexLength G ω →
    (∀ κ, ∀ R ∈ stPaths G (S κ) (T κ), 0 < f κ R → IsShortestST G ω (S κ) (T κ) R) →
    ∀ (κ : K) (𝓛 : Finset (List V)), IsXYLinkage (geoPositiveUnion G S T f κ) (S κ) (T κ) 𝓛 →
      IsLinkage G 𝓛 ∧ ∀ Q ∈ 𝓛, IsShortestST G ω (S κ) (T κ) Q

/-! ### `sec:geo-sum`: the sum of the two distances -/

/-- `lem:monotone` (i) (`item:geo-monotone`), lines 6078-6082: "Let `𝒯` be a linkage of `φ`-tight
paths (see `def:tight`) that start in `S`, let `𝒱` be a linkage of `ψ`-tight paths that end in `T`,
and let `Φ = φ + ψ`. Then ... `Φ` is non-decreasing along `𝒯` and non-increasing along `𝒱`".

Formalization: `𝒯` and `𝒱` are linkages of `G`; "non-decreasing along `𝒯`" means along every path of
`𝒯` (`NondecAlong`, values in `WithTop ℝ`, as Section 3.1 allows); `Φ = distSum G ω S T`. -/
def lem_monotone.i : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V)
    (𝒯 𝒱 : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    (∀ R ∈ 𝒯, NondecAlong (distSum G ω S T) R) ∧ (∀ R ∈ 𝒱, NonincAlong (distSum G ω S T) R)

/-- `lem:monotone` (ii) (`item:geo-levels`), lines 6078-6085: "for each `c ∈ ℝ`, the vertices with
`Φ = c` on a path `R ∈ 𝒯 ∪ 𝒱`, when present, form a subpath `R_c` of `R`, called the level-`c` segment
of `R`. The families `𝒯_c` and `𝒱_c` of the level-`c` segments of the paths of `𝒯` and of `𝒱`,
respectively, are linkages, and `φ` strictly increases along every arc of their union, which is
therefore acyclic."

Formalization (setting of `lem_monotone.i`): for every real `c`, (1) for every `R ∈ 𝒯 ∪ 𝒱` whose
list of vertices with `Φ = c` (`levelSeg`) is non-empty, this list is a contiguous sublist of `R`
(`List.IsInfix`, i.e. a subpath); (2) the families `𝒯_c = gdlLevel G ω S T c 𝒯` and
`𝒱_c = gdlLevel G ω S T c 𝒱` (`levelFamily` for `Φ`) of non-empty segments are linkages of `G`;
(3) `φ(u) < φ(v)` for every arc `(u,v)` of their union `D(𝒯_c ∪ 𝒱_c)`; (4) this union is
acyclic. -/
def lem_monotone.ii : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V)
    (𝒯 𝒱 : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    ∀ c : ℝ,
      (∀ R ∈ 𝒯 ∪ 𝒱, levelSeg (distSum G ω S T) c R ≠ [] →
        levelSeg (distSum G ω S T) c R <:+: R) ∧
      IsLinkage G (gdlLevel G ω S T c 𝒯) ∧
      IsLinkage G (gdlLevel G ω S T c 𝒱) ∧
      (∀ e ∈ (linkGraph (gdlLevel G ω S T c 𝒯 ∪ gdlLevel G ω S T c 𝒱)).arcs,
        distFrom G ω S e.1 < distFrom G ω S e.2) ∧
      IsAcyclic (linkGraph (gdlLevel G ω S T c 𝒯 ∪ gdlLevel G ω S T c 𝒱))

/-- Proof of `lem:monotone`, lines 6089-6090: "Let `(u,v)` be an arc of `G`. If `(u,v)` is `φ`-tight,
then, by (`eq:geo-triangle`), we have `Φ(v) = φ(u) + ω(v) + ψ(v) ≥ Φ(u)`."

Formalization: the equality and the inequality, in `WithTop ℝ`. -/
def lem_monotone.phi_tight_arc : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V) (u v : V),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts → IsPhiTight G ω S (u, v) →
    distSum G ω S T v = distFrom G ω S u + ((ω v : ℝ) : WithTop ℝ) + distTo G ω v T ∧
    distSum G ω S T u ≤ distSum G ω S T v

/-- Proof of `lem:monotone`, lines 6090-6091: "If `(u,v)` is `ψ`-tight, then, again by
(`eq:geo-triangle`), we have `Φ(u) = φ(u) + ω(v) + ψ(v) ≥ Φ(v)`." (The next sentence, "Since all arcs
of the paths in `𝒯` are `φ`-tight and all arcs of the paths in `𝒱` are `ψ`-tight, this proves (i)",
deduces `lem_monotone.i` from the two arc steps.) -/
def lem_monotone.psi_tight_arc : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V) (u v : V),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts → IsPsiTight G ω T (u, v) →
    distSum G ω S T u = distFrom G ω S u + ((ω v : ℝ) : WithTop ℝ) + distTo G ω v T ∧
    distSum G ω S T v ≤ distSum G ω S T u

/-- Proof of `lem:monotone`, line 6094: "Since `Φ` is monotone along every path of `𝒯 ∪ 𝒱` by (i),
we deduce from `obs:prefix` that every non-empty level of `Φ` on such a path is the vertex set of a
subpath."

Formalization (setting of `lem_monotone.i`): for every real `c` and every `R ∈ 𝒯 ∪ 𝒱`, a non-empty
level-`c` list `levelSeg Φ c R` is a contiguous sublist of `R`. This is the first part of
`lem_monotone.ii`. -/
def lem_monotone.levels_subpath : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V)
    (𝒯 𝒱 : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    ∀ c : ℝ, ∀ R ∈ 𝒯 ∪ 𝒱, levelSeg (distSum G ω S T) c R ≠ [] →
      levelSeg (distSum G ω S T) c R <:+: R

/-- Proof of `lem:monotone`, lines 6095-6101: "Now let `c ∈ ℝ`, and let `(u,v)` be an arc of a
level-`c` segment. As `Φ(u) = Φ(v) = c` is finite, both distances are finite at `u` and at `v`. The arc
`(u,v)` is `φ`-tight or `ψ`-tight, since it lies on a path of `𝒯` or of `𝒱`. In both cases, we combine
the equality that defines the tightness of `(u,v)` with `Φ(u) = Φ(v)`, and we obtain
`φ(v) - φ(u) = ω(v) > 0`."

Formalization (setting of `lem_monotone.i`): for every real `c`, every `R ∈ 𝒯 ∪ 𝒱` and every arc
`(u,v)` of the level-`c` segment `R_c = levelSeg Φ c R`, the distances `φ(u)`, `φ(v)` are real
numbers `a`, `b` with `b - a = ω(v) > 0`. -/
def lem_monotone.phi_increment : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V)
    (𝒯 𝒱 : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    ∀ c : ℝ, ∀ R ∈ 𝒯 ∪ 𝒱, ∀ u v, (u, v) ∈ listArcs (levelSeg (distSum G ω S T) c R) →
      ∃ a b : ℝ, distFrom G ω S u = (a : WithTop ℝ) ∧ distFrom G ω S v = (b : WithTop ℝ) ∧
        b - a = ω v ∧ 0 < ω v

/-- Proof of `lem:monotone`, lines 6102-6104: "Moreover, the level-`c` segments of the paths of `𝒯` are
pairwise disjoint, as these paths are, and the same holds for `𝒱`. Hence, `𝒯_c` and `𝒱_c` are
linkages, and `φ` strictly increases along every arc of their union, which is therefore acyclic. This
proves (ii)."

Formalization (setting of `lem_monotone.i`): parts (2)-(4) of `lem_monotone.ii`, for every real `c`.
The acyclicity uses, tacitly, that a digraph along whose arcs a real-valued function strictly
increases has no cycle. -/
def lem_monotone.segments_linkages_acyclic : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V)
    (𝒯 𝒱 : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    ∀ c : ℝ,
      IsLinkage G (gdlLevel G ω S T c 𝒯) ∧
      IsLinkage G (gdlLevel G ω S T c 𝒱) ∧
      (∀ e ∈ (linkGraph (gdlLevel G ω S T c 𝒯 ∪ gdlLevel G ω S T c 𝒱)).arcs,
        distFrom G ω S e.1 < distFrom G ω S e.2) ∧
      IsAcyclic (linkGraph (gdlLevel G ω S T c 𝒯 ∪ gdlLevel G ω S T c 𝒱))

/-! ### `sec:gdl`: the parameters of the geodesic dense lemma -/

/-- `sec:gdl`, lines 6114-6118: "Let `w₀ ≥ 1` and `L ≥ 3` be integers, and let `θ ∈ (0,1]` be such that
`1/θ` is an integer. ... Let `a = a(θ)` and `ν_θ = ν(θ) = 1/(2^9 L^2 a^2)`. By the facts stated after
(`eq:gamma`), `a ≥ 2^{11} w₀ L` is an integer, and `1/ν_θ` is a positive integer. Hence, the parameters
at density `ν_θ` are defined."

Formalization: `a = densA w₀ L θ`, `ν_θ = densNu w₀ L θ`; the conclusion lists `a ≥ 2^{11} w₀ L`,
`a ∈ ℕ`, `ν_θ = 1/(2^9 L^2 a^2)` (the closed form, restated from `eq:dense-params`), `1/ν_θ` a positive
integer, and "the parameters at density `ν_θ` are defined", which is `IsDensDelta ν_θ` (the
hypothesis on the density in `eq:dense-params`: `ν_θ > 0` and `1/ν_θ` an integer). "`θ ∈ (0,1]` such
that `1/θ` is an integer" is `IsDensDelta θ ∧ θ ≤ 1`. -/
def sec_gdl.params : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
    2 ^ 11 * (w₀ : ℝ) * L ≤ densA w₀ L θ ∧ (∃ N : ℕ, densA w₀ L θ = N) ∧
    densNu w₀ L θ = 1 / (2 ^ 9 * (L : ℝ) ^ 2 * densA w₀ L θ ^ 2) ∧
    (∃ N : ℕ, 0 < N ∧ 1 / densNu w₀ L θ = N) ∧ IsDensDelta (densNu w₀ L θ)

/-- `sec:gdl`, line 6125: "These are positive integers with `h_A ≥ n_A`".

Formalization: `n_A = gdlNA w₀ L θ` and `h_A = gdlHA w₀ L θ` are natural numbers `≥ 1`, and
`n_A ≤ h_A`, for the parameters of `sec:gdl`. -/
def sec_gdl.nA_hA_pos : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
    (∃ N : ℕ, 0 < N ∧ gdlNA w₀ L θ = N) ∧ (∃ N : ℕ, 0 < N ∧ gdlHA w₀ L θ = N) ∧
    gdlNA w₀ L θ ≤ gdlHA w₀ L θ

/-- `eq:gdl-ineq`, lines 6126-6131: "`n_A ≥ n_*(θ)`, `ν_θ n_A = n_*(ν_θ)`, `h_A ≥ 8 w₀ n_A/ν_θ`,
`ν_θ h_A = h_M(ν_θ)`."

Formalization: real identities and inequalities; `n_*(δ') = densNStar w₀ L δ'` and
`h_M(δ') = densHM w₀ L δ'` are the parameters of `eq:dense-params` at `(w₀, L, δ')`, and
`ν_θ = densNu w₀ L θ`. -/
def eq_gdl_ineq : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
    densNStar w₀ L θ ≤ gdlNA w₀ L θ ∧
    densNu w₀ L θ * gdlNA w₀ L θ = densNStar w₀ L (densNu w₀ L θ) ∧
    8 * (w₀ : ℝ) * gdlNA w₀ L θ / densNu w₀ L θ ≤ gdlHA w₀ L θ ∧
    densNu w₀ L θ * gdlHA w₀ L θ = densHM w₀ L (densNu w₀ L θ)

/-- `sec:gdl`, line 6189: "Since `a` is a positive integer, so are `n_A` and `h_A`." -/
def sec_gdl.verify_pos : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
    (∃ N : ℕ, 0 < N ∧ gdlNA w₀ L θ = N) ∧ (∃ N : ℕ, 0 < N ∧ gdlHA w₀ L θ = N)

/-- `sec:gdl`, line 6190: "Moreover, `h_A ≥ n_A`, as `w₀, L, a ≥ 1`." -/
def sec_gdl.verify_hA_ge_nA : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
    gdlNA w₀ L θ ≤ gdlHA w₀ L θ

/-- `sec:gdl`, line 6191: "Since `a ≥ 2^{11} w₀ L ≥ w₀` and `L, a ≥ 1`, we have `L^2 a^2 ≥ w₀ L`." -/
def sec_gdl.verify_L2a2 : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
    (w₀ : ℝ) * L ≤ (L : ℝ) ^ 2 * densA w₀ L θ ^ 2

/-- `sec:gdl`, line 6192: "Hence, `4/ν_θ = 2^{11} L^2 a^2 ≥ 2^{11} w₀ L`, and so
`a(ν_θ) = 2^{11} L^2 a^2`."

Formalization: `4/ν_θ = 2^{11} L^2 a^2`, `2^{11} L^2 a^2 ≥ 2^{11} w₀ L`, and
`densA w₀ L ν_θ = 2^{11} L^2 a^2`, with `a = densA w₀ L θ`. -/
def sec_gdl.verify_a_nu : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
    4 / densNu w₀ L θ = 2 ^ 11 * (L : ℝ) ^ 2 * densA w₀ L θ ^ 2 ∧
    2 ^ 11 * (w₀ : ℝ) * L ≤ 2 ^ 11 * (L : ℝ) ^ 2 * densA w₀ L θ ^ 2 ∧
    densA w₀ L (densNu w₀ L θ) = 2 ^ 11 * (L : ℝ) ^ 2 * densA w₀ L θ ^ 2

/-- `sec:gdl`, lines 6193-6195: "Using the closed forms in (`eq:dense-params`) at density `ν_θ`, we
obtain `n_*(ν_θ)/ν_θ = 2^{42} w₀^2 L^8 (2^{11} L^2 a^2)^6 · 2^9 L^2 a^2 = n_A`". -/
def sec_gdl.verify_nstar_nu : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
    densNStar w₀ L (densNu w₀ L θ) / densNu w₀ L θ =
      2 ^ 42 * (w₀ : ℝ) ^ 2 * (L : ℝ) ^ 8 * (2 ^ 11 * (L : ℝ) ^ 2 * densA w₀ L θ ^ 2) ^ 6 *
        (2 ^ 9 * (L : ℝ) ^ 2 * densA w₀ L θ ^ 2) ∧
    2 ^ 42 * (w₀ : ℝ) ^ 2 * (L : ℝ) ^ 8 * (2 ^ 11 * (L : ℝ) ^ 2 * densA w₀ L θ ^ 2) ^ 6 *
        (2 ^ 9 * (L : ℝ) ^ 2 * densA w₀ L θ ^ 2) = gdlNA w₀ L θ

/-- `sec:gdl`, lines 6193-6196: "Using the closed forms in (`eq:dense-params`) at density `ν_θ`, we
obtain ... `h_M(ν_θ)/ν_θ = 2^{54} w₀^3 L^{10} (2^{11} L^2 a^2)^8 · 2^9 L^2 a^2 = h_A`." -/
def sec_gdl.verify_hM_nu : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
    densHM w₀ L (densNu w₀ L θ) / densNu w₀ L θ =
      2 ^ 54 * (w₀ : ℝ) ^ 3 * (L : ℝ) ^ 10 * (2 ^ 11 * (L : ℝ) ^ 2 * densA w₀ L θ ^ 2) ^ 8 *
        (2 ^ 9 * (L : ℝ) ^ 2 * densA w₀ L θ ^ 2) ∧
    2 ^ 54 * (w₀ : ℝ) ^ 3 * (L : ℝ) ^ 10 * (2 ^ 11 * (L : ℝ) ^ 2 * densA w₀ L θ ^ 2) ^ 8 *
        (2 ^ 9 * (L : ℝ) ^ 2 * densA w₀ L θ ^ 2) = gdlHA w₀ L θ

/-- `sec:gdl`, line 6198: "Finally, we have `n_*(θ) = 2^{42} w₀^2 L^8 a^6 ≤ n_A` ..., as
`w₀, L, a ≥ 1`." -/
def sec_gdl.verify_nstar_theta : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
    densNStar w₀ L θ = 2 ^ 42 * (w₀ : ℝ) ^ 2 * (L : ℝ) ^ 8 * densA w₀ L θ ^ 6 ∧
    2 ^ 42 * (w₀ : ℝ) ^ 2 * (L : ℝ) ^ 8 * densA w₀ L θ ^ 6 ≤ gdlNA w₀ L θ

/-- `sec:gdl`, lines 6198-6199: "Finally, we have ... `8 w₀ n_A/ν_θ = 2^{129} w₀^3 L^{24} a^{16} ≤ h_A`,
as `w₀, L, a ≥ 1`. This proves (`eq:gdl-ineq`)." (The last sentence combines the verification steps
into `eq_gdl_ineq`.) -/
def sec_gdl.verify_8w0 : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
    8 * (w₀ : ℝ) * gdlNA w₀ L θ / densNu w₀ L θ =
      2 ^ 129 * (w₀ : ℝ) ^ 3 * (L : ℝ) ^ 24 * densA w₀ L θ ^ 16 ∧
    2 ^ 129 * (w₀ : ℝ) ^ 3 * (L : ℝ) ^ 24 * densA w₀ L θ ^ 16 ≤ gdlHA w₀ L θ

/-! ### `sec:gdl`: the geodesic dense lemma -/

/-- `thm:gdl` (Geodesic dense lemma), lines 6135-6142: "Let `w₀ ≥ 1` and `L ≥ 3` be integers, let
`θ ∈ (0,1]` be such that `1/θ` is an integer, and let `n_A` and `h_A` be as in (`eq:gdl-params`). Let
`G` be a digraph, let `ω : V(G) → (0,∞)` be a vertex length, let `S, T ⊆ V(G)`, and let
`φ = d_ω(S,·)` and `ψ = d_ω(·,T)`. Let `𝒯` be a linkage in `G` of `φ`-tight paths (see `def:tight`)
that start in `S`, and let `𝒱` be a linkage in `G` of `ψ`-tight paths that end in `T`. A path of `𝒯`
and a path of `𝒱` may share vertices and arcs. Suppose that `|𝒯| ≥ n_A` and `|𝒱| ≥ h_A`, and that at
least `θ|𝒯||𝒱|` pairs in `𝒯 × 𝒱` meet. Then `D(𝒯 ∪ 𝒱)` contains a path of well-linked sets of width
`w₀` and length `L-2` that is entered along one of `𝒯` and `𝒱` and missed by the other (see
`def:entered`)."

Formalization: `D(𝒯 ∪ 𝒱) = linkGraph (𝒯 ∪ 𝒱)`; "pairs in `𝒯 × 𝒱` [that] meet" is `meetPairs 𝒯 𝒱`
(ordered pairs with a common vertex) and the bound is a real inequality; the conclusion is
`HasEnteredEither` of `Paper.Defs.Density` (a path of well-linked sets in `D(𝒯 ∪ 𝒱)` with clusters
`S₁, …, S_{L-1}`, entered along `𝒯` and missed by `𝒱` or entered along `𝒱` and missed by `𝒯`). As
`L ≥ 3`, `L - 2` is not truncated. -/
def thm_gdl : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V)
    (𝒯 𝒱 : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    gdlNA w₀ L θ ≤ 𝒯.card → gdlHA w₀ L θ ≤ 𝒱.card →
    θ * 𝒯.card * 𝒱.card ≤ (meetPairs 𝒯 𝒱).card →
    HasEnteredEither (linkGraph (𝒯 ∪ 𝒱)) w₀ (L - 2) 𝒯 𝒱

/-- Section 9 introduction, line 5913: "This lemma [`thm:gdl`] is a form of `thm:density` for tight
paths (see `def:tight`), and it applies, in particular, to two co-geodesic linkages."

Formalization of "it applies to two co-geodesic linkages": let `𝒯` and `𝒱` be co-geodesic linkages of
`G` with the pairs `(S₁, T₁)` and `(S₂, T₂)` (`AreCoGeodesic` for the family `![𝒯, 𝒱]` indexed by
`Fin 2`: there is one vertex length `ω` for which `𝒯` consists of shortest `S₁`-`T₁`-paths and `𝒱` of
shortest `S₂`-`T₂`-paths); then the conclusion of `thm:gdl` holds for `𝒯` and `𝒱` under its size and
density hypotheses. (`thm:gdl` is applied with `S = S₁` and `T = T₂`; the paths of `𝒯` are `φ`-tight
for `φ = d_ω(S₁,·)` and those of `𝒱` are `ψ`-tight for `ψ = d_ω(·,T₂)`, by `lem:shortest` (i).) The
first half of the sentence is descriptive. -/
def sec_geo.gdl_applies_cogeodesic : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (S₁ T₁ S₂ T₂ : Finset V)
    (𝒯 𝒱 : Finset (List V)),
    AreCoGeodesic G ![𝒯, 𝒱] ![S₁, S₂] ![T₁, T₂] →
    gdlNA w₀ L θ ≤ 𝒯.card → gdlHA w₀ L θ ≤ 𝒱.card →
    θ * 𝒯.card * 𝒱.card ≤ (meetPairs 𝒯 𝒱).card →
    HasEnteredEither (linkGraph (𝒯 ∪ 𝒱)) w₀ (L - 2) 𝒯 𝒱

/-! ### Proof steps of `thm:gdl` (lines 6147-6186)

Each step is stated in the setting of `thm:gdl` (all its hypotheses, or those that the step needs),
together with the objects constructed before the step: the rows `𝒯' ⊆ 𝒯` with `|𝒯'| = n_A` and at
least `θ n_A |𝒱|` meeting pairs in `𝒯' × 𝒱` (step `thm_gdl.rows`); `Φ = distSum G ω S T`;
`X = V(𝒯' ∪ 𝒱) = linkVerts (𝒯' ∪ 𝒱)`; the time `t = gdlTime G ω S T 𝒯' 𝒱` (the rank time of `Φ` on
`X`); `Π({i}) = hitPairs 𝒯' 𝒱 t {i}`; in the second case, a real level `c` and the linkages
`𝒯_c = gdlLevel G ω S T c 𝒯'` and `𝒱_c = gdlLevel G ω S T c 𝒱` of level-`c` segments, the paths of
`𝒯'` and of `𝒱` that have a level-`c` segment (`gdlLevelPaths`), and a path of well-linked sets `p` in
`D(𝒯_c ∪ 𝒱_c)`, entered along `𝒴_c` and missed by `𝒵_c` with `{𝒴, 𝒵} = {𝒯', 𝒱}` (both choices are
covered). The parameters are `r = n_A`, `h = |𝒱|`, `ν = ν_θ = densNu w₀ L θ`. -/

/-- Proof of `thm:gdl`, lines 6148-6151: "As in `thm:density`, we call the paths of `𝒯` rows and the
paths of `𝒱` columns. Let `𝒯' ⊆ 𝒯` consist of the `n_A` rows of `𝒯` that meet the most columns. By
`obs:dens-rows`, at least `θ n_A |𝒱|` pairs in `𝒯' × 𝒱` meet."

Formalization: in the setting of `thm:gdl`, `n_A` is a natural number `n`; a set `𝒯'` of the `n_A` rows
of `𝒯` that meet the most columns exists (`IsTopRows 𝒯 𝒱 𝒯' n`, the reading of `obs:dens-rows`:
`𝒯' ⊆ 𝒯`, `|𝒯'| = n`, and every row of `𝒯'` meets at least as many columns as every row of `𝒯 ∖ 𝒯'`,
ties broken arbitrarily); and for every such choice of `𝒯'`, at least `θ n_A |𝒱|` pairs of `𝒯' × 𝒱`
meet. (The paper's "Let `𝒯'` consist of the `n_A` rows ... By `obs:dens-rows`, ..." holds for every
choice of the ties, so the bound is stated for every `𝒯'` with `IsTopRows`, not for one of them.) -/
def thm_gdl.rows : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V)
    (𝒯 𝒱 : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    gdlNA w₀ L θ ≤ 𝒯.card → gdlHA w₀ L θ ≤ 𝒱.card →
    θ * 𝒯.card * 𝒱.card ≤ (meetPairs 𝒯 𝒱).card →
    ∃ n : ℕ, (n : ℝ) = gdlNA w₀ L θ ∧ (∃ 𝒯' : Finset (List V), IsTopRows 𝒯 𝒱 𝒯' n) ∧
      ∀ 𝒯' : Finset (List V), IsTopRows 𝒯 𝒱 𝒯' n →
        θ * gdlNA w₀ L θ * 𝒱.card ≤ (meetPairs 𝒯' 𝒱).card

/-- Proof of `thm:gdl`, lines 6152-6154: "Let `Φ = φ + ψ`, and let `t` be the time that maps each vertex
of `V(𝒯' ∪ 𝒱)` to the rank of its value of `Φ` among the finitely many values of `Φ` on `V(𝒯' ∪ 𝒱)`,
where `∞` comes last if it occurs. The time `t` has the same levels as `Φ`, and, by `lem:monotone`, it
is non-decreasing along the rows and non-increasing along the columns."

Formalization: in the setting of `thm:gdl` with a sublinkage `𝒯' ⊆ 𝒯`, the time
`t = gdlTime G ω S T 𝒯' 𝒱` (the rank time of `Φ` on `X = V(𝒯' ∪ 𝒱)`) satisfies
`t(u) = t(v) ↔ Φ(u) = Φ(v)` for `u, v ∈ X`, is non-decreasing along every row of `𝒯'` and
non-increasing along every column. -/
def thm_gdl.time : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V)
    (𝒯 𝒱 𝒯' : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    𝒯' ⊆ 𝒯 →
    (∀ u ∈ linkVerts (𝒯' ∪ 𝒱), ∀ v ∈ linkVerts (𝒯' ∪ 𝒱),
      gdlTime G ω S T 𝒯' 𝒱 u = gdlTime G ω S T 𝒯' 𝒱 v ↔ distSum G ω S T u = distSum G ω S T v) ∧
    (∀ R ∈ 𝒯', NondecAlong (gdlTime G ω S T 𝒯' 𝒱) R) ∧
    (∀ C ∈ 𝒱, NonincAlong (gdlTime G ω S T 𝒯' 𝒱) C)

/-- Proof of `thm:gdl`, lines 6156-6162: "First, suppose that `|Π({i})| ≤ ν r h` for every `i`. We check
the hypotheses of `thm:density` at `(w₀,L,θ)` for the rows `𝒯'`, the columns `𝒱`, and the time `t`,
with `ξ = 0`. Since `t` is non-decreasing along the rows, (G1) holds, and since `ν = ν(θ)`, (G2) is our
assumption. Since `t` is non-increasing along the columns, for every integer `i`, the vertices of time
at most `i` form a suffix of each column, so the second alternative of (G3) holds with `X_i = ∅`.
Moreover, the size requirements (G4) hold, since `r ≥ n_*(θ)` and `h ≥ h_A ≥ 8 w₀ r/ν` by
(`eq:gdl-ineq`). Finally, (G5) holds by the choice of `𝒯'`. We apply `thm:density` and obtain a path of
well-linked sets of width `w₀` and length `L-2` in `D(𝒯' ∪ 𝒱)` that is entered along one of `𝒯'` and
`𝒱` and missed by the other."

Formalization: in the setting of `thm:gdl`, for `𝒯' ⊆ 𝒯` with `|𝒯'| = n_A` and at least `θ n_A |𝒱|`
meeting pairs in `𝒯' × 𝒱`, and the time `t` above: if `|Π({i})| ≤ ν n_A |𝒱|` for every integer `i`
(`Π({i}) = hitPairs 𝒯' 𝒱 t {i}`), then `HasEnteredEither (D(𝒯' ∪ 𝒱)) w₀ (L-2) 𝒯' 𝒱`. -/
def thm_gdl.case1 : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V)
    (𝒯 𝒱 𝒯' : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    gdlNA w₀ L θ ≤ 𝒯.card → gdlHA w₀ L θ ≤ 𝒱.card →
    θ * 𝒯.card * 𝒱.card ≤ (meetPairs 𝒯 𝒱).card →
    𝒯' ⊆ 𝒯 → (𝒯'.card : ℝ) = gdlNA w₀ L θ →
    θ * gdlNA w₀ L θ * 𝒱.card ≤ (meetPairs 𝒯' 𝒱).card →
    (∀ i : ℤ, ((hitPairs 𝒯' 𝒱 (gdlTime G ω S T 𝒯' 𝒱) {i}).card : ℝ) ≤
      densNu w₀ L θ * gdlNA w₀ L θ * 𝒱.card) →
    HasEnteredEither (linkGraph (𝒯' ∪ 𝒱)) w₀ (L - 2) 𝒯' 𝒱

/-- Proof of `thm:gdl`, lines 6164-6167: "We now consider the case that, for some `i`, the number
`e = |Π({i})|` of pairs with a hit of time `i` satisfies `e > ν r h`. In particular, there is a hit of
time `i`. This hit lies on a row, which starts in `S`, and on a column, which ends in `T`, so `G` has a
path from `S` to this hit and a path from this hit to `T`. Hence, `φ` and `ψ` are finite at this hit,
and so is the value `c` of `Φ` at the vertices of time `i`."

Formalization: in the setting of `thm:gdl` with `𝒯' ⊆ 𝒯`, `|𝒯'| = n_A` and the time `t` above: if
`|Π({i})| > ν n_A |𝒱|`, then (1) there is a hit of time `i` (a common vertex `v` of a row `R ∈ 𝒯'` and
a column `C ∈ 𝒱` with `t(v) = i`) at which `φ` and `ψ` are finite, and (2) there is a real `c` with
`Φ(v) = c` for every `v ∈ X` of time `i`. The intermediate sentence ("`G` has a path from `S` to this
hit and a path from this hit to `T`", the prefix of the row and the suffix of the column) is the
justification of (1) and is grouped with it. -/
def thm_gdl.case2_finite : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V)
    (𝒯 𝒱 𝒯' : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    𝒯' ⊆ 𝒯 → (𝒯'.card : ℝ) = gdlNA w₀ L θ →
    ∀ i : ℤ, densNu w₀ L θ * gdlNA w₀ L θ * 𝒱.card <
        ((hitPairs 𝒯' 𝒱 (gdlTime G ω S T 𝒯' 𝒱) {i}).card : ℝ) →
      (∃ R ∈ 𝒯', ∃ C ∈ 𝒱, ∃ v ∈ R, v ∈ C ∧ gdlTime G ω S T 𝒯' 𝒱 v = i ∧
        distFrom G ω S v ≠ ⊤ ∧ distTo G ω v T ≠ ⊤) ∧
      ∃ c : ℝ, ∀ v ∈ linkVerts (𝒯' ∪ 𝒱), gdlTime G ω S T 𝒯' 𝒱 v = i →
        distSum G ω S T v = (c : WithTop ℝ)

/-- Proof of `thm:gdl`, lines 6168-6169: "By `lem:monotone` (ii), the level-`c` segments of the paths of
`𝒯'` and of `𝒱` form linkages `𝒯_c` and `𝒱_c`, respectively, whose union is acyclic. We denote their
sizes by `r_c` and `h_c`, and note that `r_c ≤ r` and `h_c ≤ h`."

Formalization: in the setting of `thm:gdl` with `𝒯' ⊆ 𝒯`, for every real `c`,
`𝒯_c = gdlLevel G ω S T c 𝒯'` and `𝒱_c = gdlLevel G ω S T c 𝒱` are linkages of `G` with an acyclic
union, `|𝒯_c| ≤ |𝒯'|` and `|𝒱_c| ≤ |𝒱|`. -/
def thm_gdl.case2_levels : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V)
    (𝒯 𝒱 𝒯' : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    𝒯' ⊆ 𝒯 →
    ∀ c : ℝ,
      IsLinkage G (gdlLevel G ω S T c 𝒯') ∧ IsLinkage G (gdlLevel G ω S T c 𝒱) ∧
      IsAcyclic (linkGraph (gdlLevel G ω S T c 𝒯' ∪ gdlLevel G ω S T c 𝒱)) ∧
      (gdlLevel G ω S T c 𝒯').card ≤ 𝒯'.card ∧ (gdlLevel G ω S T c 𝒱).card ≤ 𝒱.card

/-- Proof of `thm:gdl`, lines 6170-6171: "Replacing each of the `e` pairs by the pair of its level-`c`
segments, we obtain `e` distinct pairs of segments that meet. Since `ν r h < e ≤ r_c h_c`, ..."

Formalization: in the setting of `thm:gdl` with `𝒯' ⊆ 𝒯` and the time `t` above, if every vertex of
`X` of time `i` has `Φ = c` (with `c` real), then (1) `e = |Π({i})| ≤ |{pairs in 𝒯_c × 𝒱_c that meet}|`
(the first sentence) and (2) `e ≤ r_c h_c = |𝒯_c| |𝒱_c|` (the bound "`e ≤ r_c h_c`" asserted at the
start of the next sentence, line 6171, which follows from (1)). -/
def thm_gdl.case2_pairs : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V)
    (𝒯 𝒱 𝒯' : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    𝒯' ⊆ 𝒯 →
    ∀ (i : ℤ) (c : ℝ),
      (∀ v ∈ linkVerts (𝒯' ∪ 𝒱), gdlTime G ω S T 𝒯' 𝒱 v = i → distSum G ω S T v = (c : WithTop ℝ)) →
      (hitPairs 𝒯' 𝒱 (gdlTime G ω S T 𝒯' 𝒱) {i}).card ≤
        (meetPairs (gdlLevel G ω S T c 𝒯') (gdlLevel G ω S T c 𝒱)).card ∧
      (hitPairs 𝒯' 𝒱 (gdlTime G ω S T 𝒯' 𝒱) {i}).card ≤
        (gdlLevel G ω S T c 𝒯').card * (gdlLevel G ω S T c 𝒱).card

/-- Proof of `thm:gdl`, lines 6171-6176: "Since `ν r h < e ≤ r_c h_c`, we have, by (`eq:gdl-ineq`),
`r_c > ν r = n_*(ν)`, `h_c > ν h ≥ h_M(ν)`, `e/(r_c h_c) > ν`."

Formalization: for the parameters of `sec:gdl` (`r = n_A`, `ν = ν_θ`), natural numbers `h ≥ h_A`,
`r_c ≤ r`, `h_c ≤ h` and `e` with `ν r h < e ≤ r_c h_c`, the five relations of the display hold (real
numbers; `e/(r_c h_c)` is real division, with `r_c h_c ≥ e > 0`). -/
def thm_gdl.case2_ineq : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
  ∀ (h rc hc e : ℕ), gdlHA w₀ L θ ≤ h → (rc : ℝ) ≤ gdlNA w₀ L θ → hc ≤ h →
    densNu w₀ L θ * gdlNA w₀ L θ * h < e → e ≤ rc * hc →
    densNu w₀ L θ * gdlNA w₀ L θ < rc ∧
    densNu w₀ L θ * gdlNA w₀ L θ = densNStar w₀ L (densNu w₀ L θ) ∧
    densNu w₀ L θ * h < hc ∧ densHM w₀ L (densNu w₀ L θ) ≤ densNu w₀ L θ * h ∧
    densNu w₀ L θ < (e : ℝ) / ((rc : ℝ) * hc)

/-- Proof of `thm:gdl`, lines 6177-6179: "Since `1/ν` is an integer, we can apply `cor:acyclic` at
density `ν` to `𝒯_c` and `𝒱_c`. We obtain a path of well-linked sets of width `w₀` and length `L-2` in
`D(𝒯_c ∪ 𝒱_c)` that is entered along `𝒴_c` and missed by `𝒵_c`, where `{𝒴, 𝒵} = {𝒯', 𝒱}`."

Formalization: in the setting of `thm:gdl` with `𝒯' ⊆ 𝒯`, for a real `c` and a natural number `e` with
`e ≤ |{meeting pairs in 𝒯_c × 𝒱_c}|`, `|𝒯_c| > n_*(ν)`, `|𝒱_c| > h_M(ν)` and `e/(|𝒯_c||𝒱_c|) > ν`,
the digraph `D(𝒯_c ∪ 𝒱_c)` contains a path of well-linked sets of width `w₀` and length `L-2` that is
entered along one of `𝒯_c`, `𝒱_c` and missed by the other. -/
def thm_gdl.case2_acyclic : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V)
    (𝒯 𝒱 𝒯' : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    𝒯' ⊆ 𝒯 →
    ∀ (c : ℝ) (e : ℕ), e ≤ (meetPairs (gdlLevel G ω S T c 𝒯') (gdlLevel G ω S T c 𝒱)).card →
      densNStar w₀ L (densNu w₀ L θ) < (gdlLevel G ω S T c 𝒯').card →
      densHM w₀ L (densNu w₀ L θ) < (gdlLevel G ω S T c 𝒱).card →
      densNu w₀ L θ <
        (e : ℝ) / (((gdlLevel G ω S T c 𝒯').card : ℝ) * (gdlLevel G ω S T c 𝒱).card) →
      HasEnteredEither (linkGraph (gdlLevel G ω S T c 𝒯' ∪ gdlLevel G ω S T c 𝒱)) w₀ (L - 2)
        (gdlLevel G ω S T c 𝒯') (gdlLevel G ω S T c 𝒱)

/-- Proof of `thm:gdl`, lines 6180-6181: "Every vertex of this path of well-linked sets has `Φ = c`, and
the vertices with `Φ = c` of each path of `𝒯' ∪ 𝒱` are exactly those of its level-`c` segment. Hence,
when we extend each level-`c` segment to its path, all added vertices lie outside the path of
well-linked sets."

Formalization: in the setting of `thm:gdl` with `𝒯' ⊆ 𝒯`, for every real `c` and every path of
well-linked sets `p` of width `w₀` in `D(𝒯_c ∪ 𝒱_c)` with clusters `S₁, …, S_{L-1}` (length `L-2`; the
upper index is written `L - 2 + 1` as in `HasEnteredEither`): (1) every vertex of the path of
well-linked sets, that is, of `V(D(𝓢,𝓟)) = (p.part 1 (L-1)).verts`, has `Φ = c`; (2) for every path
`R ∈ 𝒯' ∪ 𝒱`, the vertices of `R` with `Φ = c` are exactly the entries of its level-`c` segment
`levelSeg Φ c R`; (3) every vertex of such a path `R` that is not on its level-`c` segment (an "added
vertex" when the segment is extended to `R`) lies outside `V(D(𝓢,𝓟))`. -/
def thm_gdl.case2_outside : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V)
    (𝒯 𝒱 𝒯' : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    𝒯' ⊆ 𝒯 →
    ∀ (c : ℝ) (p : WLData V),
      IsWLPath (linkGraph (gdlLevel G ω S T c 𝒯' ∪ gdlLevel G ω S T c 𝒱)) p w₀ 1 (L - 2 + 1) →
      (∀ v ∈ (p.part 1 (L - 2 + 1)).verts, distSum G ω S T v = (c : WithTop ℝ)) ∧
      (∀ R ∈ 𝒯' ∪ 𝒱, ∀ v,
        (v ∈ R ∧ distSum G ω S T v = (c : WithTop ℝ)) ↔ v ∈ levelSeg (distSum G ω S T) c R) ∧
      (∀ R ∈ 𝒯' ∪ 𝒱, ∀ v ∈ R, v ∉ levelSeg (distSum G ω S T) c R →
        v ∉ (p.part 1 (L - 2 + 1)).verts)

/-- Proof of `thm:gdl`, lines 6181-6182: "Therefore, by `rem:dense-D` (b), the path of well-linked sets
is entered along the paths of `𝒴` that have a level-`c` segment and missed by those of `𝒵`".

Formalization: in the setting of `thm:gdl` with `𝒯' ⊆ 𝒯`, for every real `c` and every path of
well-linked sets `p` of width `w₀` and length `L-2` in `D(𝒯_c ∪ 𝒱_c)` (clusters `S₁, …, S_{L-1}`): if
`p` is entered along `𝒴_c` and missed by `𝒵_c`, then `p` is entered along the paths of `𝒴` that have a
level-`c` segment and missed by those of `𝒵` (`gdlLevelPaths`), for both choices
`(𝒴, 𝒵) = (𝒯', 𝒱)` and `(𝒴, 𝒵) = (𝒱, 𝒯')` ("where `{𝒴, 𝒵} = {𝒯', 𝒱}`", line 6178). The extension
of each segment to its path, with all added vertices outside the path of well-linked sets, is the
step `thm_gdl.case2_outside`. -/
def thm_gdl.case2_extend_segments : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V)
    (𝒯 𝒱 𝒯' : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    𝒯' ⊆ 𝒯 →
    ∀ (c : ℝ) (p : WLData V),
      IsWLPath (linkGraph (gdlLevel G ω S T c 𝒯' ∪ gdlLevel G ω S T c 𝒱)) p w₀ 1 (L - 2 + 1) →
      (IsEnteredMissed p w₀ 1 (L - 2 + 1) (gdlLevel G ω S T c 𝒯') (gdlLevel G ω S T c 𝒱) →
        IsEnteredMissed p w₀ 1 (L - 2 + 1)
          (gdlLevelPaths G ω S T c 𝒯') (gdlLevelPaths G ω S T c 𝒱)) ∧
      (IsEnteredMissed p w₀ 1 (L - 2 + 1) (gdlLevel G ω S T c 𝒱) (gdlLevel G ω S T c 𝒯') →
        IsEnteredMissed p w₀ 1 (L - 2 + 1)
          (gdlLevelPaths G ω S T c 𝒱) (gdlLevelPaths G ω S T c 𝒯'))

/-- Proof of `thm:gdl`, line 6182: "... and so, by `rem:dense-D` (a), it is entered along `𝒴` and
missed by `𝒵`."

Formalization: in the setting of `thm:gdl` with `𝒯' ⊆ 𝒯`, for every real `c` and every path of
well-linked sets `p` of width `w₀` and length `L-2` in `D(𝒯_c ∪ 𝒱_c)` (clusters `S₁, …, S_{L-1}`): if
`p` is entered along the paths of `𝒴` that have a level-`c` segment and missed by those of `𝒵`
(`gdlLevelPaths`), then it is entered along `𝒴` and missed by `𝒵`, for both choices
`(𝒴, 𝒵) = (𝒯', 𝒱)` and `(𝒴, 𝒵) = (𝒱, 𝒯')`. Together with `thm_gdl.case2_acyclic` and
`thm_gdl.case2_extend_segments`, this gives a path of well-linked sets in `D(𝒯_c ∪ 𝒱_c)` entered along
one of `𝒯'`, `𝒱` and missed by the other, the hypothesis of `thm_gdl.case2_sub`. -/
def thm_gdl.case2_extend : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V)
    (𝒯 𝒱 𝒯' : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    𝒯' ⊆ 𝒯 →
    ∀ (c : ℝ) (p : WLData V),
      IsWLPath (linkGraph (gdlLevel G ω S T c 𝒯' ∪ gdlLevel G ω S T c 𝒱)) p w₀ 1 (L - 2 + 1) →
      (IsEnteredMissed p w₀ 1 (L - 2 + 1)
          (gdlLevelPaths G ω S T c 𝒯') (gdlLevelPaths G ω S T c 𝒱) →
        IsEnteredMissed p w₀ 1 (L - 2 + 1) 𝒯' 𝒱) ∧
      (IsEnteredMissed p w₀ 1 (L - 2 + 1)
          (gdlLevelPaths G ω S T c 𝒱) (gdlLevelPaths G ω S T c 𝒯') →
        IsEnteredMissed p w₀ 1 (L - 2 + 1) 𝒱 𝒯')

/-- Proof of `thm:gdl`, line 6184: "Since `D(𝒯_c ∪ 𝒱_c) ⊆ D(𝒯' ∪ 𝒱)`, we conclude that, in both cases,
`D(𝒯' ∪ 𝒱)` contains a path of well-linked sets of width `w₀` and length `L-2` that is entered along
one of `𝒯'` and `𝒱` and missed by the other."

Formalization of the second case: in the setting of `thm:gdl` with `𝒯' ⊆ 𝒯`, for every real `c`, a
path of well-linked sets in `D(𝒯_c ∪ 𝒱_c)` entered along one of `𝒯'`, `𝒱` and missed by the other is
one in `D(𝒯' ∪ 𝒱)` (tacitly `obs:wl-basic` (iii): a path of well-linked sets in a subgraph is one in the
larger digraph). -/
def thm_gdl.case2_sub : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V)
    (𝒯 𝒱 𝒯' : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    𝒯' ⊆ 𝒯 →
    ∀ c : ℝ,
      HasEnteredEither (linkGraph (gdlLevel G ω S T c 𝒯' ∪ gdlLevel G ω S T c 𝒱)) w₀ (L - 2)
        𝒯' 𝒱 →
      HasEnteredEither (linkGraph (𝒯' ∪ 𝒱)) w₀ (L - 2) 𝒯' 𝒱

/-- Proof of `thm:gdl`, line 6185: "By `rem:dense-D` (a), this path lies in `D(𝒯 ∪ 𝒱)` and is entered
along one of `𝒯` and `𝒱` and missed by the other, as required."

Formalization: in the setting of `thm:gdl` with `𝒯' ⊆ 𝒯`, a path of well-linked sets of width `w₀` and
length `L-2` in `D(𝒯' ∪ 𝒱)` entered along one of `𝒯'`, `𝒱` and missed by the other yields one in
`D(𝒯 ∪ 𝒱)` entered along one of `𝒯`, `𝒱` and missed by the other. -/
def thm_gdl.conclude : Prop :=
  ∀ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ → 3 ≤ L → IsDensDelta θ → θ ≤ 1 →
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (ω : V → ℝ) (S T : Finset V)
    (𝒯 𝒱 𝒯' : Finset (List V)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    𝒯' ⊆ 𝒯 →
    HasEnteredEither (linkGraph (𝒯' ∪ 𝒱)) w₀ (L - 2) 𝒯' 𝒱 →
    HasEnteredEither (linkGraph (𝒯 ∪ 𝒱)) w₀ (L - 2) 𝒯 𝒱

end Paper.Statements
