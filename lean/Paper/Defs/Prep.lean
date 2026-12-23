import Paper.Defs.Anchor
import Paper.Defs.Density
import Paper.Defs.Time
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Pi
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Polynomial preparation: node systems, pair linkages, the parameters of `tab:prep-params`, and the
construction of Section 8 (`sec:prep`, main.tex lines 5438-5900)

Contents:
* node systems (`def:node-system`) and pair linkages (lines 5455-5457);
* `q`-connected graphs (line 5613);
* the parameters of `tab:prep-params` (lines 5506-5524);
* the standing assumptions of Sections 8.1-8.4 (lines 5548-5552) and the objects constructed in
  Section 8.1 (`sec:prep-ears`): segments, blocks, the families `𝓠*_i`, back-linkages, light blocks,
  the sets `Bad_i`, the graph `Θ`, the chosen segments, `W_i^-`, `W_i^+`, ears and the graph `Ξ`;
* the objects of the proofs of `lem:prep-cycles` and `lem:prep-closed`: the cycles `C_b`, the paths
  `X'_b`, the heavy sets `𝓗_{bc}`, the random selection `π`, collisions and heavy events.

Indexing conventions (readings). The nodes `1, …, n` are `Fin n` (that is, `0, …, n-1`; the order is
kept, which matters for the collisions `π(i) = π(j)`, `i < j`). The segments `1, …, n_g` are the
natural numbers `0, …, n_g - 1`, and the chosen segments `1, …, r` are `0, …, r - 1` (as natural numbers
in the data, and as `Fin n_g`, `Fin r` for the graphs `Θ` and `Ξ`, whose vertex sets are `[n_g]` and
`[r]`). The blocks of a segment keep the paper's numbering `0, …, K₁ + 1`.

Upstream notion defined here because the upstream files do not provide it: "a subgraph that is a
cycle of `D`" (`IsCycleSubgraph`). The trim of `def:trim` is `Paper.Defs.trim` (`Paper.Defs.Prelim`).
-/

namespace Paper.Defs

open MeasureTheory ProbabilityTheory

noncomputable section

variable {V : Type} [DecidableEq V]

/-! ### Node systems and pair linkages -/

/-- The data of a node system on `n` nodes (`def:node-system`, lines 5447-5451): the carriers `D_i`,
the roots `z_i`, the arrival sets `Arr_i` and the departure sets `Dep_i`, for the nodes `i ∈ Fin n` (the
paper's nodes `1, …, n`). The conditions are `IsNodeSystem`. -/
structure NodeSystem (V : Type) (n : ℕ) where
  /-- The carriers `D_i`. -/
  carrier : Fin n → Digraph V
  /-- The roots `z_i`. -/
  root : Fin n → V
  /-- The arrival sets `Arr_i`. -/
  arr : Fin n → Finset V
  /-- The departure sets `Dep_i`. -/
  dep : Fin n → Finset V

/-- `def:node-system` (line 5450): "we let `𝕏 = ⋃_{i=1}^n V_i`", where `V_i = V(D_i)`. -/
def NodeSystem.XX {n : ℕ} (N : NodeSystem V n) : Finset V :=
  Finset.univ.biUnion (fun i => (N.carrier i).verts)

/-- `def:node-system` (lines 5447-5451): "A node system in `D` consists of pairwise vertex-disjoint
subgraphs `D_1,…,D_n` with `n ≥ 1` and, for each `i`, a root `z_i ∈ V_i` and arrival and departure sets
`Arr_i, Dep_i ⊆ V_i`, where `V_i = V(D_i)`. We require that, for each `i`, every vertex of `Arr_i` can
reach `z_i` within `D_i` and `z_i` can reach every vertex of `Dep_i` within `D_i`. We call `1,…,n` the
nodes and the subgraphs `D_i` their carriers, and we let `𝕏 = ⋃_{i=1}^n V_i`."

Formalization: `n ≥ 1`; every carrier is a subgraph of `D` (not necessarily induced); distinct carriers
have no common vertex; `z_i ∈ V(D_i)`, `Arr_i ⊆ V(D_i)`, `Dep_i ⊆ V(D_i)`; for `v ∈ Arr_i`, `D_i`
contains a path from `v` to `z_i` ("can reach ... within `D_i`": reachability in `D_i`, Section 3.1),
and for `v ∈ Dep_i`, `D_i` contains a path from `z_i` to `v`. The sets `Arr_i`, `Dep_i` may be empty and
may overlap. Readings: the nodes `1, …, n` are `Fin n`. -/
def IsNodeSystem {n : ℕ} (D : Digraph V) (N : NodeSystem V n) : Prop :=
  1 ≤ n ∧ (∀ i, (N.carrier i).IsSubgraph D) ∧
  (∀ i j, i ≠ j → VDisjoint (N.carrier i) (N.carrier j)) ∧
  (∀ i, N.root i ∈ (N.carrier i).verts ∧ N.arr i ⊆ (N.carrier i).verts ∧
    N.dep i ⊆ (N.carrier i).verts) ∧
  (∀ i, ∀ v ∈ N.arr i, Reachable (N.carrier i) v (N.root i)) ∧
  (∀ i, ∀ v ∈ N.dep i, Reachable (N.carrier i) (N.root i) v)

/-- Lines 5455-5457: "Consider a node system on `n` nodes, a set `𝒥 ⊆ {(i,j) ∈ [n]² | i ≠ j}`, and an
integer `g ≥ 1`. We call linkages `𝓒_{ij}`, one for each `(i,j) ∈ 𝒥`, pair linkages of order `g` for
`𝒥` if every `𝓒_{ij}` is an anchored `Dep_i`-`Arr_j`-linkage of order `g` (see `def:anchored`) whose
paths meet `𝕏` only at their ends. Different pair linkages may intersect."

Formalization: `IsPairLinkages D A N J g C` says that `g ≥ 1`, that the pairs of `J` have distinct
entries (the setting of the definition), and that for every `(i,j) ∈ J` the linkage `C (i,j)` is
anchored with respect to `A` (`IsAnchored`, "anchoring refers to `A`", line 5470), is a
`Dep_i`-`Arr_j`-linkage of `D` of order exactly `g`, and every vertex of every one of its paths that lies
in `𝕏` is the first or the last vertex of that path ("meet `𝕏` only at their ends"). No condition
relates different pair linkages. The values of `C` outside `J` are not used. -/
def IsPairLinkages {n : ℕ} (D : Digraph V) (A : Finset V) (N : NodeSystem V n)
    (J : Finset (Fin n × Fin n)) (g : ℕ) (C : Fin n × Fin n → Finset (List V)) : Prop :=
  1 ≤ g ∧ (∀ ij ∈ J, ij.1 ≠ ij.2) ∧
  ∀ ij ∈ J, IsAnchored D A (C ij) ∧ IsXYLinkage D (N.dep ij.1) (N.arr ij.2) (C ij) ∧
    (C ij).card = g ∧ ∀ Q ∈ C ij, ∀ v ∈ Q, v ∈ N.XX → StartsAt Q v ∨ EndsAt Q v

/-- `thm:pair-preparation` (line 5466): "let `𝒥 ⊆ {(i,j) ∈ [n]² | i ≠ j}` be such that each index occurs
in at most three pairs of `𝒥`". Formalization: the pairs of `J ⊆ Fin n × Fin n` have distinct entries,
and for every `h`, at most three pairs `(i,j) ∈ J` have `h ∈ {i, j}` (this reading of "occurs in" is
settled by line 5838: "each index occurs in at most three pairs of `𝒥`, and hence `2|𝒥| ≤ 3n`"). -/
def IsPrepPairSet (n : ℕ) (J : Finset (Fin n × Fin n)) : Prop :=
  (∀ ij ∈ J, ij.1 ≠ ij.2) ∧ ∀ h : Fin n, (J.filter (fun ij => ij.1 = h ∨ ij.2 = h)).card ≤ 3

/-- "a subgraph `H` is a cycle of `D`" (Section 3.1, line 3227: "A cycle is a subgraph with distinct
vertices `v₁,…,v_n`, where `n ≥ 2`, and the arcs `v₁v₂, …, v_{n-1}v_n, v_nv₁`"): there is a list
`C = [v₁, …, v_n]` with `IsCycle D C` whose subgraph `cycleGraph C` is `H`. Used for "the union `C_b` ...
is a cycle of `D`" (`lem:prep-cycles`) and "carriers are cycles" (`lem:prep-closed`). -/
def IsCycleSubgraph (D H : Digraph V) : Prop := ∃ C, IsCycle D C ∧ cycleGraph C = H

/-- Line 5613: "Following [Diestel17, Section 1.4], for an integer `q ≥ 1`, we say that a graph is
`q`-connected if it has more than `q` vertices and remains connected after the deletion of any set of
fewer than `q` vertices."

Formalization: for a subgraph `H` of a simple graph `G` (all graphs of Section 8 are finite and simple,
line 5504), `H` has more than `q` vertices, and for every set `X ⊆ V(H)` with fewer than `q` elements the
subgraph `H - X` is connected (Mathlib's `Subgraph.Connected`: non-empty and any two vertices joined by
a walk in `H - X`, as in Diestel's "connected"). Deleting a set `X` means deleting `X ∩ V(H)`, so
restricting to `X ⊆ V(H)` loses nothing. The paper uses the notion for `q ≥ 1` only; the statements
supply this. -/
def IsQConnected {W : Type} {G : SimpleGraph W} (H : G.Subgraph) (q : ℕ) : Prop :=
  q < H.verts.ncard ∧ ∀ X : Set W, X ⊆ H.verts → X.ncard < q → (H.deleteVerts X).Connected

/-! ### The parameters of `tab:prep-params` -/

/-- `tab:prep-params`, row (R1): "`δ₀ := 1/(2n)`". A rational number of the paper, here a real number
(`δ` is real in `def:entered`'s setting, `Paper.Defs.Density`). -/
noncomputable def prepDelta0 (n : ℕ) : ℝ := 1 / (2 * (n : ℝ))

/-- `tab:prep-params`, row (R1): "`γ₀ := γ(4w,δ₀)`", where `γ(w',δ')` is the value of `eq:gamma` at
`(w', L, δ')` with `L = ℓ + 4` (lines 5497-5498).

Formalization: the natural number `⌊γ(4w, δ₀)⌋`, with `γ(4w, δ₀) = densGamma (4w) (ℓ+4) δ₀`. The paper
states that `γ₀` is a positive integer (`lem:prep-size`); the claim `lem_prep_size.step_1` states that
`densGamma (4w) (ℓ+4) δ₀` equals this natural number, so the floor only converts the type. -/
noncomputable def prepGamma0 (n w ℓ : ℕ) : ℕ := ⌊densGamma (4 * w) (ℓ + 4) (prepDelta0 n)⌋₊

/-- `tab:prep-params`, row (R1): "`m := max(2g, w²γ₀²)`". -/
noncomputable def prepM (n g w ℓ : ℕ) : ℕ := max (2 * g) (w ^ 2 * prepGamma0 n w ℓ ^ 2)

/-- `tab:prep-params`, row (R2): "`N_I := 128 n γ₀ m`". -/
noncomputable def prepNI (n g w ℓ : ℕ) : ℕ := 128 * n * prepGamma0 n w ℓ * prepM n g w ℓ

/-- `tab:prep-params`, row (R2): "`ρ₀ := 1/(4N_I)`" (a rational number; here real). -/
noncomputable def prepRho0 (n g w ℓ : ℕ) : ℝ := 1 / (4 * (prepNI n g w ℓ : ℝ))

/-- `tab:prep-params`, row (R3): "`q₀ := n + g`". -/
def prepQ0 (n g : ℕ) : ℕ := n + g

/-- `tab:prep-params`, row (R3): "`r := 8 q₀ N_I`". -/
noncomputable def prepR (n g w ℓ : ℕ) : ℕ := 8 * prepQ0 n g * prepNI n g w ℓ

/-- `tab:prep-params`, row (R4): "`δ₁ := 1/(2r)`" (a rational number; here real). -/
noncomputable def prepDelta1 (n g w ℓ : ℕ) : ℝ := 1 / (2 * (prepR n g w ℓ : ℝ))

/-- `tab:prep-params`, row (R4): "`γ₁ := γ(4w,δ₁)`", at `L = ℓ + 4`. Formalization: the natural number
`⌊γ(4w, δ₁)⌋` (see `prepGamma0`; that `γ(4w, δ₁)` is this positive integer is `lem_prep_size.step_1`). -/
noncomputable def prepGamma1 (n g w ℓ : ℕ) : ℕ :=
  ⌊densGamma (4 * w) (ℓ + 4) (prepDelta1 n g w ℓ)⌋₊

/-- `tab:prep-params`, row (R5): "`F := w²γ₁²`". -/
noncomputable def prepF (n g w ℓ : ℕ) : ℕ := w ^ 2 * prepGamma1 n g w ℓ ^ 2

/-- `tab:prep-params`, row (R6): "`K₁ := 2γ₁F`". -/
noncomputable def prepK1 (n g w ℓ : ℕ) : ℕ := 2 * prepGamma1 n g w ℓ * prepF n g w ℓ

/-- `tab:prep-params`, row (R6): "`n_g := 8rK₁`". -/
noncomputable def prepNg (n g w ℓ : ℕ) : ℕ := 8 * prepR n g w ℓ * prepK1 n g w ℓ

/-- `tab:prep-params`, row (R6): "`Σ := 2F(K₁+2)`". -/
noncomputable def prepSigma (n g w ℓ : ℕ) : ℕ := 2 * prepF n g w ℓ * (prepK1 n g w ℓ + 2)

/-- `tab:prep-params`, row (R6): "`N_p(n,g,w,ℓ) := n_gΣ`", the threshold of `thm:pair-preparation`.
"Parameters of the preparation, computed from the free inputs `n`, `g`, `w`, and `ℓ`, with `L = ℓ+4`."
-/
noncomputable def prepNp (n g w ℓ : ℕ) : ℕ := prepNg n g w ℓ * prepSigma n g w ℓ

/-! ### The standing assumptions of Sections 8.1-8.4 -/

/-- The inputs of the construction of Section 8: the path `P`, the set `A`, and the integers `n`, `g`,
`w`, `ℓ` ("Throughout this section, let `𝒥,n,g,w,ℓ` be as in `thm:pair-preparation`", line 5497; "Let
`P` be a path of `D`, and let `A ⊆ V(P)` be a linked set of `D`", line 5550). The set `𝒥` is kept
separately, since its type depends on `n`. -/
structure PrepInput (V : Type) where
  /-- The path `P`. -/
  P : List V
  /-- The linked set `A ⊆ V(P)`. -/
  A : Finset V
  /-- The number `n ≥ 2` of nodes. -/
  n : ℕ
  /-- The order `g ≥ 1` of the pair linkages. -/
  g : ℕ
  /-- The width `w ≥ 1`. -/
  w : ℕ
  /-- The length `ℓ ≥ 1`. -/
  ℓ : ℕ

namespace PrepInput

variable (I : PrepInput V)

/-- `γ₀` of row (R1) at the inputs of `I`. -/
noncomputable def gamma0 : ℕ := prepGamma0 I.n I.w I.ℓ
/-- `m` of row (R1). -/
noncomputable def m : ℕ := prepM I.n I.g I.w I.ℓ
/-- `N_I` of row (R2). -/
noncomputable def NI : ℕ := prepNI I.n I.g I.w I.ℓ
/-- `q₀` of row (R3). -/
def q0 : ℕ := prepQ0 I.n I.g
/-- `r` of row (R3). -/
noncomputable def r : ℕ := prepR I.n I.g I.w I.ℓ
/-- `γ₁` of row (R4). -/
noncomputable def gamma1 : ℕ := prepGamma1 I.n I.g I.w I.ℓ
/-- `F` of row (R5). -/
noncomputable def F : ℕ := prepF I.n I.g I.w I.ℓ
/-- `K₁` of row (R6). -/
noncomputable def K1 : ℕ := prepK1 I.n I.g I.w I.ℓ
/-- `n_g` of row (R6). -/
noncomputable def ng : ℕ := prepNg I.n I.g I.w I.ℓ
/-- `Σ` of row (R6). -/
noncomputable def Sigma : ℕ := prepSigma I.n I.g I.w I.ℓ
/-- `N = N_p(n,g,w,ℓ)` of row (R6) (line 5549: "Let `N = N_p(n,g,w,ℓ)`"). -/
noncomputable def Np : ℕ := prepNp I.n I.g I.w I.ℓ
/-- `δ₀` of row (R1) (real). -/
noncomputable def delta0 : ℝ := prepDelta0 I.n
/-- `ρ₀` of row (R2) (real). -/
noncomputable def rho0 : ℝ := prepRho0 I.n I.g I.w I.ℓ
/-- `δ₁` of row (R4) (real). -/
noncomputable def delta1 : ℝ := prepDelta1 I.n I.g I.w I.ℓ

end PrepInput

/-- The standing assumptions of Sections 8.1-8.4 (lines 5497, 5548-5552), with those of
`thm:pair-preparation` that they refer to: "Let `n ≥ 2` and `g,w,ℓ ≥ 1` be integers, and let
`𝒥 ⊆ {(i,j) ∈ [n]² | i ≠ j}` be such that each index occurs in at most three pairs of `𝒥`" (line
5466); "Let `N = N_p(n,g,w,ℓ)` ... Let `P` be a path of `D`, and let `A ⊆ V(P)` be a linked set of `D`
with `|A| ≥ N`, as in `thm:pair-preparation`. As in that theorem, anchoring refers to `A`. Moreover, we
assume that `D` contains no good path of well-linked sets of width `w` and length `ℓ`."

Formalization: the integer ranges; `J` as in `IsPrepPairSet`; `P` is a path of `D`; `A ⊆ V(P)`; `A` is a
linked set of `D`; `N_p(n,g,w,ℓ) ≤ |A|`; and `¬ HasGoodWLPath D w ℓ`. Anchoring refers to `I.A`
(the statements use `IsAnchored D I.A`). -/
def IsPrepStanding (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)) : Prop :=
  2 ≤ I.n ∧ 1 ≤ I.g ∧ 1 ≤ I.w ∧ 1 ≤ I.ℓ ∧ IsPrepPairSet I.n J ∧
  IsPath D I.P ∧ I.A ⊆ I.P.toFinset ∧ IsLinkedSet D I.A ∧ I.Np ≤ I.A.card ∧
  ¬ HasGoodWLPath D I.w I.ℓ

/-! ### Segments and blocks (Section 8.1, lines 5554-5558) -/

/-- "the vertices of `A` along `P`" (line 5554): the list of the vertices of `P` that lie in `A`, in
their order on `P`. -/
def aAlong (P : List V) (A : Finset V) : List V := P.filter (fun v => v ∈ A)

/-- The subpath of `P` from the `k`-th to the `k'`-th vertex of `A` along `P` (counted from `0`), that
is, `P[x, y]` for `x` the `k`-th and `y` the `k'`-th entry of `aAlong P A` (Section 3.1: "`Q[u,v]`
denotes the subpath of `Q` from `u` to `v`", core `subpath`). The value `[]` when one of these entries
does not exist is not used. -/
def spanA (P : List V) (A : Finset V) (k k' : ℕ) : List V :=
  match (aAlong P A)[k]?, (aAlong P A)[k']? with
  | some x, some y => subpath P x y
  | _, _ => []

namespace PrepInput

variable (I : PrepInput V)

/-- Lines 5554-5555: "We begin by dividing the first `N = n_gΣ` vertices of `A` along `P` into `n_g`
consecutive groups of `Σ = 2F(K₁+2)` vertices. The subpath of `P` from the first to the last vertex of
group `i` is the segment `W_i`."

Formalization: group `i` (for `0 ≤ i < n_g`, the paper's group `i + 1`) consists of the vertices of `A`
at the positions `iΣ, …, (i+1)Σ - 1` of `aAlong P A`, and the segment is `P[x, y]` for the first vertex
`x` and the last vertex `y` of the group. -/
def seg (i : ℕ) : List V := spanA I.P I.A (i * I.Sigma) ((i + 1) * I.Sigma - 1)

/-- Line 5556: "We subdivide each group `i` into `K₁+2` consecutive subgroups of `2F` vertices, and the
subpaths of `P` that they span are, in order, the blocks `X_{i,0},…,X_{i,K₁+1}` of `W_i`."

Formalization: `block i j` (for `0 ≤ j ≤ K₁ + 1`, the paper's numbering) is the subpath of `P` from the
first to the last vertex of the `j`-th subgroup of group `i`, which consists of the vertices of `A` at
the positions `iΣ + 2Fj, …, iΣ + 2F(j+1) - 1` of `aAlong P A`. -/
def block (i j : ℕ) : List V :=
  spanA I.P I.A (i * I.Sigma + j * (2 * I.F)) (i * I.Sigma + (j + 1) * (2 * I.F) - 1)

/-- Lines 5563-5567: "Let `𝓠*_i = {W_{i'} | i' ∈ [n_g] ∖ {i}} ∪ {X_{i,j} | j ∈ [K₁]}` be the family of the
other segments and of the inner blocks of `W_i`." (The inner blocks are `X_{i,1},…,X_{i,K₁}`, line
5562.) -/
def Qstar (i : ℕ) : Finset (List V) :=
  ((Finset.range I.ng).erase i).image I.seg ∪ (Finset.Icc 1 I.K1).image (I.block i)

/-- Line 5576: "the set `Bad_i` of the indices `i' ∈ [n_g] ∖ {i}` such that `W_{i'}` meets at least
`F/r` paths of `𝓛_i`". Here `L` is the back-linkage `𝓛_i` of `W_i`. "Meets at least `F/r` paths" is
`F ≤ r · k` for the number `k` of paths of `𝓛_i` that `W_{i'}` meets (equivalent since `r > 0` under
the standing assumptions; no division). -/
def badSet (i : ℕ) (L : Finset (List V)) : Finset ℕ :=
  ((Finset.range I.ng).erase i).filter (fun i' => I.F ≤ I.r * meetCount (I.seg i') L)

/-- Line 5579 (`par:prep-select`): "Let `Θ` be the graph on `[n_g]` in which distinct `i,i'` are
adjacent if `i' ∈ Bad_i` or `i ∈ Bad_{i'}`." Here `L i` is the back-linkage of `W_i`. Formalization:
Mathlib's `SimpleGraph.fromRel` on `Fin n_g`, whose adjacency is `i ≠ i' ∧ (i' ∈ Bad_i ∨ i ∈ Bad_{i'})`.
-/
def Theta (L : ℕ → Finset (List V)) : SimpleGraph (Fin I.ng) :=
  SimpleGraph.fromRel (fun a b => b.val ∈ I.badSet a.val (L a.val))

end PrepInput

/-- "the subpath of `Q` strictly before `X`" (line 5586, for a subpath `X` of `Q`): the vertices of `Q`
before the first vertex of `X`, that is, `Q[st(Q), u]` for the predecessor `u` of `st(X)` on `Q` (empty if
`st(X) = st(Q)`). The value for `X = []` is not used. -/
def partBefore (Q X : List V) : List V :=
  match X.head? with
  | some x => Q.take (Q.idxOf x)
  | none => Q

/-- "the subpath of `Q` strictly after `X`" (line 5586, for a subpath `X` of `Q`): the vertices of `Q`
after the last vertex of `X`. The value for `X = []` is not used. -/
def partAfter (Q X : List V) : List V :=
  match X.getLast? with
  | some y => Q.drop (Q.idxOf y + 1)
  | none => Q

/-! ### Light blocks, chosen segments and ears (Section 8.1, lines 5560-5601) -/

namespace PrepInput

variable (I : PrepInput V)

/-- Lines 5586-5587: "For `i ∈ [r]`, let `W_i^-` and `W_i^+` be the subpaths of `W_i` strictly before and
strictly after its light block `X_i`." Here for the segment `W_i` and the block `X_{i,j}` taken as light
block: `Wminus i j` is the part of `W_i` strictly before `X_{i,j}`. -/
def Wminus (i j : ℕ) : List V := partBefore (I.seg i) (I.block i j)

/-- See `Wminus`: `Wplus i j` is the part of `W_i` strictly after the block `X_{i,j}`. -/
def Wplus (i j : ℕ) : List V := partAfter (I.seg i) (I.block i j)

end PrepInput

/-- Line 5570: "By `lem:reroute-exists`, we reroute the linkage of order `2F` found above to a
`𝓠*_i`-minimal linkage `𝓛_i` of order `2F` with the same sets of starts and ends, and we call `𝓛_i` the
back-linkage of `W_i`." The linkage found above is "a linkage of order `2F` from `A ∩ V(X_{i,K₁+1})` to
`A ∩ V(X_{i,0})`" (line 5561).

Formalization: `L` is a linkage of `D` of order `2F` with `st(𝓛_i) = A ∩ V(X_{i,K₁+1})` and
`en(𝓛_i) = A ∩ V(X_{i,0})` (the starts and ends of the linkage found above are these whole sets, by
`obs:full-linkage`), and `L` is `𝓠*_i`-minimal (`IsLinkMinimal`, `def:minimal`). That `𝓛_i` lies in the
union of the original linkage and `D(𝓠*_i)` is not recorded (no later step uses it). The back-linkage is
a choice: every linkage with these properties is admitted. -/
def IsBackLinkage (D : Digraph V) (I : PrepInput V) (i : ℕ) (L : Finset (List V)) : Prop :=
  IsLinkage D L ∧ L.card = 2 * I.F ∧ starts L = I.A ∩ (I.block i (I.K1 + 1)).toFinset ∧
  ends L = I.A ∩ (I.block i 0).toFinset ∧ IsLinkMinimal (I.Qstar i) L

/-- The choices made in Section 8.1: the back-linkages `𝓛_i` (`backLink i`, for `0 ≤ i < n_g`), the
light blocks (`light i = j` means that `X_{i,j}` is the light block of `W_i`), the chosen segments
(`chosen t`, for `0 ≤ t < r`, is the index in `[n_g]` of the segment renumbered `t`, line 5582: "we
renumber the chosen segments, their blocks, and their back-linkages by `[r]`"), and the sets of ears
(`ears t = Ear_t`, for the chosen segment `t`). The conditions are `IsPrepData`. -/
structure PrepData (V : Type) where
  /-- The back-linkages `𝓛_i`. -/
  backLink : ℕ → Finset (List V)
  /-- The index `j ∈ [K₁]` of the light block `X_i = X_{i,j}` of `W_i`. -/
  light : ℕ → ℕ
  /-- The renumbering of the chosen segments: chosen segment `t` is `W_{chosen t}`. -/
  chosen : ℕ → ℕ
  /-- The sets `Ear_t` of ears of the chosen segments. -/
  ears : ℕ → Finset (List V)

namespace PrepInput

variable (I : PrepInput V)

/-- Back-linkages for all segments: `∀ i < n_g, IsBackLinkage D I i (L i)` (line 5570). -/
def IsBackLinkages (D : Digraph V) (L : ℕ → Finset (List V)) : Prop :=
  ∀ i < I.ng, IsBackLinkage D I i (L i)

/-- Line 5575: "one of the `K₁` blocks `X_{i,1},…,X_{i,K₁}` meets fewer than `F/r` paths of `𝓛_i`, and we
choose such a block as the light block `X_i`." Formalization: for every `i < n_g`, `1 ≤ lb i ≤ K₁` and
`X_{i, lb i}` meets fewer than `F/r` paths of `𝓛_i` (`r · k < F` for the number `k` of these paths). -/
def IsLightChoice (L : ℕ → Finset (List V)) (lb : ℕ → ℕ) : Prop :=
  ∀ i < I.ng, 1 ≤ lb i ∧ lb i ≤ I.K1 ∧ I.r * meetCount (I.block i (lb i)) (L i) < I.F

/-- Line 5582: "We choose `r` indices of this independent set, none of which is bad for another, and we
renumber the chosen segments, their blocks, and their back-linkages by `[r]`." Formalization: `σ` maps
`0, …, r-1` injectively into `0, …, n_g - 1`, and for distinct `s, t < r`, `σ t ∉ Bad_{σ s}` ("none of
which is bad for another"; this is the independence in `Θ`). -/
def IsSegmentChoice (L : ℕ → Finset (List V)) (σ : ℕ → ℕ) : Prop :=
  (∀ t < I.r, σ t < I.ng) ∧
  ∀ s < I.r, ∀ t < I.r, s ≠ t → σ s ≠ σ t ∧ σ t ∉ I.badSet (σ s) (L (σ s))

/-- Line 5590: "For each `i ∈ [r]`, we discard from `𝓛_i` the paths that meet `X_i` or another chosen
segment." `remaining L lb σ t` is the set of the paths of the back-linkage of the chosen segment `t` that
have no vertex on its light block and no vertex on the chosen segments `s ≠ t`. -/
def remaining (L : ℕ → Finset (List V)) (lb σ : ℕ → ℕ) (t : ℕ) : Finset (List V) :=
  (L (σ t)).filter (fun Q => Disjoint Q.toFinset (I.block (σ t) (lb (σ t))).toFinset ∧
    ∀ s < I.r, s ≠ t → Disjoint Q.toFinset (I.seg (σ s)).toFinset)

/-- Line 5594: "The trims of the remaining paths from `V(W_i^+)` to `V(W_i^-)` (see `def:trim`) are the
ears of `W_i`, and we fix a set `Ear_i` of `F` of them." Formalization: for every chosen segment `t < r`,
`E t` has `F` elements, each the trim (`trim`, `def:trim`, from `Paper.Defs.Prelim`) from `V(W_t^+)` to
`V(W_t^-)` of a remaining path. -/
def IsEarChoice (L : ℕ → Finset (List V)) (lb σ : ℕ → ℕ) (E : ℕ → Finset (List V)) : Prop :=
  ∀ t < I.r, (E t).card = I.F ∧ ∀ e ∈ E t, ∃ Q ∈ I.remaining L lb σ t,
    e = trim Q (I.Wplus (σ t) (lb (σ t))).toFinset (I.Wminus (σ t) (lb (σ t))).toFinset

/-- Line 5604 (`par:prep-ear-graph`): "Let `Ξ` be the graph on `[r]` in which distinct `i,j` are adjacent
if at least `ρ₀F²` pairs of ears in `Ear_i × Ear_j` meet." Formalization: Mathlib's `SimpleGraph.fromRel`
on `Fin r`; with `ρ₀ = 1/(4N_I)`, "at least `ρ₀F²` pairs meet" is `F² ≤ 4N_I · k` for the number `k` of
pairs `(e, e') ∈ Ear_i × Ear_j` with a common vertex (`meetPairs`). The relation is symmetric, so the
symmetrization in `fromRel` adds nothing; `fromRel` contributes the condition `s ≠ t` (the paper's
"distinct `i,j`"). -/
def Xi (E : ℕ → Finset (List V)) : SimpleGraph (Fin I.r) :=
  SimpleGraph.fromRel (fun s t => I.F ^ 2 ≤ 4 * I.NI * (meetPairs (E s.val) (E t.val)).card)

end PrepInput

/-- The construction of Section 8.1 (lines 5554-5601) with its choices: back-linkages for all segments,
a light block in every segment, `r` chosen segments none of which is bad for another, and a set of `F`
ears for every chosen segment. `IsPrepData D I d` collects the conditions imposed on the choices; all
other objects of Section 8.1 (segments, blocks, `𝓠*_i`, `Bad_i`, `Θ`, `W_i^±`, `𝕎`, `Ξ`) are determined
by `I` and `d`. -/
def IsPrepData (D : Digraph V) (I : PrepInput V) (d : PrepData V) : Prop :=
  I.IsBackLinkages D d.backLink ∧ I.IsLightChoice d.backLink d.light ∧
  I.IsSegmentChoice d.backLink d.chosen ∧ I.IsEarChoice d.backLink d.light d.chosen d.ears

namespace PrepData

variable (I : PrepInput V) (d : PrepData V)

/-- The chosen segment `t` (the paper's `W_t` after the renumbering of line 5582): `W_{σ(t)}`. -/
def cseg (t : ℕ) : List V := I.seg (d.chosen t)

/-- The light block `X_t` of the chosen segment `t`. -/
def lightBlock (t : ℕ) : List V := I.block (d.chosen t) (d.light (d.chosen t))

/-- The block `X_{t,j}` of the chosen segment `t`. -/
def cblock (t j : ℕ) : List V := I.block (d.chosen t) j

/-- `W_t^-` for the chosen segment `t`: the part of `W_t` strictly before its light block `X_t`. -/
def wminus (t : ℕ) : List V := I.Wminus (d.chosen t) (d.light (d.chosen t))

/-- `W_t^+` for the chosen segment `t`: the part of `W_t` strictly after its light block `X_t`. -/
def wplus (t : ℕ) : List V := I.Wplus (d.chosen t) (d.light (d.chosen t))

/-- Line 5585: "For `U ⊆ [r]`, let `𝕎(U) = ⋃_{i ∈ U} V(W_i)` be the set of the vertices of the chosen
segments with indices in `U`". Here `U ⊆ Fin r` (the paper's `[r]`). -/
def WW (U : Finset (Fin I.r)) : Finset V := U.biUnion (fun t => (d.cseg I t.val).toFinset)

/-- Line 5585: "... and let `𝕎 = 𝕎([r])`." -/
def WWall : Finset V := d.WW I Finset.univ

/-- The graph `Ξ` on `[r]` of the ears of `d`. -/
noncomputable def Xi : SimpleGraph (Fin I.r) := I.Xi d.ears

end PrepData

/-! ### The cycles of `lem:prep-cycles` and the objects of the proof of `lem:prep-closed` -/

/-- `lem:prep-cycles` (line 5701): "the union `C_b` of `P[en(e_b),st(e_b)]` and `e_b`". Formalization:
for a list `e` with first vertex `x` and last vertex `y`, the union (`Digraph.union`, vertex set and arc
set the unions) of the subgraphs formed by the subpath `P[y, x]` of `P` and by `e`. The value for
`e = []` is not used. -/
def earCycleGraph (P e : List V) : Digraph V :=
  match e.head?, e.getLast? with
  | some x, some y => (listGraph (subpath P y x)).union (listGraph e)
  | _, _ => Digraph.empty

/-- Proof of `lem:prep-closed` (lines 5738-5739): "let `s_b = st(e_b)`, and let `s_b^-` be its predecessor
on `P`. We cut `C_b` at the arc of `P` entering `s_b` and obtain the path `X'_b = C_b[s_b,s_b^-]`".

Formalization: the traversal of `C_b` from `s_b`: first `e_b` from `s_b` to `en(e_b)`, then `P` from
`en(e_b)` up to the predecessor `s_b^-` of `s_b`, that is, the list `e_b ++ (P[en(e_b), s_b] without its
first and its last vertex)`. The value for `e = []` is not used. -/
def cutCycle (P e : List V) : List V :=
  match e.head?, e.getLast? with
  | some x, some y => e ++ ((subpath P y x).dropLast).tail
  | _, _ => []

/-- The labels of the events of the proof of `lem:prep-closed` (lines 5832-5835): "the events
`π(i) = π(j)` for `i < j`, which we call collisions, and, for `(i,j) ∈ 𝒥` and `k ∉ {i,j}`, the heavy
events". A label `(i, j, none)` with `i < j` is the collision of `i` and `j`; a label `(i, j, some k)`
with `(i,j) ∈ J` and `k ∉ {i, j}` is the heavy event of `(i,j)` and `k`. -/
def prepEventLabels (n : ℕ) (J : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n × Option (Fin n)) :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2)).image
      (fun ij => (ij.1, ij.2, none)) ∪
    ((J ×ˢ (Finset.univ : Finset (Fin n))).filter (fun x => x.2 ≠ x.1.1 ∧ x.2 ≠ x.1.2)).image
      (fun x => (x.1.1, x.1.2, some x.2))

/-- The variables that an event of the proof of `lem:prep-closed` is defined from (lines 5837-5839: "Each
variable occurs in ... events", "Every event is determined by at most three variables"): `{i, j}` for
the collision of `i` and `j`, and `{i, j, k}` for the heavy event of `(i,j)` and `k`. A variable is a
value `π(i)`, identified with its node `i`. -/
def prepEventVars {n : ℕ} : Fin n × Fin n × Option (Fin n) → Finset (Fin n)
  | (i, j, none) => {i, j}
  | (i, j, some k) => {i, j, k}

/-- The events of the proof of `lem:prep-closed` (lines 5831-5835), as sets of selections
`π : [n] → I'`: the collision `{π | π(i) = π(j)}`, and the heavy event
`{π | π(i) ≠ π(j) and π(k) ∈ 𝓗_{π(i)π(j)}}` ("`π(i) ≠ π(j)` and `π(k) ∈ 𝓗_{π(i)π(j)}`"). Here `H b c`
is the set `𝓗_{bc}` and `I'` is a set of indices in `Fin r`. -/
def prepEventSet {n r : ℕ} (I' : Finset (Fin r)) (H : Fin r → Fin r → Finset (Fin r)) :
    Fin n × Fin n × Option (Fin n) → Set (Fin n → I')
  | (i, j, none) => {π | π i = π j}
  | (i, j, some k) => {π | π i ≠ π j ∧ (π k).val ∈ H (π i).val (π j).val}

/-- Line 5831: "For every `i ∈ [n]`, we choose `π(i) ∈ I'` independently and uniformly at random."
Formalization: the probability measure on the selections `π : Fin n → I'` that is the product of the
uniform probability measures on `I'` (Mathlib's `Measure.pi` of `uniformOn Set.univ`). -/
noncomputable def prepSelectionMeasure (n : ℕ) {r : ℕ} (I' : Finset (Fin r)) :
    Measure (Fin n → I') :=
  Measure.pi (fun _ => uniformOn (Set.univ : Set I'))

/-- The finite probability space of the proof of `lem:prep-cycles` (line 5705): "For every `i ∈ I`, we
choose an ear `e_i ∈ Ear_i` independently and uniformly at random." Formalization: the finite set of the
choice functions `ω : Fin r → List V` with `ω b ∈ Ear_b` for `b ∈ S` (and `ω b = []`, a fixed dummy
value, for `b ∉ S`); the uniform distribution on this set is the product of the uniform distributions on
the sets `Ear_b`, `b ∈ S`. Probabilities are proportions of this set, and expectations are averages over
it. -/
def PrepData.earChoices (I : PrepInput V) (d : PrepData V) (S : Finset (Fin I.r)) :
    Finset (Fin I.r → List V) :=
  Fintype.piFinset (fun b => if b ∈ S then d.ears b.val else {[]})

/-- Proof of `lem:prep-cycles` (line 5707): "the ... pairs of indices whose chosen ears meet". For a
choice `ω`, the pairs `(b, c)` of indices of `S` with `b < c` (each unordered pair once) such that the
chosen ears `ω b` and `ω c` have a common vertex. -/
def earMeetPairs {r : ℕ} (S : Finset (Fin r)) (ω : Fin r → List V) : Finset (Fin r × Fin r) :=
  (S ×ˢ S).filter (fun bc => bc.1 < bc.2 ∧ ∃ v ∈ ω bc.1, v ∈ ω bc.2)

/-- The conclusion of `lem:prep-cycles` (lines 5700-5701) for a set `S'` (the lemma's `I'`) and a choice
`e` of ears: "ears `e_b ∈ Ear_b`, `b ∈ I'`, such that, for every `b ∈ I'`, the union `C_b` of
`P[en(e_b),st(e_b)]` and `e_b` is a cycle of `D` that contains `X_b`, and the cycles `C_b`, `b ∈ I'`, are
pairwise disjoint." Formalization: for `b ∈ S'`, `e b ∈ Ear_b`, `C_b = earCycleGraph P (e b)` is a cycle
of `D` (`IsCycleSubgraph`), and the light block `X_b` (as the subgraph formed by the path) is a subgraph
of `C_b` ("contains `X_b`"); distinct `b, c ∈ S'` give vertex-disjoint `C_b`, `C_c`. -/
def PrepData.IsEarCycleFamily (D : Digraph V) (I : PrepInput V) (d : PrepData V)
    (S' : Finset (Fin I.r)) (e : Fin I.r → List V) : Prop :=
  (∀ b ∈ S', e b ∈ d.ears b.val ∧ IsCycleSubgraph D (earCycleGraph I.P (e b)) ∧
    (listGraph (d.lightBlock I b.val)).IsSubgraph (earCycleGraph I.P (e b))) ∧
  ∀ b ∈ S', ∀ c ∈ S', b ≠ c → VDisjoint (earCycleGraph I.P (e b)) (earCycleGraph I.P (e c))

/-- Proof of `lem:prep-closed` (line 5740): "`𝓩 = {X'_b | b ∈ I'}`", the set of the paths
`X'_b = cutCycle P e_b`. -/
def zLink {r : ℕ} (P : List V) (S' : Finset (Fin r)) (e : Fin r → List V) : Finset (List V) :=
  S'.image (fun b => cutCycle P (e b))

/-- Proof of `lem:prep-closed` (line 5745): "we can choose a portal set `A_b ⊆ A ∩ V(X_b)` of size `m` on
every cycle." `IsPortalChoice I d S' Ab` says that for every `b ∈ S'`, `Ab b ⊆ A ∩ V(X_b)` and
`|Ab b| = m`. -/
def PrepData.IsPortalChoice (I : PrepInput V) (d : PrepData V) (S' : Finset (Fin I.r))
    (Ab : Fin I.r → Finset V) : Prop :=
  ∀ b ∈ S', Ab b ⊆ I.A ∩ (d.lightBlock I b.val).toFinset ∧ (Ab b).card = I.m

/-- Proof of `lem:prep-closed` (lines 5821-5822): "For every `b ≠ c` in `I'`, ... a `𝓩`-minimal
`A_b`-`A_c`-linkage `𝓡_{bc}` of order `m`. We fix these linkages before selecting the nodes."
`IsPortalLinkages D I S' e Ab Rl` says that for distinct `b, c ∈ S'`, `Rl b c` is an `A_b`-`A_c`-linkage of
`D` of order `m` that is `𝓩`-minimal (`IsLinkMinimal`, with `𝓩 = zLink P S' e`). -/
def IsPortalLinkages (D : Digraph V) (I : PrepInput V) (S' : Finset (Fin I.r))
    (e : Fin I.r → List V) (Ab : Fin I.r → Finset V)
    (Rl : Fin I.r → Fin I.r → Finset (List V)) : Prop :=
  ∀ b ∈ S', ∀ c ∈ S', b ≠ c → IsXYLinkage D (Ab b) (Ab c) (Rl b c) ∧ (Rl b c).card = I.m ∧
    IsLinkMinimal (zLink I.P S' e) (Rl b c)

/-- Proof of `lem:prep-closed` (line 5823): "Let `𝓗_{bc}` be the set of the indices `d` for which `X'_d`
meets at least `δ₀m` paths of `𝓡_{bc}`." Formalization: the indices `d ∈ S'` such that `X'_d` meets at
least `m/(2n)` paths of `Rl b c` (`δ₀ = 1/(2n)`), written `m ≤ 2n · k` for the number `k` of these paths
(no division; `n ≥ 2` under the standing assumptions). -/
def PrepInput.heavySet (I : PrepInput V) (S' : Finset (Fin I.r)) (e : Fin I.r → List V)
    (Rl : Fin I.r → Fin I.r → Finset (List V)) (b c : Fin I.r) : Finset (Fin I.r) :=
  S'.filter (fun x => I.m ≤ 2 * I.n * meetCount (cutCycle I.P (e x)) (Rl b c))

/-- Proof of `lem:prep-closed` (line 5847): "Given `(i,j) ∈ 𝒥`, we delete from `𝓡_{π(i)π(j)}` every path
that meets a selected cycle other than `D_i` and `D_j`." For the selection `π` (as indices in `Fin r`)
and the linkage `R = 𝓡_{π(i)π(j)}`, `closedDeleted I e π R i j` is the set of the paths of `R` that have a
vertex on `C_{π(k)}` for some node `k ∉ {i, j}`. -/
def PrepInput.closedDeleted (I : PrepInput V) (e : Fin I.r → List V) (π : Fin I.n → Fin I.r)
    (R : Finset (List V)) (i j : Fin I.n) : Finset (List V) :=
  R.filter (fun Q => ∃ k, k ≠ i ∧ k ≠ j ∧ ∃ v ∈ Q, v ∈ (earCycleGraph I.P (e (π k))).verts)

/-- The setting of the proof of `lem:prep-closed` after its first step (lines 5729, 5734-5735): the
standing assumptions (`IsPrepStanding`), the construction of Section 8.1 (`IsPrepData`), "Let
`I ⊆ [r]` be an independent set of `Ξ` with `|I| = 2N_I`" (here `S`), and "By `lem:prep-cycles`, there
are ears and cycles as in its statement, indexed by a set `I'` with `|I'| ≥ N_I`" (here `S' ⊆ S` and the
ears `e b`, with the properties of `PrepData.IsEarCycleFamily`). -/
def IsClosedSetting (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V) : Prop :=
  IsPrepStanding D I J ∧ IsPrepData D I d ∧ (∀ a ∈ S, ∀ b ∈ S, ¬ (d.Xi I).Adj a b) ∧
  S.card = 2 * I.NI ∧ S' ⊆ S ∧ I.NI ≤ S'.card ∧ d.IsEarCycleFamily D I S' e

/-- The setting of the proof of `lem:prep-open-system` after its first step (lines 5647-5648): the
standing assumptions, the construction of Section 8.1, "Let `Ξ'` be a `q₀`-connected subgraph of `Ξ`"
and "we can choose an `n`-element set `U = {u₁,…,u_n} ⊆ V(Ξ')`" (here the injective map `u` from the nodes
`Fin n` to `V(Ξ') ⊆ Fin r`, `U` being its image). -/
def IsOpenSetting (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r) : Prop :=
  IsPrepStanding D I J ∧ IsPrepData D I d ∧ IsQConnected Ξ' I.q0 ∧ Function.Injective u ∧
  ∀ h, u h ∈ Ξ'.verts

/-- Source notion of `Paper.Cited.Mader72_kor_1` (W. Mader, *Existenz n-fach zusammenhängender
Teilgraphen in Graphen genügend großer Kantendichte*, Abh. Math. Sem. Univ. Hamburg 37 (1972), p. 86):
"Ein Graph `G` heißt `n`-fach zusammenhängend, wenn zwischen je
zwei Ecken des Graphen `n` bis auf die gemeinsamen Endpunkte disjunkte Wege existieren und `|G| > 1` ist,
falls `n ≥ 2`." ("A graph `G` is called `n`-fold connected if between any two vertices of the graph there
are `n` paths that are disjoint except for their common end vertices, and `|G| > 1` if `n ≥ 2`.")

Formalization, for a subgraph `H` of a simple graph: if `n ≥ 2` then `H` has more than one vertex; and
for any two distinct vertices `u, v` of `H` there are `n` distinct paths of `H` from `u` to `v` (an
injective family `Fin n → H.Walk u v` of paths) any two of which have no common vertex other than `u`
and `v`. Reading: "zwischen je zwei Ecken" is read for distinct vertices (paths between a vertex and
itself are trivial). Used only in `Paper.Cited`. -/
def IsMaderConnected {W : Type} {G : SimpleGraph W} (H : G.Subgraph) (n : ℕ) : Prop :=
  (2 ≤ n → 1 < H.verts.ncard) ∧
  ∀ u v : H.verts, u ≠ v → ∃ ps : Fin n → H.coe.Walk u v, Function.Injective ps ∧
    (∀ i, (ps i).IsPath) ∧
    ∀ i j, i ≠ j → ∀ x ∈ (ps i).support, x ∈ (ps j).support → x = u ∨ x = v

end

end Paper.Defs
