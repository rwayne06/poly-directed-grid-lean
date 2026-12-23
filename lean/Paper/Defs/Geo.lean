import Paper.Defs.Digraph
import Paper.Defs.Density
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.List
import Mathlib.Data.Finset.Max

/-!
# Co-geodesic linkages: vertex lengths, distances, tight arcs, the common geodesic system, the
parameters of the geodesic dense lemma (Section 9, `sec:geo`, lines 5907-6199)

Distances take values in `ℝ ∪ {∞}`, which is `WithTop ℝ` here: every real number is less than `⊤`,
and a sum with a summand `⊤` is `⊤`, as in `def:geo` ("We compute in `ℝ ∪ {∞}`: every real number is
less than `∞`, and a sum with a summand `∞` is `∞`"). The `ω`-length of a walk is always a real
number (`ω` is real-valued), and so is every quantity `ω(Q) - ω(v)`; the value `⊤` arises only as the
minimum over an empty set of paths ("the value is `∞` if there is no such path").
-/

namespace Paper.Defs

variable {V : Type} [DecidableEq V]

/-- Section 9 (`sec:geo`), line 5920: "We call a function `ω : V(G) → (0,∞)` a vertex length, and the
letter `ω` always denotes a vertex length."

Formalization: `ω` is a real function on the ambient vertex type whose values at the vertices of `G`
are positive; its values outside `V(G)` are never used (every walk of `G` consists of vertices of
`G`). The codomain `(0,∞)` is the set of positive reals, so `ω` never takes the value `∞`. -/
def IsVertexLength (G : Digraph V) (ω : V → ℝ) : Prop := ∀ v ∈ G.verts, 0 < ω v

/-- `def:geo`, line 5926: "The `ω`-length of a walk `Q = (v₀, …, v_m)` in `G` is
`ω(Q) = ∑_{i=0}^m ω(v_i)`, where every occurrence of a vertex is counted."

Formalization: the sum of `ω` over the entries of the list `Q`, with multiplicity. It is a real
number. -/
def omegaLength (ω : V → ℝ) (Q : List V) : ℝ := (Q.map ω).sum

/-- `def:geo`, line 5936: "Otherwise, the minimum exists, since `G` is finite and hence has finitely
many paths." A digraph has finitely many paths: every path is a list without repetition whose entries
lie in the finite set `V(G)`, hence an enumeration of a subset of `V(G)`.

This is the well-definedness obligation of `pathsOf`: Lean forms the finite set of all paths only from
a proof that this set is finite, so the proof sits here, next to the definition. The paper's
assertion that `G` "has finitely many paths" is also stated as the claim
`Paper.Statements.def_geo.paths_finite`, and the existence of the minima as
`Paper.Statements.def_geo.min_exists`. The proof of that claim, `Paper.Proofs.def_geo.paths_finite`, is
an application of this theorem (the proof rule allows the use of `Paper.Defs`): the well-definedness
obligation of `pathsOf` coincides with the claim. The claim has no hypotheses and its proof uses no
other claim, so no dependency is hidden. One other definition of `Paper.Defs` proves part of the content
of a claim: the `loopless` field of `H3` (`Paper/Defs/Embed.lean`) proves the "no loops" half of the
first sentence of the proof of `lem:subcubic` (line 6233), as the docstrings of `H3` and of
`Paper.Statements.lem_subcubic.no_loops_parallel` say. -/
theorem paths_finite (G : Digraph V) : {Q : List V | IsPath G Q}.Finite := by
  apply Set.Finite.subset
    (G.verts.powerset.biUnion (fun t => (Multiset.lists t.val).toFinset)).finite_toSet
  intro Q hQ
  simp only [Set.mem_ofPred_eq] at hQ
  simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.mem_powerset, Set.mem_iUnion,
    Multiset.mem_toFinset, Multiset.mem_lists_iff, exists_prop]
  refine ⟨Q.toFinset, ?_, ?_⟩
  · intro x hx
    exact hQ.1.2.1 x (List.mem_toFinset.1 hx)
  · rw [List.toFinset_val, List.Nodup.dedup hQ.2]
    rfl

/-- `def:geo`, line 5936 ("`G` is finite and hence has finitely many paths"): the finite set of all
paths of `G`, formed from `paths_finite`. Membership is exact, `Q ∈ pathsOf G ↔ IsPath G Q`
(`Set.Finite.mem_toFinset`), so the minima over `pathsOf G` in `distFrom`, `distTo` and `distST` range
over all paths of `G`, as in `def:geo`. -/
noncomputable def pathsOf (G : Digraph V) : Finset (List V) := (paths_finite G).toFinset

open scoped Classical in
/-- `def:geo`, line 5931: "`d_ω(S,v)` is the minimum of `ω(Q)` over all paths `Q` of `G` from a vertex
of `S` to `v`; ... In each case, the value is `∞` if there is no such path."

Formalization: `Finset.min` (in `WithTop ℝ`) of the `ω`-lengths of the paths `Q` of `G` with
`st(Q) ∈ S` and `en(Q) = v`; the minimum of the empty set is `⊤ = ∞`. A path "from a vertex of `S`"
may contain further vertices of `S` (only its first vertex is constrained), as for `S`-`T`-paths
in Section 3.1. The function `v ↦ d_ω(S,v)` is the paper's `d_ω(S,·)`, written `φ` when `S` is fixed
(line 5948). -/
noncomputable def distFrom (G : Digraph V) (ω : V → ℝ) (S : Finset V) (v : V) : WithTop ℝ :=
  (((pathsOf G).filter (fun Q => (∃ s ∈ S, StartsAt Q s) ∧ EndsAt Q v)).image
    (omegaLength ω)).min

open scoped Classical in
/-- `def:geo`, line 5932: "`d_ω(v,T)` is the minimum of `ω(Q) - ω(v) = ∑_{u ∈ V(Q) ∖ {v}} ω(u)` over all
paths `Q` of `G` from `v` to a vertex of `T`; ... the value is `∞` if there is no such path."

Formalization: `Finset.min` (in `WithTop ℝ`) of the real numbers `ω(Q) - ω(v)` over the paths `Q` of
`G` with `st(Q) = v` and `en(Q) ∈ T`; `⊤` if there is none. The function `v ↦ d_ω(v,T)` is the paper's
`d_ω(·,T)`, written `ψ` when `T` is fixed (line 5948). The definition uses the left-hand side
`ω(Q) - ω(v)`; the identity `ω(Q) - ω(v) = ∑_{u ∈ V(Q) ∖ {v}} ω(u)` asserted in the same line is the
claim `Paper.Statements.def_geo.dist_to_sum`. -/
noncomputable def distTo (G : Digraph V) (ω : V → ℝ) (v : V) (T : Finset V) : WithTop ℝ :=
  (((pathsOf G).filter (fun Q => StartsAt Q v ∧ ∃ t ∈ T, EndsAt Q t)).image
    (fun Q => omegaLength ω Q - ω v)).min

open scoped Classical in
/-- `def:geo`, line 5933: "`d_ω(S,T)` is the minimum of `ω(Q)` over all `S`-`T`-paths `Q` of `G`. In
each case, the value is `∞` if there is no such path."

Formalization: `Finset.min` (in `WithTop ℝ`) of the `ω`-lengths of the paths of `G` that start in `S`
and end in `T` (`IsXYPath S T`); `⊤` if there is none. -/
noncomputable def distST (G : Digraph V) (ω : V → ℝ) (S T : Finset V) : WithTop ℝ :=
  (((pathsOf G).filter (fun Q => IsXYPath S T Q)).image (omegaLength ω)).min

/-- `def:geo`, line 5938: "A shortest `S`-`T`-path is an `S`-`T`-path `Q` with `ω(Q) = d_ω(S,T)`."
Formalization: `Q` is a path of `G`, starts in `S`, ends in `T`, and its `ω`-length (a real number,
cast to `WithTop ℝ`) equals `d_ω(S,T)`. -/
def IsShortestST (G : Digraph V) (ω : V → ℝ) (S T : Finset V) (Q : List V) : Prop :=
  IsPath G Q ∧ IsXYPath S T Q ∧ ((omegaLength ω Q : ℝ) : WithTop ℝ) = distST G ω S T

/-- `def:geo`, line 5939: "a path `Q` from a vertex of `S` to `v` ... is shortest if
`ω(Q) = d_ω(S,v)`". -/
def IsShortestFrom (G : Digraph V) (ω : V → ℝ) (S : Finset V) (v : V) (Q : List V) : Prop :=
  IsPath G Q ∧ (∃ s ∈ S, StartsAt Q s) ∧ EndsAt Q v ∧
    ((omegaLength ω Q : ℝ) : WithTop ℝ) = distFrom G ω S v

/-- `def:geo`, line 5939: "a path `Q` ... from `v` to a vertex of `T` is shortest if
`ω(Q) - ω(v) = d_ω(v,T)`". -/
def IsShortestTo (G : Digraph V) (ω : V → ℝ) (v : V) (T : Finset V) (Q : List V) : Prop :=
  IsPath G Q ∧ StartsAt Q v ∧ (∃ t ∈ T, EndsAt Q t) ∧
    ((omegaLength ω Q - ω v : ℝ) : WithTop ℝ) = distTo G ω v T

/-- Section 9, line 5910: "We call linkages co-geodesic if there is a common vertex length (defined
below) for which each of them consists of shortest paths between its own pair of vertex sets."

Formalization: a family of linkages `𝓡 i` of `G` (indexed by `i : ι`), where the linkage `𝓡 i` comes
with its own pair of vertex sets `(S i, T i)`; the family is co-geodesic if there is one vertex length
`ω` of `G` such that, for every `i`, every path of `𝓡 i` is a shortest `S i`-`T i`-path for `ω`
(`IsShortestST`, distances in `G`).

Readings: (1) "its own pair of vertex sets" is read as given data (the pair `(S i, T i)` is part of
the family), not as "there exists a pair": every use in the paper names the terminal sets of the
linkages. (2) The standing convention of line 5919 ("`S` and `T` ... denote sets of vertices of `G`")
is included as the first conjunct `S i, T i ⊆ V(G)`. The notion is used in the claim
`sec_geo.gdl_applies_cogeodesic` (line 5913); `lem:geosystem` (line 5911, "Such linkages are provided
by `lem:geosystem`") states the property directly in its conclusion. -/
def AreCoGeodesic {ι : Type} (G : Digraph V) (𝓡 : ι → Finset (List V)) (S T : ι → Finset V) :
    Prop :=
  (∀ i, S i ⊆ G.verts ∧ T i ⊆ G.verts) ∧
  ∃ ω : V → ℝ, IsVertexLength G ω ∧
    ∀ i, IsLinkage G (𝓡 i) ∧ ∀ Q ∈ 𝓡 i, IsShortestST G ω (S i) (T i) Q

/-- `def:tight`, line 5960: "An arc `(u,v)` of `G` is `φ`-tight if `φ(v) = φ(u) + ω(v)`", where
`φ = d_ω(S,·)` (line 5948, "we let `φ = d_ω(S,·)` and `ψ = d_ω(·,T)`").

Formalization: `e = (u,v)` is an arc of `G` and `d_ω(S,v) = d_ω(S,u) + ω(v)` in `WithTop ℝ`. Since
`⊤ + x = ⊤`, an arc with `φ(u) = ∞` and `φ(v) = ∞` is `φ`-tight (the equality is computed in
`ℝ ∪ {∞}`, as `def:geo` prescribes). -/
def IsPhiTight (G : Digraph V) (ω : V → ℝ) (S : Finset V) (e : V × V) : Prop :=
  e ∈ G.arcs ∧ distFrom G ω S e.2 = distFrom G ω S e.1 + ((ω e.2 : ℝ) : WithTop ℝ)

/-- `def:tight`, line 5960: "... and `ψ`-tight if `ψ(u) = ω(v) + ψ(v)`", where `ψ = d_ω(·,T)`.

Formalization: `e = (u,v)` is an arc of `G` and `d_ω(u,T) = ω(v) + d_ω(v,T)` in `WithTop ℝ` (an arc
with `ψ(u) = ψ(v) = ∞` is `ψ`-tight). -/
def IsPsiTight (G : Digraph V) (ω : V → ℝ) (T : Finset V) (e : V × V) : Prop :=
  e ∈ G.arcs ∧ distTo G ω e.1 T = ((ω e.2 : ℝ) : WithTop ℝ) + distTo G ω e.2 T

/-- `def:tight`, line 5962: "A path is `φ`-tight ... if all its arcs are `φ`-tight". The arcs of the
list `Q` are its consecutive pairs (`listArcs`); a trivial path has no arc and is `φ`-tight. -/
def IsPhiTightPath (G : Digraph V) (ω : V → ℝ) (S : Finset V) (Q : List V) : Prop :=
  ∀ e ∈ listArcs Q, IsPhiTight G ω S e

/-- `def:tight`, line 5962: "A path is ... `ψ`-tight if all its arcs are ... `ψ`-tight". -/
def IsPsiTightPath (G : Digraph V) (ω : V → ℝ) (T : Finset V) (Q : List V) : Prop :=
  ∀ e ∈ listArcs Q, IsPsiTight G ω T e

/-- `lem:monotone`, line 6079: "let `Φ = φ + ψ`", with `φ = d_ω(S,·)` and `ψ = d_ω(·,T)`; the sum is
computed in `ℝ ∪ {∞}` (`WithTop ℝ`), so `Φ(v) = ∞` as soon as one of the two distances is `∞`. -/
noncomputable def distSum (G : Digraph V) (ω : V → ℝ) (S T : Finset V) (v : V) : WithTop ℝ :=
  distFrom G ω S v + distTo G ω v T

open scoped Classical in
/-- `lem:monotone` (ii), line 6083: "for each `c ∈ ℝ`, the vertices with `Φ = c` on a path `R`, when
present, form a subpath `R_c` of `R`, called the level-`c` segment of `R`."

Formalization: the list of the vertices `x` of `R` with `Φ(x) = c`, in their order on `R`
(`List.filter`). That this list is a subpath of `R` (a contiguous sublist, `List.IsInfix`) when it is
non-empty is the claim `lem_monotone.ii`; the definition itself only selects the vertices. `Φ` is any
function to `WithTop ℝ` and `c` is real (level `∞` is excluded, as `c ∈ ℝ`). -/
noncomputable def levelSeg (Φ : V → WithTop ℝ) (c : ℝ) (R : List V) : List V :=
  R.filter (fun x => Φ x = ((c : ℝ) : WithTop ℝ))

open scoped Classical in
/-- `lem:monotone` (ii), line 6084: "The families `𝓣_c` and `𝓥_c` of the level-`c` segments of the
paths of `𝓣` and of `𝓥`". Formalization: the set of the non-empty level-`c` segments `R_c` of the paths
`R` of the family `𝓡` ("when present": a path without a vertex with `Φ = c` has no level-`c`
segment). -/
noncomputable def levelFamily (Φ : V → WithTop ℝ) (c : ℝ) (𝓡 : Finset (List V)) :
    Finset (List V) :=
  (𝓡.image (levelSeg Φ c)).filter (fun Q => Q ≠ [])

/-! ### The linear program of the proof of `lem:geosystem` (lines 6025-6058) -/

open scoped Classical in
/-- Proof of `lem:geosystem`, line 6025: "For every `κ ∈ 𝒦`, let `𝒬_κ` be the set of
`S_κ`-`T_κ`-paths of `G`". Here `stPaths G S T` is the finite set of the paths of `G` that start in
`S` and end in `T`. -/
noncomputable def stPaths (G : Digraph V) (S T : Finset V) : Finset (List V) :=
  (pathsOf G).filter (fun Q => IsXYPath S T Q)

open scoped Classical in
/-- Proof of `lem:geosystem`, lines 6026-6030: "We work with path weights `f` that have a separate
weight `f_{κ,R}` for each commodity `κ` and each path `R ∈ 𝒬_κ`, even if `R` belongs to several of
these sets. For such weights, we define the total load of a vertex `v` by
`load_f(v) = ∑_{κ ∈ 𝒦} ∑_{R ∈ 𝒬_κ, v ∈ V(R)} f_{κ,R}`."

Formalization: the commodities form a finite type `K`; the path weights are a function
`f : K → List V → ℝ`, so that a path in several sets `𝒬_κ` has one weight per commodity; only the
values `f κ R` with `R ∈ 𝒬_κ` are used. -/
noncomputable def geoLoad {K : Type} [Fintype K] (G : Digraph V) (S T : K → Finset V)
    (f : K → List V → ℝ) (v : V) : ℝ :=
  ∑ κ, ∑ R ∈ (stPaths G (S κ) (T κ)).filter (fun R => v ∈ R), f κ R

/-- Proof of `lem:geosystem`, lines 6032-6040, the constraints of the linear program:
"`f_{κ,R} ≥ 0`, `∑_{R ∈ 𝒬_κ} f_{κ,R} = 1` (`κ ∈ 𝒦`), `load_f(v) ≤ β` (`v ∈ V(G)`)." The equality
constraints ask for a unit path flow for each commodity (line 6041). The bound `β` is a parameter
(the proof takes `β = q/g`). -/
def geoLPFeasible {K : Type} [Fintype K] (G : Digraph V) (S T : K → Finset V) (β : ℝ)
    (f : K → List V → ℝ) : Prop :=
  (∀ κ, ∀ R ∈ stPaths G (S κ) (T κ), 0 ≤ f κ R) ∧
  (∀ κ, ∑ R ∈ stPaths G (S κ) (T κ), f κ R = 1) ∧
  ∀ v ∈ G.verts, geoLoad G S T f v ≤ β

/-- Proof of `lem:geosystem`, line 6035, the objective of the linear program:
"minimize `∑_{κ ∈ 𝒦} ∑_{R ∈ 𝒬_κ} |V(R)| f_{κ,R}`". `|V(R)|` is the number of vertices of `R`. -/
noncomputable def geoLPCost {K : Type} [Fintype K] (G : Digraph V) (S T : K → Finset V)
    (f : K → List V → ℝ) : ℝ :=
  ∑ κ, ∑ R ∈ stPaths G (S κ) (T κ), (R.toFinset.card : ℝ) * f κ R

/-- Proof of `lem:geosystem`, line 6045: "the program has an optimal solution `f`": `f` is feasible
and its objective value is at most that of every feasible solution. -/
def geoLPOptimal {K : Type} [Fintype K] (G : Digraph V) (S T : K → Finset V) (β : ℝ)
    (f : K → List V → ℝ) : Prop :=
  geoLPFeasible G S T β f ∧
    ∀ f', geoLPFeasible G S T β f' → geoLPCost G S T f ≤ geoLPCost G S T f'

/-- Proof of `lem:geosystem`, lines 6047-6051, the constraints of the dual program: "over all
`π_κ ∈ ℝ` and `λ_v ≥ 0` such that `π_κ ≤ ∑_{v ∈ V(R)} (1 + λ_v)` (`κ ∈ 𝒦`, `R ∈ 𝒬_κ`)"
(`eq:sys-dual`). Formalization: `π : K → ℝ`, `lam : V → ℝ` (the paper's `λ`), with `lam v ≥ 0` for
the vertices `v` of `G`. -/
def geoDualFeasible {K : Type} [Fintype K] (G : Digraph V) (S T : K → Finset V) (π : K → ℝ)
    (lam : V → ℝ) : Prop :=
  (∀ v ∈ G.verts, 0 ≤ lam v) ∧
    ∀ κ, ∀ R ∈ stPaths G (S κ) (T κ), π κ ≤ ∑ v ∈ R.toFinset, (1 + lam v)

/-- Proof of `lem:geosystem`, line 6047, the objective of the dual program: "maximizes
`∑_κ π_κ - β ∑_v λ_v`", the second sum over the vertices `v` of `G`. -/
noncomputable def geoDualObj {K : Type} [Fintype K] (G : Digraph V) (β : ℝ) (π : K → ℝ)
    (lam : V → ℝ) : ℝ :=
  ∑ κ, π κ - β * ∑ v ∈ G.verts, lam v

/-- Proof of `lem:geosystem`, line 6052: "the dual program also has an optimal solution `(π, λ)`":
`(π, λ)` is dual feasible and its dual objective value is at least that of every dual feasible
solution. -/
def geoDualOptimal {K : Type} [Fintype K] (G : Digraph V) (S T : K → Finset V) (β : ℝ)
    (π : K → ℝ) (lam : V → ℝ) : Prop :=
  geoDualFeasible G S T π lam ∧
    ∀ π' lam', geoDualFeasible G S T π' lam' → geoDualObj G β π' lam' ≤ geoDualObj G β π lam

open scoped Classical in
/-- Proof of `lem:geosystem`, line 6058: "We now fix a commodity `κ` and let `G_κ` be the union of its
paths of positive weight": the digraph `D(·)` formed by the paths `R ∈ 𝒬_κ` with `f_{κ,R} > 0`
(their vertices and arcs only). -/
noncomputable def geoPositiveUnion {K : Type} (G : Digraph V) (S T : K → Finset V)
    (f : K → List V → ℝ) (κ : K) : Digraph V :=
  linkGraph ((stPaths G (S κ) (T κ)).filter (fun R => 0 < f κ R))

/-- `lem:monotone` (ii) and the proof of `thm:gdl` (lines 6168-6169): the linkage `𝒳_c` of the
level-`c` segments of the paths of `𝒳` for `Φ = φ + ψ = distSum G ω S T` (`levelFamily`); in the proof
of `thm:gdl`, `𝒯_c` and `𝒱_c` are `gdlLevel G ω S T c 𝒯'` and `gdlLevel G ω S T c 𝒱`. -/
noncomputable def gdlLevel (G : Digraph V) (ω : V → ℝ) (S T : Finset V) (c : ℝ)
    (𝒳 : Finset (List V)) : Finset (List V) :=
  levelFamily (distSum G ω S T) c 𝒳

/-- Proof of `thm:gdl`, line 6181: "the paths of `𝒴` that have a level-`c` segment". For a family `𝒳`
of paths, the paths `R ∈ 𝒳` whose level-`c` segment for `Φ = φ + ψ = distSum G ω S T` is non-empty
(`levelSeg Φ c R ≠ []`), that is, the paths of `𝒳` with a vertex where `Φ = c`. -/
noncomputable def gdlLevelPaths (G : Digraph V) (ω : V → ℝ) (S T : Finset V) (c : ℝ)
    (𝒳 : Finset (List V)) : Finset (List V) :=
  𝒳.filter (fun R => levelSeg (distSum G ω S T) c R ≠ [])

/-! ### The time of the proof of `thm:gdl` (line 6152) -/

open scoped Classical in
/-- Proof of `thm:gdl`, lines 6152-6153: "let `t` be the time that maps each vertex of `V(𝒯' ∪ 𝒱)` to
the rank of its value of `Φ` among the finitely many values of `Φ` on `V(𝒯' ∪ 𝒱)`, where `∞` comes last
if it occurs."

Formalization: for the finite vertex set `X = V(𝒯' ∪ 𝒱)`, the rank of `Φ(v)` is the number of values of
`Φ` on `X` that are smaller than `Φ(v)` (ranks start at `0`; the paper does not fix the first rank,
and only the order of the ranks matters). As `⊤` is the largest element of `WithTop ℝ`, the value `∞`
comes last. The time is an integer function; its values outside `X` are not used. -/
noncomputable def rankTime (Φ : V → WithTop ℝ) (X : Finset V) (v : V) : ℤ :=
  (((X.image Φ).filter (fun y => y < Φ v)).card : ℤ)

/-- Proof of `thm:gdl`, line 6152: the time `t` of the proof, for the rows `𝒯'` and the columns `𝒱`:
the rank time (`rankTime`) of `Φ = φ + ψ = distSum G ω S T` on `X = V(𝒯' ∪ 𝒱) = linkVerts (𝒯' ∪ 𝒱)`. -/
noncomputable def gdlTime (G : Digraph V) (ω : V → ℝ) (S T : Finset V) (𝒯' 𝒱 : Finset (List V)) :
    V → ℤ :=
  rankTime (distSum G ω S T) (linkVerts (𝒯' ∪ 𝒱))

/-! ### The parameters of the geodesic dense lemma (`sec:gdl`, `eq:gdl-params`) -/

/-- `eq:gdl-params` (lines 6114-6124): "Let `w₀ ≥ 1` and `L ≥ 3` be integers, and let `θ ∈ (0,1]` be
such that `1/θ` is an integer. ... Let `a = a(θ)` ... We define `n_A = 2^{117} w₀^2 L^{22} a^{14}`".

Formalization: a real number (as the parameters of `Paper.Defs.Density`), with `a = densA w₀ L θ`
(the paper's `a(θ)` of `eq:dense-params` at `(w₀, L, θ)`). That it is a positive integer is the claim
`sec_gdl.nA_hA_pos`. -/
noncomputable def gdlNA (w₀ L : ℕ) (θ : ℝ) : ℝ :=
  2 ^ 117 * (w₀ : ℝ) ^ 2 * (L : ℝ) ^ 22 * densA w₀ L θ ^ 14

/-- `eq:gdl-params` (line 6123): "`h_A = 2^{151} w₀^3 L^{28} a^{18}`", with `a = a(θ) = densA w₀ L θ`.
A real number; that it is a positive integer is the claim `sec_gdl.nA_hA_pos`. -/
noncomputable def gdlHA (w₀ L : ℕ) (θ : ℝ) : ℝ :=
  2 ^ 151 * (w₀ : ℝ) ^ 3 * (L : ℝ) ^ 28 * densA w₀ L θ ^ 18

end Paper.Defs
