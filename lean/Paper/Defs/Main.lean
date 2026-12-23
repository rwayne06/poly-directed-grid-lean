import Paper.Defs.Packing
import Paper.Defs.DTW
import Paper.Defs.Butterfly
import Paper.Defs.Stage1
import Paper.Defs.Stage2
import Paper.Defs.Stage3
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# Definitions of Sections 14 and 15 (`sec:main`, `sec:algorithms`, main.tex lines 9894-10390)

Cycle packings with a length bound, `H`-models and the Erdős–Pósa property (Section 14), havens,
the objects of the decision algorithm of `thm:long-cycle-algorithm`, the width-test refinement and
the "required property" of the paragraph `par:jrst-correctness`, the example of `fig:jrst-example`,
and the source notions that the cited results of these sections use (Section 15).
-/

namespace Paper.Defs

/-! ### The parameters of Section 14 (`eq:main-wl`, `eq:pk`) -/

/-- `eq:main-wl` (lines 9902-9905): "We use Stage 1 to obtain a good path of well-linked sets of width
`w'(k)` and length `ℓ'(k)`, where `w'` and `ℓ'` are the polynomials
`w'(k) = 2^{211} 3^{11} w₃(k)^{29} (ℓ₃(k)+1)^{30}`, `ℓ'(k) = 2^{162} 3^8 w₃(k)^{23} (ℓ₃(k)+1)^{24}`."
This is `w'`, with `w₃`, `ℓ₃` of `eq:s3-thresholds` (`Paper.Defs.w₃`, `Paper.Defs.ℓ₃`).

Formalization: a function `ℕ → ℕ` given by the formula (no subtraction or division, so no junk value
beyond those of `w₃` and `ℓ₃`, which are exact for `k ≥ 1`). That it is a polynomial in `k` of degree
`2 320` is the claim `lem_pk_degree` (in the form `IsPolynomialOfDegree`). -/
def wPrime (k : ℕ) : ℕ := 2 ^ 211 * 3 ^ 11 * w₃ k ^ 29 * (ℓ₃ k + 1) ^ 30

/-- `eq:main-wl` (line 9904): "`ℓ'(k) = 2^{162} 3^8 w₃(k)^{23} (ℓ₃(k)+1)^{24}`" (see `wPrime`). -/
def lPrime (k : ℕ) : ℕ := 2 ^ 162 * 3 ^ 8 * w₃ k ^ 23 * (ℓ₃ k + 1) ^ 24

/-- `eq:pk` (lines 9907-9910): "Let `p` be the bound of `thm:stage1` on `t_P(w,ℓ)` at `w = w'(k)` and
`ℓ = ℓ'(k)`, that is, `p(k) = 6·2^{54126} w'(k)^{4512} ℓ'(k)^{2100} (ℓ'(k)+4)^{3064}`."

Formalization: a function `ℕ → ℕ` given by the formula. The paper evaluates `p` at integers `k ≥ 1`
(`p(1)` in `cor:younger` when `ν(D) = 0`, where it is multiplied by `0`); at every `k ≥ 1` the formula
gives the value of the polynomial, since `w₃` and `ℓ₃` are exact there. That `p` is a polynomial of
degree `20 031 568` is the claim `lem_pk_degree`. -/
def pk (k : ℕ) : ℕ := 6 * 2 ^ 54126 * wPrime k ^ 4512 * lPrime k ^ 2100 * (lPrime k + 4) ^ 3064

/-- `lem:pk-degree`, `cor:younger`, `cor:strong-pattern` (lines 9915, 10037, 10088): "`f` is a polynomial
in `k` of degree `d`", for a function `f : ℕ → ℕ` defined by a formula on the integers `k ≥ k₀` (used for
`w'`, `ℓ'`, `p` in `lem:pk-degree`, for `n ↦ n p(n+1)` in `cor:younger` and for `k ↦ k p(sk)` in
`cor:strong-pattern`): there is a polynomial `P` with rational coefficients and `natDegree P = d` such
that `P(k) = f(k)` for every integer `k ≥ k₀`.

Reading: a polynomial that agrees with `f` at infinitely many integers is unique, so this says that "the"
polynomial given by the formula has degree `d`. The coefficient ring is not stated in the paper; the
degree of a polynomial with integer (or rational) coefficients is the same over `ℚ`. For `d ≥ 1` the
condition `natDegree P = d` excludes the zero polynomial, so it is the usual degree. -/
def IsPolynomialOfDegree (f : ℕ → ℕ) (k₀ d : ℕ) : Prop :=
  ∃ P : Polynomial ℚ, P.natDegree = d ∧ ∀ k : ℕ, k₀ ≤ k → P.eval (k : ℚ) = (f k : ℚ)

variable {V : Type} [DecidableEq V]

/-! ### Packings of cycles (Section 14.1) -/

/-- Section 14.1 (lines 9959-9967, and `cor:younger`, line 10036): "`D` contains `k` pairwise disjoint
cycles". A family of exactly `k` pairwise disjoint cycles of `D` (`IsCyclePacking`); a digraph that
contains more than `k` of them also contains `k` of them. -/
def HasCyclePacking (D : Digraph V) (k : ℕ) : Prop :=
  ∃ C : Finset (List V), IsCyclePacking D C ∧ C.card = k

/-- `lem:butterfly-cycles` (line 10016) and `thm:long-cycle-algorithm` (line 10236): "`D` contains `k`
pairwise disjoint cycles of length at least `ℓ`". A family of exactly `k` pairwise disjoint cycles of
`D`, each of length at least `ℓ`; the length of a cycle `[v₁, …, vₙ]` is `n`, the number of its arcs
and of its vertices (Section 3.1, line 3229: "Its length is `n`, the number of its arcs"). -/
def HasLongCyclePacking (D : Digraph V) (k ℓ : ℕ) : Prop :=
  ∃ C : Finset (List V), IsCyclePacking D C ∧ C.card = k ∧ ∀ c ∈ C, ℓ ≤ c.length

/-- The directed cycle of length two (line 9982: "the directed cycle of length two"; line 9984), on the
vertices `0` and `1` of `ℕ`, with the arcs `01` and `10`. -/
def twoCycle : Digraph ℕ where
  verts := {0, 1}
  arcs := {(0, 1), (1, 0)}
  arcs_sub := by decide
  loopless := by decide

/-! ### Objects of the proof of `prop:cycle-packing` -/

/-- `def:dtw` and line 9990: for a vertex `y` of the arborescence of an arboreal decomposition, the union
`⋃_{e ∼ y} Θ_e` of the guards of the arcs incident to `y` ("`e ∼ y` means that the arc `e` is incident
to `y`, that is, `y` is its head or its tail", line 3814). In `par:jrst-correctness` (line 10312) this is
the set `Θ^y`. -/
def incidentGuards (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (y : ℕ) : Finset V :=
  (Y.arcs.filter (fun e => e.1 = y ∨ e.2 = y)).biUnion Θ

/-- Line 9990 (proof of `prop:cycle-packing`): "let `Γ_y = Ω_y ∪ ⋃_{e ∼ y} Θ_e`". This is the set whose
size enters the width of the decomposition (`decompWidth`, `def:dtw`). -/
def nodeBag (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V) (y : ℕ) : Finset V :=
  Ω y ∪ incidentGuards Y Θ y

open scoped Classical in
/-- Line 9990 (proof of `prop:cycle-packing`): "For `y ∈ V(Y)`, let `V_y` be the union of the sets `Ω_z`
over the vertices `z` reachable from `y` in `Y`". Reachability is that of Section 3.1 (`Reachable`: a
path of `Y` from `y` to `z`; `y` is reachable from itself by the trivial path when `y ∈ V(Y)`). -/
noncomputable def reachBags (Y : Digraph ℕ) (Ω : ℕ → Finset V) (y : ℕ) : Finset V :=
  (Y.verts.filter (fun z => Reachable Y y z)).biUnion Ω

/-- Lines 9996-9997 (proof of `prop:cycle-packing`): "we can choose a vertex `y` of `Y` at maximum
distance from `r`" and "`z` is farther from `r` than `y`". The paper does not define the distance in a
digraph (the distances of `def:geo` are another notion, for a vertex length `ω`); it is read as usual:
`arcDist Y r y` is the least number of arcs of a path of `Y` from `r` to `y` (a path is a list of
vertices, Section 3.1, so a path with `n + 1` vertices has `n` arcs). Counting vertices instead of arcs
adds `1` to every distance and changes no comparison. Junk value: `0` when `Y` has no path from `r` to
`y` (`sInf ∅ = 0`); this does not occur in the paper's use, since every vertex of an arborescence is
reachable from its root. -/
noncomputable def arcDist (Y : Digraph ℕ) (r y : ℕ) : ℕ :=
  sInf {n | ∃ P, IsPath Y P ∧ StartsAt P r ∧ EndsAt P y ∧ P.length = n + 1}

/-! ### `H`-models and the Erdős–Pósa property (Section 14.2) -/

/-- `def:pattern-model` (line 10059): "Given a digraph `H`, we call a subgraph of a digraph an
*`H`-model* if it contains `H` as a butterfly minor (see `def:butterfly`)."
`IsModel H D F`: `F` is a subgraph of `D` and `H` is a butterfly minor of `F`. The digraph `H` may
live on another vertex type `U`. -/
def IsModel {U : Type} (H : Digraph U) (D F : Digraph V) : Prop :=
  F.IsSubgraph D ∧ IsButterflyMinor H F

/-- Section 14.2 (lines 10061, 10070, 10083): "`D` contains `k` pairwise disjoint `H`-models".
Formalization: `k` subgraphs `F₀, …, F_{k-1}` of `D`, indexed by `Fin k`, each an `H`-model, any two of
which with distinct indices are (vertex-)disjoint (`VDisjoint`, Section 3.1: "disjointness always
means vertex-disjointness"). An indexed family is used, rather than a set of subgraphs, so that `k`
models are `k` distinct members of the family even when some of them could coincide as digraphs
(only the empty subgraph could, and it is disjoint from itself). -/
def HasDisjointModels {U : Type} (H : Digraph U) (D : Digraph V) (k : ℕ) : Prop :=
  ∃ F : Fin k → Digraph V, (∀ i, IsModel H D (F i)) ∧ ∀ i j, i ≠ j → VDisjoint (F i) (F j)

/-- Lines 10070, 10085: "`D - X` contains no `H`-model": no subgraph of `D - X` contains `H` as a
butterfly minor. -/
def HasNoModel {U : Type} (H : Digraph U) (D : Digraph V) : Prop :=
  ∀ F : Digraph V, ¬ IsModel H D F

/-- Line 10060: "a set `X` of vertices of a digraph `D` meets every `H`-model": every `H`-model of `D`
has a vertex in `X` ("meets" = has a common vertex, Section 3.1, line 3217). -/
def MeetsEveryModel {U : Type} (H : Digraph U) (D : Digraph V) (X : Finset V) : Prop :=
  ∀ F : Digraph V, IsModel H D F → ¬ Disjoint X F.verts

/-- Line 10061 (definition), with the function `f` given: "for every integer `k ≥ 1`, every digraph
contains `k` pairwise disjoint `H`-models or a set of at most `f(k)` vertices that meets every
`H`-model." `HasErdosPosaPropertyWith H f` says that `f` is a function as in the definition of the
Erdős–Pósa property (`HasErdosPosaProperty`); line 10064 ("we obtain a polynomial bound on `f`") is
stated with it (`sec_main_patterns.ep_polynomial`).

Readings: `f : ℕ → ℕ` (the domain and codomain are not stated; [AKKW16, Definition 1.1], which the
paper follows, has `f : ℕ → ℕ`); "a set of at most `f(k)` vertices" of the digraph, so `X ⊆ V(D)`;
"every digraph" is a digraph on an arbitrary vertex type. -/
def HasErdosPosaPropertyWith {U : Type} (H : Digraph U) (f : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V),
    HasDisjointModels H D k ∨ ∃ X : Finset V, X ⊆ D.verts ∧ X.card ≤ f k ∧ MeetsEveryModel H D X

/-- Line 10061 (definition): "We say that `H` has the *Erdős–Pósa property* if there is a function `f`
such that, for every integer `k ≥ 1`, every digraph contains `k` pairwise disjoint `H`-models or a set of
at most `f(k)` vertices that meets every `H`-model."

Formalization: there is `f : ℕ → ℕ` with `HasErdosPosaPropertyWith H f` (see there for the readings). -/
def HasErdosPosaProperty {U : Type} (H : Digraph U) : Prop :=
  ∃ f : ℕ → ℕ, HasErdosPosaPropertyWith H f

/-- Proof of `cor:strong-pattern` (line 10096: "each block becomes a copy of `G_s`"): the disjoint union
of `k` copies of a digraph `H`, with the vertices `(b, u)` for `b ∈ [k]` and `u ∈ V(H)`, and the arcs
`(b,u)(b,v)` for `b ∈ [k]` and `uv ∈ E(H)`. The `b`-th copy is the block `b`. -/
def disjCopies {W : Type} [DecidableEq W] (k : ℕ) (H : Digraph W) : Digraph (ℕ × W) where
  verts := (Finset.Icc 1 k) ×ˢ H.verts
  arcs := ((Finset.Icc 1 k) ×ˢ H.arcs).image (fun t => ((t.1, t.2.1), (t.1, t.2.2)))
  arcs_sub := by
    intro e he
    simp only [Finset.mem_image, Finset.mem_product] at he
    obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := he
    exact ⟨Finset.mem_product.2 ⟨h1, (H.arcs_sub _ h2).1⟩, Finset.mem_product.2 ⟨h1, (H.arcs_sub _ h2).2⟩⟩
  loopless := by
    intro e he
    simp only [Finset.mem_image, Finset.mem_product] at he
    obtain ⟨t, ⟨_, h2⟩, rfl⟩ := he
    intro h
    exact H.loopless _ h2 (Prod.ext_iff.1 h).2

/-- Proof of `cor:strong-pattern` (lines 10093-10095): the subgraph of `G_{sk}` that remains after the
deletions. "We partition the cycles of `G_{sk}` into `k` blocks of `s` consecutive cycles, and we delete
every arc of the paths `P_1, …, P_{2sk}` of `def:cyl-grid` that joins two blocks. We also delete all arcs
of the paths `P_{2s+1}, …, P_{2sk}`."

Formalization: block `b ∈ [k]` consists of the cycles `C_{(b-1)s+1}, …, C_{bs}`. In `cylGrid (s*k)` the
cycle arcs join two vertices `v_{i,j}`, `v_{i,j'}` of the same cycle (same first coordinate) and are all
kept; a path arc of `P_j` joins `v_{i,j}` and `v_{i+1,j}` (same second coordinate `j`), and it joins two
blocks exactly when `s` divides `i`, the smaller of the two cycle indices. The kept path arcs are those
with `j ≤ 2s` and `s ∤ i`. All vertices are kept. -/
def blockSubgraph (s k : ℕ) : Digraph (ℕ × ℕ) where
  verts := (cylGrid (s * k)).verts
  arcs := (cylGrid (s * k)).arcs.filter
    (fun e => e.1.1 = e.2.1 ∨ (e.1.2 ≤ 2 * s ∧ min e.1.1 e.2.1 % s ≠ 0))
  arcs_sub := fun e he => (cylGrid (s * k)).arcs_sub e (Finset.mem_filter.1 he).1
  loopless := fun e he => (cylGrid (s * k)).loopless e (Finset.mem_filter.1 he).1

/-- Proof of `cor:strong-pattern` (line 10096, "each block becomes a copy of `G_s`"): the isomorphism
condition of `def:butterfly` (`IsIso`) with the map given. `f` is a bijection from `V(F)` onto `V(M)`
such that, for all vertices `a, b` of `F`, `ab` is an arc of `F` if and only if `f(a)f(b)` is an arc of
`M`. (`IsIso F M` is `∃ f, IsIsoBy f F M`.) -/
def IsIsoBy {W : Type} (f : V → W) (F : Digraph V) (M : Digraph W) : Prop :=
  Set.BijOn f F.verts M.verts ∧ ∀ a ∈ F.verts, ∀ b ∈ F.verts, ((a, b) ∈ F.arcs ↔ (f a, f b) ∈ M.arcs)

/-- `def:butterfly` and the proof of `cor:strong-pattern` (lines 10095-10096): butterfly contracting the
arcs of a list one after the other. `ContractsAlong F es G` says that `G` arises from `F` by butterfly
contracting the arcs of `es` in their order, where "the degree condition on each contracted arc is checked
in the digraph at hand when that arc is contracted" (`def:butterfly`): each arc `uv` of the list is an arc
of the current digraph and is butterfly contractible there (`IsContractibleArc`), and it is contracted with
`contract`, which keeps the name `u` for the new vertex and removes `v`. -/
inductive ContractsAlong : Digraph V → List (V × V) → Digraph V → Prop
  | nil (F : Digraph V) : ContractsAlong F [] F
  | cons (F G : Digraph V) (u v : V) (es : List (V × V)) (h : (u, v) ∈ F.arcs) :
      IsContractibleArc F u v → ContractsAlong (contract F u v h) es G → ContractsAlong F ((u, v) :: es) G

/-- Proof of `cor:strong-pattern` (line 10095): "each vertex `v_{i,j}` with `j > 2s` has in-degree and
out-degree one, and we butterfly contract the arc of `C_i` that leaves it." The list of these arcs of
`G_{sk}`, in the order in which they are contracted: for `i = 1, …, sk`, the arcs of `C_i` leaving
`v_{i,2sk}, v_{i,2sk-1}, …, v_{i,2s+1}`, that is, `v_{i,2sk} v_{i,1}`, then `v_{i,j} v_{i,j+1}` for
`j = 2sk-1, …, 2s+1` (for `k = 1` the list is empty: no `j > 2s` exists).

The paper does not fix an order. This order is chosen because, with `contract` (which keeps the tail `u`
of the contracted arc as the name of the new vertex and removes its head), each arc of the list is still
an arc of the digraph at hand, with the same name, when it is contracted: the tail `v_{i,j}` of the next
arc has not been touched, and its head `v_{i,j+1}` is the vertex into which the previous contractions of
`C_i` have merged `v_{i,j+2}, …, v_{i,2sk}` and `v_{i,1}`. At the end, `v_{i,1}` and `v_{i,2s+1}, …,
v_{i,2sk}` are identified into one vertex, named `v_{i,2s+1}` (the figure `fig:strong-pattern-blocks`
says "identified with `v_{i,1}`"; this is the same identification).

Every order of these contractions is possible and gives the same digraph up to the names of the vertices,
so the choice is immaterial: at any time, the vertex into which the contractions so far have merged the tail
`v_{i,j}` of an arc not yet contracted is the class of an interval `v_{i,a}, …, v_{i,j}` with
`2s < a ≤ j ≤ 2sk` (it does not contain `v_{i,1}`, which comes after `v_{i,2sk}` on `C_i`), and its only
remaining out-arc is the arc of `C_i` leaving `v_{i,j}`, so that arc is butterfly contractible; and the
final digraph is the quotient of `blockSubgraph s k` by the classes of the contracted arcs, whatever the
order. The order chosen here keeps the names. -/
def blockContractionArcs (s k : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (List.range' 1 (s * k)).flatMap (fun i =>
    (List.range' (2 * s + 1) (2 * s * k - 2 * s)).reverse.map
      (fun j => ((i, j), (i, if j = 2 * s * k then 1 else j + 1))))

/-- Proof of `cor:strong-pattern` (line 10096) and `fig:strong-pattern-blocks` (b): the map that shows
that "each block becomes a copy of `G_s`" after the contractions of `blockContractionArcs`. The cycle `C_i`
(`i ∈ [sk]`) lies in the block `b = ⌈i/s⌉` and is its cycle number `i - (b-1)s`; the vertex `v_{i,j}`
(`2 ≤ j ≤ 2s`) goes to the vertex `v_{i-(b-1)s, j}` of the `b`-th copy of `G_s`, and the vertex
`v_{i,2s+1}`, which represents the identified vertices `v_{i,1}, v_{i,2s+1}, …, v_{i,2sk}`, goes to
`v_{i-(b-1)s, 1}`. (For `k = 1` nothing is contracted and `v_{i,1}` goes to `v_{i,1}` of the only copy.)
In `ℕ`, `⌈i/s⌉ = (i+s-1)/s` for `s ≥ 1`; the subtractions are exact for `i ≥ 1`, the only values used. -/
def blockIsoMap (s : ℕ) (v : ℕ × ℕ) : ℕ × (ℕ × ℕ) :=
  ((v.1 + s - 1) / s, (v.1 - ((v.1 + s - 1) / s - 1) * s, if v.2 = 2 * s + 1 then 1 else v.2))

/-! ### Havens (Section 15) -/

/-- Section 15 (lines 10184-10186): "Let `q ≥ 0` be an integer. A *haven of order `q`* in a digraph `D`
is a function `β` that assigns to every set `Z ⊆ V(D)` with `|Z| < q` the vertex set of a strong
component of `D - Z`, such that `β(Z) ⊆ β(Z')` whenever `Z' ⊆ Z` and `|Z| < q`."

Formalization: `β` is a function on all finite vertex sets, of which only the values at the sets
`Z ⊆ V(D)` with `|Z| < q` are constrained. "The vertex set of a strong component of `D - Z`" is
`IsStrongComponent (D - Z) (β Z)` (strong components are non-empty, Section 3.1, as the paper insists at
line 10198). For `q = 0` every `β` is a haven of order `0`. -/
def IsHaven (D : Digraph V) (q : ℕ) (β : Finset V → Finset V) : Prop :=
  (∀ Z, Z ⊆ D.verts → Z.card < q → IsStrongComponent (D.deleteVerts Z) (β Z)) ∧
  ∀ Z Z', Z ⊆ D.verts → Z' ⊆ Z → Z.card < q → β Z ⊆ β Z'

/-- `D` has a haven of order `q` (see `IsHaven`). -/
def HasHaven (D : Digraph V) (q : ℕ) : Prop := ∃ β, IsHaven D q β

/-- Line 10198 (variant used to explain why strong components must be non-empty): a "haven" in which
`β(Z)` may also be the empty set when `D - Z` has no vertex, as if the vertexless digraph had the empty
set as a strong component. Not a notion of the paper; it formalizes the alternative convention that the
remark at line 10198 excludes. -/
def IsHavenEmptyAllowed (D : Digraph V) (q : ℕ) (β : Finset V → Finset V) : Prop :=
  (∀ Z, Z ⊆ D.verts → Z.card < q →
    IsStrongComponent (D.deleteVerts Z) (β Z) ∨ ((D.deleteVerts Z).verts = ∅ ∧ β Z = ∅)) ∧
  ∀ Z Z', Z ⊆ D.verts → Z' ⊆ Z → Z.card < q → β Z ⊆ β Z'

/-! ### The width test and the decision algorithm of `thm:long-cycle-algorithm` -/

/-- `prop:clms-width-test` (lines 10193-10195), as an input of the algorithms of Section 15: what the
width test outputs, without its running time (PROMPT section 7). "There is an algorithm that, given a
digraph `D` on `n ≥ 1` vertices and an integer `q ≥ 1`, ... either correctly reports that `D` has a haven
of order `q` or produces an arboreal decomposition of `D` of width at most `3q-2`."

The width test is modelled by two functions: the predicate `reportsHaven D q` ("the test reports a haven
of order `q` in `D`") and the triple `decomp D q = (Y, Θ, Ω)` ("the arboreal decomposition that the test
produces"; its value matters only when no haven is reported). Its specification: for every digraph `D`
with at least one vertex and every integer `q ≥ 1`, if it reports a haven of order `q` then `D` has one
("correctly reports"), and otherwise `decomp D q` is an arboreal decomposition of `D` of width at most
`3q - 2` (the width is an integer, so `3q - 2` is not truncated). The decomposition is part of the model
because the algorithm of `thm:long-cycle-algorithm` runs the linkage algorithm on it (lines 10256-10257).
The specification does not say how the decomposition is built; in particular it does not include the
"required property" of `par:jrst-correctness` (`HasComponentProperty`). For the paper, that property is
what makes the algorithm of [Johnson2001, (4.4)] correct and polynomial as written (lines 10313-10317:
the description of (4.4) assumes a numbering of the arcs leaving a vertex that may not exist, and the
proofs of (4.3) and (4.4) use that every `S_i` is disjoint from `Θ^y`; line 10384: "For a decomposition
with the required property, the analysis of [Johnson2001] applies as written"); this is why the
algorithm of `prop:jrst-linkage` first runs the width test (line 10221). The paper proves the property
for the decompositions that the width test builds as described in `par:jrst-correctness`
(`par_jrst_correctness.width_test_property`, stated for the construction `WidthTestBuilds`), not for every
decomposition that the statement of `prop:clms-width-test` allows. Model gap: no statement relates
`IsWidthTestOutcome` to `WidthTestBuilds`, so `width_test_property` does not apply to the decomposition
`decomp D q` of this model. It plays no role in the formal statements: in the output-only model of PROMPT
section 7, the linkage algorithm is any correct answer function (`IsLinkageAnswer`, and
`Paper.Cited.Johnson2001_4_8` for every decomposition, as in its source), so its answer is correct on
every decomposition, with or without the property. -/
def IsWidthTestOutcome (reportsHaven : Digraph V → ℕ → Prop)
    (decomp : Digraph V → ℕ → Digraph ℕ × (ℕ × ℕ → Finset V) × (ℕ → Finset V)) : Prop :=
  ∀ (D : Digraph V) (q : ℕ), D.verts.Nonempty → 1 ≤ q →
    (reportsHaven D q → HasHaven D q) ∧
    (¬ reportsHaven D q →
      IsArborealDecomp D (decomp D q).1 (decomp D q).2.1 (decomp D q).2.2 ∧
        decompWidth (decomp D q).1 (decomp D q).2.1 (decomp D q).2.2 ≤ 3 * (q : ℤ) - 2)

/-- `prop:jrst-linkage` (lines 10215-10216): `Q₁, …, Q_k` are "pairwise disjoint paths ..., where each
`Q_i` is a path from `x_i` to `y_i`" in `D`. The family is indexed by `Fin k` (`i ∈ [k]` is `i : Fin k`);
the vertices `x_i`, `y_i` need not be distinct (for `x_i = y_i` the trivial path is allowed,
Section 3.1). -/
def IsPrescribedLinkage {k : ℕ} (D : Digraph V) (x y : Fin k → V) (Q : Fin k → List V) : Prop :=
  (∀ i, IsPath D (Q i) ∧ StartsAt (Q i) (x i) ∧ EndsAt (Q i) (y i)) ∧
  ∀ i j, i ≠ j → Disjoint (Q i).toFinset (Q j).toFinset

/-- `D` has pairwise disjoint paths `Q_i` from `x_i` to `y_i`, `i ∈ [k]` (see `IsPrescribedLinkage`). -/
def HasPrescribedLinkage {k : ℕ} (D : Digraph V) (x y : Fin k → V) : Prop :=
  ∃ Q, IsPrescribedLinkage D x y Q

/-- `prop:jrst-linkage` (lines 10214-10218), as an input of the algorithm of `thm:long-cycle-algorithm`:
what the linkage algorithm outputs, for fixed `k` and `w`, without its running time (PROMPT section 7).
"There is an algorithm that, given a digraph `D` on `n` vertices, an arboreal decomposition of `D` of width
at most `w`, and vertices `x_1, y_1, …, x_k, y_k` of `D`, decides whether `D` has pairwise disjoint paths
`Q_1, …, Q_k`, where each `Q_i` is a path from `x_i` to `y_i`."

The algorithm is modelled by its answer function `ans D Y Θ Ω x y`; its specification: for every input as
in the statement (an arboreal decomposition `(Y, Θ, Ω)` of `D` of width at most `w`, in `ℤ`, and vertices
`x_i`, `y_i` of `D`), the answer is `true` exactly when the paths exist. `prop:jrst-linkage` says that, for
all `k ≥ 1` and `w ≥ 0`, such an answer function exists; its statement `Paper.Statements.prop_jrst_linkage`
is this existence, written out. -/
def IsLinkageAnswer (k w : ℕ)
    (ans : Digraph V → Digraph ℕ → (ℕ × ℕ → Finset V) → (ℕ → Finset V) → (Fin k → V) → (Fin k → V) →
      Bool) : Prop :=
  ∀ (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V) (x y : Fin k → V),
    IsArborealDecomp D Y Θ Ω → decompWidth Y Θ Ω ≤ (w : ℤ) → (∀ i, x i ∈ D.verts ∧ y i ∈ D.verts) →
    (ans D Y Θ Ω x y = true ↔ HasPrescribedLinkage D x y)

/-- Proof of `thm:long-cycle-algorithm` (lines 10247-10248): "families of `k` pairwise disjoint directed
paths `P_1, …, P_k` in `D`, each with exactly `ℓ` vertices". Indexed by `Fin k`; a path with exactly `ℓ`
vertices is a list of length `ℓ` (`IsPath`: distinct vertices). -/
def IsPathFamily {k : ℕ} (D : Digraph V) (ℓ : ℕ) (P : Fin k → List V) : Prop :=
  (∀ i, IsPath D (P i) ∧ (P i).length = ℓ) ∧
  ∀ i j, i ≠ j → Disjoint (P i).toFinset (P j).toFinset

/-- Proof of `thm:long-cycle-algorithm` (line 10250): "let `D'` be the digraph obtained from `D` by
deleting all inner vertices of the paths `P_i`". -/
def familyResidual {k : ℕ} (D : Digraph V) (P : Fin k → List V) : Digraph V :=
  D.deleteVerts (Finset.univ.biUnion (fun i => innerVerts (P i)))

/-- Proof of `thm:long-cycle-algorithm` (lines 10247-10266): the answer of the decision algorithm, for the
parameters `k`, `ℓ` and `b = p(r)`, given the width test `(reportsHaven, decomp)` (see
`IsWidthTestOutcome`) and the answer function `ans` of the linkage algorithm of `prop:jrst-linkage` (see
`IsLinkageAnswer`). "We first give a decision algorithm. ... If no family leads to a yes answer, we answer
no." It answers yes if and only if some enumerated family `P_1, …, P_k` (see `IsPathFamily`), with
`s_i = st(P_i)` and `t_i = en(P_i)`, leads to a yes answer: either the width test reports a haven of order
`b + 1` in `D' = familyResidual D P` (line 10252), or "we then run the algorithm of `prop:jrst-linkage` with
this decomposition" (line 10257), that is, `ans` applied to `D'`, the decomposition `decomp D' (b + 1)`
that the width test produced, and the terminals `t_i` (sources) and `s_i` (sinks), answers `true`
("If such paths exist, we answer yes", line 10259). -/
def LongCycleDecision (reportsHaven : Digraph V → ℕ → Prop)
    (decomp : Digraph V → ℕ → Digraph ℕ × (ℕ × ℕ → Finset V) × (ℕ → Finset V)) (k : ℕ)
    (ans : Digraph V → Digraph ℕ → (ℕ × ℕ → Finset V) → (ℕ → Finset V) → (Fin k → V) → (Fin k → V) →
      Bool) (ℓ b : ℕ) (D : Digraph V) : Prop :=
  ∃ (P : Fin k → List V) (s t : Fin k → V), IsPathFamily D ℓ P ∧
    (∀ i, StartsAt (P i) (s i) ∧ EndsAt (P i) (t i)) ∧
    (reportsHaven (familyResidual D P) (b + 1) ∨
      ans (familyResidual D P) (decomp (familyResidual D P) (b + 1)).1
        (decomp (familyResidual D P) (b + 1)).2.1 (decomp (familyResidual D P) (b + 1)).2.2 t s = true)

open scoped Classical in
/-- Proof of `thm:long-cycle-algorithm` (lines 10271-10272): the self-reduction. "To recover the cycles
after a yes answer, we consider the arcs of `D` one at a time, and we delete an arc whenever the decision
algorithm still answers yes after its deletion." `selfReduce dec F es` processes the arcs of the list
`es` in order, starting from `F`; `dec` is the answer of the decision algorithm. The algorithm runs it
on the input digraph and a list of its arcs, each once. -/
noncomputable def selfReduce (dec : Digraph V → Prop) : Digraph V → List (V × V) → Digraph V
  | F, [] => F
  | F, e :: es => if dec (F.deleteArc e) then selfReduce dec (F.deleteArc e) es else selfReduce dec F es

/-- `thm:long-cycle-algorithm` (line 10234): "let `r = max{2, k, ⌈ℓ/2⌉}`". In `ℕ`, `⌈ℓ/2⌉ = (ℓ+1)/2`
(floor division). -/
def longCycleR (k ℓ : ℕ) : ℕ := max 2 (max k ((ℓ + 1) / 2))

/-! ### Source notions for the cited results of Sections 14 and 15 -/

/-- [Johnson2001] (published version, J. Combin. Theory Ser. B 82 (2001), p. 149):
"A *linkage* in a digraph `D` is a subdigraph `L` of `D` such
that every weak component of `L` (that is, a component of the underlying undirected graph) is a directed
path. Let `σ = (s_1, t_1, s_2, t_2, ..., s_k, t_k)` be a sequence of `2k` (not necessarily distinct)
vertices of `D`. We say that a linkage `L` is a *`σ`-linkage* if the weak components of `L` can be
numbered `P_1, P_2, ..., P_k` in such a way that, for `i = 1, 2, ..., k`, the digraph `P_i` is a directed
path with first vertex `s_i` and last vertex `t_i`."

Formalization: `σ` is given by the two maps `s t : Fin k → V`. `L` is a `σ`-linkage if there are
pairwise vertex-disjoint paths `P_i` of `D` from `s_i` to `t_i` with `L = ⋃_i P_i` (each path regarded as
the subgraph of its vertices and arcs, `listGraph`). This is equivalent to the source's definition: the
weak components of a union of pairwise disjoint paths, with only the arcs of the paths, are these paths,
and conversely the weak components of `L` are pairwise disjoint and cover `L`. -/
def IsSigmaLinkage {k : ℕ} (D L : Digraph V) (s t : Fin k → V) : Prop :=
  ∃ P : Fin k → List V, IsPrescribedLinkage D s t P ∧ L = Digraph.biUnion Finset.univ (fun i => listGraph (P i))

/-- [Johnson2001] (published version, J. Combin. Theory Ser. B 82 (2001), p. 140):
"By an *arborescence* we mean a directed graph `R` such that `R` has
a vertex `r₀`, called the *root* of `R`, with the property that for every vertex `r ∈ V(R)` there is a
unique directed walk from `r₀` to `r`."

Formalization: `R` on vertices in `ℕ` (as in `IsArborealDecomp`); a directed walk is `IsWalk` (a
non-empty list of vertices of `R` whose consecutive entries are arcs). This is the source's definition,
not the paper's `IsArborescence`; the two are equivalent for finite digraphs. The direction that the paper
uses (every arboreal decomposition of `def:dtw` is one of [Johnson2001], line 10077) is the first part of
`sec_main_patterns.decomp_compat`. -/
def IsJRSTArborescence (R : Digraph ℕ) (r₀ : ℕ) : Prop :=
  r₀ ∈ R.verts ∧ ∀ r ∈ R.verts, ∃! W : List ℕ, IsWalk R W ∧ StartsAt W r₀ ∧ EndsAt W r

open scoped Classical in
/-- [Johnson2001] (published version, p. 140): "If `r, r' ∈ V(R)` we write `r' > r` if `r' ≠ r` and there
exists a directed walk in `R` with initial vertex `r` and terminal vertex `r'`. If `e ∈ E(R)` we write
`r' > e` if either `r' = r` or `r' > r`, where `r` is the head of `e`. ... An *arboreal decomposition* of
a digraph `D` is a triple `(R, X, W)`, where `R` is an arborescence and `X = (X_e : e ∈ E(R))` and
`W = (W_r : r ∈ V(R))` are sets of vertices of `D` that satisfy (D1) `(W_r : r ∈ V(R))` is a partition of
`V(D)` into nonempty sets, and (D2) if `e ∈ E(R)`, then `⋃{W_r : r ∈ V(R), r > e}` is `X_e`-normal. The
*width* of `(R, X, W)` is the least integer `w` such that, for all `r ∈ V(R)`, `|W_r ∪ ⋃_{e∼r} X_e| ≤ w+1`."
(p. 140); "We say that a set `S ⊆ V(D) - Z` is *`Z`-normal* if there is no directed walk in `D∖Z` with
first and last vertices in `S` that uses a vertex of `D∖(Z ∪ S)`."

Formalization: the arborescence is `IsJRSTArborescence`; `{r : r > e}` is the set of vertices `r` of `R`
with a directed walk from the head of `e` to `r` (this includes the head itself, by the trivial walk);
`Z`-normality is `IsNormal` (which includes `S ∩ Z = ∅`, from `S ⊆ V(D) - Z`); the width is
`decompWidth`. -/
def IsJRSTDecomp (D : Digraph V) (R : Digraph ℕ) (X : ℕ × ℕ → Finset V) (W : ℕ → Finset V) : Prop :=
  (∃ r₀, IsJRSTArborescence R r₀) ∧
  (∀ e ∈ R.arcs, X e ⊆ D.verts) ∧
  (∀ r ∈ R.verts, (W r).Nonempty ∧ W r ⊆ D.verts) ∧
  (∀ r ∈ R.verts, ∀ r' ∈ R.verts, r ≠ r' → Disjoint (W r) (W r')) ∧
  (∀ v ∈ D.verts, ∃ r ∈ R.verts, v ∈ W r) ∧
  (∀ e ∈ R.arcs, IsNormal D (X e)
    ((R.verts.filter (fun r => ∃ Wk : List ℕ, IsWalk R Wk ∧ StartsAt Wk e.2 ∧ EndsAt Wk r)).biUnion W))

/-- [CLMS22, Definition 2.4] (arXiv 2007.07738v2, p. 9),
used by the paper at lines 10371 and 10383 without being restated: "We say that an arboreal decomposition
`(R, X, W)` of a digraph `D` is *nice* if (iii) for every `e ∈ E(R)`, `⋃{W_r : r ∈ V(R), r > e}` induces a
strong component of `D ∖ X_e`, and (iv) if `r ∈ V(R)` and `r_1, …, r_ℓ` are the out-neighbors of `r` in
`R`, then `(⋃_{1≤i≤ℓ} W_{r_i}) ∩ (⋃_{e∼r} X_e) = ∅`."

Formalization: the arboreal decompositions of [CLMS22, Definition 2.3] are those of `def:dtw` (`rem:clms`,
`IsArborealDecomp`), and "`r > e`" means that `r` lies in the subtree below `e` (`rem:clms`). In (iii),
"induces a strong component of `D ∖ X_e`" is `IsStrongComponent (D - X_e) S` for the union `S` below `e`
(the union is disjoint from `X_e`, so `D[S] = (D - X_e)[S]`). In (iv), the out-neighbours of `r` are the
heads of the arcs of `R` with tail `r`. -/
def IsNiceDecomp (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V) : Prop :=
  IsArborealDecomp D Y Θ Ω ∧
  (∀ e ∈ Y.arcs, IsStrongComponent (D.deleteVerts (Θ e)) ((subtreeBelow Y e).biUnion Ω)) ∧
  (∀ r ∈ Y.verts,
    Disjoint ((Y.arcs.filter (fun e => e.1 = r)).biUnion (fun e => Ω e.2)) (incidentGuards Y Θ r))

/-- [HKMM26b, Definition 2.10] (arXiv 2602.11716v1, p. 9),
the variant of arboreal decompositions mentioned at line 10077: "A directed tree-decomposition of a
digraph `D` is a triple `(T, β, γ)`, where `β : V(T) → 2^{V(D)}` and `γ : E(T) → 2^{V(D)}` are functions
and `T` is an arborescence such that (T1) `{β(t) : t ∈ V(T)}` is a partition of `V(D)` into (possibly
empty) sets and (T2) for every `e = (s, t) ∈ E(T)`, there is no closed directed walk in `D - γ(e)`
containing a vertex in `A` and a vertex in `B`, where `A = ⋃{β(t) : t ∈ V(T_t)}` and `B = V(D) ∖ A`."
The width is defined as for arboreal decompositions: "the smallest integer `w` such that `|Γ(t)| ≤ w+1`
for all `t ∈ V(T)`", with `Γ(t) = β(t) ∪ ⋃{γ(e) : e ∼ t}`, which is `decompWidth`.

Formalization: `T` is an arborescence in the sense of `def:dtw` (HKMM26b: "an acyclic directed graph
obtained from an undirected rooted tree by orienting all edges away from the root. That is, `T` has a
vertex `r₀`, called the root of `T`, with the property that for every `r ∈ V(T)` there is a unique directed
path from `r₀` to `r` in `T`"; equivalent for finite digraphs), on vertices in `ℕ`; `β = Ω` and `γ = Θ`
take values in the subsets of `V(D)`; `T_t` is the set of vertices reachable from `t`, the subtree below `e = (s,t)`.
"Partition into possibly empty sets": the bags are subsets of `V(D)`, pairwise disjoint and cover `V(D)`.
A closed directed walk is a walk (`IsWalk`) whose first and last vertices coincide. -/
def IsHKMMDecomp (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V) : Prop :=
  (∃ r, IsArborescence Y r) ∧
  (∀ e ∈ Y.arcs, Θ e ⊆ D.verts) ∧
  (∀ y ∈ Y.verts, Ω y ⊆ D.verts) ∧
  (∀ y ∈ Y.verts, ∀ y' ∈ Y.verts, y ≠ y' → Disjoint (Ω y) (Ω y')) ∧
  (∀ v ∈ D.verts, ∃ y ∈ Y.verts, v ∈ Ω y) ∧
  (∀ e ∈ Y.arcs, ∀ W, IsWalk (D.deleteVerts (Θ e)) W → W.head? = W.getLast? →
    (∃ a ∈ W, a ∈ (subtreeBelow Y e).biUnion Ω) → ∀ b ∈ W, b ∈ D.verts → b ∈ (subtreeBelow Y e).biUnion Ω)

namespace CLMS22

/-- [CLMS22, Definition 2.9] (arXiv 2007.07738v2, p. 11),
used in the statement of [CLMS22, Theorem 2.19] (`Paper.Cited.CLMS22_thm_2_19`): "A *haven of order `k`* in
`D` is a function `β` assigning to every set `Z ⊆ V(D)`, with `|Z| ≤ k - 1`, the vertex set of a strong
component of `D ∖ Z` in such way that if `Z' ⊆ Z ⊆ V(D)` then `β(Z) ⊆ β(Z')`." Here `k` is a non-negative
integer (Theorem 2.19: "Let `D` be a digraph and `k` be a non-negative integer").

Formalization: `|Z| ≤ k - 1` is compared in `ℤ` (so for `k = 0` no set is constrained, as in the source);
"the vertex set of a strong component of `D ∖ Z`" is `CLMS22.IsStrongComponent` (CLMS22, Section 2.1:
"a maximal induced subdigraph of `D` that is strongly connected"), read literally, so that the empty set
is the strong component of a digraph without vertices; the monotonicity is required for the sets `Z` on
which `β` is defined (`|Z| ≤ k - 1`). The paper reads CLMS22's strong components as non-empty (line 10198);
under that reading these havens are the paper's (`sec_algorithms.clms_havens`). -/
def IsHaven (D : Digraph V) (k : ℕ) (β : Finset V → Finset V) : Prop :=
  (∀ Z, Z ⊆ D.verts → (Z.card : ℤ) ≤ (k : ℤ) - 1 → CLMS22.IsStrongComponent (D.deleteVerts Z) (β Z)) ∧
  ∀ Z Z', Z ⊆ D.verts → Z' ⊆ Z → (Z.card : ℤ) ≤ (k : ℤ) - 1 → β Z ⊆ β Z'

end CLMS22

/-! ### The paragraph `par:jrst-correctness` (lines 10301-10387) -/

/-- Lines 10313-10314: "the arcs `e_1, …, e_d` must be numbered so that no arc of `D` has its head in
`S_i` and its tail in `S_j` for `i < j`", where `e_1, …, e_d` are the arcs of `Y` leaving `y` and `S_i` is
the union of the sets `Ω_z` over the subtree below `e_i` (line 10312).

Formalization: a numbering is an injective map `σ` from the arcs leaving `y` to `ℕ` (it orders them); the
condition is required for all arcs `e, e'` leaving `y` with `σ e < σ e'`. -/
def HasOutArcNumbering (D : Digraph V) (Y : Digraph ℕ) (Ω : ℕ → Finset V) (y : ℕ) : Prop :=
  ∃ σ : ℕ × ℕ → ℕ, Set.InjOn σ {e | e ∈ Y.arcs ∧ e.1 = y} ∧
    ∀ e ∈ Y.arcs, ∀ e' ∈ Y.arcs, e.1 = y → e'.1 = y → σ e < σ e' →
      ∀ a ∈ D.arcs, ¬ (a.2 ∈ (subtreeBelow Y e).biUnion Ω ∧ a.1 ∈ (subtreeBelow Y e').biUnion Ω)

/-- Lines 10315, 10376, 10382: "the required property" of a decomposition: at every vertex `y` of the
arborescence, every set `S_i` (the union of the sets `Ω_z` over the subtree below an arc `e_i` leaving `y`)
is "the vertex set of a strong component of `D - Θ^y`", where `Θ^y` is the union of the sets `Θ_e` over
the arcs `e` incident to `y` (`incidentGuards`). -/
def HasComponentProperty (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V) :
    Prop :=
  ∀ e ∈ Y.arcs, IsStrongComponent (D.deleteVerts (incidentGuards Y Θ e.1)) ((subtreeBelow Y e).biUnion Ω)

/-- Line 10321: "an *arboreal predecomposition*, ..., which is defined like an arboreal decomposition
except that some sets `Ω_z` may be empty". Formalization: `IsArborealDecomp` without the non-emptiness of
the bags (the paper's description; the addendum [JRSTadd] also requires the bag of the root to be
non-empty and allows an empty union below an arc, which is `Θ_e`-normal anyway). -/
def IsArborealPredecomp (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V) :
    Prop :=
  (∃ r, IsArborescence Y r) ∧
  (∀ e ∈ Y.arcs, Θ e ⊆ D.verts) ∧
  (∀ y ∈ Y.verts, Ω y ⊆ D.verts) ∧
  (∀ y ∈ Y.verts, ∀ y' ∈ Y.verts, y ≠ y' → Disjoint (Ω y) (Ω y')) ∧
  (∀ v ∈ D.verts, ∃ y ∈ Y.verts, v ∈ Ω y) ∧
  (∀ e ∈ Y.arcs, IsNormal D (Θ e) ((subtreeBelow Y e).biUnion Ω))

open scoped Classical in
/-- Line 10309 (description of the width test): the vertex sets of the new leaves of a refinement. "for
every strong component `C` of `D - X` and every strong component `B` of `C - T` with `V(B) ⊆ Ω_y`, it
adds a child `z_B` of `y`, with `Ω_{z_B} = V(B)`". `refinementBags D T X Ωy` is the set of these sets
`V(B)`, where `C - T` is the strong component `(D - X)[V(C)]` minus `T`. Distinct pairs `(C, B)` give
distinct sets `V(B)` (the strong components `C` are disjoint and `V(B) ⊆ V(C)` is non-empty). -/
noncomputable def refinementBags (D : Digraph V) (T X Ωy : Finset V) : Finset (Finset V) :=
  D.verts.powerset.filter (fun B => ∃ C, IsStrongComponent (D.deleteVerts X) C ∧
    IsStrongComponent (((D.deleteVerts X).induce C).deleteVerts T) B ∧ B ⊆ Ωy)

/-- Lines 10305-10309 (one iteration of the width test, "following the proof of [CLMS22, Theorem
2.17]"): the triple `(Y', Θ', Ω')` arises from `(Y, Θ, Ω)` by refining the leaf `y` with the sets `T`
and `X`, the new children being numbered by `z`. "Otherwise, let `T` be the set `Θ_e` of the arc `e`
entering `y`, or `T = ∅` if `y` is the root. ... the algorithm chooses a set `X` that meets `Ω_y` and
satisfies `|X| < |Ω_y|`, keeps the non-empty set `Ω_y ∩ X` at `y`, and breaks the rest of `Ω_y` into new
leaves below `y`. Namely, for every strong component `C` of `D - X` and every strong component `B` of
`C - T` with `V(B) ⊆ Ω_y`, it adds a child `z_B` of `y`, with `Ω_{z_B} = V(B)` and
`Θ_{yz_B} = X ∪ (V(C) ∩ T)`."

Formalization: `y` is a vertex of `Y` with no arc leaving it (a leaf); `T` is `Θ_{(x,y)}` for an arc
`(x,y)` of `Y`, or `∅` if no arc of `Y` enters `y` (in an arborescence this is the root); `X ⊆ V(D)`
meets `Ω_y` and `|X| < |Ω_y|`; the new vertices `z_B` (`B ∈ refinementBags D T X Ω_y`) are pairwise
distinct natural numbers that are not vertices of `Y`; `Y'` has the vertices and arcs of `Y` and the new
vertices `z_B` and arcs `y z_B`; `Ω'` agrees with `Ω` on the vertices of `Y` other than `y`,
`Ω'_y = Ω_y ∩ X` and `Ω'_{z_B} = B`; `Θ'` agrees with `Θ` on the arcs of `Y`, and `Θ'_{y z_B} =
X ∪ (C ∩ T)` for the strong component `C` of `D - X` that contains `B`. The test "for which
`|Ω_y ∪ ⋃_{e∼y} Θ_e|` is too large" is not part of this relation (see `IsWidthTestStep`). -/
def IsRefinement (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V) (y : ℕ)
    (T X : Finset V) (z : Finset V → ℕ) (Y' : Digraph ℕ) (Θ' : ℕ × ℕ → Finset V) (Ω' : ℕ → Finset V) :
    Prop :=
  y ∈ Y.verts ∧ (∀ e ∈ Y.arcs, e.1 ≠ y) ∧
  ((∃ x, (x, y) ∈ Y.arcs ∧ T = Θ (x, y)) ∨ ((∀ x, (x, y) ∉ Y.arcs) ∧ T = ∅)) ∧
  X ⊆ D.verts ∧ (X ∩ Ω y).Nonempty ∧ X.card < (Ω y).card ∧
  Set.InjOn z (refinementBags D T X (Ω y)) ∧
  (∀ B ∈ refinementBags D T X (Ω y), z B ∉ Y.verts) ∧
  Y'.verts = Y.verts ∪ (refinementBags D T X (Ω y)).image z ∧
  Y'.arcs = Y.arcs ∪ (refinementBags D T X (Ω y)).image (fun B => (y, z B)) ∧
  (∀ u ∈ Y.verts, u ≠ y → Ω' u = Ω u) ∧ Ω' y = Ω y ∩ X ∧
  (∀ B ∈ refinementBags D T X (Ω y), Ω' (z B) = B) ∧
  (∀ e ∈ Y.arcs, Θ' e = Θ e) ∧
  (∀ B ∈ refinementBags D T X (Ω y), ∃ C, IsStrongComponent (D.deleteVerts X) C ∧ B ⊆ C ∧
    Θ' (y, z B) = X ∪ (C ∩ T))

/-- Lines 10306-10307: one iteration of the width test that refines a leaf. "In each iteration, it looks
for a leaf `y` for which `|Ω_y ∪ ⋃_{e∼y} Θ_e|` is too large, and it stops if there is none." The
threshold "too large" is not specified in the paper (in [CLMS22, proof of Theorem 2.17] it is `3k`);
it is the parameter `m`: the leaf `y` is refined only if `|Ω_y ∪ ⋃_{e∼y} Θ_e| ≥ m`. -/
def IsWidthTestStep (D : Digraph V) (m : ℕ) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V)
    (Y' : Digraph ℕ) (Θ' : ℕ × ℕ → Finset V) (Ω' : ℕ → Finset V) : Prop :=
  ∃ y T X z, IsRefinement D Y Θ Ω y T X z Y' Θ' Ω' ∧ m ≤ (nodeBag Y Θ Ω y).card

/-- Line 10305: "It starts with the trivial decomposition, in which a single vertex of the arborescence
carries all of `V(D)`": `Y` has one vertex `y₀`, no arc, and `Ω_{y₀} = V(D)`. -/
def IsTrivialDecomp (D : Digraph V) (Y : Digraph ℕ) (Ω : ℕ → Finset V) : Prop :=
  ∃ y₀, Y.verts = {y₀} ∧ Y.arcs = ∅ ∧ Ω y₀ = D.verts

/-- Lines 10304-10309: the triples that the width test builds, with the threshold `m` for "too large":
the trivial decomposition, and every triple obtained from a triple built so far by one iteration
(`IsWidthTestStep`). -/
inductive WidthTestBuilds (D : Digraph V) (m : ℕ) :
    Digraph ℕ → (ℕ × ℕ → Finset V) → (ℕ → Finset V) → Prop
  | start (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V) :
      IsTrivialDecomp D Y Ω → WidthTestBuilds D m Y Θ Ω
  | step (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V) (Y' : Digraph ℕ)
      (Θ' : ℕ × ℕ → Finset V) (Ω' : ℕ → Finset V) :
      WidthTestBuilds D m Y Θ Ω → IsWidthTestStep D m Y Θ Ω Y' Θ' Ω' → WidthTestBuilds D m Y' Θ' Ω'

/-! ### The example of `fig:jrst-example` -/

/-- `fig:jrst-example` (a): "A digraph `D` with the arcs `aa'`, `a'a`, `bb'`, and `b'b` (black), the arcs
`ab` and `ba` (red), and an isolated vertex `v`." Encoding: `a' = 0`, `a = 1`, `b = 2`, `b' = 3`,
`v = 4`. -/
def jrstExD : Digraph ℕ where
  verts := {0, 1, 2, 3, 4}
  arcs := {(1, 0), (0, 1), (2, 3), (3, 2), (1, 2), (2, 1)}
  arcs_sub := by decide
  loopless := by decide

/-- `fig:jrst-example` (b), the arborescence (from the figure): the root `0` (bag `{v}`), its children `1`
(bag `{a'}`) and `3` (bag `{b'}`), the child `2` of `1` (bag `{a}`) and the child `4` of `3` (bag
`{b}`). -/
def jrstExY : Digraph ℕ where
  verts := {0, 1, 2, 3, 4}
  arcs := {(0, 1), (1, 2), (0, 3), (3, 4)}
  arcs_sub := by decide
  loopless := by decide

/-- `fig:jrst-example` (b), the sets `Θ_e` "next to each arc `e`": `Θ_{01} = {b}`, `Θ_{12} = {a', b}`,
`Θ_{03} = {a}`, `Θ_{34} = {a, b'}` (encoding of `jrstExD`); `∅` elsewhere (unused). -/
def jrstExTheta : ℕ × ℕ → Finset ℕ
  | (0, 1) => {2}
  | (1, 2) => {0, 2}
  | (0, 3) => {1}
  | (3, 4) => {1, 3}
  | _ => ∅

/-- `fig:jrst-example` (b), "the set `Ω_z` in each vertex `z` of the arborescence": `Ω_0 = {v}`,
`Ω_1 = {a'}`, `Ω_2 = {a}`, `Ω_3 = {b'}`, `Ω_4 = {b}` (encoding of `jrstExD`); `∅` elsewhere (unused). -/
def jrstExOmega : ℕ → Finset ℕ
  | 0 => {4}
  | 1 => {0}
  | 2 => {1}
  | 3 => {3}
  | 4 => {2}
  | _ => ∅

end Paper.Defs
