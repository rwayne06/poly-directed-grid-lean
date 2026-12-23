import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Paper.Defs.WellLinked
import Paper.Defs.Prelim
import Paper.Defs.Time
import Paper.Defs.Chains

/-!
# The density theorem: parameters, entered and missed paths, hits (Section 6, `sec:density`)

This file contains the definitions of Section 6 (`main.tex`, lines 4815-5316): the parameters of
`eq:dense-params` and `eq:gamma`, the notion of a path of well-linked sets that is entered along one
linkage and missed by another (`def:entered`), the hits and the sets `Π(J)` of `thm:density`, and the
local objects of the proofs of `thm:density`, `cor:timed-dense` and `cor:acyclic`.

All parameters are real numbers (`ℝ`). The paper's `w₀` and `L` are natural numbers (the statements
carry the hypotheses `1 ≤ w₀` and `3 ≤ L`), and `δ` is a real number with `δ > 0` and `1/δ` an
integer (`IsDensDelta`). The closed forms, the integrality and the inequalities that the paper states
about the parameters are claims (`Paper.Statements`), not part of the definitions.
-/

namespace Paper.Defs

/-! ### Parameters (`eq:dense-params`, `eq:gamma`) -/

/-- Line 4830: "Let `δ>0` be such that `1/δ` is an integer." -/
def IsDensDelta (δ : ℝ) : Prop := 0 < δ ∧ ∃ N : ℤ, 1 / δ = (N : ℝ)

/-- `eq:dense-params` (lines 4831-4838): "From `w₀`, `L`, and `δ`, we define
`a = max(4/δ, 2^{11} w₀ L)`". Real-valued; `densA w L δ` is the paper's `a(w,δ)` at `(w, L, δ)`
(line 4858: "the values of (eq:dense-params) ... at `(w',L,δ')`"). -/
noncomputable def densA (w L : ℕ) (δ : ℝ) : ℝ := max (4 / δ) (2 ^ 11 * (w : ℝ) * L)

/-- `eq:dense-params`: "`ε = 1/a`". -/
noncomputable def densEps (w L : ℕ) (δ : ℝ) : ℝ := 1 / densA w L δ

/-- `eq:dense-params`: "`ρ = 1/(8 w₀ L)`". -/
noncomputable def densRho (w L : ℕ) : ℝ := 1 / (8 * (w : ℝ) * L)

/-- `eq:dense-params`: "`K = 2^9 L^2 a`". Real-valued; that it is a positive integer is the claim
`sec_density.params_pos_int`. -/
noncomputable def densK (w L : ℕ) (δ : ℝ) : ℝ := 2 ^ 9 * (L : ℝ) ^ 2 * densA w L δ

/-- `eq:dense-params`: "`ν = ε/K = 1/(2^9 L^2 a^2)`". Defined by the first expression `ε/K`; the
closed form is the claim `eq_dense_params.closed_forms`. -/
noncomputable def densNu (w L : ℕ) (δ : ℝ) : ℝ := densEps w L δ / densK w L δ

/-- `eq:dense-params`: "`h₁ = 2^{11} w₀ L^2/ν^2 = 2^{29} w₀ L^6 a^4`". Defined by the first
expression; the closed form is the claim `eq_dense_params.closed_forms`. -/
noncomputable def densH1 (w L : ℕ) (δ : ℝ) : ℝ := 2 ^ 11 * (w : ℝ) * (L : ℝ) ^ 2 / densNu w L δ ^ 2

/-- `eq:dense-params`: "`n_* = 16 w₀ h₁/ν = 2^{42} w₀^2 L^8 a^6`". Defined by the first expression;
`densNStar w L δ` is the paper's `n_*(w,δ)` at `(w, L, δ)`. -/
noncomputable def densNStar (w L : ℕ) (δ : ℝ) : ℝ := 16 * (w : ℝ) * densH1 w L δ / densNu w L δ

/-- `eq:dense-params`: "`h_M = 8 w₀ n_*/ν = 2^{54} w₀^3 L^{10} a^8`". Defined by the first
expression; `densHM w L δ` is the paper's `h_M(w,δ)`. -/
noncomputable def densHM (w L : ℕ) (δ : ℝ) : ℝ := 8 * (w : ℝ) * densNStar w L δ / densNu w L δ

/-- `eq:gamma` (lines 4839-4842): "`γ = 32K/ν = 2^{23} L^4 a^3`". Defined by the first expression;
`densGamma w L δ` is the paper's `γ(w,δ)`. -/
noncomputable def densGamma (w L : ℕ) (δ : ℝ) : ℝ := 32 * densK w L δ / densNu w L δ

/-! ### Entered and missed (`def:entered`) -/

variable {V : Type} [DecidableEq V]

/-- `def:entered`, item (D1) (line 4867): "`A(S₁)` has exactly one vertex on each of `w` paths of
`𝓧`, and `B(S_p)` has exactly one vertex on each of `w` paths of `𝓧`, which need not be the same
paths".

Formalization: for the path of well-linked sets `p` with clusters `S_a, …, S_b` (the paper's
`S₁, …, S_p`, see the index shift of line 3510), there are `w` paths of `X` each of which contains
exactly one vertex of `A(S_a)`, and there are `w` paths of `X` each of which contains exactly one
vertex of `B(S_b)`. These are the paths "named in (D1)". -/
def EnteredD1 (p : WLData V) (w a b : ℕ) (X : Finset (List V)) : Prop :=
  (∃ X₁ ⊆ X, X₁.card = w ∧ ∀ P ∈ X₁, (P.toFinset ∩ p.A a).card = 1) ∧
  (∃ X₂ ⊆ X, X₂.card = w ∧ ∀ P ∈ X₂, (P.toFinset ∩ p.B b).card = 1)

/-- `def:entered`, item (D2) (lines 4868-4869): "the part of each path named in (D1) for `A(S₁)`
before its vertex in `A(S₁)`, and the part of each path named in (D1) for `B(S_p)` after its vertex
in `B(S_p)`, have no vertex on the path of well-linked sets, that is, in its clusters or on its
linkages".

Formalization: for every path `P` of `X` and every vertex `c` of `P` in `A(S_a)`, no vertex that
precedes `c` on `P` lies in `V(D(𝓢,𝓟)) = (p.part a b).verts`; and for every path `P` of `X` and
every vertex `c` of `P` in `B(S_b)`, no vertex that comes after `c` on `P` lies there.

Reading: "the paths named in (D1) for `A(S₁)`" are taken to be the paths of `X` that meet `A(S₁)`.
For a linkage `X` satisfying (D1), these are exactly the named paths, each with exactly one vertex in
`A(S₁)` (this is the argument of `rem:dense-D`(a), lines 4882-4884, with `𝓧' = 𝓧`), and similarly
for `B(S_p)`; so the formalization agrees with the paper's wording whenever (D1) holds, which is the
only case in which the paper uses (D2). "Before" and "after" are strict ("precedes", line 3233). -/
def EnteredD2 (p : WLData V) (a b : ℕ) (X : Finset (List V)) : Prop :=
  (∀ P ∈ X, ∀ c ∈ p.A a, ∀ u, Precedes P u c → u ∉ (p.part a b).verts) ∧
  (∀ P ∈ X, ∀ c ∈ p.B b, ∀ u, Precedes P c u → u ∉ (p.part a b).verts)

/-- `def:entered`, item (D3) (line 4870): "at least `w` paths of `𝓨` do not meet the path of
well-linked sets". Formalization: at least `w` paths of `Y` have no vertex in
`V(D(𝓢,𝓟)) = (p.part a b).verts` (the clusters and the joining paths, lines 3506-3507). -/
def MissedD3 (p : WLData V) (w a b : ℕ) (Y : Finset (List V)) : Prop :=
  w ≤ (Y.filter (fun P => Disjoint P.toFinset (p.part a b).verts)).card

/-- `def:entered` (lines 4864-4873): "Let `𝓧` and `𝓨` be linkages, and consider a path of well-linked
sets of width `w` with clusters `S₁,…,S_p`. We say that it is entered along `𝓧` and missed by `𝓨`
if: (D1) ...; (D2) ...; and (D3) ...". See `EnteredD1`, `EnteredD2`, `MissedD3`.

Formalization: the clusters are `p.S a, …, p.S b` (the paper's `S₁, …, S_p`); being a path of
well-linked sets of width `w` (`IsWLPath`) and `X`, `Y` being linkages are stated separately where
the notion is used. "(D1) or (D2) holds for `𝓧`" is `EnteredD1 p w a b X` or `EnteredD2 p a b X`,
and "(D3) holds for `𝓨`" is `MissedD3 p w a b Y` (line 4872).

This definition is faithful to `def:entered` only together with `IsWLPath F p w a b` (for some
digraph `F`) and `IsLinkage G X`, `IsLinkage G Y` (for some digraph `G`), as in the paper ("Let `𝓧`
and `𝓨` be linkages"): the reading of (D2) in `EnteredD2` (every path of `𝓧` meeting `A(S₁)`, resp.
`B(S_p)`, instead of "each path named in (D1)") agrees with the paper's wording when `𝓧` is a
linkage, (D1) holds and `|A(S₁)| = |B(S_p)| = w` (`rem:dense-D`(a), lines 4882-4884). For this
agreement only the linkage hypothesis on `X` matters; (D3) is literal. `HasEnteredEither` contains
`IsWLPath`; the linkage hypotheses on `X`, `Y` must be supplied by every statement that uses
`IsEnteredMissed` (explicitly, or through hypotheses implying them). -/
def IsEnteredMissed (p : WLData V) (w a b : ℕ) (X Y : Finset (List V)) : Prop :=
  EnteredD1 p w a b X ∧ EnteredD2 p a b X ∧ MissedD3 p w a b Y

/-- The conclusion of `thm:density`, `cor:timed-dense` and `cor:acyclic` (lines 4923-4924, 5150,
5299): "`D(𝓣 ∪ 𝓥)` contains a path of well-linked sets of width `w₀` and length `L-2` that is entered
along one of `𝓣` and `𝓥` and missed by the other (see `def:entered`)".

Formalization: `HasEnteredEither F w ℓ X Y` says that there is a path of well-linked sets `p` of
width `w` and length `ℓ` in `F`, with clusters numbered `S₁, …, S_{ℓ+1}` as in `def:entered`, that
is entered along `X` and missed by `Y`, or entered along `Y` and missed by `X`. -/
def HasEnteredEither (F : Digraph V) (w ℓ : ℕ) (X Y : Finset (List V)) : Prop :=
  ∃ p : WLData V, IsWLPath F p w 1 (ℓ + 1) ∧
    (IsEnteredMissed p w 1 (ℓ + 1) X Y ∨ IsEnteredMissed p w 1 (ℓ + 1) Y X)

/-- `rem:dense-D`(c) (line 4893): "the prefixes ending at `A(S₁)`": for a path `P` and a vertex `c`
of `P`, the subpath `P[st(P), c]` (the list of the vertices of `P` up to and including the first
occurrence of `c`). -/
def densPrefixTo (P : List V) (c : V) : List V := P.take (P.idxOf c + 1)

/-- `rem:dense-D`(c) (line 4893): "the suffixes starting at `B(S_p)`": for a path `P` and a vertex
`b` of `P`, the subpath `P[b, en(P)]` (the list of the vertices of `P` from the first occurrence of
`b` on). -/
def densSuffixFrom (P : List V) (b : V) : List V := P.drop (P.idxOf b)

/-! ### Hits and the sets `Π(J)` (`thm:density`) -/

/-- `thm:density` (lines 4914-4915): "A hit of a row and a column is a common vertex of the two ...
and the time of a hit is the time of this vertex. For a set `J` of integers, let `Π(J)` be the set
of the pairs in `𝓣 × 𝓥` that have a hit of time in `J`."

Formalization: the pairs `(R, Q) ∈ T × C` with a common vertex `v` (`v ∈ R` and `v ∈ Q`) such that
`t v ∈ J`. The time `t` is a total function `V → ℤ`; only its values on `V(𝓣 ∪ 𝓥)` matter. -/
noncomputable def hitPairs (T C : Finset (List V)) (t : V → ℤ) (J : Set ℤ) :
    Finset (List V × List V) :=
  open Classical in (T ×ˢ C).filter (fun pq => ∃ v ∈ pq.1, v ∈ pq.2 ∧ t v ∈ J)

/-- `thm:density` (G5) and the corollaries: "pairs in `𝓣 × 𝓥` [that] have a hit", "pairs in
`𝓣 × 𝓥` [that] meet": the pairs `(R, Q) ∈ T × C` with a common vertex. -/
def meetPairs (T C : Finset (List V)) : Finset (List V × List V) :=
  (T ×ˢ C).filter (fun pq => ∃ v ∈ pq.1, v ∈ pq.2)


/-! ### The hypotheses of `thm:density` -/

/-- `thm:density` (G3), second alternative (line 4920): for a column `Q` and an integer `i`, "its
vertices of time at most `i` form a suffix of it": the set `{v ∈ V(Q) | t(v) ≤ i}` is a suffix of `Q`
(`IsSuffixSet`, possibly empty). -/
def SublevelIsSuffix (t : V → ℤ) (i : ℤ) (Q : List V) : Prop :=
  IsSuffixSet Q (Q.toFinset.filter (fun v => t v ≤ i))

/-- The hypotheses of `thm:density` (lines 4910-4922), bundled for the statements of the steps of its
proof; `Paper.Statements.thm_density` spells out the same hypotheses. `T` are the rows, `C` the
columns (the paper's `𝓥`), `r = |T|`, `h = |C|`, `t` the time.
* `w₀ ≥ 1`, `L ≥ 3` integers, `δ > 0` with `1/δ` an integer, `ξ ≥ 0` real;
* `T` and `C` are linkages in a digraph `D` ("a row and a column may share vertices and arcs");
* (G1) "`t` is non-decreasing along every row";
* (G2) "`|Π({i})| ≤ ν r h` for every integer `i`";
* (G3) "`t` is non-decreasing along every column, or, for every integer `i`, there is a set `X_i` of at
  most `ξ` vertices such that, for every column that avoids `X_i`, its vertices of time at most `i`
  form a suffix of it" (`X_i` is any finite set of elements of the vertex type: a set containing
  non-vertices of `D` can be shrunk to its vertices without changing the condition);
* (G4) "`r ≥ n_*` and `h ≥ 8(w₀ r + ξ(K+1))/ν`";
* (G5) "at least `δ r h` pairs in `𝓣 × 𝓥` have a hit". -/
structure DensityHyp (w0 L : ℕ) (δ ξ : ℝ) (D : Digraph V) (T C : Finset (List V)) (t : V → ℤ) :
    Prop where
  /-- "Let `w₀ ≥ 1` ... be integers". -/
  hw0 : 1 ≤ w0
  /-- "and `L ≥ 3`". -/
  hL : 3 ≤ L
  /-- "let `δ > 0` be such that `1/δ` is an integer". -/
  hδ : IsDensDelta δ
  /-- "let `ξ ≥ 0` be a real number". -/
  hξ : 0 ≤ ξ
  /-- "Let `𝓣` (the rows) ... be linkages in a digraph". -/
  hT : IsLinkage D T
  /-- "and `𝓥` (the columns) be linkages in a digraph". -/
  hC : IsLinkage D C
  /-- (G1) "`t` is non-decreasing along every row". -/
  G1 : ∀ R ∈ T, NondecAlong t R
  /-- (G2) "`|Π({i})| ≤ ν r h` for every integer `i`". -/
  G2 : ∀ i : ℤ, ((hitPairs T C t {i}).card : ℝ) ≤ densNu w0 L δ * T.card * C.card
  /-- (G3) "`t` is non-decreasing along every column, or, for every integer `i`, there is a set `X_i`
  of at most `ξ` vertices such that, for every column that avoids `X_i`, its vertices of time at most
  `i` form a suffix of it". -/
  G3 : (∀ Q ∈ C, NondecAlong t Q) ∨
    ∀ i : ℤ, ∃ X : Finset V, (X.card : ℝ) ≤ ξ ∧ ∀ Q ∈ C, Disjoint Q.toFinset X → SublevelIsSuffix t i Q
  /-- (G4) "`r ≥ n_*` and `h ≥ 8(w₀ r + ξ(K+1))/ν`". -/
  G4 : densNStar w0 L δ ≤ T.card ∧
    8 * ((w0 : ℝ) * T.card + ξ * (densK w0 L δ + 1)) / densNu w0 L δ ≤ C.card
  /-- (G5) "at least `δ r h` pairs in `𝓣 × 𝓥` have a hit". -/
  G5 : δ * T.card * C.card ≤ ((meetPairs T C).card : ℝ)

/-! ### Local objects of the proof of `thm:density` (lines 4945-5139) -/

/-- Proof of `thm:density`, line 4948: "For a set `J` of integers, let `e(J) = |Π(J)|/(rh)`." -/
noncomputable def thm_density.e (T C : Finset (List V)) (t : V → ℤ) (J : Set ℤ) : ℝ :=
  ((hitPairs T C t J).card : ℝ) / ((T.card : ℝ) * C.card)

/-- Proof of `thm:density`, line 4952: "the least `τ_i` for which the slot `J_i = (τ_{i-1}, τ_i]`
satisfies `e(J_i) ≥ ν`". `IsLeastEnd T C t ν τprev τ` says that `τ` is the least integer with
`e((τprev, τ]) ≥ ν` (`(τprev, τ]` is the integer interval `Set.Ioc τprev τ`). -/
def thm_density.IsLeastEnd (T C : Finset (List V)) (t : V → ℤ) (ν : ℝ) (τprev τ : ℤ) : Prop :=
  ν ≤ thm_density.e T C t (Set.Ioc τprev τ) ∧
    ∀ τ' : ℤ, ν ≤ thm_density.e T C t (Set.Ioc τprev τ') → τ ≤ τ'

/-- Proof of `thm:density`, lines 4952-4954: "We choose an integer `τ₀` below all times and then,
successively, the least `τ_i` for which the slot `J_i = (τ_{i-1}, τ_i]` satisfies `e(J_i) ≥ ν`. ...
All `K` slots exist."

`IsSlotSeq T C t ν K τ` says that `τ 0 < t v` for every vertex `v` of `V(𝓣 ∪ 𝓥)` (reading: "below"
means strictly less than, `τ₀ < t(v)`, as the word says), and that `τ i` is the least such end for
`1 ≤ i ≤ K`. -/
def thm_density.IsSlotSeq (T C : Finset (List V)) (t : V → ℤ) (ν : ℝ) (K : ℕ) (τ : ℕ → ℤ) : Prop :=
  (∀ v ∈ linkVerts (T ∪ C), τ 0 < t v) ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ K → thm_density.IsLeastEnd T C t ν (τ (i - 1)) (τ i)

/-- (G3) with a fixed choice of the exceptional sets (proof of `thm:density`, line 4959: "the sets
`X_i` are as in (G3)"): either the time is non-decreasing along every column (then `X` is not used),
or `|X i| ≤ ξ` and every column that avoids `X i` has its vertices of time at most `i` as a suffix,
for every integer `i`. -/
def thm_density.G3With (t : V → ℤ) (ξ : ℝ) (C : Finset (List V)) (X : ℤ → Finset V) : Prop :=
  (∀ Q ∈ C, NondecAlong t Q) ∨
    ∀ i : ℤ, ((X i).card : ℝ) ≤ ξ ∧ ∀ Q ∈ C, Disjoint Q.toFinset (X i) → SublevelIsSuffix t i Q

/-- Proof of `thm:density`, lines 4945-4960 (formalization device: the paper introduces these objects
one by one in the text). The data of the proof of `thm:density` after the choice of the slots: the
parameters `w₀, L, δ, ξ`, the digraph `D`, the rows `T`, the columns `C` (the paper's `𝓥`), the time
`t`, the number `Kn` of slots (a natural number equal to `K`), the slot boundaries `τ 0, …, τ Kn`,
and the exceptional sets `X i` of (G3). The conditions are in `thm_density.Setup.Valid`. -/
structure thm_density.Setup (V : Type) where
  /-- The width `w₀`. -/
  w0 : ℕ
  /-- The integer `L`. -/
  L : ℕ
  /-- The density `δ`. -/
  δ : ℝ
  /-- The real number `ξ` of (G3) and (G4). -/
  ξ : ℝ
  /-- The digraph in which the rows and the columns are linkages. -/
  D : Digraph V
  /-- The rows `𝓣`. -/
  T : Finset (List V)
  /-- The columns `𝓥`. -/
  C : Finset (List V)
  /-- The time `t`. -/
  t : V → ℤ
  /-- The number of slots, a natural number equal to `K` (`Valid.hK`). -/
  Kn : ℕ
  /-- The slot boundaries `τ₀, …, τ_K` (line 4952). -/
  τ : ℕ → ℤ
  /-- The exceptional sets `X_i` of (G3), for every integer `i` (line 4959). -/
  X : ℤ → Finset V

namespace thm_density.Setup

variable (S : thm_density.Setup V)

/-- `ν` of `eq:dense-params` at `(w₀, L, δ)`. -/
noncomputable def ν : ℝ := densNu S.w0 S.L S.δ
/-- `ε` of `eq:dense-params`. -/
noncomputable def ε : ℝ := densEps S.w0 S.L S.δ
/-- `ρ` of `eq:dense-params`. -/
noncomputable def ρ : ℝ := densRho S.w0 S.L
/-- `K` of `eq:dense-params` (real-valued). -/
noncomputable def K : ℝ := densK S.w0 S.L S.δ
/-- `h₁` of `eq:dense-params`. -/
noncomputable def h1 : ℝ := densH1 S.w0 S.L S.δ
/-- `n_*` of `eq:dense-params`. -/
noncomputable def nStar : ℝ := densNStar S.w0 S.L S.δ
/-- Line 4911: "`r = |𝓣|`". -/
def r : ℝ := S.T.card
/-- Line 4911: "`h = |𝓥|`". -/
def h : ℝ := S.C.card
/-- Proof of `thm:density`, line 4946: "Let `d = ξ(K+1)`." -/
noncomputable def d : ℝ := S.ξ * (S.K + 1)
/-- `e(J) = |Π(J)|/(rh)` (line 4948). -/
noncomputable def e (J : Set ℤ) : ℝ := thm_density.e S.T S.C S.t J
/-- Line 4952: the slot `J_i = (τ_{i-1}, τ_i]` (for `1 ≤ i ≤ K`). -/
def J (i : ℕ) : Set ℤ := Set.Ioc (S.τ (i - 1)) (S.τ i)

/-- Proof of `thm:density`, lines 4945-4960: the conditions on the data after the choice of the
slots: the hypotheses of `thm:density` (`DensityHyp`, lines 4910-4922), `Kn = K`, the slots chosen as
in lines 4952-4954 (`IsSlotSeq`), and the sets `X i` chosen as in (G3) (`G3With`, line 4959). -/
structure Valid : Prop where
  /-- The hypotheses of `thm:density`. -/
  hyp : DensityHyp S.w0 S.L S.δ S.ξ S.D S.T S.C S.t
  /-- `Kn = K`. -/
  hK : (S.Kn : ℝ) = densK S.w0 S.L S.δ
  /-- The slots are chosen as in lines 4952-4954. -/
  slots : thm_density.IsSlotSeq S.T S.C S.t (densNu S.w0 S.L S.δ) S.Kn S.τ
  /-- The sets `X i` are as in (G3). -/
  hX : thm_density.G3With S.t S.ξ S.C S.X

/-- Line 4958: the first case, "the time is non-decreasing along every column". The second case is
its negation ("Otherwise"). -/
def first : Prop := ∀ Q ∈ S.C, NondecAlong S.t Q

/-- Lines 4958-4960: "If the time is non-decreasing along every column, then we retain all columns.
Otherwise, we retain the columns that avoid `⋃_{i=0}^K X_{τ_i}`, where the sets `X_i` are as in (G3).
Let `𝓥'` be the set of retained columns". -/
noncomputable def Vr : Finset (List V) :=
  open Classical in
  if S.first then S.C
  else S.C.filter (fun Q => Disjoint Q.toFinset ((Finset.range (S.Kn + 1)).biUnion (fun i => S.X (S.τ i))))

/-- Line 4965: "At each boundary `τ_i`, the sublevel set of a row or a column is the set of its
vertices of time at most `τ_i`." -/
def sublevel (j : ℕ) (Q : List V) : Finset V := Q.toFinset.filter (fun v => S.t v ≤ S.τ j)

/-- Lines 4968-4969: the lines `𝓐` of an orientation: `𝓣` in the forward orientation (`fwd = true`),
`𝓥'` in the second orientation (`fwd = false`). -/
noncomputable def lines (fwd : Bool) : Finset (List V) := if fwd then S.T else S.Vr
/-- Lines 4968-4969: the crossers `𝓑`: `𝓥'` in the forward orientation, `𝓣` in the second. -/
noncomputable def cross (fwd : Bool) : Finset (List V) := if fwd then S.Vr else S.T
/-- Lines 4968-4969: `r_A` (`r` in the forward orientation, `h` in the second). -/
def rA (fwd : Bool) : ℝ := if fwd then S.r else S.h
/-- Lines 4968-4969: `r_B` (`h` in the forward orientation, `r` in the second). -/
def rB (fwd : Bool) : ℝ := if fwd then S.h else S.r

/-- Line 4977: "For `i ∈ [K]`, let `I_i = {v | t(v) ∈ J_i}` be the window of the slot `J_i`."
Formalization: the vertices of `V(𝓣 ∪ 𝓥)` (the domain of the time) with time in `J_i`. -/
def window (i : ℕ) : Finset V :=
  (linkVerts (S.T ∪ S.C)).filter (fun v => S.τ (i - 1) < S.t v ∧ S.t v ≤ S.τ i)

/-- Line 4980: "the part of a line `a` in" the window `I_i` (`a[i]`, `x[i]`), and likewise the part of
a crosser: the vertices of the path `x` with time in `J_i`, in the order of `x`. By (O1) this is a
subpath of `x`, possibly empty. -/
def part (x : List V) (i : ℕ) : List V :=
  x.filter (fun v => decide (S.τ (i - 1) < S.t v ∧ S.t v ≤ S.τ i))

/-- Line 4985 (O2): "the non-empty parts `𝓠_i` of the crossers in" the window `I_i`. -/
noncomputable def Q (fwd : Bool) (i : ℕ) : Finset (List V) :=
  ((S.cross fwd).image (fun b => S.part b i)).filter (fun q => q ≠ [])

/-- Lines 4978-4981: the slot index of the `k`-th window in the chosen order: "We order the windows by
increasing `i`, except in the second orientation in the second case, where we order them by
decreasing `i` ... in the second orientation in the second case, the `k`-th window in this order is
`I_{K+1-k}`." -/
noncomputable def order (fwd : Bool) (k : ℕ) : ℕ :=
  open Classical in if fwd = false ∧ ¬ S.first then S.Kn + 1 - k else k

/-- Line 4998: "For a line `x`, let the weight `m_x(i)` of slot `J_i` on `x` be the number of crossers
meeting `x` in this slot, divided by `r_B`." Reading: a crosser meets `x` in the slot `J_i` if it has
a hit with `x` of time in `J_i`. -/
noncomputable def weight (fwd : Bool) (x : List V) (i : ℕ) : ℝ :=
  (((S.cross fwd).filter (fun b => ∃ v ∈ x, v ∈ b ∧ S.τ (i - 1) < S.t v ∧ S.t v ≤ S.τ i)).card : ℝ) /
    S.rB fwd

end thm_density.Setup

/-- Proof of `thm:density`, lines 5003-5005: "On each line, we scan the slots in increasing order of
`i`, starting with a running sum of zero. If adding `m_x(i)` would make the sum at least `ρ`, then we
declare `i` a break and reset the sum to zero. Otherwise, we add `m_x(i)` to the sum."

`greedyScan ρ m i` is the pair (running sum, set of breaks) after scanning the slots `1, …, i` with
weights `m 1, …, m i`. -/
noncomputable def thm_density.greedyScan (ρ : ℝ) (m : ℕ → ℝ) : ℕ → ℝ × Finset ℕ
  | 0 => (0, ∅)
  | i + 1 =>
    if ρ ≤ (thm_density.greedyScan ρ m i).1 + m (i + 1) then (0, insert (i + 1) (thm_density.greedyScan ρ m i).2)
    else ((thm_density.greedyScan ρ m i).1 + m (i + 1), (thm_density.greedyScan ρ m i).2)

/-- Proof of `thm:density`, lines 5003-5005: "If adding `m_x(i)` would make the sum at least `ρ`,
then we declare `i` a break". The breaks among the slots `1, …, K` (the second component of
`greedyScan ρ m K`). -/
noncomputable def thm_density.greedyBreaks (ρ : ℝ) (m : ℕ → ℝ) (K : ℕ) : Finset ℕ :=
  (thm_density.greedyScan ρ m K).2

/-- Proof of `thm:density`, line 5006: "Each break completes a block of slots of total weight at least
`ρ`, and these blocks are pairwise disjoint." The block completed by the break `i` (for a set `brk`
of breaks): the slots after the previous break, up to and including `i`, that is, the integer interval
`(i', i]` where `i'` is the largest break below `i`, or `i' = 0` (slots from `1` on) if there is none
(`Finset.sup` of the empty set is `0`). -/
def thm_density.breakBlock (brk : Finset ℕ) (i : ℕ) : Finset ℕ :=
  Finset.Ioc ((brk.filter (fun j => j < i)).sup id) i

/-- Proof of `thm:density`, line 5011: "The ranges of a line are its maximal non-empty runs of slots
that contain no break". `runRanges K brk` is the set of the pairs `(lo, hi)` with
`1 ≤ lo ≤ hi ≤ K` such that `[lo, hi]` contains no element of `brk`, and `lo = 1` or `lo - 1 ∈ brk`,
and `hi = K` or `hi + 1 ∈ brk` (maximality). The range `[lo, hi]` stands for the run
`{lo, …, hi}` of slots. -/
def thm_density.runRanges (K : ℕ) (brk : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K)).filter (fun Λ =>
    Λ.1 ≤ Λ.2 ∧ (∀ i ∈ Finset.Icc Λ.1 Λ.2, i ∉ brk) ∧ (Λ.1 = 1 ∨ Λ.1 - 1 ∈ brk) ∧
      (Λ.2 = K ∨ Λ.2 + 1 ∈ brk))

namespace thm_density.Setup

variable (S : thm_density.Setup V)

/-- Lines 5003-5005: the breaks of the line `x` in the orientation `fwd` (greedy scan with the
weights `m_x(i)` and the threshold `ρ`). -/
noncomputable def brk (fwd : Bool) (x : List V) : Finset ℕ :=
  thm_density.greedyBreaks S.ρ (S.weight fwd x) S.Kn

/-- Line 5011: the ranges of the line `x` ("its maximal non-empty runs of slots that contain no
break"). -/
noncomputable def rangesOf (fwd : Bool) (x : List V) : Finset (ℕ × ℕ) :=
  thm_density.runRanges S.Kn (S.brk fwd x)

/-- Line 5011: "each taken together with the line": the ranges of all lines of the orientation, as
pairs (line, run of slots). -/
noncomputable def allRanges (fwd : Bool) : Finset (List V × (ℕ × ℕ)) :=
  (S.lines fwd).biUnion (fun x => (S.rangesOf fwd x).image (fun Λ => (x, Λ)))

/-- Line 5013: "The piece of a range `Λ` on `x` is the part of `x` with time in `⋃_{i∈Λ} J_i`." -/
def piece (x : List V) (Λ : ℕ × ℕ) : List V :=
  x.filter (fun v => decide (∃ i ∈ Finset.Icc Λ.1 Λ.2, S.τ (i - 1) < S.t v ∧ S.t v ≤ S.τ i))

/-- Lines 5014, 5020: the pieces of an orientation ("we ignore empty pieces"): the non-empty pieces
of the ranges of all lines. -/
noncomputable def pieces (fwd : Bool) : Finset (List V) :=
  ((S.allRanges fwd).image (fun xΛ => S.piece xΛ.1 xΛ.2)).filter (fun z => z ≠ [])

/-- Line 5044: "`f_i = |R_i|/r`", for a family `R i` of sets of rows (the forward covering). -/
noncomputable def f (R : ℕ → Finset (List V)) (i : ℕ) : ℝ := ((R i).card : ℝ) / S.r

/-- Line 5052: "`Φ = ∑_i 1/f_i`" (sum over the slots `i ∈ [K]`). -/
noncomputable def Φ (R : ℕ → Finset (List V)) : ℝ := ∑ i ∈ Finset.Icc 1 S.Kn, 1 / S.f R i

/-- Lines 5057-5060: "For `p ∈ 𝓥'`, we define its normalized incidence in slot `i` by
`α_i(p) = |{R ∈ R_i | (R,p) ∈ Π(J_i)}|/|R_i|`." -/
noncomputable def alpha (R : ℕ → Finset (List V)) (i : ℕ) (p : List V) : ℝ :=
  (((R i).filter (fun R' => (R', p) ∈ hitPairs S.T S.C S.t (S.J i))).card : ℝ) / (R i).card

/-- Line 5065: "To a range `Λ`, whose line we denote by `p_Λ ∈ 𝓥'`, we assign the score
`ζ(Λ) = ∑_{i∈Λ} α_i(p_Λ)`." A range is a pair `(p_Λ, (lo, hi))` (see `allRanges`). -/
noncomputable def score (R : ℕ → Finset (List V)) (xΛ : List V × (ℕ × ℕ)) : ℝ :=
  ∑ i ∈ Finset.Icc xΛ.2.1 xΛ.2.2, S.alpha R i xΛ.1

end thm_density.Setup

/-- Proof of `thm:density`, lines 5028-5029, one step of the covering of a slot: "Whenever `Y^-(q)`
contains at least `νy/16` elements that are not yet covered, we record all these elements as one set
and mark them as covered." The state is (covered set, list of recorded pairs (crosser, set)); the
threshold is `θ = νy/16`. -/
noncomputable def thm_density.coverStep {α β : Type} [DecidableEq α] (θ : ℝ) (Ym : β → Finset α)
    (st : Finset α × List (β × Finset α)) (q : β) : Finset α × List (β × Finset α) :=
  open Classical in
  if θ ≤ ((Ym q \ st.1).card : ℝ) then (st.1 ∪ (Ym q \ st.1), st.2 ++ [(q, Ym q \ st.1)]) else st

/-- Proof of `thm:density`, lines 5028-5030: the covering process, run over the crossers in the order
of the list `ord`. "When this process stops, the recorded sets partition the final covered set
`C(J)`". Reading: the paper does not fix the order in which the crossers are examined; one pass over
the crossers in any order is a complete run of the process (a crosser that is not recorded when it is
examined has fewer than `θ` uncovered elements then, hence also later), and every complete run is of
this form. The result is (`C(J)`, recorded pairs). -/
noncomputable def thm_density.greedyCover {α β : Type} [DecidableEq α] (θ : ℝ) (Ym : β → Finset α) (ord : List β) :
    Finset α × List (β × Finset α) :=
  ord.foldl (thm_density.coverStep θ Ym) (∅, [])


/-! ### The windowed webs, the coverings and the chains of the proof of `thm:density` -/

namespace thm_density.Setup

variable (S : thm_density.Setup V)

/-- (O2), lines 4979-4985: the windowed web of the orientation `fwd`: the lines `𝓐`, the windows
`I_i` "in this order" (the `k`-th window is `I_{order k}`, lines 4978-4981), and the non-empty parts
`𝓠_i` of the crossers in them. Window indices of this web are positions in the chosen order; the slot
of the `k`-th window is `S.order fwd k`. -/
noncomputable def web (fwd : Bool) : WindowedWeb V where
  A := S.lines fwd
  K := S.Kn
  I := fun k => S.window (S.order fwd k)
  Q := fun k => S.Q fwd (S.order fwd k)

/-- Lines 5020-5021: "The pieces are pairwise disjoint and form another windowed web with the same
crossers": the lines are the (non-empty) pieces of the orientation, with the windows and the crossers
of `web`. -/
noncomputable def pieceWeb (fwd : Bool) : WindowedWeb V where
  A := S.pieces fwd
  K := S.Kn
  I := fun k => S.window (S.order fwd k)
  Q := fun k => S.Q fwd (S.order fwd k)

/-- Line 5026: "a set `𝓨` of lines or pieces": the web of the lines (`pc = false`) or the web of the
pieces (`pc = true`) of the orientation `fwd`. -/
noncomputable def webOf (fwd pc : Bool) : WindowedWeb V := if pc then S.pieceWeb fwd else S.web fwd

/-- Lines 5025-5030, "We now show how to cover a slot. We fix an orientation, a set `𝓨` of lines or
pieces, a number `y ≥ |𝓨|` with `y > 0`, and a slot `J = J_i`. We apply `lem:prune` to the window `i`
and the set `𝓨` ... Whenever `Y^-(q)` contains at least `νy/16` elements that are not yet covered, we
record all these elements as one set and mark them as covered."

The covering of the slot `i` (its window has index `order fwd i` in `webOf fwd pc`), with the sets
`Y^-(q)` of `lem:prune` (`WindowedWeb.pruned`), threshold `νy/16`, and the crossers examined in the
order of the list `ord` (see `greedyCover`). The result is (`C(J_i)`, recorded pairs). -/
noncomputable def cover (fwd pc : Bool) (Ycal : Finset (List V)) (y : ℝ) (i : ℕ)
    (ord : List (List V)) : Finset (List V) × List (List V × Finset (List V)) :=
  thm_density.greedyCover (S.ν * y / 16) ((S.webOf fwd pc).pruned S.w0 (S.order fwd i) Ycal) ord

/-- Proof of `thm:density`, lines 5028-5030 (formalization device: the paper does not fix the order
in which the crossers are examined, see `greedyCover`). An order of examination of the crossers for
every slot: for each `i ∈ [K]`, `ord i` lists the crossers of the window of slot `i`
(`(webOf fwd pc).Q (order fwd i)`) without repetition. -/
def IsEnum (fwd pc : Bool) (ord : ℕ → List (List V)) : Prop :=
  ∀ i ∈ Finset.Icc 1 S.Kn, (ord i).Nodup ∧ (ord i).toFinset = (S.webOf fwd pc).Q (S.order fwd i)

/-- Lines 5043-5044: "we cover every slot in the forward orientation with `𝓨 = 𝓣` and `y = r`. Let
`R_i = C(J_i)`". -/
noncomputable def Rfwd (ord : ℕ → List (List V)) (i : ℕ) : Finset (List V) :=
  (S.cover true false S.T S.r i (ord i)).1

/-- Line 5069: "We choose `h₁` ranges of largest score." `IsChosen R chosen` says that `chosen` is a
set of `h₁` ranges of the second orientation such that every chosen range has a score at least the
score of every range that is not chosen (scores computed from the family `R` of `Rfwd`). -/
def IsChosen (R : ℕ → Finset (List V)) (chosen : Finset (List V × (ℕ × ℕ))) : Prop :=
  chosen ⊆ S.allRanges false ∧ (chosen.card : ℝ) = S.h1 ∧
    ∀ Λ ∈ chosen, ∀ Λ' ∈ S.allRanges false \ chosen, S.score R Λ' ≤ S.score R Λ

/-- Line 5077: "the non-empty pieces of the chosen ranges" (the set `𝓨` of the second covering). -/
noncomputable def chosenPieces (chosen : Finset (List V × (ℕ × ℕ))) : Finset (List V) :=
  (chosen.image (fun xΛ => S.piece xΛ.1 xΛ.2)).filter (fun z => z ≠ [])

/-- Lines 5077-5078: "Now we cover every slot in the second orientation, with the non-empty pieces of
the chosen ranges as `𝓨` and with `y = h₁`. Let `C_i = C(J_i)`". -/
noncomputable def C2 (chosen : Finset (List V × (ℕ × ℕ))) (ord : ℕ → List (List V)) (i : ℕ) :
    Finset (List V) :=
  (S.cover false true (S.chosenPieces chosen) S.h1 i (ord i)).1

/-- Lines 5100-5101: "In the forward covering, we replace every line in a recorded set for the window
`i` by its piece whose range contains `i`, and we delete the line if `i` is a break." The image of a
set `Z` of lines recorded for the slot `i`: the pieces of the ranges `(x, Λ)` with `x ∈ Z` and
`i ∈ Λ` (a line with the break `i` has no such range, and so it is deleted). -/
noncomputable def replaceSet (fwd : Bool) (i : ℕ) (Z : Finset (List V)) : Finset (List V) :=
  ((S.allRanges fwd).filter (fun xΛ => xΛ.1 ∈ Z ∧ i ∈ Finset.Icc xΛ.2.1 xΛ.2.2)).image
    (fun xΛ => S.piece xΛ.1 xΛ.2)

/-- Lines 5100-5105: the chains used for `lem:levels`, from the recorded pairs `rec i` of the slots
`i ∈ [K]`: each recorded pair `(q, Z)` of the slot `i` gives the triple `(order fwd i, q, Z')` of the
web of pieces, where `Z'` is `replaceSet fwd i Z` in the forward covering (`fwd = true`) and `Z`
itself in the second covering ("the elements are already pieces whose ranges contain their
windows"). -/
noncomputable def replacedChains (fwd : Bool) (rec : ℕ → List (List V × Finset (List V))) :
    Finset (WebChain V) :=
  (Finset.Icc 1 S.Kn).biUnion (fun i => ((rec i).map (fun qZ =>
    (⟨S.order fwd i, qZ.1, if fwd then S.replaceSet fwd i qZ.2 else qZ.2⟩ : WebChain V))).toFinset)

/-- Lines 5101-5102: the deletions of the forward covering: the pairs (slot `i`, line `x`) with `x`
covered in the slot `i` (that is, in a recorded set for the window `i`) and `i` a break of `x`. -/
noncomputable def deletions (fwd : Bool) (Cv : ℕ → Finset (List V)) : ℕ :=
  ∑ i ∈ Finset.Icc 1 S.Kn, ((Cv i).filter (fun x => i ∈ S.brk fwd x)).card

/-- Lines 5103-5105: properties of the chains `Ch` of the web of pieces used for `lem:levels`:
every element of the set of a chain with window `k` is the piece of a range `(x, Λ)` whose run `Λ`
contains the slot `order fwd k` of the window ("pieces whose ranges contain their windows"), and,
"within a window, these pieces lie on distinct original lines": two pieces of the same line that lie
in chains of the same window are equal. -/
def PiecesOK (fwd : Bool) (Ch : Finset (WebChain V)) : Prop :=
  (∀ c ∈ Ch, ∀ z ∈ c.Y, ∃ xΛ ∈ S.allRanges fwd,
      z = S.piece xΛ.1 xΛ.2 ∧ S.order fwd c.k ∈ Finset.Icc xΛ.2.1 xΛ.2.2) ∧
  (∀ c ∈ Ch, ∀ c' ∈ Ch, c.k = c'.k → ∀ xΛ ∈ S.allRanges fwd, ∀ xΛ' ∈ S.allRanges fwd,
      xΛ.1 = xΛ'.1 → S.piece xΛ.1 xΛ.2 ∈ c.Y → S.piece xΛ'.1 xΛ'.2 ∈ c'.Y →
      S.piece xΛ.1 xΛ.2 = S.piece xΛ'.1 xΛ'.2)

/-- Lines 5120-5121: "by `lem:levels,lem:seqpath`, we obtain a path of well-linked sets ... We use the
notation `k_i`, `U_i`, `S_i`, and `𝓟_i` of the construction before `lem:seqpath`." The setting of the
verification of (D1)-(D3): `Ch` is a set of chains of the web of pieces with `PiecesOK`, and
`s 0, …, s L` with the sets `U 1, …, U L` is a sequence of states of chains of `Ch` with the choices
of the construction before `lem:seqpath` (`IsSeqConstruction`). -/
def SeqSetting (fwd : Bool) (Ch : Finset (WebChain V)) (s : ℕ → WebState V)
    (U : ℕ → Finset (List V)) : Prop :=
  (∀ c ∈ Ch, (S.pieceWeb fwd).IsChain S.w0 c) ∧ S.PiecesOK fwd Ch ∧
    (S.pieceWeb fwd).IsSeqConstruction S.w0 S.L s U ∧ ∀ i ≤ S.L, (s i).c ∈ Ch

/-- Proof of `thm:density`, lines 5120-5121 ("We use the notation `k_i`, `U_i`, `S_i`, and `𝓟_i` of the
construction before `lem:seqpath`"), and the construction before `lem:seqpath` (lines 4756-4766). The
path of well-linked sets of this construction in the web of pieces (`WindowedWeb.seqPathData`): the
clusters `S_1, …, S_{L-1}`, their interfaces and the linkages `𝓟_1, …, 𝓟_{L-2}`. -/
noncomputable def seqPath (fwd : Bool) (s : ℕ → WebState V) (U : ℕ → Finset (List V)) : WLData V :=
  (S.pieceWeb fwd).seqPathData s U

/-- Lines 5095-5098: the covering used to construct the path. "If `∑_i f_i ≥ 5L`, then we use the
forward covering, with `y = r` and `C_i = R_i`. Otherwise, we use the second covering, with `y = h₁`."
`IsCovering fwd Ycal y ord` says: either `fwd = true`, `𝓨 = 𝓣`, `y = r` and `ord` enumerates the
crossers of the web of lines (the forward covering), or `fwd = false`, `y = h₁`, `𝓨` is the set of
non-empty pieces of a set `chosen` of `h₁` ranges of the second orientation, and `ord` enumerates the
crossers of the web of pieces (the second covering). (Which of the two is used depends on `∑_i f_i`;
the steps below hold for both.) -/
def IsCovering (fwd : Bool) (Ycal : Finset (List V)) (y : ℝ) (ord : ℕ → List (List V)) : Prop :=
  (fwd = true ∧ Ycal = S.T ∧ y = S.r ∧ S.IsEnum true false ord) ∨
  (fwd = false ∧ y = S.h1 ∧
    (∃ chosen ⊆ S.allRanges false, (chosen.card : ℝ) = S.h1 ∧ Ycal = S.chosenPieces chosen) ∧
    S.IsEnum false true ord)

/-- Line 5099: "the sum `Σ = ∑_i |C_i|/y`" of the covering (`C_i` the covered set of the slot `i`). -/
noncomputable def covSum (fwd : Bool) (Ycal : Finset (List V)) (y : ℝ) (ord : ℕ → List (List V)) :
    ℝ :=
  ∑ i ∈ Finset.Icc 1 S.Kn, ((S.cover fwd (!fwd) Ycal y i (ord i)).1.card : ℝ) / y

/-- Lines 5100-5107: the chains of the covering after the replacement (`replacedChains` applied to the
recorded pairs of every slot). -/
noncomputable def covChains (fwd : Bool) (Ycal : Finset (List V)) (y : ℝ)
    (ord : ℕ → List (List V)) : Finset (WebChain V) :=
  S.replacedChains fwd (fun i => (S.cover fwd (!fwd) Ycal y i (ord i)).2)

end thm_density.Setup

/-! ### `obs:dens-rows`, the corollaries -/

/-- `obs:dens-rows` (line 5288): the number of columns of `C` met by the row `P`. -/
def colDeg (C : Finset (List V)) (P : List V) : ℕ := (C.filter (fun Q => ∃ v ∈ P, v ∈ Q)).card

/-- `obs:dens-rows` (line 5288): "the `n` rows of `𝓣` that meet the most columns of `𝓥`". Reading:
`T' ⊆ T` has `n` rows, and every row of `T'` meets at least as many columns as every row of
`T ∖ T'` (ties are broken arbitrarily). -/
def IsTopRows (T C T' : Finset (List V)) (n : ℕ) : Prop :=
  T' ⊆ T ∧ T'.card = n ∧ ∀ P ∈ T', ∀ P' ∈ T \ T', colDeg C P' ≤ colDeg C P

/-- `cor:timed-dense` (line 5148): "Let `𝓣` and `𝓥` consist of subpaths of distinct members of `𝓡`
and `𝓠`, respectively." `SubpathsOfDistinct T R` says that there is a map `f` from `T` to `R`,
injective on `T`, such that every path `P` of `T` is a subpath of `f P` (`IsSubpath`, Section 3.1). -/
def SubpathsOfDistinct (T R : Finset (List V)) : Prop :=
  ∃ f : List V → List V, (∀ P ∈ T, f P ∈ R ∧ IsSubpath (f P) P) ∧ Set.InjOn f T

/-- Proof of `cor:timed-dense` (lines 5256-5257): "We extend this chain by the empty set below its
index range and by `V(𝓝)` above it." For the cuts `Ω 0, …, Ω M` and `top = V(𝓝)`, the extended chain
`Ω_i` for every integer `i`: `∅` for `i < 0`, `Ω i` for `0 ≤ i ≤ M`, and `top` for `i > M`. -/
def cor_timed_dense.extCut (M : ℕ) (Ω : ℕ → Finset (V × Bool)) (top : Finset (V × Bool)) (i : ℤ) :
    Finset (V × Bool) :=
  if i < 0 then ∅ else if (M : ℤ) < i then top else Ω i.toNat

/-- Proof of `cor:timed-dense` (line 5258): "Let `t(v)` be the first index `i` with `v^+ ∈ Ω_i`" (in
the extended chain `extCut`). Formalization: the least natural number `i` with `v^+ ∈ Ω_i` (no
negative index qualifies, as `Ω_i = ∅` for `i < 0`); for `v ∈ V(Γ)` it exists and is at most `M`,
since `v^+ ∈ V(𝓝) = Ω_M`. For other `v` the value (`sInf ∅ = 0`) is not used. -/
noncomputable def cor_timed_dense.time (M : ℕ) (Ω : ℕ → Finset (V × Bool)) (top : Finset (V × Bool))
    (v : V) : ℕ :=
  sInf {i : ℕ | auxPos v ∈ cor_timed_dense.extCut M Ω top (i : ℤ)}

/-- Proof of `cor:timed-dense` (lines 5255-5257): the extended chain of cuts of the residual digraph
`𝓝` of `𝓡` and `D(𝓠)`, indexed by all integers (`extCut` with `top = V(𝓝)`). -/
def cor_timed_dense.Om (R Q : Finset (List V)) (M : ℕ) (Ω : ℕ → Finset (V × Bool)) (i : ℤ) :
    Finset (V × Bool) :=
  cor_timed_dense.extCut M Ω (residual R (linkGraph Q)).verts i

/-- Proof of `cor:timed-dense` (line 5258): the time `t(v)`, "the first index `i` with `v^+ ∈ Ω_i`",
as an integer (see `cor_timed_dense.time`). -/
noncomputable def cor_timed_dense.tm (R Q : Finset (List V)) (M : ℕ) (Ω : ℕ → Finset (V × Bool))
    (v : V) : ℤ :=
  (cor_timed_dense.time M Ω (residual R (linkGraph Q)).verts v : ℤ)

end Paper.Defs

/-! ### `fig:residual-clock` (lines 5153-5251) -/

namespace Paper.Defs.fig_residual_clock

/-- `fig:residual-clock`: vertices are natural numbers, `a₁, …, a₅ = 1, …, 5`, `b₁, …, b₅ = 6, …, 10`,
`c₁ = 11`, `d₂ = 12`, `e₁ = 13`, `f₁ = 14`, `g₁ = 15`, `h₁ = 16`. The row `R₁ = (a₁, …, a₅)`. -/
def R1 : List ℕ := [1, 2, 3, 4, 5]
/-- `fig:residual-clock`: the row `R₂ = (b₁, …, b₅)`. -/
def R2 : List ℕ := [6, 7, 8, 9, 10]
/-- `fig:residual-clock`: the column `Q₁ = (f₁, a₄, c₁, b₂, g₁)`. -/
def Q1 : List ℕ := [14, 4, 11, 7, 15]
/-- `fig:residual-clock`: the column `Q₂ = (a₂, a₃, d₂)`. -/
def Q2 : List ℕ := [2, 3, 12]
/-- `fig:residual-clock`: the column `Q₃ = (h₁, b₄, e₁, a₁)`. -/
def Q3 : List ℕ := [16, 9, 13, 1]
/-- `fig:residual-clock`: "The rows ... form a `𝓠`-minimal linkage `𝓡`". -/
def R : Finset (List ℕ) := {R1, R2}
/-- `fig:residual-clock`: "`𝓠` consists of the columns `Q₁`, `Q₂`, and `Q₃`". -/
def Q : Finset (List ℕ) := {Q1, Q2, Q3}
/-- `fig:residual-clock`: "All of `D(𝓡 ∪ 𝓠)` is drawn": the digraph of the figure is `D(𝓡 ∪ 𝓠)`. -/
def D : Digraph ℕ := linkGraph (R ∪ Q)
/-- `fig:residual-clock`: "Each vertex `v` is drawn above its time `t(v)`": the times read from the
x-coordinates of the drawing (TikZ code, lines 5181-5196): `a₁, …, a₅ ↦ 2, 3, 4, 6, 8`,
`b₁, …, b₅ ↦ 2, 3, 5, 7, 9`, `c₁ ↦ 3`, `d₂ ↦ 1`, `e₁ ↦ 2`, `f₁ ↦ 6`, `g₁ ↦ 1`, `h₁ ↦ 7` (and `0`
elsewhere, not used). -/
def t : ℕ → ℤ
  | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 6 | 5 => 8
  | 6 => 2 | 7 => 3 | 8 => 5 | 9 => 7 | 10 => 9
  | 11 => 3 | 12 => 1 | 13 => 2 | 14 => 6 | 15 => 1 | 16 => 7
  | _ => 0

/-- `fig:residual-clock`: "a chain of cuts `∅ = Ω₀ ⊆ ⋯ ⊆ Ω₉ = V(𝓝)` of the residual digraph `𝓝` of
`𝓡` and `D(𝓠)`". The caption does not list the cuts; it gives the times (the first index `i` with
`v^+ ∈ Ω_i`), `Bef(Ω₃)`, `X(Ω₃) = {a₃}`, and that `Ω₃` contains `a₂^+` and `a₃^-` but not `a₃^+`.
Reading: we take for `Ω_i`, `i ≤ 8`, the set of the vertices of `𝓝` reachable from the positive
copies `v^+` with `t(v) ≤ i` (the least cut with these positive copies), and `Ω₉ = V(𝓝)`; this chain
has all the stated properties. Copies are written `(v, false) = v^-`, `(v, true) = v^+`. -/
def Ω : ℕ → Finset (ℕ × Bool)
  | 0 => ∅
  | 1 => {(12, true), (15, true)}
  | 2 => {(1, true), (1, false), (6, true), (6, false), (12, true), (13, true), (15, true)}
  | 3 => {(1, true), (1, false), (2, true), (2, false), (3, false), (6, true), (6, false), (7, true),
      (7, false), (11, true), (12, true), (13, true), (15, true), (15, false)}
  | 4 => {(1, true), (1, false), (2, true), (2, false), (3, true), (3, false), (6, true), (6, false),
      (7, true), (7, false), (11, true), (12, true), (12, false), (13, true), (15, true), (15, false)}
  | 5 => {(1, true), (1, false), (2, true), (2, false), (3, true), (3, false), (6, true), (6, false),
      (7, true), (7, false), (8, true), (8, false), (11, true), (12, true), (12, false), (13, true),
      (15, true), (15, false)}
  | 6 => {(1, true), (1, false), (2, true), (2, false), (3, true), (3, false), (4, true), (4, false),
      (6, true), (6, false), (7, true), (7, false), (8, true), (8, false), (11, true), (11, false),
      (12, true), (12, false), (13, true), (14, true), (15, true), (15, false)}
  | 7 => {(1, true), (1, false), (2, true), (2, false), (3, true), (3, false), (4, true), (4, false),
      (6, true), (6, false), (7, true), (7, false), (8, true), (8, false), (9, true), (9, false),
      (11, true), (11, false), (12, true), (12, false), (13, true), (13, false), (14, true),
      (15, true), (15, false), (16, true)}
  | 8 => {(1, true), (1, false), (2, true), (2, false), (3, true), (3, false), (4, true), (4, false),
      (5, true), (5, false), (6, true), (6, false), (7, true), (7, false), (8, true), (8, false),
      (9, true), (9, false), (11, true), (11, false), (12, true), (12, false), (13, true),
      (13, false), (14, true), (15, true), (15, false), (16, true)}
  | _ => (residual R (linkGraph Q)).verts

end Paper.Defs.fig_residual_clock
