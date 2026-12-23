import Paper.Defs.Digraph
import Mathlib.Data.List.Rotate
import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Real.Basic

/-!
# Notions of Sections 3.1 and 3.2 (`sec:prelim-digraphs`, `sec:prelim-textbook`) beyond the core

The core notions of Section 3.1 (digraphs, walks, paths, cycles, subpaths, prefixes, linkages,
separators, reversal, strong components) are in `Paper.Defs.Digraph`. This file adds: meeting, hits,
integer intervals, the length of a walk, reachability from a set, subpaths as a predicate, the path
`Z[u,v]` in a cycle, the union `D(𝓡 ∪ G)`, the trim (`def:trim`), the concatenation of linkages
(`obs:concat`), and the notions named in Section 3.2 (linear programs of `prop:lp`, "linked" in the
sense of Schrijver, topological orders, adjacent transpositions and inversions), together with two
notions of the source of the cited result on strong components (Bang-Jensen and Gutin), used only in
`Paper.Cited`.
-/

namespace Paper.Defs

/-! ### Meeting, hits, integer intervals, length -/

section Basic

variable {V : Type} [DecidableEq V]

/-- Section 3.1, line 3216: "Two subgraphs, or a subgraph and a set of vertices, *meet* if they have
a common vertex." This is the case of two subgraphs. -/
def Meets (F₁ F₂ : Digraph V) : Prop := ∃ v, v ∈ F₁.verts ∧ v ∈ F₂.verts

/-- Section 3.1, line 3216: "Two subgraphs, or a subgraph and a set of vertices, *meet* if they have
a common vertex." This is the case of a subgraph `F` and a vertex set `X`. -/
def MeetsSet (F : Digraph V) (X : Finset V) : Prop := ∃ v, v ∈ F.verts ∧ v ∈ X

/-- Section 3.1, line 3310: "We call a common vertex of two paths a *hit*." `IsHit Q Q' x` says that
`x` is a hit of the paths `Q` and `Q'` (lists of vertices). -/
def IsHit (Q Q' : List V) (x : V) : Prop := x ∈ Q ∧ x ∈ Q'

end Basic

/-- Section 3.1, lines 3219-3220: "For integers `i` and `j`, we write `[i,j] = {i, i+1, …, j}`, which
is empty if `j < i`, and `[s] = [1,s]` for `s ≥ 1`. We call a non-empty set `[i,j]` an *integer
interval*." Here `[i,j]` is `Finset.Icc i j` over `ℤ`. -/
def IsIntegerInterval (I : Finset ℤ) : Prop := ∃ i j : ℤ, i ≤ j ∧ I = Finset.Icc i j

/-- Section 3.1, lines 3222-3223: "A walk is a sequence `v₀, …, vₙ` of vertices, with `n ≥ 0`, ...
and `n` is its *length*." For a walk given as a (non-empty) list, the length is the number of entries
minus one, that is, the number of arcs it traverses. -/
def walkLength {V : Type} (W : List V) : ℕ := W.length - 1

section Paths

variable {V : Type} [DecidableEq V]

/-- Section 3.1, line 3286: "A vertex `v` is *reachable* from a vertex `u` in a digraph if the digraph
contains a path from `u` to `v`, and from a vertex set `U` if it is reachable from a vertex of `U`."
This is the second case: `v` is reachable from the set `U` in `D`. -/
def ReachableFrom (D : Digraph V) (U : Finset V) (v : V) : Prop := ∃ u ∈ U, Reachable D u v

/-- Section 3.1, line 3234: "If `u = v` or `u` precedes `v`, then `Q[u,v]` denotes the subpath of `Q`
from `u` to `v`" (for vertices `u, v` of the path `Q`). `IsSubpath Q Y` says that `Y` is a subpath of
`Q`, that is, `Y = Q[u,v]` for vertices `u, v` of `Q` with `u = v` or `u` preceding `v` on `Q`
(`subpath` and `Precedes` are the core definitions). -/
def IsSubpath (Q Y : List V) : Prop :=
  ∃ u v, u ∈ Q ∧ (u = v ∨ Precedes Q u v) ∧ Y = subpath Q u v

/-- Section 3.1, `obs:prefix` (ii), (iii): a vertex set that "is empty or the vertex set of a subpath"
of `Q`. -/
def IsEmptyOrSubpath (Q : List V) (X : Finset V) : Prop :=
  X = ∅ ∨ ∃ Y, IsSubpath Q Y ∧ X = Y.toFinset

/-- Section 3.1, line 3235: "For vertices `u, v` of a cycle `Z`, we denote by `Z[u,v]` the path in `Z`
from `u` to `v`: it starts at `u` and follows the arcs of `Z` until it reaches `v`, and it is the
trivial path `u` if `u = v`."

Formalization: the cycle is given by the list `Z = [v₁, …, vₙ]` of its vertices in cyclic order (as in
the core `IsCycle`, whose arcs are `v₁v₂, …, v_{n-1}vₙ, vₙv₁`). The list is rotated so that it starts
at `u`, and then cut after the first occurrence of `v`. For `u = v` this is `[u]`. The value for
vertices `u, v` not on `Z` is not used. That this is the only path in `Z` from `u` to `v` is the claim
`Paper.Statements.sec_prelim_digraphs.cycle_segment`. -/
def cycleSeg (Z : List V) (u v : V) : List V :=
  (Z.rotate (Z.idxOf u)).take ((Z.rotate (Z.idxOf u)).idxOf v + 1)

/-- Section 3.1, line 3309: "For a linkage `𝓡` and a subgraph `G` of `D`, we write `D(𝓡 ∪ G)` for the
union of the paths of `𝓡` and of `G`." -/
def linkUnion (R : Finset (List V)) (G : Digraph V) : Digraph V := (linkGraph R).union G

/-! ### The trim (`def:trim`) -/

/-- `def:trim` ("the first vertex `y` of `Q` in `T`"): `y` is a vertex of `Q` in `T`, and no vertex
of `Q` in `T` precedes `y` on `Q`. -/
def IsFirstIn (Q : List V) (T : Finset V) (y : V) : Prop :=
  y ∈ Q ∧ y ∈ T ∧ ∀ z, Precedes Q z y → z ∉ T

/-- `def:trim` ("the last vertex of `Q[st(Q),y]` in `S`"): `x` is a vertex of the list `Q` in `S`, and
no vertex of `Q` in `S` comes after `x` on `Q`. -/
def IsLastIn (Q : List V) (S : Finset V) (x : V) : Prop :=
  x ∈ Q ∧ x ∈ S ∧ ∀ z, Precedes Q x z → z ∉ S

/-- `def:trim` (lines 3315-3317): computes "the first vertex `y` of `Q` in `T`". The value is the
first entry of the list `Q` that lies in `T` (`some y`), or `none` if `Q` has no entry in `T`. It is
used to compute `trim`. That the computed `y` is the paper's (`IsFirstIn`) follows from the claim
`Paper.Statements.def_trim.wd`, which states that `trim Q S T = Q[x,y]` for the paper's `x` and `y`
(the last entry of `Q[x,y]` is `y` when `x` precedes `y` on the path `Q`). -/
def firstIn (Q : List V) (T : Finset V) : Option V := Q.find? (fun v => decide (v ∈ T))

/-- `def:trim` (line 3317): computes "the last vertex of `Q[st(Q),y]` in `S`" when it is applied to
the list `Q[st(Q),y]`. The value is the last entry of the given list that lies in `S` (`some x`), or
`none` if the list has no entry in `S`. It is used to compute `trim`. That the computed `x` is the
paper's (`IsLastIn`) follows from the claim `Paper.Statements.def_trim.wd`, which states that
`trim Q S T = Q[x,y]` for the paper's `x` and `y` (the first entry of `Q[x,y]` is `x` when `x` precedes
`y` on the path `Q`). -/
def lastIn (Q : List V) (S : Finset V) : Option V := Q.reverse.find? (fun v => decide (v ∈ S))

/-- The hypotheses of `def:trim` (lines 3315-3316): "Let `S` and `T` be disjoint vertex sets, and let
`Q` be a path that meets `T` such that, for the first vertex `y` of `Q` in `T`, the subpath
`Q[st(Q),y]` has a vertex in `S`." Being a path (of some digraph) is required separately where the
notion is used. "The first vertex `y`" is unique on a path; it is quantified universally here, which
is equivalent since it exists as soon as `Q` meets `T`. `Q[st(Q),y]` is `subpath Q a y` with
`a = st(Q)`. -/
def TrimHyp (Q : List V) (S T : Finset V) : Prop :=
  Disjoint S T ∧ (∃ v ∈ Q, v ∈ T) ∧
    ∀ a y, StartsAt Q a → IsFirstIn Q T y → ∃ v ∈ subpath Q a y, v ∈ S

/-- `def:trim` (lines 3314-3319): "Let `S` and `T` be disjoint vertex sets, and let `Q` be a path that
meets `T` such that, for the first vertex `y` of `Q` in `T`, the subpath `Q[st(Q),y]` has a vertex in
`S`. ... Let `x` be the last vertex of `Q[st(Q),y]` in `S`. The *trim* of `Q` from `S` to `T` is the
subpath `Q[x,y]`."

Formalization: `y` is computed as the first entry of `Q` in `T`, the prefix `Q[st(Q),y]` as
`Q.take (Q.idxOf y + 1)`, and `x` as the last entry of that prefix in `S`; the result is
`subpath Q x y`. When the hypotheses fail (`Q` misses `T`, or the prefix misses `S`) the value is the
junk value `[]`, which is never used: every claim about the trim assumes the hypotheses
(`TrimHyp`). That the computed `x` and `y` are the paper's, so that the value is `Q[x,y]`, is the claim
`Paper.Statements.def_trim.wd`. -/
def trim (Q : List V) (S T : Finset V) : List V :=
  match firstIn Q T with
  | none => []
  | some y =>
    match lastIn (Q.take (Q.idxOf y + 1)) S with
    | none => []
    | some x => subpath Q x y

/-- Section 3.1, line 3324: "for an `S`-`T`-linkage `𝓡`, the trims from `S` to `T` of its paths": the
set of the trims of the paths of `R`. -/
def linkTrim (R : Finset (List V)) (S T : Finset V) : Finset (List V) :=
  R.image (fun Q => trim Q S T)

/-! ### Concatenation of linkages (`obs:concat`) -/

/-- `obs:concat`: the iterated concatenation `Q₁ ⋯ Q_r = (⋯((Q₁ · Q₂) · Q₃) ⋯) · Q_r` of the walks
`q 1, …, q r` (with the core `concat`, which takes the common vertex once). The value for `r = 0` is
the junk value `[]` (the paper has `r ≥ 1`). -/
def concatPieces (q : ℕ → List V) : ℕ → List V
  | 0 => []
  | 1 => q 1
  | n + 2 => concat (concatPieces q (n + 1)) (q (n + 2))

/-- `obs:concat` (line 3372): "For `Q ∈ 𝓠₁`, let `Q₁ = Q`, and for `1 ≤ c < r`, let `Q_{c+1}` be the
path of `𝓠_{c+1}` that starts at `en(Q_c)`." `IsPieceSeq L r q` says that `q 1, …, q r` is such a
sequence of pieces for the linkages `L 1, …, L r`, starting with the path `q 1 ∈ L 1` (the values
`q c` for `c = 0` and `c > r` are not used). Under the hypotheses of `obs:concat` the sequence is
determined by `q 1` (claim `Paper.Statements.obs_concat.step_partition`). -/
def IsPieceSeq (L : ℕ → Finset (List V)) (r : ℕ) (q : ℕ → List V) : Prop :=
  q 1 ∈ L 1 ∧ ∀ c, 1 ≤ c → c < r → q (c + 1) ∈ L (c + 1) ∧ ∃ v, EndsAt (q c) v ∧ StartsAt (q (c + 1)) v

/-- `obs:concat` (line 3373): "every path of `𝓠_c` is the piece `Q_c` of exactly one of these paths".
`IsPieceOf L r c R P` says that `P = Q₁ ⋯ Q_r` for a sequence of pieces `Q₁, …, Q_r` (`IsPieceSeq`)
whose `c`-th piece `Q_c` is `R`. -/
def IsPieceOf (L : ℕ → Finset (List V)) (r c : ℕ) (R P : List V) : Prop :=
  ∃ q, IsPieceSeq L r q ∧ P = concatPieces q r ∧ q c = R

/-- The hypotheses of `obs:concat` (lines 3371-3372): "Let `𝓠₁, …, 𝓠_r` be linkages of the same order
such that `en(𝓠_c) = st(𝓠_{c+1})` and `V(𝓠_c) ∩ V(𝓠_{c+1}) = en(𝓠_c)` for `1 ≤ c < r`, and
`V(𝓠_c) ∩ V(𝓠_{c'}) = ∅` whenever `|c - c'| ≥ 2`."

Formalization: the linkages are `L 1, …, L r` (linkages of `D`), with `r ≥ 1` (reading: the list
`𝓠₁, …, 𝓠_r` is non-empty, since the statement speaks of `𝓠₁` and of `c ∈ [r]`); "of the same order"
is `|L c| = |L 1|` for `c ∈ [r]`; `|c - c'| ≥ 2` is written `c + 2 ≤ c' ∨ c' + 2 ≤ c` (natural
numbers). -/
def IsConcatenable (D : Digraph V) (L : ℕ → Finset (List V)) (r : ℕ) : Prop :=
  1 ≤ r ∧
  (∀ c, 1 ≤ c → c ≤ r → IsLinkage D (L c) ∧ (L c).card = (L 1).card) ∧
  (∀ c, 1 ≤ c → c < r →
    ends (L c) = starts (L (c + 1)) ∧ linkVerts (L c) ∩ linkVerts (L (c + 1)) = ends (L c)) ∧
  (∀ c c', 1 ≤ c → c ≤ r → 1 ≤ c' → c' ≤ r → (c + 2 ≤ c' ∨ c' + 2 ≤ c) →
    Disjoint (linkVerts (L c)) (linkVerts (L c')))

/-- `obs:concat` (line 3374): "We call this linkage the *concatenation* of `𝓠₁, …, 𝓠_r`", the set of
the paths `Q₁ ⋯ Q_r` with `Q ∈ 𝓠₁`.

Formalization: computed step by step: the concatenations of `L 1, …, L (c+1)` are the walks `P · R`
for a concatenation `P` of `L 1, …, L c` and a path `R ∈ L (c+1)` that starts at `en(P)` (the test
`R.head? = P.getLast?`). Under the hypotheses of `obs:concat` (`IsConcatenable`) there is exactly one
such `R` for each `P`, so this is the paper's set `{Q₁ ⋯ Q_r | Q ∈ 𝓠₁}`. More precisely, when
`1 ≤ r` and every list of `L 1, …, L r` is non-empty (for instance under `IsConcatenable`, whose
linkages consist of paths, which are non-empty lists), the elements of `linkConcat L r` are exactly
the walks `concatPieces q r` for the sequences `q` with `IsPieceSeq L r q` (a property of this
definition, not a claim of the paper). Without these conditions the two sets can differ: for `r = 0`
the value is the junk value `∅`, and for `L c = {[]}` (every `c`) and `r = 2` the value is `{[]}`
(since `[].head? = none = [].getLast?`), while no sequence `q` satisfies `IsPieceSeq L 2 q`. -/
def linkConcat (L : ℕ → Finset (List V)) : ℕ → Finset (List V)
  | 0 => ∅
  | 1 => L 1
  | n + 2 => (linkConcat L (n + 1)).biUnion
      (fun P => ((L (n + 2)).filter (fun R => R.head? = P.getLast?)).image (concat P))

/-! ### Notions named in Section 3.2 -/

/-- Section 3.2, line 3435 (remark after `prop:pym`): "in [Schrijver03, Section 9.6c], a set `X` is
said to be *linked to* a set `Y` if `|X| = |Y|` and there is an `X`-`Y`-linkage of order `|X|`." This
is also Schrijver's definition (Section 9.6c, p. 140: "Call `X` linked to `Y` if `|X| = |Y|` and `D`
has `|X|` vertex-disjoint `X − Y` paths"), with Schrijver's `X − Y` paths (paths running from a vertex
in `X` to a vertex in `Y`, Section 3.2, p. 31) equal to the paper's `X`-`Y`-paths. -/
def IsLinkedTo (D : Digraph V) (X Y : Finset V) : Prop :=
  X.card = Y.card ∧ ∃ R, IsXYLinkage D X Y R ∧ R.card = X.card

/-- Section 3.2, line 3443: "a *topological order*, that is, an injective numbering of its vertices
that increases along every arc". `IsTopologicalOrder D t` says that `t` (with values in `ℕ`) is
injective on `V(D)` and `t(u) < t(v)` for every arc `uv` of `D`. -/
def IsTopologicalOrder (D : Digraph V) (t : V → ℕ) : Prop :=
  Set.InjOn t D.verts ∧ ∀ e ∈ D.arcs, t e.1 < t e.2

/-- Section 3.2, line 3444 (source notion for the cited ordering of the strong components, "see e.g.
[BangJensenG02, Section 1.5]"). Bang-Jensen and Gutin, *Digraphs*, Section 1.5;
printed p. 16: "A digraph `D` is *strongly connected*
(or, just, *strong*) if, for every pair `x, y` of distinct vertices in `D`, there exists an
`(x, y)`-walk and a `(y, x)`-walk. ... We define a digraph with one vertex to be strongly connected."
Digraphs of the source have a non-empty vertex set ("a non-empty finite set `V(D)`", p. 2), so the
condition `V(D) ≠ ∅` is part of the notion. Used only in `Paper.Cited`; the paper's notion is the core
`IsStronglyConnected` (with paths instead of walks). -/
def IsStrongBJG (D : Digraph V) : Prop :=
  D.verts.Nonempty ∧ ∀ x ∈ D.verts, ∀ y ∈ D.verts, x ≠ y →
    ∃ W, IsWalk D W ∧ StartsAt W x ∧ EndsAt W y

/-- Section 3.2, line 3444 (source notion for the cited ordering of the strong components, "see e.g.
[BangJensenG02, Section 1.5]"). Bang-Jensen and Gutin, *Digraphs*, Section 1.5, printed p. 17:
"A *strong component* of a digraph `D` is a maximal induced subdigraph of `D` which is strong." `X` is
the vertex set of the induced subdigraph `D[X]`. Used only in `Paper.Cited`. -/
def IsStrongComponentBJG (D : Digraph V) (X : Finset V) : Prop :=
  X ⊆ D.verts ∧ IsStrongBJG (D.induce X) ∧
    ∀ Y, X ⊂ Y → Y ⊆ D.verts → ¬ IsStrongBJG (D.induce Y)

end Paths

/-- Section 3.2, line 3442: "*adjacent transpositions*, that is, transpositions of two consecutive
integers". For permutations of `[n]`, represented as permutations of `Fin n = {0, …, n-1}` (the shift
by one preserves consecutiveness), an adjacent transposition is `(i  i+1)` for `i, i+1 ∈ Fin n`. -/
def IsAdjTransp {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 ∧ σ = Equiv.swap i j

/-- Section 3.2, line 3442: "the number of pairs `c < c'` with `π(c) > π(c')`" (the inversions of the
permutation `π`). -/
def inversions {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ π p.2 < π p.1)).card

open Matrix in
/-- `prop:lp`: "the linear program minimize `cᵀx` subject to `Mx = b`, `Nx ≤ h`, `x ≥ 0`": the
feasibility of `x ∈ ℝⁿ` (vector inequalities are componentwise). -/
def LPFeasible {n m₁ m₂ : ℕ} (M : Matrix (Fin m₁) (Fin n) ℝ) (b : Fin m₁ → ℝ)
    (N : Matrix (Fin m₂) (Fin n) ℝ) (h : Fin m₂ → ℝ) (x : Fin n → ℝ) : Prop :=
  M *ᵥ x = b ∧ N *ᵥ x ≤ h ∧ 0 ≤ x

open Matrix in
/-- `prop:lp`: "has an optimal solution `x*`": `x*` is feasible and minimizes `cᵀx` over all feasible
`x`. -/
def LPOptimal {n m₁ m₂ : ℕ} (c : Fin n → ℝ) (M : Matrix (Fin m₁) (Fin n) ℝ) (b : Fin m₁ → ℝ)
    (N : Matrix (Fin m₂) (Fin n) ℝ) (h : Fin m₂ → ℝ) (x : Fin n → ℝ) : Prop :=
  LPFeasible M b N h x ∧ ∀ x', LPFeasible M b N h x' → c ⬝ᵥ x ≤ c ⬝ᵥ x'

open Matrix in
/-- `prop:lp`: the dual "maximize `bᵀπ - hᵀλ` subject to `Mᵀπ - Nᵀλ ≤ c`, `λ ≥ 0`": feasibility of
`(π, λ) ∈ ℝ^{m₁} × ℝ^{m₂}`. -/
def LPDualFeasible {n m₁ m₂ : ℕ} (c : Fin n → ℝ) (M : Matrix (Fin m₁) (Fin n) ℝ)
    (N : Matrix (Fin m₂) (Fin n) ℝ) (π : Fin m₁ → ℝ) (lam : Fin m₂ → ℝ) : Prop :=
  Mᵀ *ᵥ π - Nᵀ *ᵥ lam ≤ c ∧ 0 ≤ lam

open Matrix in
/-- `prop:lp`: "its dual has an optimal solution `(π*, λ*)`": `(π*, λ*)` is dual feasible and
maximizes `bᵀπ - hᵀλ` over all dual feasible `(π, λ)`. -/
def LPDualOptimal {n m₁ m₂ : ℕ} (c : Fin n → ℝ) (M : Matrix (Fin m₁) (Fin n) ℝ) (b : Fin m₁ → ℝ)
    (N : Matrix (Fin m₂) (Fin n) ℝ) (h : Fin m₂ → ℝ) (π : Fin m₁ → ℝ) (lam : Fin m₂ → ℝ) : Prop :=
  LPDualFeasible c M N π lam ∧
    ∀ π' lam', LPDualFeasible c M N π' lam' → b ⬝ᵥ π' - h ⬝ᵥ lam' ≤ b ⬝ᵥ π - h ⬝ᵥ lam

end Paper.Defs
