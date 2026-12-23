import Paper.Defs.Butterfly
import Paper.Defs.WellLinked
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Stage 3, first part: parameters, acyclic grids, ordered routing, references, temporal walks
(Section 13: `sec:stage3`, `sec:s3-grids`, `sec:s3-prep`, `sec:s3-assembly`, main.tex lines 8062-8809,
and the parameters of `thm:s3-extraction` and `lem:anchored-grid`, lines 9302-9479)

Conventions of the section (lines 8067-8068): "Throughout this section, `k` denotes the order of the
cylindrical grid, and `K` denotes the size of an acyclic grid (see `def:s3-grid`). All other letters are
local to the statement or the proof in which they are introduced, except the polynomials `W` and `C` of
`lem:anchored-grid`."

Indexing. Rows, columns, references and marks are indexed by natural numbers, with the paper's ranges
`[K] = {1, …, K}` written `Finset.Icc 1 K`. Clusters of a path of well-linked sets are indexed as in the
core definition `IsWLPath D p w a b` (clusters `p.S a, …, p.S b`). Ordered vertex sets are lists without
repetition; a position in such a list is `List.idxOf`, which counts from `0` while the paper counts from
`1`: all notions below (identity pairs, forward shifts, increasing matchings) only compare positions, so
the shift by one changes nothing.
-/

namespace Paper.Defs

/-! ### Parameters (`lem:s3-assembly`, `thm:s3-extraction`, `lem:anchored-grid`, `eq:s3-thresholds`) -/

/-- `lem:s3-assembly` (line 8640): "Let `K ≥ 2` be an integer, and let `w_K = (K²-1)²+1` and
`q_K = 2K(K-1)`." This is `w_K`. Natural-number valued; for `K ≥ 1` the subtraction `K² - 1` is exact.
The paper only uses `K ≥ 2`. -/
def assemblyW (K : ℕ) : ℕ := (K ^ 2 - 1) ^ 2 + 1

/-- `lem:s3-assembly` (line 8640): `q_K = 2K(K-1)`. For `K ≥ 1` the subtraction is exact. -/
def assemblyQ (K : ℕ) : ℕ := 2 * K * (K - 1)

/-- `thm:s3-extraction` (lines 9303-9307): "Let `w ≥ p ≥ 2` be integers, and let
`N = 4(4p-7)(w-1)`, `T = 4p-3`, `L = (12p+1)p³`, `M = 2Lp²`, `Q = 3+M(T+1)`." This is `N`.
Natural-number valued: for `p ≥ 2` and `w ≥ 1` both subtractions are exact (`4p - 7 ≥ 1`). -/
def bufferN (p w : ℕ) : ℕ := 4 * (4 * p - 7) * (w - 1)

/-- `thm:s3-extraction` (line 9305): `T = 4p - 3` (exact for `p ≥ 1`). -/
def bufferT (p : ℕ) : ℕ := 4 * p - 3

/-- `thm:s3-extraction` (line 9305): `L = (12p+1)p³`. -/
def bufferL (p : ℕ) : ℕ := (12 * p + 1) * p ^ 3

/-- `thm:s3-extraction` (line 9306): `M = 2Lp²`. -/
def bufferM (p : ℕ) : ℕ := 2 * bufferL p * p ^ 2

/-- `thm:s3-extraction` (line 9306): `Q = 3 + M(T+1)`. -/
def bufferQ (p : ℕ) : ℕ := 3 + bufferM p * (bufferT p + 1)

/-- `lem:anchored-grid` (lines 9463-9468): "Let `N` and `Q` be the buffer parameters of
`thm:s3-extraction` for `p = K` and output width `w`, that is, `N = 4(4K-7)(w-1)`, `T = 4K-3`,
`Q = 3+M(T+1)`, `L = (12K+1)K³`, `M = 2LK²`", where `w = w_K` (line 9462). This is `N`; the other
buffer parameters at `p = K` are `bufferT K`, `bufferL K`, `bufferM K` and `anchorQ K = bufferQ K`. -/
def anchorN (K : ℕ) : ℕ := bufferN K (assemblyW K)

/-- `lem:anchored-grid` (line 9465): `Q = 3 + M(T+1)` at `p = K`. -/
def anchorQ (K : ℕ) : ℕ := bufferQ K

/-- `lem:anchored-grid` (lines 9469-9472): "Define the cluster counts for active blocks and buffer blocks
by `ℓ_A = (w-1)⁴`, `ℓ_B = 2Q((N-1)⁴+1) - 1`". This is `ℓ_A` (with `w = w_K`; exact for `K ≥ 1`). -/
def anchorLA (K : ℕ) : ℕ := (assemblyW K - 1) ^ 4

/-- `lem:anchored-grid` (line 9471): `ℓ_B = 2Q((N-1)⁴+1) - 1`. For `K ≥ 2` we have `N ≥ 36`, so
`N - 1` is exact, and `2Q((N-1)⁴+1) ≥ 1`, so the final subtraction is exact. -/
def anchorLB (K : ℕ) : ℕ := 2 * anchorQ K * ((anchorN K - 1) ^ 4 + 1) - 1

/-- `lem:anchored-grid` (lines 9473-9475): "and let `W(K) = (N-1)²+1`, `C(K) = (q+1)ℓ_B + qℓ_A + 2q`."
This is the polynomial `W` (evaluated at `K`; exact for `K ≥ 2`). -/
def anchorW (K : ℕ) : ℕ := (anchorN K - 1) ^ 2 + 1

/-- `lem:anchored-grid` (line 9475): `C(K) = (q+1)ℓ_B + qℓ_A + 2q`, with `q = q_K`. -/
def anchorC (K : ℕ) : ℕ :=
  (assemblyQ K + 1) * anchorLB K + assemblyQ K * anchorLA K + 2 * assemblyQ K

/-- `thm:stage3`, equation `eq:s3-thresholds` (lines 8073-8077): "For every integer `k ≥ 2`, let
`w₃(k) = W(11k²)`, `ℓ₃(k) = C(11k²)+1`, where `W` and `C` are the polynomials of `lem:anchored-grid`."
This is `w₃`. Natural-number valued; for `k ≥ 2` every subtraction inside is exact (see `anchorLB`). -/
def w₃ (k : ℕ) : ℕ := anchorW (11 * k ^ 2)

/-- `eq:s3-thresholds` (line 8075): `ℓ₃(k) = C(11k²) + 1`. -/
def ℓ₃ (k : ℕ) : ℕ := anchorC (11 * k ^ 2) + 1

/-! ### Paths as subgraphs; meeting subgraphs in order (`sec:s3-grids`) -/

variable {V : Type} [DecidableEq V]

/-- Lines 8111, 8114, 8414, "is a path" for a subgraph: the digraph `H` is a path, that is, it consists of
the vertices and arcs of a path: `H = listGraph Y` for a non-empty list `Y` without repetitions. As in
Section 3.1, a path has at least one vertex ("and in particular it has a vertex", line 8111). Used for
intersections such as `U_x ∩ Z`, which are subgraph intersections `Digraph.inter` (vertices and arcs). -/
def IsPathDigraph (H : Digraph V) : Prop := ∃ Y : List V, Y ≠ [] ∧ Y.Nodup ∧ listGraph Y = H

/-- Lines 8106, 8620, 8740: "the last vertex `u` of `X ∩ Q`", read along `Q`: `u` is a vertex of `X`
on `Q`, and every other vertex of `X` on `Q` precedes `u` on `Q`. Reading: when `X ∩ Q` is a path
(the only case used), its last vertex is its last vertex along `Q`, by `obs:subpath`(i) ("the vertices
of `Y` have the same order on `Y` and on `Q`"). -/
def IsLastAlong (Q : List V) (X : Finset V) (u : V) : Prop :=
  u ∈ X ∧ u ∈ Q ∧ ∀ x ∈ X, x ∈ Q → x = u ∨ Precedes Q x u

/-- Lines 8106, 8620, 8740: "the first vertex `v` of `X ∩ Q`", read along `Q` (see `IsLastAlong`). -/
def IsFirstAlong (Q : List V) (X : Finset V) (v : V) : Prop :=
  v ∈ X ∧ v ∈ Q ∧ ∀ x ∈ X, x ∈ Q → x = v ∨ Precedes Q v x

/-- Section 3.1 notation `Q[u,v]` with `u = st(Q)`, used in `def:s3-temporal`(iv) (line 8247, "follows
`X_g` from its first vertex in `S_g` to `st(J_g)`") and in the proof of `lem:s3-clean-columns` (line 8618,
`Y_c[a_c,u]`): the subpath `Q[st(Q), x]` of a path `Q`, that is, the initial segment of `Q` up to the vertex
`x`. Meaningful when `x` lies on `Q`. -/
def listPrefixTo (Q : List V) (x : V) : List V := Q.take (Q.idxOf x + 1)

/-- Section 3.1 notation `Q[u,v]` with `v = en(Q)`, used in `def:s3-temporal`(iv) (line 8247, "then
follows `X_{g+1}` to its last vertex in `S_g`") and in the proof of `lem:s3-clean-columns` (line 8618,
`Y_d[v,b_d]`): the subpath `Q[y, en(Q)]` of a path `Q`, that is, the final segment of `Q` from the vertex
`y`. Meaningful when `y` lies on `Q`. -/
def listSuffixFrom (Q : List V) (y : V) : List V := Q.drop (Q.idxOf y)

/-- Lines 8098-8099: "Let `Q` be a path, and let `X` and `X'` be subgraphs such that `X ∩ Q` and
`X' ∩ Q` are disjoint paths. We say that `Q` meets `X` before `X'` if every vertex of `X ∩ Q` precedes
every vertex of `X' ∩ Q` on `Q`."

Formalization: the path `Q` is a list (its digraph is `listGraph Q`), `X ∩ Q` is the subgraph
intersection `X.inter (listGraph Q)`. Reading: the notion is only defined when `X ∩ Q` and `X' ∩ Q` are
disjoint paths, so this precondition is part of the definition; "precedes" is `Precedes` of Section 3.1
(strict). That `Q` is a path is not part of the definition; every use supplies it. -/
def MeetsBefore (Q : List V) (X X' : Digraph V) : Prop :=
  IsPathDigraph (X.inter (listGraph Q)) ∧ IsPathDigraph (X'.inter (listGraph Q)) ∧
  Disjoint (X.verts ∩ Q.toFinset) (X'.verts ∩ Q.toFinset) ∧
  ∀ u ∈ X.verts, u ∈ Q → ∀ v ∈ X'.verts, v ∈ Q → Precedes Q u v

/-- Line 8102: "If `Q` meets `X_c` before `X_{c'}` whenever `1 ≤ c < c' ≤ r`, then we say that `Q`
meets `X_1, …, X_r` in this order." Literal reading: for `r ≤ 1` the condition is empty (in particular,
for `r = 1` it does not say that `X_1 ∩ Q` is a path). The statements that use it with `r = h`
(`lem_s3_clean_columns.step_columns`, `.step_shift_path`, `.step_disjoint`, `.step_oneshift`) and
`fig_s3_shift_route` state the path conditions `IsPathDigraph (X_x ∩ Q)` separately; every other use has
`r ≥ 2` (`r = K` in `AssemblyRows`, `lem_s3_assembly` and its steps, always with `K ≥ 2`, and there the
path conditions come from `IsCleanColumn`; `r = 3` in `fig_s3_web` and `fig_s3_column`; in
`par_s3_between` and `lem_s3_assembly.step_connections` the hypotheses `1 ≤ c < d ≤ r`, resp.
`1 ≤ c < r`, force `r ≥ 2`). -/
def MeetsInOrder (Q : List V) (X : ℕ → Digraph V) (r : ℕ) : Prop :=
  ∀ c c', 1 ≤ c → c < c' → c' ≤ r → MeetsBefore Q (X c) (X c')

/-! ### Clean columns and acyclic grids (`def:s3-grid`) -/

/-- `def:s3-grid` (lines 8110-8111): "Let `F` be a digraph, and let `U_1, …, U_h` be pairwise disjoint
paths in `F`, where `h ≥ 1`. A clean column for `U_1, …, U_h` is a path `Z` in `F` such that, for every
`x ∈ [h]`, the subgraph `U_x ∩ Z` is a path, and in particular it has a vertex."

Formalization: the paths `U_1, …, U_h` form the finite set `Us` (pairwise disjoint non-empty paths are
distinct, so nothing is lost); the setting of the definition ("pairwise disjoint paths in `F`, `h ≥ 1`")
is part of it: `Us` is a linkage of `F` (`IsLinkage`) and is non-empty. -/
def IsCleanColumn (F : Digraph V) (Us : Finset (List V)) (Z : List V) : Prop :=
  IsLinkage F Us ∧ Us.Nonempty ∧ IsPath F Z ∧
  ∀ U ∈ Us, IsPathDigraph ((listGraph U).inter (listGraph Z))

/-- `def:s3-grid` (line 8112): "pairwise disjoint paths `U_1, …, U_K` in `F`, its rows, and pairwise
disjoint paths `Z_1, …, Z_K` in `F`, its columns". Rows `U x` and columns `Z y` for `x, y ∈ [K]`. -/
def GridBase (F : Digraph V) (K : ℕ) (U Z : ℕ → List V) : Prop :=
  (∀ x ∈ Finset.Icc 1 K, IsPath F (U x)) ∧
  (∀ x ∈ Finset.Icc 1 K, ∀ x' ∈ Finset.Icc 1 K, x ≠ x' → Disjoint (U x).toFinset (U x').toFinset) ∧
  (∀ y ∈ Finset.Icc 1 K, IsPath F (Z y)) ∧
  (∀ y ∈ Finset.Icc 1 K, ∀ y' ∈ Finset.Icc 1 K, y ≠ y' → Disjoint (Z y).toFinset (Z y').toFinset)

/-- `def:s3-grid`, (W1) (line 8114): "Every column is a clean column for the rows, that is, for all
`x, y ∈ [K]`, the subgraph `U_x ∩ Z_y` is a path, and in particular it has a vertex." Formalized by its
"that is" form (the remaining conditions of a clean column are in `GridBase`). -/
def GridW1 (K : ℕ) (U Z : ℕ → List V) : Prop :=
  ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K,
    IsPathDigraph ((listGraph (U x)).inter (listGraph (Z y)))

/-- `def:s3-grid`, (W2) (line 8115): "For all `x ∈ [K]` and `1 ≤ y < y' ≤ K`, the row `U_x` meets `Z_y`
before `Z_{y'}`." -/
def GridW2 (K : ℕ) (U Z : ℕ → List V) : Prop :=
  ∀ x ∈ Finset.Icc 1 K, ∀ y y', 1 ≤ y → y < y' → y' ≤ K →
    MeetsBefore (U x) (listGraph (Z y)) (listGraph (Z y'))

/-- `def:s3-grid`, (W3) (line 8116): "For all `y ∈ [K]` and `1 ≤ x < x' ≤ K`, the column `Z_y` meets
`U_x` before `U_{x'}`." -/
def GridW3 (K : ℕ) (U Z : ℕ → List V) : Prop :=
  ∀ y ∈ Finset.Icc 1 K, ∀ x x', 1 ≤ x → x < x' → x' ≤ K →
    MeetsBefore (Z y) (listGraph (U x)) (listGraph (U x'))

/-- `def:s3-grid` (lines 8112-8117): "An acyclic grid of size `K` in `F`, where `K ≥ 1`, consists of
pairwise disjoint paths `U_1, …, U_K` in `F`, its rows, and pairwise disjoint paths `Z_1, …, Z_K` in `F`,
its columns, such that the following conditions hold. (W1) … (W2) … (W3) …"

Formalization: `IsAcyclicGrid F K U Z` says that the rows `U 1, …, U K` and the columns `Z 1, …, Z K`
form an acyclic grid of size `K` in `F`. Reading: the definition does not require the union to be acyclic,
and neither does this formalization. Line 8123 states that this acyclicity, which [ReedRST96] requires, follows
from conditions (W1)-(W3): that is the claim `Paper.Statements.def_s3_grid.union_acyclic` (the union
`gridUnion K U Z` of an acyclic grid is acyclic), proved in Lean, so the name is justified by a claim of the
paper rather than by the definition. -/
def IsAcyclicGrid (F : Digraph V) (K : ℕ) (U Z : ℕ → List V) : Prop :=
  1 ≤ K ∧ GridBase F K U Z ∧ GridW1 K U Z ∧ GridW2 K U Z ∧ GridW3 K U Z

/-- `def:s3-grid` (line 8118): "The union of an acyclic grid is the union of its rows and its columns." -/
def gridUnion (K : ℕ) (U Z : ℕ → List V) : Digraph V :=
  (Digraph.biUnion (Finset.Icc 1 K) (fun x => listGraph (U x))).union
    (Digraph.biUnion (Finset.Icc 1 K) (fun y => listGraph (Z y)))

/-- `def:s3-grid` (line 8119): "An acyclic grid is rooted in a path of well-linked sets with clusters
`S_0, …, S_ℓ` if its union is a subgraph of the union of this path and if every row starts in `A(S_0)`
and ends in `B(S_ℓ)`."

Formalization: for the path of well-linked sets with clusters `p.S a, …, p.S b` (the clusters may be
numbered `S_a, …, S_b`, as allowed after `def:wl-path`), whose union is `p.part a b`. Nothing is required
of the ends of the columns. -/
def IsRootedIn (p : WLData V) (a b K : ℕ) (U Z : ℕ → List V) : Prop :=
  (gridUnion K U Z).IsSubgraph (p.part a b) ∧
  ∀ x ∈ Finset.Icc 1 K, IsXYPath (p.A a) (p.B b) (U x)

/-- Lines 8646, 9478: "`D(𝓢,𝓟)` contains an acyclic grid of size `K` rooted in `(𝓢,𝓟)`": there are rows
and columns forming an acyclic grid of size `K` in the union `p.part a b` of the path with clusters
`p.S a, …, p.S b`, rooted in this path. -/
def HasRootedGrid (p : WLData V) (a b K : ℕ) : Prop :=
  ∃ U Z : ℕ → List V, IsAcyclicGrid (p.part a b) K U Z ∧ IsRootedIn p a b K U Z

/-! ### Ordered routing (`def:s3-ordered`) -/

/-- `def:s3-ordered` (line 8178), "ordered vertex set `A = {a_1 < ⋯ < a_N}`": the list `a = [a_1, …, a_N]`
without repetition enumerates the set `A` in its order. `IsOrderOf a A`: `a` is an order of `A`. -/
def IsOrderOf (a : List V) (A : Finset V) : Prop := a.Nodup ∧ a.toFinset = A

/-- `def:s3-ordered` (line 8178): "Let `A = {a_1 < ⋯ < a_N}` and `B = {b_1 < ⋯ < b_{N'}}` be disjoint
ordered vertex sets of a digraph `F`." The setting of the definition, for the lists `a` and `b`. -/
def IsOrderedPair (F : Digraph V) (a b : List V) : Prop :=
  a.Nodup ∧ b.Nodup ∧ Disjoint a.toFinset b.toFinset ∧ a.toFinset ⊆ F.verts ∧ b.toFinset ⊆ F.verts

/-- `def:s3-ordered` (lines 8179-8180): "A partial matching from `A` to `B` is a set `𝓜` of pairs
`(a_c, b_d)` with distinct first entries and distinct second entries. Its rank is `|𝓜|`."
Formalization: a finite set of vertex pairs with first entries in `a` and second entries in `b`, injective
in each entry; the rank is `M.card`. -/
def IsPartialMatching (a b : List V) (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, e.1 ∈ a ∧ e.2 ∈ b) ∧ (∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') ∧
  (∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e')

/-- `def:s3-ordered` (line 8181): "It is increasing if `c < c'` implies `d < d'` for any two of its pairs
`(a_c, b_d)` and `(a_{c'}, b_{d'})`." Positions are `List.idxOf` (from `0`; see the module docstring). -/
def IsIncreasingMatching (a b : List V) (M : Finset (V × V)) : Prop :=
  ∀ e ∈ M, ∀ e' ∈ M, a.idxOf e.1 < a.idxOf e'.1 → b.idxOf e.2 < b.idxOf e'.2

/-- `def:s3-ordered` (line 8182): "It is realized in `F` if there are pairwise disjoint paths in `F`, one
from `a_c` to `b_d` for each `(a_c, b_d) ∈ 𝓜`." The paths are `P e` for `e ∈ M`; "disjoint" is
vertex-disjointness (Section 3.1). -/
def IsRealizedIn (F : Digraph V) (M : Finset (V × V)) : Prop :=
  ∃ P : V × V → List V,
    (∀ e ∈ M, IsPath F (P e) ∧ StartsAt (P e) e.1 ∧ EndsAt (P e) e.2) ∧
    ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → Disjoint (P e).toFinset (P e').toFinset

/-- `def:s3-ordered` (line 8183): "A pair `(a_c, b_c)` is an identity pair". -/
def IsIdentityPair (a b : List V) (e : V × V) : Prop := a.idxOf e.1 = b.idxOf e.2

/-- `def:s3-ordered` (line 8183): "a pair `(a_c, b_d)` with `c < d` is a forward shift." -/
def IsForwardShift (a b : List V) (e : V × V) : Prop := a.idxOf e.1 < b.idxOf e.2

/-- `def:s3-ordered`(i) (line 8185): "The sets have increasing linkage through rank `p` in `F` if every
increasing partial matching of rank at most `p` is realized in `F`." The setting (disjoint ordered vertex
sets of `F`) is part of the definition. -/
def HasIncrLinkageThrough (F : Digraph V) (a b : List V) (p : ℕ) : Prop :=
  IsOrderedPair F a b ∧
  ∀ M, IsPartialMatching a b M → IsIncreasingMatching a b M → M.card ≤ p → IsRealizedIn F M

/-- `def:s3-ordered`(ii) (line 8186): "When `N = N'`, they have one-shift routing in `F` if every increasing
partial matching consisting of identity pairs and at most one forward shift is realized in `F`."
Formalization: the setting and `N = N'` are part of the definition; the matchings considered have only
identity pairs and forward shifts, and any two forward shifts in them are equal. -/
def HasOneShiftRouting (F : Digraph V) (a b : List V) : Prop :=
  IsOrderedPair F a b ∧ a.length = b.length ∧
  ∀ M, IsPartialMatching a b M → IsIncreasingMatching a b M →
    (∀ e ∈ M, IsIdentityPair a b e ∨ IsForwardShift a b e) →
    (∀ e ∈ M, ∀ e' ∈ M, IsForwardShift a b e → IsForwardShift a b e' → e = e') →
    IsRealizedIn F M

/-- `def:s3-ordered` (line 8188): "A cluster `S` of a path of well-linked sets has one-shift routing if its
interfaces `A(S)` and `B(S)` have this property in `S` for some choice of their orders." For the cluster
`p.S i`. -/
def ClusterHasOneShiftRouting (p : WLData V) (i : ℕ) : Prop :=
  ∃ a b : List V, IsOrderOf a (p.A i) ∧ IsOrderOf b (p.B i) ∧ HasOneShiftRouting (p.S i) a b

/-- `lem:s3-assembly` (line 8645): "every buffer `R_i` has increasing linkage through rank `K` for some
orders of its interfaces". For the cluster `p.S i`: some orders of `A(S_i)` and `B(S_i)` have increasing
linkage through rank `K` in `S_i`. -/
def ClusterHasIncrLinkage (p : WLData V) (i K : ℕ) : Prop :=
  ∃ a b : List V, IsOrderOf a (p.A i) ∧ IsOrderOf b (p.B i) ∧ HasIncrLinkageThrough (p.S i) a b K

/-! ### Monotone subsequences (line 8222) -/

/-- Line 8222: "We say that a sequence `(x_1, …, x_n)` of real numbers has an increasing subsequence of
length `r` if there are indices `c_1 < ⋯ < c_r` with `x_{c_1} < ⋯ < x_{c_r}`". The sequence is
`x : Fin n → ℝ`, the indices are a strictly increasing `c : Fin r → Fin n`; strict monotonicity. -/
def HasIncrSubseq {n : ℕ} (x : Fin n → ℝ) (r : ℕ) : Prop :=
  ∃ c : Fin r → Fin n, StrictMono c ∧ StrictMono (x ∘ c)

/-- Line 8222: "and a decreasing one if there are such indices with `x_{c_1} > ⋯ > x_{c_r}`." -/
def HasDecrSubseq {n : ℕ} (x : Fin n → ℝ) (r : ℕ) : Prop :=
  ∃ c : Fin r → Fin n, StrictMono c ∧ StrictAnti (x ∘ c)

/-! ### Digraphs, paths and circuits in the sense of [ReedRST96] (for `prop:rrst-column`) -/

/-- [ReedRST96], Section 1, p. 1: "All graphs and digraphs in this paper are finite, and may have loops or
multiple edges. We denote the vertex- and edge-sets of a graph or digraph `G` by `V(G)` and `E(G)`."
(Copy: preprint revised 6 June 1996.) A digraph with a finite vertex set
and a finite edge set, each edge with a tail and a head (loops `tail e = head e` and parallel edges
allowed). Used to state `prop:rrst-column` as its source states it (`Paper.Cited.ReedRST96_4_6`). -/
structure RRSTDigraph (V E : Type) where
  /-- [ReedRST96], p. 1: the vertex set `V(G)`. -/
  verts : Finset V
  /-- [ReedRST96], p. 1: the edge set `E(G)`. -/
  edges : Finset E
  /-- [ReedRST96], p. 1 (a digraph): the tail of an edge. -/
  tail : E → V
  /-- [ReedRST96], p. 1 (a digraph): the head of an edge. -/
  head : E → V
  /-- [ReedRST96], p. 1: the ends of an edge of `G` are vertices of `G`. -/
  ends_mem : ∀ e ∈ edges, tail e ∈ verts ∧ head e ∈ verts

/-- [ReedRST96], (4.6), printed p. 22 (used at line 8414 through `prop:rrst-column`): a subdigraph in the
sense of [ReedRST96] (the paths `P_i`, `Q`, `R` and the intersections `R ∩ P_i` of (4.6)), given by its
vertex set and its edge set. -/
structure RRSTSub (V E : Type) where
  /-- [ReedRST96]: the vertex set of the subdigraph. -/
  verts : Finset V
  /-- [ReedRST96]: the edge set of the subdigraph. -/
  edges : Finset E

/-- [ReedRST96], (4.6), printed p. 22, "`R ∩ P_i` is a path": the intersection `H ∩ H'` of two
subdigraphs, with the common vertices and the common edges. -/
def RRSTSub.inter {E : Type} [DecidableEq E] (H H' : RRSTSub V E) : RRSTSub V E :=
  ⟨H.verts ∩ H'.verts, H.edges ∩ H'.edges⟩

/-- [ReedRST96], (4.6), printed p. 22, "paths in `G`": `H` is a subdigraph of `G`, that is, its vertices and
edges are vertices and edges of `G`, and every edge of `H` has its ends in `H`. -/
def RRSTDigraph.IsSub {E : Type} (G : RRSTDigraph V E) (H : RRSTSub V E) : Prop :=
  H.verts ⊆ G.verts ∧ H.edges ⊆ G.edges ∧ ∀ e ∈ H.edges, G.tail e ∈ H.verts ∧ G.head e ∈ H.verts

/-- [ReedRST96], p. 2: "A path (all paths in this paper are 'directed paths') has at least one vertex, and
no 'repeated' vertices." `G.IsPathShape H`: the subdigraph `H` is a path with respect to the incidences of
`G`: there are distinct vertices `v_0, …, v_n` (`n ≥ 0`) and edges `e_1, …, e_n` with tail `v_{i-1}` and
head `v_i`, and `H` has exactly these vertices and edges. -/
def RRSTDigraph.IsPathShape {E : Type} [DecidableEq E] (G : RRSTDigraph V E) (H : RRSTSub V E) : Prop :=
  ∃ (vs : List V) (es : List E), vs ≠ [] ∧ vs.Nodup ∧ es.length + 1 = vs.length ∧
    (∀ (i : ℕ) (e : E), es[i]? = some e → vs[i]? = some (G.tail e) ∧ vs[i + 1]? = some (G.head e)) ∧
    H.verts = vs.toFinset ∧ H.edges = es.toFinset

/-- [ReedRST96], (4.6), printed p. 22, "a path in `G`": a subdigraph of `G` (`IsSub`) that is a path
(`IsPathShape`, the definition of p. 2). -/
def RRSTDigraph.IsPath {E : Type} [DecidableEq E] (G : RRSTDigraph V E) (H : RRSTSub V E) : Prop :=
  G.IsSub H ∧ G.IsPathShape H

/-- [ReedRST96], "directed circuit" (used without definition there, in the standard sense): distinct
vertices `v_1, …, v_n` with `n ≥ 1` and edges `e_1, …, e_n` of `G` such that `e_i` has tail `v_i` and head
`v_{i+1}` (indices modulo `n`). For `n = 1` this is a loop; for `n = 2` two edges `v_1v_2` and `v_2v_1`.
"`G` has no directed circuit" is `¬ G.HasDirectedCircuit`. -/
def RRSTDigraph.HasDirectedCircuit {E : Type} (G : RRSTDigraph V E) : Prop :=
  ∃ (vs : List V) (es : List E), vs ≠ [] ∧ vs.Nodup ∧ es.length = vs.length ∧ (∀ e ∈ es, e ∈ G.edges) ∧
    ∀ (i : ℕ) (e : E), es[i]? = some e →
      vs[i]? = some (G.tail e) ∧ vs[(i + 1) % vs.length]? = some (G.head e)

/-- Line 8417 ("a digraph of ours ... in their sense"): a digraph of the paper as a digraph in the sense
of [ReedRST96]; the edges are the arcs, with tail `e.1` and head `e.2`. -/
def Digraph.toRRST (D : Digraph V) : RRSTDigraph V (V × V) :=
  ⟨D.verts, D.arcs, Prod.fst, Prod.snd, D.arcs_sub⟩

/-- Lines 8417-8418 ("`prop:rrst-column` applies to our digraphs"): a subgraph of the paper (a `Digraph`)
as a subdigraph in the sense of [ReedRST96], with the same vertices and with its arcs as edges. -/
def Digraph.toRRSTSub (H : Digraph V) : RRSTSub V (V × V) := ⟨H.verts, H.arcs⟩

/-! ### Reference paths, hops, temporal walks, lifts (`def:s3-temporal`) -/

open scoped Classical in
/-- `def:s3-temporal`(i) (line 8239, "We concatenate these linkages with the joining linkages"): the path
of the linkage `R` that starts at `x`, that is, some path of `R` starting at `x` (for a linkage there is at
most one), and the trivial path `[x]` if there is none (this default is never used in the setting of the
paper). -/
noncomputable def refPathFrom (R : Finset (List V)) (x : V) : List V :=
  if h : ∃ Q ∈ R, StartsAt Q x then Classical.choose h else [x]

/-- `def:s3-temporal`(i) (line 8239), one step of the concatenation: a path `R` that has reached the end `x`
of its piece in the cluster `S_g` continues along the path of `𝓟_g` that starts at `x`, and then along the path
of `𝓛_{g+1}` that starts at the end of that path. (The `none` cases do not occur: `refPathFrom` never
returns the empty list.) -/
noncomputable def refStep (p : WLData V) (L : ℕ → Finset (List V)) (g : ℕ) (R : List V) : List V :=
  match R.getLast? with
  | none => R
  | some x =>
    match (refPathFrom (p.P g) x).getLast? with
    | none => R
    | some y => concat (concat R (refPathFrom (p.P g) x)) (refPathFrom (L (g + 1)) y)

/-- `def:s3-temporal`(i) (line 8239), the concatenation started with a path `Q` of `𝓛_a`, carried through
the clusters `S_a, …, S_{a+n}` (`n` steps of `refStep`). -/
noncomputable def refUpTo (p : WLData V) (L : ℕ → Finset (List V)) (a : ℕ) (Q : List V) :
    ℕ → List V
  | 0 => Q
  | n + 1 => refStep p L (a + n) (refUpTo p L a Q n)

/-- `def:s3-temporal`(i) (lines 8238-8239): "In each cluster `S_i`, we choose an `A(S_i)`-`B(S_i)`-linkage
`𝓛_i` of order `w`. We concatenate these linkages with the joining linkages and obtain an
`A(S_1)`-`B(S_m)`-linkage `𝓡` of order `w`, by `lem:s3-parts`(iii). Its paths are the references".

Formalization: for clusters `p.S a, …, p.S b` (the paper takes `a = 1`, `b = m`) and chosen linkages
`L i`, the references are the paths obtained from each path of `L a` by the concatenation `refUpTo`
(alternately the path of the joining linkage `p.P g` that starts at the current end, and the path of
`L (g+1)` that starts at the end of that one). That this is an `A(S_a)`-`B(S_b)`-linkage of order `w` is
the claim `def_s3_temporal.refs_linkage`. -/
noncomputable def references (p : WLData V) (L : ℕ → Finset (List V)) (a b : ℕ) :
    Finset (List V) :=
  (L a).image (fun Q => refUpTo p L a Q (b - a))

/-- `def:s3-temporal`(i) (line 8240): "the segment of a reference `R` in `S_i` is `R_i = R ∩ S_i ∈ 𝓛_i`."
Formalization: the list of the vertices of `R` that lie in `S`, in their order along `R`. That this list
is a path of `𝓛_i` whose digraph is the subgraph intersection `R ∩ S_i` is the claim
`def_s3_temporal.segment`. -/
def refSegment (R : List V) (S : Digraph V) : List V := R.filter (fun v => decide (v ∈ S.verts))

/-- `def:s3-temporal`(i) (line 8238), the choice of the linkages `𝓛_i`: "In each cluster `S_i`, we choose an
`A(S_i)`-`B(S_i)`-linkage `𝓛_i` of order `w`." For every cluster `S_i` with `a ≤ i ≤ b`, `L i` is an
`A(S_i)`-`B(S_i)`-linkage of order `w` in `S_i`. -/
def IsRefChoice (p : WLData V) (w a b : ℕ) (L : ℕ → Finset (List V)) : Prop :=
  ∀ i ∈ Finset.Icc a b, IsXYLinkage (p.S i) (p.A i) (p.B i) (L i) ∧ (L i).card = w

/-- `def:s3-temporal` (line 8236), its setting: "Let `(𝓢,𝓟)` be a path of well-linked sets of width
`w` with clusters `S_1, …, S_m`, where `m ≥ 1`, and with linkages `𝓟_1, …, 𝓟_{m-1}`", together with the
chosen linkages `𝓛_i` of item (i). The path lies in the digraph `D` (not named in the paper). -/
def TemporalSetting (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V)) : Prop :=
  1 ≤ m ∧ IsWLPath D p w 1 m ∧ IsRefChoice p w 1 m L

/-- `def:s3-temporal`(ii) (line 8241): "A hop in `S_i` from a reference `R` to a distinct reference `R'` is
a path in `S_i` that starts on `R`, ends on `R'`, and is internally disjoint from all references."
Formalization: `Rs` is the set of references, `S` the cluster; "starts on `R`" means that `st(J)` is a
vertex of `R`; "internally disjoint from all references" uses `InternallyDisjoint` (no inner vertex of
`J` on any reference). -/
def IsHop (S : Digraph V) (Rs : Finset (List V)) (R R' J : List V) : Prop :=
  R ∈ Rs ∧ R' ∈ Rs ∧ R ≠ R' ∧ IsPath S J ∧ (∃ x ∈ R, StartsAt J x) ∧ (∃ y ∈ R', EndsAt J y) ∧
  ∀ R'' ∈ Rs, InternallyDisjoint J (listGraph R'')

open scoped Classical in
/-- `def:s3-temporal`(ii) (line 8242): "The auxiliary digraph `Γ_i` has vertex set `𝓡`, and it has an arc
`RR'` exactly when there is such a hop." A digraph on the type `List V` of paths; it has no loops since a
hop joins distinct references. -/
noncomputable def auxDigraph (S : Digraph V) (Rs : Finset (List V)) : Digraph (List V) where
  verts := Rs
  arcs := (Rs ×ˢ Rs).filter (fun e => ∃ J, IsHop S Rs e.1 e.2 J)
  arcs_sub := fun _ he => Finset.mem_product.1 (Finset.mem_filter.1 he).1
  loopless := by
    intro e he
    obtain ⟨J, hJ⟩ := (Finset.mem_filter.1 he).2
    exact hJ.2.2.1

/-- `def:s3-temporal`(iii) (line 8243): "For `1 ≤ i ≤ j ≤ m`, a temporal walk through `S_i, …, S_j` is a
sequence `(X_i, …, X_{j+1})` of references such that, for each `g = i, …, j`, either `X_{g+1} = X_g`
(a wait) or `X_g X_{g+1} ∈ E(Γ_g)` (a move)." The sequence is `X i, …, X (j+1)`; the auxiliary digraph
`Γ_g` is `auxDigraph (p.S g) Rs`. The range `1 ≤ i ≤ j ≤ m` is supplied by the statements. -/
def IsTemporalWalk (p : WLData V) (Rs : Finset (List V)) (i j : ℕ) (X : ℕ → List V) : Prop :=
  (∀ g ∈ Finset.Icc i (j + 1), X g ∈ Rs) ∧
  ∀ g ∈ Finset.Icc i j, X (g + 1) = X g ∨ (X g, X (g + 1)) ∈ (auxDigraph (p.S g) Rs).arcs

/-- `def:s3-temporal`(iii) (line 8244): "It visits a reference `R` if `X_g = R` for some `g`" (with
`i ≤ g ≤ j+1`). -/
def VisitsRef (i j : ℕ) (X : ℕ → List V) (R : List V) : Prop :=
  ∃ g ∈ Finset.Icc i (j + 1), X g = R

/-- `def:s3-temporal`(iv) (lines 8246-8247): the piece `T_g` of a lift in the cluster `S_g`: "If the walk
waits in `S_g`, let `T_g` be the entire segment of `X_g` in `S_g`. If it moves, then `T_g` follows `X_g`
from its first vertex in `S_g` to `st(J_g)`, traverses `J_g`, and then follows `X_{g+1}` to its last
vertex in `S_g`." Formalization: in the move case `T_g = (X_g)_g[st, st(J_g)] · J_g ·
(X_{g+1})_g[en(J_g), en]`, with the segments `refSegment`; the last branch (an empty hop) does not occur
for a hop. -/
def liftPiece (p : WLData V) (X J : ℕ → List V) (g : ℕ) : List V :=
  if X (g + 1) = X g then refSegment (X g) (p.S g)
  else
    match (J g).head?, (J g).getLast? with
    | some x, some y =>
      concat (concat (listPrefixTo (refSegment (X g) (p.S g)) x) (J g))
        (listSuffixFrom (refSegment (X (g + 1)) (p.S g)) y)
    | _, _ => []

open scoped Classical in
/-- `def:s3-temporal`(iv) (line 8248): "the path of `𝓟_g` on `X_{g+1}`": the path of the joining linkage
`P` all of whose vertices lie on the reference `X` (each reference contains exactly one path of each
joining linkage, claim `def_s3_temporal.joins`); the empty list if there is none (not used). -/
noncomputable def refPathOn (P : Finset (List V)) (X : List V) : List V :=
  if h : ∃ M ∈ P, ∀ v ∈ M, v ∈ X then Classical.choose h else []

/-- `def:s3-temporal`(iv) (lines 8248-8249), the concatenation `T_i · M_i · T_{i+1} ⋯ M_{i+n-1} · T_{i+n}`,
where `M_g` is the path of `𝓟_g` on `X_{g+1}` (see `liftOf`). -/
noncomputable def liftAux (p : WLData V) (X J : ℕ → List V) (i : ℕ) : ℕ → List V
  | 0 => liftPiece p X J i
  | n + 1 =>
    concat (concat (liftAux p X J i n) (refPathOn (p.P (i + n)) (X (i + n + 1))))
      (liftPiece p X J (i + n + 1))

/-- `def:s3-temporal`(iv) (lines 8248-8249): "For `i ≤ g < j`, we join `T_g` to `T_{g+1}` along the path
of `𝓟_g` on `X_{g+1}`. The resulting concatenation is a lift of the walk." The lift of the walk
`X i, …, X (j+1)` through `S_i, …, S_j` with the hops `J g`. -/
noncomputable def liftOf (p : WLData V) (X J : ℕ → List V) (i j : ℕ) : List V :=
  liftAux p X J i (j - i)

/-- `def:s3-temporal`(iv) (line 8245): "To lift the temporal walk, we choose, for each move in a cluster
`S_g`, a hop `J_g` in `S_g` from `X_g` to `X_{g+1}`." The choice `J` is valid for the walk `X` through
`S_i, …, S_j` (the values of `J` at waits are not used). -/
def IsHopChoice (p : WLData V) (Rs : Finset (List V)) (i j : ℕ) (X J : ℕ → List V) : Prop :=
  ∀ g ∈ Finset.Icc i j, X (g + 1) ≠ X g → IsHop (p.S g) Rs (X g) (X (g + 1)) (J g)

/-- `def:s3-temporal`(iv) (lines 8245-8249): `T` is a lift of the temporal walk `X` through `S_i, …, S_j`
("The resulting concatenation is a lift of the walk"; "a lift": it depends on the choice of the hops, so
`T` is the lift for some valid choice). -/
def IsLift (p : WLData V) (Rs : Finset (List V)) (i j : ℕ) (X : ℕ → List V) (T : List V) : Prop :=
  ∃ J : ℕ → List V, IsHopChoice p Rs i j X J ∧ T = liftOf p X J i j

/-- `lem:s3-lift`(ii)-(iii) (lines 8342-8343) and their proofs (lines 8357, 8365), the setting of a lift:
"Let `T` be a lift of a temporal walk `(X_i, …, X_{j+1})`". The setting of `def:s3-temporal`
with clusters `S_1, …, S_m`, a temporal walk `X` through `S_i, …, S_j` with `1 ≤ i ≤ j ≤ m`, and a choice
`J` of hops for its moves; the lift is `liftOf p X J i j`. -/
def LiftSetting (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V)) (i j : ℕ)
    (X J : ℕ → List V) : Prop :=
  TemporalSetting D p w m L ∧ 1 ≤ i ∧ i ≤ j ∧ j ≤ m ∧
  IsTemporalWalk p (references p L 1 m) i j X ∧ IsHopChoice p (references p L 1 m) i j X J

/-- Proof of `lem:s3-lift`(iii) (line 8365): "let `F` be the union of the references and of `T`", for the
lift `T = liftOf p X J i j`. -/
noncomputable def liftUnion (p : WLData V) (L : ℕ → Finset (List V)) (m : ℕ) (X J : ℕ → List V)
    (i j : ℕ) : Digraph V :=
  (linkGraph (references p L 1 m)).union (listGraph (liftOf p X J i j))

open scoped Classical in
/-- Proof of `lem:s3-lift`(iii) (line 8368): "We let `κ(v) = 2g` if `v ∈ V(S_g)`, and `κ(v) = 2g+1` if `v`
is an inner vertex of a path of `𝓟_g`." For clusters `S_1, …, S_m`. Formalization: the least such `g`
(there is at most one, claim `lem_s3_lift.acyclic_step_2`); value `0` for a vertex outside the union of
the path (not used). -/
noncomputable def kappa (p : WLData V) (m : ℕ) (v : V) : ℕ :=
  if h : ∃ g, (1 ≤ g ∧ g ≤ m) ∧ v ∈ (p.S g).verts then 2 * Nat.find h
  else if h' : ∃ g, (1 ≤ g ∧ g < m) ∧ ∃ M ∈ p.P g, v ∈ innerVerts M then 2 * Nat.find h' + 1
  else 0

open scoped Classical in
/-- Proof of `lem:s3-walks` (line 8396): "Let `𝓠_{i-1} = {R}`, and for `g ∈ [i,j]`, let `𝓠_g` be the set of
the last references `X_{g+1}` of all temporal walks `(X_i, …, X_{g+1})` through `S_i, …, S_g` with
`X_i = R`." Indexing: `walkReach p Rs i R n = 𝓠_{i+n-1}`, so `n = 0` gives `𝓠_{i-1} = {R}` and `n + 1`
gives `𝓠_{i+n}`. -/
noncomputable def walkReach (p : WLData V) (Rs : Finset (List V)) (i : ℕ) (R : List V) :
    ℕ → Finset (List V)
  | 0 => {R}
  | n + 1 => Rs.filter (fun R' => ∃ X, IsTemporalWalk p Rs i (i + n) X ∧ X i = R ∧ X (i + n + 1) = R')

/-! ### Blocks, joints and joint linkages (`obs:s3-blocks`) -/

/-- `obs:s3-blocks` (line 8450): "Let `τ ≥ 1` be an integer, and let `[α_ν, β_ν]`, `ν ∈ [τ]`, be non-empty
intervals with `α_1 = 0`, `β_τ = ℓ`, and `α_{ν+1} = β_ν + 2` for `ν < τ`." -/
def IsBlockIntervals (ℓ τ : ℕ) (α β : ℕ → ℕ) : Prop :=
  1 ≤ τ ∧ (∀ ν ∈ Finset.Icc 1 τ, α ν ≤ β ν) ∧ α 1 = 0 ∧ β τ = ℓ ∧
  ∀ ν, 1 ≤ ν → ν < τ → α (ν + 1) = β ν + 2

/-- `obs:s3-blocks` (lines 8451-8455): block `ν` has union `D^ν = D_{α_ν,β_ν}` (`p.part (α ν) (β ν)`), the
joint between blocks `ν` and `ν+1` is `S_{σ_ν}` with `σ_ν = β_ν + 1`, and "For `ν < τ` and sets
`X ⊆ B(S_{β_ν})` and `Y ⊆ A(S_{α_{ν+1}})` with `|X| = |Y|`, there is an `X`-`Y`-linkage of order `|X|` in
`D_{β_ν,α_{ν+1}}` whose paths meet `D^ν` only in their starts and `D^{ν+1}` only in their ends. We call such
a linkage a joint linkage."

Formalization: `IsJointLinkage p α β ν X Y C`; "meet `D^ν` only in their starts" is: every vertex of the
path that lies in `D^ν` is its first vertex (and likewise for ends). -/
def IsJointLinkage (p : WLData V) (α β : ℕ → ℕ) (ν : ℕ) (X Y : Finset V) (C : Finset (List V)) :
    Prop :=
  X ⊆ p.B (β ν) ∧ Y ⊆ p.A (α (ν + 1)) ∧ X.card = Y.card ∧
  IsXYLinkage (p.part (β ν) (α (ν + 1))) X Y C ∧ C.card = X.card ∧
  ∀ Q ∈ C, (∀ v ∈ Q, v ∈ (p.part (α ν) (β ν)).verts → StartsAt Q v) ∧
    (∀ v ∈ Q, v ∈ (p.part (α (ν + 1)) (β (ν + 1))).verts → EndsAt Q v)

/-- `obs:s3-blocks` (line 8456): "the clusters `D^1, …, D^τ` with the interfaces `A'_ν`, `B'_ν` and the
linkages `𝓒^1, …, 𝓒^{τ-1}`", as path data with clusters numbered `1, …, τ`. -/
def blockData (p : WLData V) (α β : ℕ → ℕ) (A' B' : ℕ → Finset V) (C : ℕ → Finset (List V)) :
    WLData V :=
  ⟨fun ν => p.part (α ν) (β ν), A', B', C⟩

/-- Proof of `lem:s3-clean-columns` (line 8605): "the intervals `[α_ν, β_ν]` given by `α_ν = (ν-1)(b+1)`
for `ν ∈ [m]`". -/
def cleanAlpha (b ν : ℕ) : ℕ := (ν - 1) * (b + 1)

/-- Proof of `lem:s3-clean-columns` (line 8605): "`β_ν = α_ν + b - 1` for `ν < m`, and `β_m = ℓ`". (With
`b = (h-1)⁴ ≥ 1` the subtraction is exact.) -/
def cleanBeta (b m ℓ ν : ℕ) : ℕ := if ν < m then (ν - 1) * (b + 1) + b - 1 else ℓ

/-- Proof of `lem:s3-clean-columns`, line 8613: "we order its interfaces so that `a_x = st(Y_x)`". The list
`[st(Y_1), …, st(Y_h)]` of the first vertices of the paths `Y 1, …, Y h`. -/
def pathStartsList (Y : ℕ → List V) (h : ℕ) : List V :=
  (List.range h).filterMap (fun x => (Y (x + 1)).head?)

/-- Proof of `lem:s3-clean-columns`, line 8613: "and `b_x = en(Y_x)` for `x ∈ [h]`". The list
`[en(Y_1), …, en(Y_h)]` of the last vertices of the paths `Y 1, …, Y h`. -/
def pathEndsList (Y : ℕ → List V) (h : ℕ) : List V :=
  (List.range h).filterMap (fun x => (Y (x + 1)).getLast?)

/-- Proof of `lem:s3-clean-columns` (lines 8616-8620): "the walk `Y_c[a_c, u] · Z[u, v] · Y_d[v, b_d]`"
(with `a_c = st(Y_c)`, `b_d = en(Y_d)`). -/
def shiftWalk (Yc Z Yd : List V) (u v : V) : List V :=
  concat (concat (listPrefixTo Yc u) (subpath Z u v)) (listSuffixFrom Yd v)

/-! ### Assembly with ordered buffers (`lem:s3-assembly` and its proof) -/

/-- `lem:s3-assembly` (lines 8640-8645), its hypotheses with chosen witnesses: `K ≥ 2`; a path of
well-linked sets of width `w_K` in `D` with clusters `R_0, C_1, R_1, …, C_q, R_q` (`q = q_K`), that is,
`S_0, …, S_{2q}` with `R_i = S_{2i}` and `C_i = S_{2i-1}`; for each active cluster `C_i` the linkage
`Lk i` ("an `A(C_i)`-`B(C_i)`-linkage of order `w_K`", the tracks) and the clean column `T i` for its paths
(line 8654: "we write `𝓛_i` for the linkage in the statement and `T_i` for its clean column"). -/
def AssemblySetting (D : Digraph V) (p : WLData V) (K : ℕ) (Lk : ℕ → Finset (List V))
    (T : ℕ → List V) : Prop :=
  2 ≤ K ∧ IsWLPath D p (assemblyW K) 0 (2 * assemblyQ K) ∧
  ∀ i ∈ Finset.Icc 1 (assemblyQ K),
    IsXYLinkage (p.S (2 * i - 1)) (p.A (2 * i - 1)) (p.B (2 * i - 1)) (Lk i) ∧
    (Lk i).card = assemblyW K ∧ IsCleanColumn (p.S (2 * i - 1)) (Lk i) (T i)

/-- `lem:s3-assembly` (line 8645), buffers with chosen orders: for every buffer `R_i = S_{2i}`
(`0 ≤ i ≤ q`), `aa i` and `bb i` are orders of `A(R_i)` and `B(R_i)` with increasing linkage through rank
`K` in `R_i`. -/
def BufferOrders (p : WLData V) (K : ℕ) (aa bb : ℕ → List V) : Prop :=
  ∀ i ∈ Finset.Icc 0 (assemblyQ K),
    IsOrderOf (aa i) (p.A (2 * i)) ∧ IsOrderOf (bb i) (p.B (2 * i)) ∧
    HasIncrLinkageThrough (p.S (2 * i)) (aa i) (bb i) K

/-- Proof of `lem:s3-assembly` (lines 8656-8657): "For a track `ρ` of `C_i`, let `ρ⁻` be the path of the
incoming linkage that ends at `st(ρ)`, and let `ρ⁺` be the path of the outgoing linkage that starts at
`en(ρ)`. Let `e⁻(ρ) = st(ρ⁻) ∈ B(R_{i-1})` and `e⁺(ρ) = en(ρ⁺) ∈ A(R_i)`."

Formalization: `em` and `ep` satisfy the defining property of `e⁻` and `e⁺` on the tracks `Lk` of
`C_i = S_{2i-1}`; the incoming linkage is `𝓟_{2i-2}` (from `B(R_{i-1})` to `A(C_i)`) and the outgoing one
is `𝓟_{2i-1}` (from `B(C_i)` to `A(R_i)`). -/
def IsEndMaps (p : WLData V) (i : ℕ) (Lk : Finset (List V)) (em ep : List V → V) : Prop :=
  ∀ ρ ∈ Lk,
    (∃ M ∈ p.P (2 * i - 2), StartsAt M (em ρ) ∧ ∃ y, StartsAt ρ y ∧ EndsAt M y) ∧
    (∃ M ∈ p.P (2 * i - 1), EndsAt M (ep ρ) ∧ ∃ y, EndsAt ρ y ∧ StartsAt M y)

/-- Proof of `lem:s3-assembly` (line 8738): the marks `μ^i_1, …, μ^i_K` of each active cluster `C_i` are
`K` distinct tracks of `C_i`: `μ i z ∈ Lk i` for `z ∈ [K]`, injective in `z`. -/
def AssemblyMarks (K : ℕ) (Lk : ℕ → Finset (List V)) (μ : ℕ → ℕ → List V) : Prop :=
  ∀ i ∈ Finset.Icc 1 (assemblyQ K),
    (∀ z ∈ Finset.Icc 1 K, μ i z ∈ Lk i) ∧ Set.InjOn (μ i) (Finset.Icc 1 K : Set ℕ)

/-- Proof of `lem:s3-assembly` (lines 8750-8757), the buffer paths: `Bp i z` is the path in the buffer
`R_i = S_{2i}` that carries row `z`. In an internal buffer (`1 ≤ i ≤ q-1`) it runs from `e⁺(μ^i_z)` to
`e⁻(μ^{i+1}_z)` ("the pairs `(e⁺(μ^i_z), e⁻(μ^{i+1}_z))` ... we realize these pairs by a linkage in
`R_i`"); in the outer buffers "we join the `K` prescribed inner ends to subsets of `A(R_0)` and of
`B(R_q)`". For each `i` the paths `Bp i 1, …, Bp i K` are pairwise disjoint paths of `R_i`. -/
def AssemblyBufferPaths (p : WLData V) (K : ℕ) (em ep : ℕ → List V → V) (μ : ℕ → ℕ → List V)
    (Bp : ℕ → ℕ → List V) : Prop :=
  (∀ i ∈ Finset.Icc 0 (assemblyQ K), ∀ z ∈ Finset.Icc 1 K, IsPath (p.S (2 * i)) (Bp i z)) ∧
  (∀ i ∈ Finset.Icc 0 (assemblyQ K), ∀ z ∈ Finset.Icc 1 K, ∀ z' ∈ Finset.Icc 1 K, z ≠ z' →
    Disjoint (Bp i z).toFinset (Bp i z').toFinset) ∧
  (∀ z ∈ Finset.Icc 1 K, (∃ s ∈ p.A 0, StartsAt (Bp 0 z) s) ∧ EndsAt (Bp 0 z) (em 1 (μ 1 z))) ∧
  (∀ i ∈ Finset.Icc 1 (assemblyQ K - 1), ∀ z ∈ Finset.Icc 1 K,
    StartsAt (Bp i z) (ep i (μ i z)) ∧ EndsAt (Bp i z) (em (i + 1) (μ (i + 1) z))) ∧
  (∀ z ∈ Finset.Icc 1 K, StartsAt (Bp (assemblyQ K) z) (ep (assemblyQ K) (μ (assemblyQ K) z)) ∧
    ∃ t ∈ p.B (2 * assemblyQ K), EndsAt (Bp (assemblyQ K) z) t)

/-- Proof of `lem:s3-assembly` (lines 8758-8760), the properties of the rows `U_1, …, U_K`: "we obtain
disjoint rows `U_1, …, U_K` from `A(R_0)` to `B(R_q)`, with `U_z ∩ C_i = μ^i_z`. Each row traverses the
clusters in the order of the path, and its segment between two clusters lies in the part between them.
Consequently, a connection of `C_i` from `μ^i_x` to `μ^i_{x+1}` meets `U_x` only at its start, `U_{x+1}`
only at its end, and no other row."

Formalization: rows are paths of `D(𝓢,𝓟) = p.part 0 (2q)`; `U_z ∩ C_i = μ^i_z` as subgraphs; for vertices
`u` of `U_z` in `S_g` and `v` in `S_{g'}` with `g < g'`, `u` precedes `v` on `U_z` and `U_z[u,v]` lies in
`D_{g,g'}`; and for every active cluster whose clean column `T_i` meets its marks in this order, the
connection `T_i[u,v]` from the last vertex `u` of `μ^i_x` to the first vertex `v` of `μ^i_{x+1}` along
`T_i` meets the rows as stated. -/
def AssemblyRows (p : WLData V) (K : ℕ) (T : ℕ → List V) (μ : ℕ → ℕ → List V) (U : ℕ → List V) :
    Prop :=
  (∀ z ∈ Finset.Icc 1 K,
    IsPath (p.part 0 (2 * assemblyQ K)) (U z) ∧ IsXYPath (p.A 0) (p.B (2 * assemblyQ K)) (U z)) ∧
  (∀ z ∈ Finset.Icc 1 K, ∀ z' ∈ Finset.Icc 1 K, z ≠ z' → Disjoint (U z).toFinset (U z').toFinset) ∧
  (∀ i ∈ Finset.Icc 1 (assemblyQ K), ∀ z ∈ Finset.Icc 1 K,
    (listGraph (U z)).inter (p.S (2 * i - 1)) = listGraph (μ i z)) ∧
  (∀ z ∈ Finset.Icc 1 K, ∀ g g', g < g' → g' ≤ 2 * assemblyQ K →
    ∀ u ∈ U z, u ∈ (p.S g).verts → ∀ v ∈ U z, v ∈ (p.S g').verts →
      Precedes (U z) u v ∧ (listGraph (subpath (U z) u v)).IsSubgraph (p.part g g')) ∧
  (∀ i ∈ Finset.Icc 1 (assemblyQ K), MeetsInOrder (T i) (fun z => listGraph (μ i z)) K →
    ∀ x ∈ Finset.Icc 1 (K - 1), ∀ u v,
      IsLastAlong (T i) (μ i x).toFinset u → IsFirstAlong (T i) (μ i (x + 1)).toFinset v →
      (subpath (T i) u v).toFinset ∩ (U x).toFinset = {u} ∧
      (subpath (T i) u v).toFinset ∩ (U (x + 1)).toFinset = {v} ∧
      ∀ z ∈ Finset.Icc 1 K, z ≠ x → z ≠ x + 1 → Disjoint (subpath (T i) u v).toFinset (U z).toFinset)

/-- Proof of `lem:s3-assembly` (line 8747): "We choose `K(K-1)` of these clusters and denote their indices
by `i(y,x)`, in the order of the path, first by `y ∈ [K]` and then by `x ∈ [K-1]`." `sel y x = i(y,x)`:
active indices in `[q]`, strictly increasing in the lexicographic order of `(y, x)`. -/
def AssemblySelection (K : ℕ) (sel : ℕ → ℕ → ℕ) : Prop :=
  (∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), sel y x ∈ Finset.Icc 1 (assemblyQ K)) ∧
  ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), ∀ y' ∈ Finset.Icc 1 K,
    ∀ x' ∈ Finset.Icc 1 (K - 1), (y < y' ∨ (y = y' ∧ x < x')) → sel y x < sel y' x'

/-- Proof of `lem:s3-assembly` (lines 8740-8742, 8748): "In `C_{i(y,x)}`, we let `J_{y,x}` be the
connection from mark `x` to mark `x+1`", where a connection is "the segment of `T_i` from its last vertex
on the first of these marks to its first vertex on the second". `J y x = T_i[u, v]` with `i = i(y,x)`. -/
def AssemblyConnections (T : ℕ → List V) (μ : ℕ → ℕ → List V) (sel : ℕ → ℕ → ℕ)
    (J : ℕ → ℕ → List V) (K : ℕ) : Prop :=
  ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), ∃ u v,
    IsLastAlong (T (sel y x)) (μ (sel y x) x).toFinset u ∧
    IsFirstAlong (T (sel y x)) (μ (sel y x) (x + 1)).toFinset v ∧ J y x = subpath (T (sel y x)) u v

/-- Proof of `lem:s3-assembly` (line 8794): the row segment `U_x[en(J), st(J')]` between the connection
`J = J_{y,x-1}` and the connection `J' = J_{y,x}` (`U^y_x`). Empty if a connection is empty (not used). -/
def segBetween (U J J' : List V) : List V :=
  match J.getLast?, J'.head? with
  | some s, some t => subpath U s t
  | _, _ => []

/-- Proof of `lem:s3-assembly` (line 8798): the concatenation `J_1 · U^y_2 · J_2 ⋯ U^y_{n} · J_{n}` of the
first `n` connections and the row segments between them (see `assemblyColumn`); `[]` for `n = 0` (not
used). -/
def assemblyColumnAux (U J : ℕ → List V) : ℕ → List V
  | 0 => []
  | 1 => J 1
  | n + 2 => concat (concat (assemblyColumnAux U J (n + 1)) (segBetween (U (n + 2)) (J (n + 1))
      (J (n + 2)))) (J (n + 2))

/-- Proof of `lem:s3-assembly` (lines 8792-8800): "For each `y ∈ [K]`, we let
`U^y_x = U_x[en(J_{y,x-1}), st(J_{y,x})]` (`2 ≤ x ≤ K-1`), and we define the column
`Z_y = J_{y,1} · U^y_2 · J_{y,2} ⋯ U^y_{K-1} · J_{y,K-1}`, where `Z_y = J_{y,1}` if `K = 2`." With
`J x = J_{y,x}` and the rows `U`. -/
def assemblyColumn (U J : ℕ → List V) (K : ℕ) : List V := assemblyColumnAux U J (K - 1)

/-! ### The union of a cycle of well-linked sets -/

/-- After `def:wl-cycle` (line 3564): "We write `D(𝓢,𝓟)` for its union, that is, the union of its clusters
and of the paths of `𝓟_0, …, 𝓟_{ℓ-1}`", for a cycle of well-linked sets with clusters `S_0, …, S_{ℓ-1}`
(defined here for `thm:stage3`, "the union of this cycle"). -/
def stage3CycleUnion (p : WLData V) (ℓ : ℕ) : Digraph V :=
  (Digraph.biUnion (Finset.range ℓ) p.S).union (linkGraph ((Finset.range ℓ).biUnion p.P))

end Paper.Defs
