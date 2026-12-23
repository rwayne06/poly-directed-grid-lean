import Paper.Defs.Stage3
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Claims of Section 13, first part (`sec:stage3`, `sec:s3-grids`, `sec:s3-prep`, `sec:s3-assembly`;
main.tex lines 8062-8809)

Conventions: see the module docstring of `Paper.Defs.Stage3`. Index ranges `[n] = {1, …, n}` are
`Finset.Icc 1 n`. A path is a list (`IsPath`); "`X ∩ Q` is a path" is `IsPathDigraph` of the subgraph
intersection. The setting of `def:s3-temporal` (a path of well-linked sets with clusters `S_1, …, S_m`, the
chosen linkages `𝓛_i` and the references `𝓡 = references p L 1 m`) is `TemporalSetting`.
-/

namespace Paper.Statements

open Paper.Defs

/-! ### `thm:stage3` -/

/-- `thm:stage3` (lines 8072-8077), first claim: "Then `w₃` and `ℓ₃` are polynomials in `k` of degrees `20`
and `58`, respectively".

Reading: `w₃(k) = W(11k²)` and `ℓ₃(k) = C(11k²)+1` are defined "for every integer `k ≥ 2`"; "is a polynomial
of degree `d`" means that there is a polynomial with integer coefficients of degree `d` whose value at
every integer `k ≥ 2` is `w₃(k)` (resp. `ℓ₃(k)`) (`W` and `C` have integer coefficients; a polynomial is
determined by its values at infinitely many points, so it is the paper's polynomial). -/
def thm_stage3.degrees : Prop :=
  ∃ P₃ Q₃ : Polynomial ℤ, P₃.natDegree = 20 ∧ Q₃.natDegree = 58 ∧
    ∀ k : ℕ, 2 ≤ k → P₃.eval (k : ℤ) = (w₃ k : ℤ) ∧ Q₃.eval (k : ℤ) = (ℓ₃ k : ℤ)

/-- `thm:stage3` (line 8078), second claim: "and for every integer `k ≥ 2`, the numbers `w₃(k)` and `ℓ₃(k)`
are positive integers with `ℓ₃(k) ≥ 2`." The parameters are natural numbers (`Paper.Defs.w₃`; all
subtractions in their definitions are exact for `k ≥ 2`), so "integer" is automatic and the content is
positivity and `ℓ₃(k) ≥ 2`. -/
def thm_stage3.values : Prop :=
  ∀ k : ℕ, 2 ≤ k → 0 < w₃ k ∧ 0 < ℓ₃ k ∧ 2 ≤ ℓ₃ k

/-- `thm:stage3` (line 8079), main claim: "If `D` contains a cycle of well-linked sets of width at least
`w₃(k)` and length at least `ℓ₃(k)`, then the union of this cycle, and hence `D`, contains the cylindrical
grid `G_k` as a butterfly minor (see `def:wl-cycle`, `def:cyl-grid`, `def:butterfly`)." (For every integer
`k ≥ 2`, line 8073.)

Formalization: a cycle of well-linked sets of some width `w ≥ w₃(k)` and some length `ℓ ≥ ℓ₃(k)` in `D`
(`IsWLCycle`); its union `D(𝓢,𝓟)` is `stage3CycleUnion p ℓ` (clusters `S_0, …, S_{ℓ-1}` and the paths of
`𝓟_0, …, 𝓟_{ℓ-1}`); `G_k` is `cylGrid k`. Both conclusions are stated. -/
def thm_stage3 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ : ℕ),
    w₃ k ≤ w → ℓ₃ k ≤ ℓ → IsWLCycle D p w ℓ →
      IsButterflyMinor (cylGrid k) (stage3CycleUnion p ℓ) ∧ IsButterflyMinor (cylGrid k) D

/-! ### Meeting subgraphs in order (`sec:s3-grids`, lines 8098-8107) -/

/-- `sec:s3-grids`, line 8100: "By `obs:subpath`(i), the paths `X ∩ Q` and `X' ∩ Q` are subpaths of `Q`."
Formalization: for a path `Q` (of some digraph `D`) and a subgraph `X` such that `X ∩ Q` is a path, the
digraph `X ∩ Q` is the subgraph formed by a subpath `Q[u,v]` (with `u = v` or `u` preceding `v`). -/
def sec_s3_grids.meets_subpaths : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V) (X : Digraph V),
    IsPath D Q → IsPathDigraph (X.inter (listGraph Q)) →
    ∃ u v, (u = v ∨ Precedes Q u v) ∧ X.inter (listGraph Q) = listGraph (subpath Q u v)

/-- `sec:s3-grids`, line 8101: "Hence, they are ordered on `Q` by `obs:subpath`(ii), and `Q` meets one of
`X` and `X'` before the other." In the setting of line 8098: `Q` is a path, `X ∩ Q` and `X' ∩ Q` are
disjoint paths. -/
def sec_s3_grids.meets_dichotomy : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V) (X X' : Digraph V),
    IsPath D Q → IsPathDigraph (X.inter (listGraph Q)) → IsPathDigraph (X'.inter (listGraph Q)) →
    Disjoint (X.verts ∩ Q.toFinset) (X'.verts ∩ Q.toFinset) →
    MeetsBefore Q X X' ∨ MeetsBefore Q X' X

/-- `par:s3-between` (lines 8104-8107): "Let `Q` be a path that meets `X_1, …, X_r` in this order, and let
`1 ≤ c < d ≤ r`. Then the segment of `Q` from the last vertex `u` of `X_c ∩ Q` to the first vertex `v` of
`X_d ∩ Q` meets `X_c` only at `u`, meets `X_d` only at `v`, and meets no `X_e` with `e < c` or `e > d`.
Indeed, every other vertex that `Q` shares with these subgraphs lies before `u` or after `v` on `Q`."

Formalization: "the last vertex of `X_c ∩ Q`" is read along `Q` (`IsLastAlong`, see its docstring); the
segment is `Q[u,v] = subpath Q u v`, and the tacit fact that `u` precedes `v` (so that the segment is
defined) is part of the conclusion; "meets `X_c` only at `u`" is `V(Q[u,v]) ∩ V(X_c) = {u}`; `e` ranges
over `[r]`. Nothing is claimed for `c < e < d`. -/
def par_s3_between : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V) (X : ℕ → Digraph V) (r c d : ℕ) (u v : V),
    IsPath D Q → MeetsInOrder Q X r → 1 ≤ c → c < d → d ≤ r →
    IsLastAlong Q (X c).verts u → IsFirstAlong Q (X d).verts v →
    Precedes Q u v ∧ (subpath Q u v).toFinset ∩ (X c).verts = {u} ∧
    (subpath Q u v).toFinset ∩ (X d).verts = {v} ∧
    ∀ e, 1 ≤ e → e ≤ r → (e < c ∨ d < e) → Disjoint (subpath Q u v).toFinset (X e).verts

/-! ### Acyclic grids (`def:s3-grid` and the text after it) -/

/-- After `def:s3-grid`, line 8123: "In [ReedRST96], the union of the grid is also required to be acyclic,
which follows from conditions (W1)-(W3)."

Formalization of the mathematical part: if the rows `U 1, …, U K` and the columns `Z 1, …, Z K` form an
acyclic grid of size `K` in a digraph `F` (`IsAcyclicGrid`: `K ≥ 1`, rows and columns pairwise disjoint
paths of `F`, and (W1)-(W3)), then the union of the grid (`gridUnion K U Z`, the union of its rows and its
columns, line 8118) is acyclic (`IsAcyclic`, Section 3.1: it contains no cycle).

Readings: "the grid" is an acyclic grid of `def:s3-grid`, the definition that the sentence comments on;
"follows from conditions (W1)-(W3)" is read with the setting in which these conditions are stated (rows and
columns are pairwise disjoint paths, `K ≥ 1`), so the hypothesis is the whole definition, `IsAcyclicGrid`.
The arcs of the union are those of its rows and columns only (Section 3.1, "this union has no other arcs"),
so the claim says nothing about other arcs of `F`. The attribution to [ReedRST96] is a statement about the
literature and is not formalized; it was checked against the preprint of [ReedRST96], Section 4: a
`(p, q)`-grid is a `(p, q)`-web whose paths satisfy (i)-(iii) (before (4.5)), and condition (iii) of a web
is that the union of all its paths "has no directed circuits"; for digraphs without loops this is
acyclicity (line 8417, `sec_s3_prep.rrst_acyclic`). -/
def def_s3_grid.union_acyclic : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (K : ℕ) (U Z : ℕ → List V),
    IsAcyclicGrid F K U Z → IsAcyclic (gridUnion K U Z)

/-- After `def:s3-grid`, line 8127: "By `obs:subpath`(i), every path `U_x ∩ Z_y` is a subpath of both `U_x`
and `Z_y`, and its vertices have the same order on both." Formalization: for paths `U` and `Z` of a
digraph whose intersection is a path, the intersection is the digraph of a subpath of `U` and of a subpath
of `Z`, and two of its vertices compare in the same way on `U` and on `Z`. -/
def def_s3_grid.cell_subpath : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (U Z : List V), IsPath D U → IsPath D Z →
    IsPathDigraph ((listGraph U).inter (listGraph Z)) →
    (∃ u v, (u = v ∨ Precedes U u v) ∧ (listGraph U).inter (listGraph Z) = listGraph (subpath U u v)) ∧
    (∃ u v, (u = v ∨ Precedes Z u v) ∧ (listGraph U).inter (listGraph Z) = listGraph (subpath Z u v)) ∧
    ∀ a ∈ U, a ∈ Z → ∀ b ∈ U, b ∈ Z → (Precedes U a b ↔ Precedes Z a b)

/-- Line 8128: "Conditions (W1) and (W2) alone do not align the orders in which different columns meet the
rows (see `fig:s3-web`)." Formalization: there are rows and columns (pairwise disjoint paths of a digraph,
`K ≥ 1`) that satisfy (W1) and (W2) but not (W3). -/
def def_s3_grid.w1_w2_not_w3 : Prop :=
  ∃ (F : Digraph ℕ) (K : ℕ) (U Z : ℕ → List ℕ),
    1 ≤ K ∧ GridBase F K U Z ∧ GridW1 K U Z ∧ GridW2 K U Z ∧ ¬ GridW3 K U Z

/-- `fig:s3-web` (caption, lines 8169-8173): "Three rows (blue) and three columns (red) that satisfy only
(W1) and (W2) on the left, and that form an acyclic grid on the right. For simplicity, the intersections
are single vertices, whereas in general `U_x ∩ Z_y` is a path. Every row meets the columns in the order
`Z_1, Z_2, Z_3`. On the left, the columns meet the rows in different orders. The column `Z_2` on the left
crosses `U_1` and `U_2` a second time in the drawing, but these crossings are not common vertices."

Formalization of the drawn instances (vertices are natural numbers; the digraph is the union of the rows
and columns). Left: the dots `(0.6,2), (0.6,1), (0.6,0), (1.5,1), (1.5,2), (2.3,0), (3.2,0), (3.2,1),
(3.2,2)` are `0, 1, 2, 3, 4, 5, 6, 7, 8`; rows (left to right) `U_1 = [0,4,8]`, `U_2 = [1,3,7]`,
`U_3 = [2,5,6]`; columns `Z_1 = [0,1,2]` (downwards), `Z_2 = [3,4,5]` (up through `(1.5,1)`, `(1.5,2)`, then
down to `(2.3,0)`; its other crossings are not vertices), `Z_3 = [6,7,8]` (upwards). Claimed: rows and
columns are pairwise disjoint paths of their union, (W1) and (W2) hold, (W3) fails, `Z_1` meets
`U_1, U_2, U_3`, `Z_2` meets `U_2, U_1, U_3` and `Z_3` meets `U_3, U_2, U_1` in this order (as written below
the left panel), and all intersections are single vertices. Right: the grid with `U_x = [3x-3, 3x-2, 3x-1]`
and `Z_y = [y-1, y+2, y+5]` is an acyclic grid of size `3` in the union of its rows and columns, with
single-vertex intersections. -/
def fig_s3_web : Prop :=
  (let U : ℕ → List ℕ := fun x => [[], [0, 4, 8], [1, 3, 7], [2, 5, 6]].getD x []
   let Z : ℕ → List ℕ := fun y => [[], [0, 1, 2], [3, 4, 5], [6, 7, 8]].getD y []
   GridBase (gridUnion 3 U Z) 3 U Z ∧ GridW1 3 U Z ∧ GridW2 3 U Z ∧ ¬ GridW3 3 U Z ∧
   MeetsInOrder (Z 1) (fun x => listGraph (U x)) 3 ∧
   MeetsInOrder (Z 2) (fun x => listGraph ([U 2, U 1, U 3].getD (x - 1) [])) 3 ∧
   MeetsInOrder (Z 3) (fun x => listGraph (U (4 - x))) 3 ∧
   ∀ x ∈ Finset.Icc 1 3, ∀ y ∈ Finset.Icc 1 3,
     ((listGraph (U x)).inter (listGraph (Z y))).verts.card = 1) ∧
  (let U : ℕ → List ℕ := fun x => [[], [0, 1, 2], [3, 4, 5], [6, 7, 8]].getD x []
   let Z : ℕ → List ℕ := fun y => [[], [0, 3, 6], [1, 4, 7], [2, 5, 8]].getD y []
   IsAcyclicGrid (gridUnion 3 U Z) 3 U Z ∧
   ∀ x ∈ Finset.Icc 1 3, ∀ y ∈ Finset.Icc 1 3,
     ((listGraph (U x)).inter (listGraph (Z y))).verts.card = 1)

/-! ### Ordered routing (`def:s3-ordered` and the text after it) -/

/-- Line 8192: "Since the full identity matching has no forward shift, one-shift routing requires it to be
realized." The full identity matching is `{(a_c, b_c) | c ∈ [N]}`, the set of pairs of the two lists
(`a.zip b`). -/
def def_s3_ordered.identity_required : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (a b : List V),
    HasOneShiftRouting F a b → IsRealizedIn F (a.zip b).toFinset

/-- Lines 8193-8194: "Now consider an increasing partial matching that consists of identity pairs and one
pair `(a_c, b_d)` with `c < d`. Since this matching is increasing, each of its identity pairs `(a_e, b_e)`
satisfies `e < c` or `e > d`." The forward shift is `e₀ = (a_c, b_d)`; for an identity pair `e` the index
is `a.idxOf e.1`; in the setting of `def:s3-ordered` (disjoint ordered vertex sets of a digraph `F`). -/
def def_s3_ordered.identity_outside_shift : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (a b : List V) (M : Finset (V × V)) (e₀ : V × V),
    IsOrderedPair F a b → IsPartialMatching a b M → IsIncreasingMatching a b M → e₀ ∈ M →
    IsForwardShift a b e₀ → (∀ e ∈ M, e ≠ e₀ → IsIdentityPair a b e) →
    ∀ e ∈ M, e ≠ e₀ → a.idxOf e.1 < a.idxOf e₀.1 ∨ b.idxOf e₀.2 < a.idxOf e.1

/-- `fig:s3-oneshift` (caption, lines 8211-8213): "An increasing partial matching
`{(a_1,b_1), (a_2,b_5), (a_6,b_6)}` with one forward shift (red) and two identity pairs (blue). The arrows
show the prescribed pairs, and one-shift routing requires vertex-disjoint paths that realize them.
Identity pairs `(a_e, b_e)` with `2 < e < 5` cannot be added, since the matching would no longer be
increasing."

Formalization: for any twelve distinct vertices, with `A = [a_1, …, a_6]` and `B = [b_1, …, b_6]`: the set
is a partial matching, increasing, `(a_2,b_5)` is a forward shift, `(a_1,b_1)` and `(a_6,b_6)` are identity
pairs; adding `(a_3,b_3)` or `(a_4,b_4)` gives a matching that is not increasing; and in every digraph in
which `A` and `B` have one-shift routing, the matching is realized. -/
def fig_s3_oneshift : Prop :=
  ∀ (V : Type) [DecidableEq V] (a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ : V),
    [a₁, a₂, a₃, a₄, a₅, a₆, b₁, b₂, b₃, b₄, b₅, b₆].Nodup →
    let a := [a₁, a₂, a₃, a₄, a₅, a₆]
    let b := [b₁, b₂, b₃, b₄, b₅, b₆]
    let M : Finset (V × V) := {(a₁, b₁), (a₂, b₅), (a₆, b₆)}
    IsPartialMatching a b M ∧ IsIncreasingMatching a b M ∧ IsForwardShift a b (a₂, b₅) ∧
    IsIdentityPair a b (a₁, b₁) ∧ IsIdentityPair a b (a₆, b₆) ∧
    ¬ IsIncreasingMatching a b (insert (a₃, b₃) M) ∧ ¬ IsIncreasingMatching a b (insert (a₄, b₄) M) ∧
    ∀ F : Digraph V, HasOneShiftRouting F a b → IsRealizedIn F M

/-- `par:s3-reverse-orders` (lines 8217-8219): "Reversing the orders of both `A` and `B` preserves
increasing linkage through rank `p`. Indeed, a partial matching is increasing exactly when any two of its
pairs compare in the same way in both entries, and reversing both orders preserves this condition."
Reversing an order is reversing the list. -/
def par_s3_reverse_orders : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (a b : List V) (p : ℕ),
    HasIncrLinkageThrough F a b p → HasIncrLinkageThrough F a.reverse b.reverse p

/-- `par:s3-reverse-orders` (line 8219), first half of the justification: "a partial matching is increasing
exactly when any two of its pairs compare in the same way in both entries".

Formalization: in the setting of `def:s3-ordered` (disjoint ordered vertex sets `A = (a_1, …, a_N)` and
`B = (b_1, …, b_{N'})` of a digraph `F`, `IsOrderedPair`), a partial matching `M` from `A` to `B` is
increasing (`IsIncreasingMatching`) if and only if any two pairs `e, e' ∈ M` "compare in the same way in
both entries": `e.1` comes before `e'.1` in `A` exactly when `e.2` comes before `e'.2` in `B` (positions
are `List.idxOf`, as in `IsIncreasingMatching`). -/
def par_s3_reverse_orders.step_char : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (a b : List V) (M : Finset (V × V)),
    IsOrderedPair F a b → IsPartialMatching a b M →
    (IsIncreasingMatching a b M ↔
      ∀ e ∈ M, ∀ e' ∈ M, (a.idxOf e.1 < a.idxOf e'.1 ↔ b.idxOf e.2 < b.idxOf e'.2))

/-- `par:s3-reverse-orders` (line 8219), second half of the justification: "and reversing both orders
preserves this condition."

Formalization: in the same setting, if any two pairs of the partial matching `M` compare in the same way
in both entries with respect to the orders `a` and `b`, then they do so with respect to the reversed
orders `a.reverse` and `b.reverse` (reversing an order is reversing the list, as in
`par_s3_reverse_orders`). -/
def par_s3_reverse_orders.step_reverse : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (a b : List V) (M : Finset (V × V)),
    IsOrderedPair F a b → IsPartialMatching a b M →
    (∀ e ∈ M, ∀ e' ∈ M, (a.idxOf e.1 < a.idxOf e'.1 ↔ b.idxOf e.2 < b.idxOf e'.2)) →
    ∀ e ∈ M, ∀ e' ∈ M,
      (a.reverse.idxOf e.1 < a.reverse.idxOf e'.1 ↔ b.reverse.idxOf e.2 < b.reverse.idxOf e'.2)

/-- `lem:erdos-szekeres` (lines 8224-8227), the paper's form of [ErdosSzekeres35, p. 468, (8)]: "Let
`r, r' ≥ 1` be integers. Every sequence of more than `(r-1)(r'-1)` distinct real numbers has an increasing
subsequence of length `r` or a decreasing subsequence of length `r'`." With the definitions of line 8222
(`HasIncrSubseq`, `HasDecrSubseq`: strict monotonicity). "Distinct" is injectivity; for `r, r' ≥ 1` the
subtractions are exact. To be proved from `Paper.Cited.ErdosSzekeres35_eq_8` (or directly). -/
def lem_erdos_szekeres : Prop :=
  ∀ r r' : ℕ, 1 ≤ r → 1 ≤ r' → ∀ (n : ℕ) (x : Fin n → ℝ), Function.Injective x →
    (r - 1) * (r' - 1) < n → HasIncrSubseq x r ∨ HasDecrSubseq x r'

/-! ### References, hops, temporal walks and lifts (`def:s3-temporal`) -/

/-- `def:s3-temporal`(i), line 8238 (tacit): "In each cluster `S_i`, we choose an `A(S_i)`-`B(S_i)`-linkage
`𝓛_i` of order `w`." Such linkages exist, since `A(S_i)` is well-linked to `B(S_i)` in `S_i` and both have
size `w` (`def:wl-path`, `def:linked`). -/
def def_s3_temporal.refs_exist : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ),
    1 ≤ m → IsWLPath D p w 1 m → ∃ L : ℕ → Finset (List V), IsRefChoice p w 1 m L

/-- `def:s3-temporal`(i), line 8239: "We concatenate these linkages with the joining linkages and obtain an
`A(S_1)`-`B(S_m)`-linkage `𝓡` of order `w`, by `lem:s3-parts`(iii)." The linkage is a linkage of the union
`D(𝓢,𝓟) = D_{1,m}` (as `lem:s3-parts`(iii) provides). -/
def def_s3_temporal.refs_linkage : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V)),
    TemporalSetting D p w m L →
    IsXYLinkage (p.part 1 m) (p.A 1) (p.B m) (references p L 1 m) ∧ (references p L 1 m).card = w

/-- `def:s3-temporal`(i), line 8240: "the segment of a reference `R` in `S_i` is `R_i = R ∩ S_i ∈ 𝓛_i`."
Formalization: the segment `refSegment R (p.S i)` (the vertices of `R` in `S_i`, in order) is a path of
`𝓛_i`, its digraph is the subgraph intersection `R ∩ S_i`, and (tacitly, from "uses each path of these
linkages exactly once" in `lem:s3-parts`(iii)) the segments of the references in `S_i` are exactly the paths
of `𝓛_i`. -/
def def_s3_temporal.segment : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V)),
    TemporalSetting D p w m L → ∀ i ∈ Finset.Icc 1 m,
      (∀ R ∈ references p L 1 m, refSegment R (p.S i) ∈ L i ∧
        listGraph (refSegment R (p.S i)) = (listGraph R).inter (p.S i)) ∧
      (references p L 1 m).image (fun R => refSegment R (p.S i)) = L i

/-- `def:s3-temporal`(iv), line 8248 (tacit well-definedness): "the path of `𝓟_g` on `X_{g+1}`" exists and
is unique: every reference contains (all vertices of) exactly one path of each joining linkage `𝓟_g`
(`1 ≤ g < m`), namely `refPathOn (p.P g) R` (by `lem:s3-parts`(iii), "uses each path of these linkages
exactly once"). -/
def def_s3_temporal.joins : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V)),
    TemporalSetting D p w m L → ∀ R ∈ references p L 1 m, ∀ g, 1 ≤ g → g < m →
      refPathOn (p.P g) R ∈ p.P g ∧ (∀ v ∈ refPathOn (p.P g) R, v ∈ R) ∧
      ∀ M ∈ p.P g, (∀ v ∈ M, v ∈ R) → M = refPathOn (p.P g) R

/-- `def:s3-temporal`(iv), line 8245 (tacit), and proof of `lem:s3-column`, line 8433: "Every move of this
walk is an arc of an auxiliary digraph, so there is a hop for it by `def:s3-temporal`(ii), and hence this
walk has a lift". Every temporal walk through `S_i, …, S_j` (`1 ≤ i ≤ j ≤ m`) has a choice of hops. -/
def def_s3_temporal.lift_exists : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V)),
    TemporalSetting D p w m L → ∀ (i j : ℕ) (X : ℕ → List V), 1 ≤ i → i ≤ j → j ≤ m →
      IsTemporalWalk p (references p L 1 m) i j X →
      ∃ J : ℕ → List V, IsHopChoice p (references p L 1 m) i j X J

/-- Line 8253 with `fig:s3-hops` (caption, lines 8295-8304): "We allow a temporal walk at most one move in
each cluster, because several arcs of one auxiliary digraph need not lift together to a path inside one
cluster, as `fig:s3-hops` shows." Caption: "(a) A cluster `S_i` with three references `R^1`, `R^2`, and
`R^3` (gray) and four hops (orange). The references cross `S_i` from left to right, and each hop meets the
references only in its ends. Only the references and the four hops are drawn, and `S_i` has no other hops.
(b) The auxiliary digraph `Γ_i`, which has an arc `RR'` (orange) exactly when `S_i` has a hop from `R` to
`R'`. The two hops on the right make `Γ_i` strongly connected, as every auxiliary digraph must be by
`lem:s3-lift`(i). Although `R^1R^2` and `R^2R^3` are arcs of `Γ_i`, the corresponding hops do not combine
with `R^2` into a path. Indeed, along `R^2`, the end `u` of the hop from `R^1` comes after the start `v` of
the hop to `R^3`, so such a path would have to follow `R^2` backward from `u` to `v` (dashed purple). A
temporal walk may still move from `R^1` to `R^2` in `S_i` and from `R^2` to `R^3` in a later cluster, as in
`fig:s3-temporal`."

Formalization (existence of the drawn situation; the drawing is only a part of the cluster, which has
further non-hop parts): there are a path of well-linked sets with references (`TemporalSetting`, vertices
in `ℕ`) and a cluster `S_i` such that there are exactly three references `R^1, R^2, R^3`, `Γ_i` has exactly
the four arcs drawn (`R^1R^2`, `R^2R^3`, `R^2R^1`, `R^3R^2`; positions of the hops in the TikZ code), each
arc has a single hop ("no other hops"), `Γ_i` is strongly connected, and for the hops `J` from `R^1` to
`R^2` and `J'` from `R^2` to `R^3`: the start `v` of `J'` precedes the end `u` of `J` on `R^2` (the reason
given in the caption), and these hops "do not combine with `R^2` into a path" (the claim of line 8253 and of
the caption): there is no path from `st(J)` to `en(J')` in the union of `J`, `R^2` and `J'` (a path inside the
cluster that uses only these arcs would be such a path; the whole reference `R^2` is allowed, which makes the
claim stronger). The penultimate sentence of the caption is a remark on `def:s3-temporal`(iii) and is not a
separate claim; the last one is about the literature. -/
def fig_s3_hops : Prop :=
  ∃ (D : Digraph ℕ) (p : WLData ℕ) (w m : ℕ) (L : ℕ → Finset (List ℕ)) (i : ℕ) (R₁ R₂ R₃ : List ℕ),
    TemporalSetting D p w m L ∧ i ∈ Finset.Icc 1 m ∧ references p L 1 m = {R₁, R₂, R₃} ∧
    R₁ ≠ R₂ ∧ R₂ ≠ R₃ ∧ R₁ ≠ R₃ ∧
    (auxDigraph (p.S i) (references p L 1 m)).arcs = {(R₁, R₂), (R₂, R₃), (R₂, R₁), (R₃, R₂)} ∧
    (∀ R R' J J', IsHop (p.S i) (references p L 1 m) R R' J →
      IsHop (p.S i) (references p L 1 m) R R' J' → J = J') ∧
    IsStronglyConnected (auxDigraph (p.S i) (references p L 1 m)) ∧
    ∀ J J', IsHop (p.S i) (references p L 1 m) R₁ R₂ J → IsHop (p.S i) (references p L 1 m) R₂ R₃ J' →
      (∃ u v, EndsAt J u ∧ StartsAt J' v ∧ Precedes R₂ v u) ∧
      ¬ ∃ (Q : List ℕ) (x y : ℕ), StartsAt J x ∧ EndsAt J' y ∧
        IsPath (((listGraph J).union (listGraph R₂)).union (listGraph J')) Q ∧ StartsAt Q x ∧ EndsAt Q y

/-- `fig:s3-temporal` (caption, lines 8327-8330): "The lift (red) of the temporal walk `(R, R', R', R'')`
through `S_1, S_2, S_3`, with the references in gray. The lift follows `R` into `S_1`, hops to `R'`, follows
`R'` through `S_2`, and hops to `R''` in `S_3`. Thus, it meets `R'` in the subpath `R'[u,v]` from the end `u`
of its first hop to the start `v` of its second hop. Its union with the references is acyclic, as
`lem:s3-lift`(iii) guarantees for every lift."

Formalization: for every path of well-linked sets with three clusters `S_1, S_2, S_3`, every temporal walk
`(X_1, X_2, X_3, X_4) = (R, R', R', R'')` that moves in `S_1`, waits in `S_2` and moves in `S_3`, and every
lift `T` of it (hops `J_1`, `J_3`): `T ∩ R' = R'[u, v]` as subgraphs, with `u = en(J_1)`, `v = st(J_3)`, and
the union of the references and `T` is acyclic. (The second sentence of the caption describes
`def:s3-temporal`(iv).) -/
def fig_s3_temporal : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w : ℕ) (L : ℕ → Finset (List V))
    (X J : ℕ → List V),
    LiftSetting D p w 3 L 1 3 X J → X 2 ≠ X 1 → X 3 = X 2 → X 4 ≠ X 3 →
    ∃ u v, EndsAt (J 1) u ∧ StartsAt (J 3) v ∧
      (listGraph (liftOf p X J 1 3)).inter (listGraph (X 2)) = listGraph (subpath (X 2) u v) ∧
      IsAcyclic (liftUnion p L 3 X J 1 3)

/-! ### `lem:s3-lift` -/

/-- `lem:s3-lift`(i) (`item:s3-lift-strong`, line 8341): "In the setting of `def:s3-temporal`, ... Every
auxiliary digraph `Γ_i` is strongly connected." -/
def lem_s3_lift.item_s3_lift_strong : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V)),
    TemporalSetting D p w m L → ∀ i ∈ Finset.Icc 1 m,
      IsStronglyConnected (auxDigraph (p.S i) (references p L 1 m))

/-- `lem:s3-lift`(ii) (`item:s3-lift-path`, line 8342): "Every lift `T` of a temporal walk
`(X_i, …, X_{j+1})` is a path from `st((X_i)_i) ∈ A(S_i)` to `en((X_{j+1})_j) ∈ B(S_j)` in the part from
`S_i` to `S_j`, and `T` meets every reference that the walk visits."

Formalization: `1 ≤ i ≤ j ≤ m` (`def:s3-temporal`(iii)); `(X_i)_i` is the segment `refSegment (X i) (p.S i)`;
the part from `S_i` to `S_j` is `p.part i j` (`def:part`); "meets" is having a common vertex. -/
def lem_s3_lift.item_s3_lift_path : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V)),
    TemporalSetting D p w m L → ∀ (i j : ℕ) (X : ℕ → List V) (T : List V), 1 ≤ i → i ≤ j → j ≤ m →
      IsTemporalWalk p (references p L 1 m) i j X → IsLift p (references p L 1 m) i j X T →
      IsPath (p.part i j) T ∧
      (∃ x ∈ p.A i, StartsAt (refSegment (X i) (p.S i)) x ∧ StartsAt T x) ∧
      (∃ y ∈ p.B j, EndsAt (refSegment (X (j + 1)) (p.S j)) y ∧ EndsAt T y) ∧
      ∀ R, VisitsRef i j X R → ∃ v ∈ T, v ∈ R

/-- `lem:s3-lift`(iii) (`item:s3-lift-acyclic`, line 8343): "For every lift `T` of a temporal walk, the union
of the references and of `T` is acyclic." The union is `D(𝓡 ∪ {T})`, `(linkGraph 𝓡).union (listGraph T)`. -/
def lem_s3_lift.item_s3_lift_acyclic : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V)),
    TemporalSetting D p w m L → ∀ (i j : ℕ) (X : ℕ → List V) (T : List V), 1 ≤ i → i ≤ j → j ≤ m →
      IsTemporalWalk p (references p L 1 m) i j X → IsLift p (references p L 1 m) i j X T →
      IsAcyclic ((linkGraph (references p L 1 m)).union (listGraph T))

/-- Proof of `lem:s3-lift`(i), line 8349: "Note that `Γ_i` has `|𝓡| = w ≥ 1` vertices." -/
def lem_s3_lift.strong_step_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V)),
    TemporalSetting D p w m L → ∀ i ∈ Finset.Icc 1 m,
      (auxDigraph (p.S i) (references p L 1 m)).verts.card = w ∧ 1 ≤ w

/-- Proof of `lem:s3-lift`(i), lines 8350-8351: "Let `R` and `R'` be distinct references. Since `A(S_i)` is
well-linked to `B(S_i)` in `S_i`, there is a path in `S_i` from `st(R_i)` to `en(R'_i)`." -/
def lem_s3_lift.strong_step_2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V)),
    TemporalSetting D p w m L → ∀ i ∈ Finset.Icc 1 m, ∀ R ∈ references p L 1 m,
      ∀ R' ∈ references p L 1 m, R ≠ R' →
        ∃ x y Q, StartsAt (refSegment R (p.S i)) x ∧ EndsAt (refSegment R' (p.S i)) y ∧
          IsPath (p.S i) Q ∧ StartsAt Q x ∧ EndsAt Q y

/-- Proof of `lem:s3-lift`(i), lines 8352-8354: "We record the successive references that this path meets
and suppress consecutive repetitions. The subpath between two consecutive meetings with distinct
references is a hop, so we obtain an `R`-`R'`-walk in `Γ_i`. Hence, `Γ_i` is strongly connected."
Formalization of the step: every path of `S_i` that starts on a reference `R` and ends on a reference `R'`
gives a walk in `Γ_i` from `R` to `R'`. (The final "Hence" combines this step with `strong_step_1`,
`strong_step_2` and `obs:walk-path`.) -/
def lem_s3_lift.strong_step_3 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V)),
    TemporalSetting D p w m L → ∀ i ∈ Finset.Icc 1 m, ∀ R ∈ references p L 1 m,
      ∀ R' ∈ references p L 1 m, ∀ (Q : List V) (x y : V), IsPath (p.S i) Q → StartsAt Q x →
        EndsAt Q y → x ∈ R → y ∈ R' →
        ∃ W, IsWalk (auxDigraph (p.S i) (references p L 1 m)) W ∧ StartsAt W R ∧ EndsAt W R'

/-- Proof of `lem:s3-lift`(ii), line 8358: "Each `T_g` is a path in `S_g` from `st((X_g)_g)` to
`en((X_{g+1})_g)`, since a hop joins two disjoint references and has no inner vertex on either of them."
`T_g` is `liftPiece p X J g`. -/
def lem_s3_lift.path_step_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V))
    (i j : ℕ) (X J : ℕ → List V),
    LiftSetting D p w m L i j X J → ∀ g ∈ Finset.Icc i j,
      IsPath (p.S g) (liftPiece p X J g) ∧
      (∃ x, StartsAt (refSegment (X g) (p.S g)) x ∧ StartsAt (liftPiece p X J g) x) ∧
      (∃ y, EndsAt (refSegment (X (g + 1)) (p.S g)) y ∧ EndsAt (liftPiece p X J g) y)

/-- Proof of `lem:s3-lift`(ii), line 8359: "For `i ≤ g < j`, the path `M_g` of `𝓟_g` on `X_{g+1}` runs from
`en((X_{g+1})_g) = en(T_g)` to `st((X_{g+1})_{g+1}) = st(T_{g+1})`." (`M_g = refPathOn (p.P g) (X (g+1))`;
the equalities with `en(T_g)` and `st(T_{g+1})` are `path_step_1`.) -/
def lem_s3_lift.path_step_2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V))
    (i j : ℕ) (X J : ℕ → List V),
    LiftSetting D p w m L i j X J → ∀ g, i ≤ g → g < j →
      refPathOn (p.P g) (X (g + 1)) ∈ p.P g ∧
      (∃ y, EndsAt (refSegment (X (g + 1)) (p.S g)) y ∧ StartsAt (refPathOn (p.P g) (X (g + 1))) y) ∧
      (∃ x, StartsAt (refSegment (X (g + 1)) (p.S (g + 1))) x ∧
        EndsAt (refPathOn (p.P g) (X (g + 1))) x)

/-- Proof of `lem:s3-lift`(ii), lines 8360-8361: "Hence, we may apply `lem:s3-parts`(iii) to the intervals
`[g,g]` with `g ∈ [i,j]`, with the linkages `{T_g}` of order `1` in `D_{g,g} = S_g` and the sublinkages
`{M_g} ⊆ 𝓟_g`. The resulting concatenation `T` is a path from `st((X_i)_i)` to `en((X_{j+1})_j)` in the
part from `S_i` to `S_j`." -/
def lem_s3_lift.path_step_3 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V))
    (i j : ℕ) (X J : ℕ → List V),
    LiftSetting D p w m L i j X J →
      IsPath (p.part i j) (liftOf p X J i j) ∧
      (∃ x, StartsAt (refSegment (X i) (p.S i)) x ∧ StartsAt (liftOf p X J i j) x) ∧
      (∃ y, EndsAt (refSegment (X (j + 1)) (p.S j)) y ∧ EndsAt (liftOf p X J i j) y)

/-- Proof of `lem:s3-lift`(ii), line 8362: "Moreover, `T` meets every reference that the walk visits, since
`T_g` starts on `X_g` for every `g ∈ [i,j]`, and `T_j` ends on `X_{j+1}`." -/
def lem_s3_lift.path_step_4 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V))
    (i j : ℕ) (X J : ℕ → List V),
    LiftSetting D p w m L i j X J → ∀ g ∈ Finset.Icc i (j + 1), ∃ v ∈ liftOf p X J i j, v ∈ X g

/-- Proof of `lem:s3-lift`(iii), line 8366: "Since `T` is a concatenation of these hops and of subpaths of
references, `F` is the union of the references and of these hops." `F = liftUnion …`; the hops of the
moves are `J g` for the `g ∈ [i,j]` with `X_{g+1} ≠ X_g`. -/
def lem_s3_lift.acyclic_step_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V))
    (i j : ℕ) (X J : ℕ → List V),
    LiftSetting D p w m L i j X J →
      liftUnion p L m X J i j = (linkGraph (references p L 1 m)).union
        (Digraph.biUnion ((Finset.Icc i j).filter (fun g => X (g + 1) ≠ X g)) (fun g => listGraph (J g)))

/-- Proof of `lem:s3-lift`(iii), lines 8367-8368: "Since `F` lies in `D(𝓢,𝓟)`, every vertex `v` of `F` lies in
a cluster or is an inner vertex of a joining path. We let `κ(v) = 2g` if `v ∈ V(S_g)`, and `κ(v) = 2g+1` if
`v` is an inner vertex of a path of `𝓟_g`." Formalization: the first sentence, and the well-definedness of
`κ` (`kappa p m`): it takes the value `2g` on `V(S_g)` and `2g+1` on the inner vertices of the paths of
`𝓟_g`. -/
def lem_s3_lift.acyclic_step_2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V))
    (i j : ℕ) (X J : ℕ → List V),
    LiftSetting D p w m L i j X J → ∀ v ∈ (liftUnion p L m X J i j).verts,
      ((∃ g ∈ Finset.Icc 1 m, v ∈ (p.S g).verts) ∨
        (∃ g, 1 ≤ g ∧ g < m ∧ ∃ M ∈ p.P g, v ∈ innerVerts M)) ∧
      (∀ g ∈ Finset.Icc 1 m, v ∈ (p.S g).verts → kappa p m v = 2 * g) ∧
      (∀ g, 1 ≤ g → g < m → ∀ M ∈ p.P g, v ∈ innerVerts M → kappa p m v = 2 * g + 1)

/-- Proof of `lem:s3-lift`(iii), lines 8369-8370: "Every reference traverses its segments and the joining
paths between them in the order of the clusters, and every hop lies in one cluster. Hence, `κ` is
non-decreasing along every arc of `F`, and it is constant on every cycle of `F`." -/
def lem_s3_lift.acyclic_step_3 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V))
    (i j : ℕ) (X J : ℕ → List V),
    LiftSetting D p w m L i j X J →
      (∀ e ∈ (liftUnion p L m X J i j).arcs, kappa p m e.1 ≤ kappa p m e.2) ∧
      ∀ C, IsCycle (liftUnion p L m X J i j) C → ∀ u ∈ C, ∀ v ∈ C, kappa p m u = kappa p m v

/-- Proof of `lem:s3-lift`(iii), line 8372: "If `κ` is odd on `C`, then `C` lies in the union of the joining
paths of one linkage `𝓟_g`, which are disjoint paths, a contradiction." Formalization: no cycle of `F` has
the constant odd value `2g+1` of `κ` on all its vertices. -/
def lem_s3_lift.acyclic_step_4 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V))
    (i j : ℕ) (X J : ℕ → List V),
    LiftSetting D p w m L i j X J → ∀ (C : List V) (g : ℕ), IsCycle (liftUnion p L m X J i j) C →
      ¬ ∀ v ∈ C, kappa p m v = 2 * g + 1

/-- Proof of `lem:s3-lift`(iii), lines 8373-8374: "Hence, `κ` is even on `C`, and all vertices of `C` lie in
one cluster `S_g`. Every arc of a joining path has an end outside `S_g`, so every arc of a reference with
both ends in `S_g` is an arc of its segment in `S_g`." -/
def lem_s3_lift.acyclic_step_5 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V))
    (i j : ℕ) (X J : ℕ → List V),
    LiftSetting D p w m L i j X J →
      (∀ C, IsCycle (liftUnion p L m X J i j) C → ∃ g ∈ Finset.Icc 1 m, ∀ v ∈ C, v ∈ (p.S g).verts) ∧
      ∀ R ∈ references p L 1 m, ∀ g ∈ Finset.Icc 1 m, ∀ e ∈ (listGraph R).arcs,
        e.1 ∈ (p.S g).verts → e.2 ∈ (p.S g).verts → e ∈ (listGraph (refSegment R (p.S g))).arcs

/-- Proof of `lem:s3-lift`(iii), lines 8375-8376: "Moreover, every hop other than `J_g` lies in another
cluster. Thus, `C` lies in the union of the segments in `S_g` and, if the walk moves in `S_g`, of the hop
`J_g`." For a cycle `C` of `F` with all vertices in `S_g`: every arc of `C` is an arc of the segment in
`S_g` of some reference, or the walk moves in `S_g` and the arc is an arc of `J_g`. -/
def lem_s3_lift.acyclic_step_6 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V))
    (i j : ℕ) (X J : ℕ → List V),
    LiftSetting D p w m L i j X J → ∀ (C : List V) (g : ℕ), IsCycle (liftUnion p L m X J i j) C →
      g ∈ Finset.Icc 1 m → (∀ v ∈ C, v ∈ (p.S g).verts) →
      ∀ e ∈ (cycleGraph C).arcs,
        (∃ R ∈ references p L 1 m, e ∈ (listGraph (refSegment R (p.S g))).arcs) ∨
        (g ∈ Finset.Icc i j ∧ X (g + 1) ≠ X g ∧ e ∈ (listGraph (J g)).arcs)

/-- Proof of `lem:s3-lift`(iii), lines 8377-8379: "Since the segments are disjoint paths, the walk moves in
`S_g`, and `C` uses an arc of `J_g`. The inner vertices of `J_g` lie on no reference, so their only arcs in
`F` are arcs of `J_g`. Hence, `C` traverses all of `J_g`, from its start on `X_g` to its end on `X_{g+1}`."
Formalization: for a cycle `C` of `F` in `S_g`, the walk moves in `S_g` and every arc of `J_g` is an arc of
`C`. -/
def lem_s3_lift.acyclic_step_7 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V))
    (i j : ℕ) (X J : ℕ → List V),
    LiftSetting D p w m L i j X J → ∀ (C : List V) (g : ℕ), IsCycle (liftUnion p L m X J i j) C →
      g ∈ Finset.Icc 1 m → (∀ v ∈ C, v ∈ (p.S g).verts) →
      g ∈ Finset.Icc i j ∧ X (g + 1) ≠ X g ∧ (listGraph (J g)).arcs ⊆ (cycleGraph C).arcs

/-- Proof of `lem:s3-lift`(iii), lines 8380-8382: "From there, `C` can only follow the segment of `X_{g+1}`
in `S_g`, since `J_g` starts on `X_g ≠ X_{g+1}`. In particular, `C` never returns to the start of `J_g`, a
contradiction. Therefore, the union `F` of the references and of `T` is acyclic." Formalization of the
step: no cycle of `F` in `S_g` contains all arcs of the hop `J_g` of a move in `S_g`. -/
def lem_s3_lift.acyclic_step_8 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V))
    (i j : ℕ) (X J : ℕ → List V),
    LiftSetting D p w m L i j X J → ∀ (C : List V) (g : ℕ), IsCycle (liftUnion p L m X J i j) C →
      g ∈ Finset.Icc 1 m → (∀ v ∈ C, v ∈ (p.S g).verts) → g ∈ Finset.Icc i j → X (g + 1) ≠ X g →
      ¬ (listGraph (J g)).arcs ⊆ (cycleGraph C).arcs

/-! ### `lem:s3-walks` -/

/-- `lem:s3-walks` (lines 8389-8392): "In the setting of `def:s3-temporal`, let `1 ≤ i ≤ j ≤ m` with
`j - i + 1 ≥ w - 1`. Then for all references `R, R'` there is a temporal walk `(X_i, …, X_{j+1})` through
`S_i, …, S_j` with `X_i = R` and `X_{j+1} = R'`." The inequality is taken in `ℤ` (no truncation). -/
def lem_s3_walks : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V)),
    TemporalSetting D p w m L → ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ m →
      (w : ℤ) - 1 ≤ (j : ℤ) - i + 1 →
      ∀ R ∈ references p L 1 m, ∀ R' ∈ references p L 1 m,
        ∃ X, IsTemporalWalk p (references p L 1 m) i j X ∧ X i = R ∧ X (j + 1) = R'

/-- Proof of `lem:s3-walks`, lines 8397-8398: "By extending the walks that define `𝓠_{g-1}` by a wait in
`S_g`, we obtain `𝓠_{g-1} ⊆ 𝓠_g` for every `g ∈ [i,j]`. For `g = i`, the walk that we extend, here and below,
is the one-term sequence `(R)`, whose extensions are `(R,R)` and `(R,U')` with `RU' ∈ E(Γ_i)`."
With `walkReach p 𝓡 i R n = 𝓠_{i+n-1}`: for `g = i + n ≤ m`, `𝓠_{g-1} ⊆ 𝓠_g`. -/
def lem_s3_walks.step_monotone : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V)),
    TemporalSetting D p w m L → ∀ (i n : ℕ) (R : List V), 1 ≤ i → i + n ≤ m →
      R ∈ references p L 1 m →
      walkReach p (references p L 1 m) i R n ⊆ walkReach p (references p L 1 m) i R (n + 1)

/-- Proof of `lem:s3-walks`, lines 8399-8401: "If `𝓠_{g-1} ≠ 𝓡`, then `Γ_g` has an arc `UU'` with
`U ∈ 𝓠_{g-1}` and `U' ∉ 𝓠_{g-1}`, since `Γ_g` is strongly connected by `lem:s3-lift`(i). Extending a walk that
ends at `U` by the move along `UU'` in `S_g`, we obtain `U' ∈ 𝓠_g`, and so `|𝓠_g| > |𝓠_{g-1}|`. Thus, the
sets `𝓠_g` grow strictly until they equal `𝓡`." (With `g = i + n ≤ m`.) -/
def lem_s3_walks.step_grow : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V)),
    TemporalSetting D p w m L → ∀ (i n : ℕ) (R : List V), 1 ≤ i → i + n ≤ m →
      R ∈ references p L 1 m → walkReach p (references p L 1 m) i R n ≠ references p L 1 m →
      (walkReach p (references p L 1 m) i R n).card <
        (walkReach p (references p L 1 m) i R (n + 1)).card

/-- Proof of `lem:s3-walks`, lines 8402-8403: "Since `|𝓠_{i-1}| = 1`, `|𝓡| = w`, and `j - i + 1 ≥ w - 1`, we
obtain `𝓠_j = 𝓡`." (`𝓠_j = walkReach p 𝓡 i R (j - i + 1)`.) The final sentence ("In particular, `R' ∈ 𝓠_j`,
that is, there is a temporal walk ...") is the definition of `𝓠_j`. -/
def lem_s3_walks.step_count : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w m : ℕ) (L : ℕ → Finset (List V)),
    TemporalSetting D p w m L → ∀ (i j : ℕ) (R : List V), 1 ≤ i → i ≤ j → j ≤ m →
      (w : ℤ) - 1 ≤ (j : ℤ) - i + 1 → R ∈ references p L 1 m →
      walkReach p (references p L 1 m) i R (j - i + 1) = references p L 1 m

/-! ### `prop:rrst-column` and its transfer from [ReedRST96] -/

/-- `prop:rrst-column` (lines 8411-8415), the paper's form of [ReedRST96, (4.6)]: "Let `r ≥ 1` be an
integer, and let `p = r(r+1)/2`. Let `F` be an acyclic digraph, and let `U_1, …, U_p` be disjoint paths in
`F`. If some path in `F` meets all of `U_1, …, U_p`, then there is a path `Z` in `F` such that `Z ∩ U_c` is a
path for at least `r` indices `c ∈ [p]`."

Formalization: `r(r+1)/2` is exact in `ℕ`; "disjoint" is vertex-disjointness of `U_c`, `U_{c'}` for
`c ≠ c'`; "meets" is having a common vertex; "for at least `r` indices" is a set `I ⊆ [p]` with `|I| ≥ r`;
`Z ∩ U_c` is the subgraph intersection. To be proved from `Paper.Cited.ReedRST96_4_6` with the transfer
claims `sec_s3_prep.rrst_acyclic` and `sec_s3_prep.rrst_paths` (or directly). -/
def prop_rrst_column : Prop :=
  ∀ (V : Type) [DecidableEq V] (r : ℕ), 1 ≤ r → ∀ (F : Digraph V) (U : ℕ → List V), IsAcyclic F →
    (∀ c ∈ Finset.Icc 1 (r * (r + 1) / 2), IsPath F (U c)) →
    (∀ c ∈ Finset.Icc 1 (r * (r + 1) / 2), ∀ c' ∈ Finset.Icc 1 (r * (r + 1) / 2), c ≠ c' →
      Disjoint (U c).toFinset (U c').toFinset) →
    (∃ Q, IsPath F Q ∧ ∀ c ∈ Finset.Icc 1 (r * (r + 1) / 2), ∃ v ∈ Q, v ∈ U c) →
    ∃ Z, IsPath F Z ∧ ∃ I ⊆ Finset.Icc 1 (r * (r + 1) / 2), r ≤ I.card ∧
      ∀ c ∈ I, IsPathDigraph ((listGraph Z).inter (listGraph (U c)))

/-- Line 8417: "We remark that the digraphs of [ReedRST96] may have loops and parallel arcs, and that,
since our digraphs have no loops, a digraph of ours is acyclic exactly when it has no directed circuit in
their sense." For a digraph `D` of the paper, regarded as a digraph of [ReedRST96] (`Digraph.toRRST`). -/
def sec_s3_prep.rrst_acyclic : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), IsAcyclic D ↔ ¬ D.toRRST.HasDirectedCircuit

/-- Lines 8418-8419: "Hence, `prop:rrst-column` applies to our digraphs. Moreover, their paths have at least
one vertex, as here". The correspondence of paths used in this transfer (tacit): a path of the paper (a
list) gives a path of `D` in the sense of [ReedRST96] (the subdigraph `listGraph Q`); every path of `D` in
their sense is of this form; and a subgraph of the paper is a path in their sense exactly when it is a
path in the paper's sense (both have at least one vertex). -/
def sec_s3_prep.rrst_paths : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V),
    (∀ Q, IsPath D Q → D.toRRST.IsPath (listGraph Q).toRRSTSub) ∧
    (∀ H : RRSTSub V (V × V), D.toRRST.IsPath H → ∃ Q, IsPath D Q ∧ (listGraph Q).toRRSTSub = H) ∧
    ∀ H : Digraph V, D.toRRST.IsPathShape H.toRRSTSub ↔ IsPathDigraph H

/-- Line 8419: "Moreover, their paths have at least one vertex, as here, so that `Z` meets these `r`
paths." If `Z ∩ U` is a path, then `Z` and `U` have a common vertex. -/
def sec_s3_prep.rrst_meets : Prop :=
  ∀ (V : Type) [DecidableEq V] (Z U : List V),
    IsPathDigraph ((listGraph Z).inter (listGraph U)) → ∃ v ∈ Z, v ∈ U

/-! ### `lem:s3-column` -/

/-- `lem:s3-column` (lines 8422-8426): "Let `h ≥ 4` be an integer, and let `P = (h-1)²+1` and `b = (h-1)⁴`.
Let `(𝓢,𝓟)` be a path of well-linked sets of width `P` with clusters `S_1, …, S_m`, where `m ≥ b`, and let `𝓡`
be a set of reference paths of it as in `def:s3-temporal`. Then there are distinct references
`Y_1, …, Y_h ∈ 𝓡` and a path `Z` in `D(𝓢,𝓟)` such that `Y_x ∩ Z` is a path for every `x ∈ [h]` and `Z` meets
`Y_x` before `Y_{x'}` for `1 ≤ x < x' ≤ h`."

Formalization: the path lies in a digraph `D` (not named); `𝓡 = references p L 1 m` for a choice `L` of the
linkages `𝓛_i`; `D(𝓢,𝓟) = p.part 1 m`; "distinct" is injectivity on `[h]`. -/
def lem_s3_column : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (h m : ℕ) (L : ℕ → Finset (List V)),
    4 ≤ h → (h - 1) ^ 4 ≤ m → IsWLPath D p ((h - 1) ^ 2 + 1) 1 m →
    IsRefChoice p ((h - 1) ^ 2 + 1) 1 m L →
    ∃ Y : ℕ → List V, (∀ x ∈ Finset.Icc 1 h, Y x ∈ references p L 1 m) ∧
      Set.InjOn Y (Finset.Icc 1 h : Set ℕ) ∧
      ∃ Z, IsPath (p.part 1 m) Z ∧
        (∀ x ∈ Finset.Icc 1 h, IsPathDigraph ((listGraph (Y x)).inter (listGraph Z))) ∧
        ∀ x x', 1 ≤ x → x < x' → x' ≤ h → MeetsBefore Z (listGraph (Y x)) (listGraph (Y x'))

/-- Proof of `lem:s3-column`, lines 8429-8431: "We fix an order `R^1, …, R^P` of the `P` references. For
`c ∈ [P-1]`, we apply `lem:s3-walks` to the `P-1` clusters `S_g` with `(c-1)(P-1) < g ≤ c(P-1)`, and we
obtain a temporal walk through these clusters from `R^c` to `R^{c+1}`. Each of these walks ends at the
reference at which the next one starts." The order is a bijection `ord` from `[P]` onto `𝓡`; `P - 1` is
written `(h-1)²`. -/
def lem_s3_column.step_walks : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (h m : ℕ) (L : ℕ → Finset (List V)),
    4 ≤ h → (h - 1) ^ 4 ≤ m → IsWLPath D p ((h - 1) ^ 2 + 1) 1 m →
    IsRefChoice p ((h - 1) ^ 2 + 1) 1 m L →
    ∀ ord : ℕ → List V,
      Set.BijOn ord (Finset.Icc 1 ((h - 1) ^ 2 + 1) : Set ℕ) (references p L 1 m : Set (List V)) →
      ∀ c ∈ Finset.Icc 1 ((h - 1) ^ 2), ∃ X : ℕ → List V,
        IsTemporalWalk p (references p L 1 m) ((c - 1) * (h - 1) ^ 2 + 1) (c * (h - 1) ^ 2) X ∧
        X ((c - 1) * (h - 1) ^ 2 + 1) = ord c ∧ X (c * (h - 1) ^ 2 + 1) = ord (c + 1)

/-- Proof of `lem:s3-column`, line 8432: "Since `(P-1)² = b`". With `P = (h-1)²+1` and `b = (h-1)⁴`. -/
def lem_s3_column.param_b : Prop :=
  ∀ h : ℕ, ((h - 1) ^ 2 + 1 - 1) ^ 2 = (h - 1) ^ 4

/-- Proof of `lem:s3-column`, line 8432: "Since `(P-1)² = b ≤ m`, these walks, followed by waits on `R^P` in
the remaining clusters `S_g` with `b < g ≤ m`, form a temporal walk through `S_1, …, S_m` that visits all
`P` references." -/
def lem_s3_column.step_walk_all : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (h m : ℕ) (L : ℕ → Finset (List V)),
    4 ≤ h → (h - 1) ^ 4 ≤ m → IsWLPath D p ((h - 1) ^ 2 + 1) 1 m →
    IsRefChoice p ((h - 1) ^ 2 + 1) 1 m L →
    ∃ X : ℕ → List V, IsTemporalWalk p (references p L 1 m) 1 m X ∧
      ∀ R ∈ references p L 1 m, VisitsRef 1 m X R

/-- Proof of `lem:s3-column`, lines 8433-8435: "Every move of this walk is an arc of an auxiliary digraph,
so there is a hop for it by `def:s3-temporal`(ii), and hence this walk has a lift `T`. By `lem:s3-lift`(ii),
`T` is a path in the part from `S_1` to `S_m`, which is `D(𝓢,𝓟)`, and `T` meets all `P` references. By
`lem:s3-lift`(iii), the union `F` of the references and of `T` is acyclic." -/
def lem_s3_column.step_lift : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (h m : ℕ) (L : ℕ → Finset (List V)),
    4 ≤ h → (h - 1) ^ 4 ≤ m → IsWLPath D p ((h - 1) ^ 2 + 1) 1 m →
    IsRefChoice p ((h - 1) ^ 2 + 1) 1 m L →
    ∀ X : ℕ → List V, IsTemporalWalk p (references p L 1 m) 1 m X →
      (∀ R ∈ references p L 1 m, VisitsRef 1 m X R) →
      ∃ T, IsLift p (references p L 1 m) 1 m X T ∧ IsPath (p.part 1 m) T ∧
        (∀ R ∈ references p L 1 m, ∃ v ∈ T, v ∈ R) ∧
        IsAcyclic ((linkGraph (references p L 1 m)).union (listGraph T))

/-- Proof of `lem:s3-column`, line 8436: "Since `h ≥ 4`, we have `2P - h(h+1) = (h-1)(h-4) ≥ 0`, and so
`P ≥ h(h+1)/2`." The identity in `ℤ`; the inequality with the exact `ℕ` division (`h(h+1)` is even). -/
def lem_s3_column.param_rrst : Prop :=
  ∀ h : ℕ, 4 ≤ h →
    2 * (((h : ℤ) - 1) ^ 2 + 1) - (h : ℤ) * (h + 1) = ((h : ℤ) - 1) * ((h : ℤ) - 4) ∧
    0 ≤ ((h : ℤ) - 1) * ((h : ℤ) - 4) ∧ h * (h + 1) / 2 ≤ (h - 1) ^ 2 + 1

/-- Proof of `lem:s3-column`, lines 8437-8438: "We apply `prop:rrst-column` with `r = h` to `F`, to
`h(h+1)/2` of the references, and to the path `T`, which meets all of them. We obtain a path `Z` in `F`, and
hence in `D(𝓢,𝓟)`, such that `Y ∩ Z` is a path for at least `h` of these references `Y`." -/
def lem_s3_column.step_rrst : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (h m : ℕ) (L : ℕ → Finset (List V)),
    4 ≤ h → (h - 1) ^ 4 ≤ m → IsWLPath D p ((h - 1) ^ 2 + 1) 1 m →
    IsRefChoice p ((h - 1) ^ 2 + 1) 1 m L →
    ∀ T : List V, IsPath (p.part 1 m) T → (∀ R ∈ references p L 1 m, ∃ v ∈ T, v ∈ R) →
      IsAcyclic ((linkGraph (references p L 1 m)).union (listGraph T)) →
      ∃ Z, IsPath ((linkGraph (references p L 1 m)).union (listGraph T)) Z ∧ IsPath (p.part 1 m) Z ∧
        ∃ Ys ⊆ references p L 1 m, h ≤ Ys.card ∧
          ∀ Y ∈ Ys, IsPathDigraph ((listGraph Y).inter (listGraph Z))

/-- Proof of `lem:s3-column`, lines 8439-8441: "By `obs:subpath`(i), these paths are subpaths of `Z`. They
are disjoint, since the references are, and so they are ordered on `Z` by `obs:subpath`(ii). We choose `h`
of these references and number them `Y_1, …, Y_h` in the order of their subpaths on `Z`, so that `Z` meets
`Y_x` before `Y_{x'}` for `1 ≤ x < x' ≤ h`." Formalization: for a path `Z` and a set `Ys` of at least `h`
pairwise disjoint paths each meeting `Z` in a path, `h` of them can be numbered in the order of `Z`. -/
def lem_s3_column.step_order : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Z : List V) (Ys : Finset (List V)) (h : ℕ),
    IsPath D Z → (∀ Y ∈ Ys, ∀ Y' ∈ Ys, Y ≠ Y' → Disjoint Y.toFinset Y'.toFinset) →
    (∀ Y ∈ Ys, IsPathDigraph ((listGraph Y).inter (listGraph Z))) → h ≤ Ys.card →
    ∃ Y : ℕ → List V, (∀ x ∈ Finset.Icc 1 h, Y x ∈ Ys) ∧ Set.InjOn Y (Finset.Icc 1 h : Set ℕ) ∧
      ∀ x x', 1 ≤ x → x < x' → x' ≤ h → MeetsBefore Z (listGraph (Y x)) (listGraph (Y x'))

/-! ### `obs:s3-blocks` -/

/-- `obs:s3-blocks` (lines 8449-8455), the claim on joint linkages: "Let `(𝓢,𝓟)` be a path of well-linked
sets with clusters `S_0, …, S_ℓ`. Let `τ ≥ 1` be an integer, and let `[α_ν, β_ν]`, `ν ∈ [τ]`, be non-empty
intervals with `α_1 = 0`, `β_τ = ℓ`, and `α_{ν+1} = β_ν + 2` for `ν < τ`. ... For `ν < τ` and sets
`X ⊆ B(S_{β_ν})` and `Y ⊆ A(S_{α_{ν+1}})` with `|X| = |Y|`, there is an `X`-`Y`-linkage of order `|X|` in
`D_{β_ν,α_{ν+1}}` whose paths meet `D^ν` only in their starts and `D^{ν+1}` only in their ends."
The width `w` of `(𝓢,𝓟)` is not named in the paper; the path lies in some digraph `D`. -/
def obs_s3_blocks.joint_linkage : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ τ : ℕ) (α β : ℕ → ℕ),
    IsWLPath D p w 0 ℓ → IsBlockIntervals ℓ τ α β → ∀ ν, 1 ≤ ν → ν < τ →
      ∀ X Y : Finset V, X ⊆ p.B (β ν) → Y ⊆ p.A (α (ν + 1)) → X.card = Y.card →
        ∃ C, IsJointLinkage p α β ν X Y C

/-- `obs:s3-blocks` (lines 8449-8457), main claim: "Finally, let `s ≥ 1`, let `A'_ν ⊆ A(S_{α_ν})` and
`B'_ν ⊆ B(S_{β_ν})` be sets of size `s` for `ν ∈ [τ]`, and let `𝓒^ν` be a joint linkage from `B'_ν` to
`A'_{ν+1}` for `ν < τ`. Then the clusters `D^1, …, D^τ` with the interfaces `A'_ν`, `B'_ν` and the linkages
`𝓒^1, …, 𝓒^{τ-1}` form a path of well-linked sets of width `s` whose union is a subgraph of `D(𝓢,𝓟)`."

Formalization: the new path is `blockData p α β A' B' C` with clusters numbered `1, …, τ`; it is a path of
well-linked sets in `D` (the digraph of `(𝓢,𝓟)`); `D(𝓢,𝓟) = p.part 0 ℓ`. -/
def obs_s3_blocks : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ τ s : ℕ) (α β : ℕ → ℕ)
    (A' B' : ℕ → Finset V) (C : ℕ → Finset (List V)),
    IsWLPath D p w 0 ℓ → IsBlockIntervals ℓ τ α β → 1 ≤ s →
    (∀ ν ∈ Finset.Icc 1 τ, A' ν ⊆ p.A (α ν) ∧ (A' ν).card = s ∧ B' ν ⊆ p.B (β ν) ∧ (B' ν).card = s) →
    (∀ ν, 1 ≤ ν → ν < τ → IsJointLinkage p α β ν (B' ν) (A' (ν + 1)) (C ν)) →
    IsWLPath D (blockData p α β A' B' C) s 1 τ ∧
      ((blockData p α β A' B' C).part 1 τ).IsSubgraph (p.part 0 ℓ)

/-- Proof of `obs:s3-blocks`, lines 8533-8535: "Let `ν < τ`, and let `X` and `Y` be as in the statement. Let
`𝓜_1 ⊆ 𝓟_{β_ν}` consist of the paths that start in `X`, and let `𝓜_2 ⊆ 𝓟_{σ_ν}` consist of the paths that end
in `Y`. Since `A(S_{σ_ν})` is well-linked to `B(S_{σ_ν})` in the joint `S_{σ_ν}`, there is an
`en(𝓜_1)`-`st(𝓜_2)`-linkage `𝓛` of order `|X|` in `S_{σ_ν}`." (`σ_ν = β_ν + 1`.) -/
def obs_s3_blocks.step_link : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ τ : ℕ) (α β : ℕ → ℕ),
    IsWLPath D p w 0 ℓ → IsBlockIntervals ℓ τ α β → ∀ ν, 1 ≤ ν → ν < τ →
      ∀ X Y : Finset V, X ⊆ p.B (β ν) → Y ⊆ p.A (α (ν + 1)) → X.card = Y.card →
        open scoped Classical in
        ∃ Lj, IsXYLinkage (p.S (β ν + 1)) (ends ((p.P (β ν)).filter (fun Q => ∃ x ∈ X, StartsAt Q x)))
          (starts ((p.P (β ν + 1)).filter (fun Q => ∃ y ∈ Y, EndsAt Q y))) Lj ∧ Lj.card = X.card

/-- Proof of `obs:s3-blocks`, lines 8536-8539: "We apply `lem:s3-parts`(iii) to the intervals
`[α_ν, β_ν]`, `[σ_ν, σ_ν]`, and `[α_{ν+1}, β_{ν+1}]`, with the trivial paths on `X`, the linkage `𝓛`, and the
trivial paths on `Y` as the linkages `𝓛_1`, `𝓛_2`, and `𝓛_3`, and with the sublinkages `𝓜_1` and `𝓜_2`. We
obtain an `X`-`Y`-linkage of order `|X|`, each of whose paths `Q` meets `D^ν` exactly in its trivial first
piece and `D^{ν+1}` exactly in its trivial last piece, that is, `V(Q) ∩ V(D^ν) = {st(Q)}` and
`V(Q) ∩ V(D^{ν+1}) = {en(Q)}`. Moreover, each such path `Q` lies in `D_{β_ν,α_{ν+1}}`, since its pieces lie
in `S_{β_ν}`, in `𝓟_{β_ν}`, in `S_{σ_ν}`, in `𝓟_{σ_ν}`, and in `S_{α_{ν+1}}`. Hence, this linkage is a joint
linkage." Formalization: given the linkage `𝓛` of `step_link`, a joint linkage from `X` to `Y` exists. -/
def obs_s3_blocks.step_concat : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ τ : ℕ) (α β : ℕ → ℕ),
    IsWLPath D p w 0 ℓ → IsBlockIntervals ℓ τ α β → ∀ ν, 1 ≤ ν → ν < τ →
      ∀ (X Y : Finset V) (Lj : Finset (List V)), X ⊆ p.B (β ν) → Y ⊆ p.A (α (ν + 1)) →
        X.card = Y.card →
        open scoped Classical in
        IsXYLinkage (p.S (β ν + 1)) (ends ((p.P (β ν)).filter (fun Q => ∃ x ∈ X, StartsAt Q x)))
          (starts ((p.P (β ν + 1)).filter (fun Q => ∃ y ∈ Y, EndsAt Q y))) Lj → Lj.card = X.card →
        ∃ C, IsJointLinkage p α β ν X Y C

/-- Proof of `obs:s3-blocks`, line 8543: "By `lem:s3-parts`(i), the blocks are pairwise disjoint." -/
def obs_s3_blocks.step_disjoint_blocks : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ τ : ℕ) (α β : ℕ → ℕ),
    IsWLPath D p w 0 ℓ → IsBlockIntervals ℓ τ α β → ∀ ν ∈ Finset.Icc 1 τ, ∀ ν' ∈ Finset.Icc 1 τ,
      ν ≠ ν' → VDisjoint (p.part (α ν) (β ν)) (p.part (α ν') (β ν'))

/-- Proof of `obs:s3-blocks`, lines 8544-8545: "The interfaces `A'_ν` and `B'_ν` are disjoint, since they lie
in distinct clusters or in disjoint interfaces of one cluster. Moreover, `A'_ν` is well-linked to `B'_ν` in
`D^ν`, by `lem:consecutive` and `obs:linked`." For subsets `A'' ⊆ A(S_{α_ν})`, `B'' ⊆ B(S_{β_ν})`. -/
def obs_s3_blocks.step_interfaces : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ τ : ℕ) (α β : ℕ → ℕ),
    IsWLPath D p w 0 ℓ → IsBlockIntervals ℓ τ α β → ∀ ν ∈ Finset.Icc 1 τ,
      ∀ A'' B'' : Finset V, A'' ⊆ p.A (α ν) → B'' ⊆ p.B (β ν) →
        Disjoint A'' B'' ∧ WellLinkedTo (p.part (α ν) (β ν)) A'' B''

/-- Proof of `obs:s3-blocks`, lines 8546-8547: "The joint linkage `𝓒^ν` lies in the part
`D_{β_ν,α_{ν+1}}`, whose index interval `[β_ν, β_ν+2]` meets only the index intervals of blocks `ν` and
`ν+1`, and so this part is disjoint from all other blocks, by `lem:s3-parts`(i). Hence, since `𝓒^ν` is a joint
linkage, its paths meet the blocks only in their end vertices." Formalization in the form required by
`def:wl-path` for the linkage between the clusters `D^ν` and `D^{ν+1}`: each path of `𝓒^ν` is internally
disjoint from `D^ν` and `D^{ν+1}` and disjoint from every other block (the paragraph shows both). -/
def obs_s3_blocks.step_avoid_other_blocks : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ τ : ℕ) (α β : ℕ → ℕ),
    IsWLPath D p w 0 ℓ → IsBlockIntervals ℓ τ α β → ∀ ν, 1 ≤ ν → ν < τ →
      ∀ (X Y : Finset V) (C : Finset (List V)), IsJointLinkage p α β ν X Y C → ∀ Q ∈ C,
        InternallyDisjoint Q (p.part (α ν) (β ν)) ∧ InternallyDisjoint Q (p.part (α (ν + 1)) (β (ν + 1))) ∧
        ∀ μ ∈ Finset.Icc 1 τ, μ ≠ ν → μ ≠ ν + 1 → Disjoint Q.toFinset (p.part (α μ) (β μ)).verts

/-- Proof of `obs:s3-blocks`, lines 8548-8550: "By the same lemma, `D_{β_ν,α_{ν+1}}` is disjoint from
`D_{β_μ,α_{μ+1}}` for `μ ≥ ν+2`, and its intersection with `D_{β_{ν+1},α_{ν+2}}` lies in `D^{ν+1}`. The paths
of `𝓒^ν` meet `D^{ν+1}` only in `A'_{ν+1}`, and those of `𝓒^{ν+1}` meet it only in `B'_{ν+1}`, which is
disjoint from `A'_{ν+1}`. Thus, the joint linkages are pairwise disjoint." For any two joint linkages of
distinct indices `ν ≠ ν'` (with their own end sets). The first sentence is
`obs_s3_blocks.step_joint_parts`, the second `obs_s3_blocks.step_meet_blocks`; this statement is the
conclusion ("Thus"). -/
def obs_s3_blocks.step_linkages_disjoint : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ τ : ℕ) (α β : ℕ → ℕ),
    IsWLPath D p w 0 ℓ → IsBlockIntervals ℓ τ α β → ∀ ν ν', 1 ≤ ν → ν < τ → 1 ≤ ν' → ν' < τ →
      ν ≠ ν' → ∀ (X Y X' Y' : Finset V) (C C' : Finset (List V)),
        IsJointLinkage p α β ν X Y C → IsJointLinkage p α β ν' X' Y' C' →
        Disjoint (linkVerts C) (linkVerts C')

/-- Proof of `obs:s3-blocks`, line 8548: "By the same lemma, `D_{β_ν,α_{ν+1}}` is disjoint from
`D_{β_μ,α_{μ+1}}` for `μ ≥ ν+2`, and its intersection with `D_{β_{ν+1},α_{ν+2}}` lies in `D^{ν+1}`." ("The
same lemma" is `lem:s3-parts`(i), cited in the preceding sentence.)

Formalization: for `1 ≤ ν < τ`, the part `D_{β_ν,α_{ν+1}}` has no common vertex with `D_{β_μ,α_{μ+1}}` for
every `μ` with `ν+2 ≤ μ < τ` (the joint parts exist for `μ < τ`); and, if `ν+1 < τ`, every common vertex of
`D_{β_ν,α_{ν+1}}` and `D_{β_{ν+1},α_{ν+2}}` is a vertex of `D^{ν+1} = D_{α_{ν+1},β_{ν+1}}` ("lies in" for
an intersection of parts is a statement about its vertices). -/
def obs_s3_blocks.step_joint_parts : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ τ : ℕ) (α β : ℕ → ℕ),
    IsWLPath D p w 0 ℓ → IsBlockIntervals ℓ τ α β → ∀ ν, 1 ≤ ν → ν < τ →
      (∀ μ, ν + 2 ≤ μ → μ < τ → VDisjoint (p.part (β ν) (α (ν + 1))) (p.part (β μ) (α (μ + 1)))) ∧
      (ν + 1 < τ → (p.part (β ν) (α (ν + 1))).verts ∩ (p.part (β (ν + 1)) (α (ν + 2))).verts ⊆
        (p.part (α (ν + 1)) (β (ν + 1))).verts)

/-- Proof of `obs:s3-blocks`, line 8549: "The paths of `𝓒^ν` meet `D^{ν+1}` only in `A'_{ν+1}`, and those of
`𝓒^{ν+1}` meet it only in `B'_{ν+1}`, which is disjoint from `A'_{ν+1}`."

Formalization, for any joint linkage `𝓒` of index `ν` from `X` to `Y` (`𝓒^ν` is one with `X = B'_ν` and
`Y = A'_{ν+1}`; `𝓒^{ν+1}` is one of index `ν+1` with `X = B'_{ν+1}`): a vertex of a path of `𝓒` that lies in
the next block `D^{ν+1}` is in `Y`, and a vertex of a path of `𝓒` that lies in the block `D^ν` is in `X`.
The first part with `ν` and the second part with `ν+1` give the two halves of the sentence. Its last
clause, "which is disjoint from `A'_{ν+1}`", is the disjointness of the interfaces of a block stated at
lines 8544-8545 (`obs_s3_blocks.step_interfaces`). -/
def obs_s3_blocks.step_meet_blocks : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (w ℓ τ : ℕ) (α β : ℕ → ℕ),
    IsWLPath D p w 0 ℓ → IsBlockIntervals ℓ τ α β → ∀ ν, 1 ≤ ν → ν < τ →
      ∀ (X Y : Finset V) (C : Finset (List V)), IsJointLinkage p α β ν X Y C → ∀ Q ∈ C,
        (∀ v ∈ Q, v ∈ (p.part (α (ν + 1)) (β (ν + 1))).verts → v ∈ Y) ∧
        (∀ v ∈ Q, v ∈ (p.part (α ν) (β ν)).verts → v ∈ X)

/-- `fig:s3-blocks` (caption, lines 8519-8528): "Blocks, joints, and joint linkages as in `obs:s3-blocks`,
for a path of well-linked sets of width `3` and length `ℓ = 6` with clusters `S_0, …, S_6`, with the `τ = 3`
intervals `[α_1,β_1] = [0,1]`, `[α_2,β_2] = [3,3]`, and `[α_3,β_3] = [5,6]`, and with `s = 2`. ... the joints
`S_{σ_1} = S_2` and `S_{σ_2} = S_4` belong to no block. ... Each `𝓒^ν` (orange) is the joint linkage built in
the proof for `X = B'_ν` and `Y = A'_{ν+1}`. ... Thus, `𝓒^ν` lies in `D_{β_ν,α_{ν+1}}` and meets the blocks
only in `B'_ν` and `A'_{ν+1}`. ... Block `2` consists of the single cluster `S_3`, and the linkages `𝓒^1` and
`𝓒^2` lie in `D_{1,3}` and `D_{3,5}`, whose intersection is `S_3`. Since `𝓒^1` meets `S_3` only in
`A'_2 ⊆ A(S_3)`, and `𝓒^2` meets it only in `B'_2 ⊆ B(S_3)`, these two linkages are disjoint. The clusters
(yellow) and the routes inside the joints are schematic, and the sets `A'_ν` and `B'_ν` are sample choices."

Formalization: the three intervals satisfy the hypotheses of `obs:s3-blocks`, the joints `S_2`, `S_4`
(`σ_ν = β_ν + 1`) lie in no block, and, for every path of well-linked sets of width `3` with clusters
`S_0, …, S_6`, `V(D_{1,3}) ∩ V(D_{3,5}) = V(S_3)` and any joint linkages `𝓒^1` (from `B'_1` to `A'_2`) and
`𝓒^2` (from `B'_2` to `A'_3`), for sets `A'_ν`, `B'_ν` of size `2`, meet `S_3` only in `A'_2`, resp. `B'_2`,
and are disjoint. (The route through the joints is the construction of `obs_s3_blocks.step_concat`.) -/
def fig_s3_blocks : Prop :=
  let α : ℕ → ℕ := fun ν => [0, 0, 3, 5].getD ν 0
  let β : ℕ → ℕ := fun ν => [0, 1, 3, 6].getD ν 0
  IsBlockIntervals 6 3 α β ∧ β 1 + 1 = 2 ∧ β 2 + 1 = 4 ∧
  (∀ ν ∈ Finset.Icc 1 3, ¬ (α ν ≤ 2 ∧ 2 ≤ β ν) ∧ ¬ (α ν ≤ 4 ∧ 4 ≤ β ν)) ∧
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V), IsWLPath D p 3 0 6 →
    (p.part 1 3).verts ∩ (p.part 3 5).verts = (p.S 3).verts ∧
    ∀ (A' B' : ℕ → Finset V) (C : ℕ → Finset (List V)),
      (∀ ν ∈ Finset.Icc 1 3, A' ν ⊆ p.A (α ν) ∧ (A' ν).card = 2 ∧ B' ν ⊆ p.B (β ν) ∧ (B' ν).card = 2) →
      IsJointLinkage p α β 1 (B' 1) (A' 2) (C 1) → IsJointLinkage p α β 2 (B' 2) (A' 3) (C 2) →
      (∀ Q ∈ C 1, ∀ v ∈ Q, v ∈ (p.S 3).verts → v ∈ A' 2) ∧
      (∀ Q ∈ C 2, ∀ v ∈ Q, v ∈ (p.S 3).verts → v ∈ B' 2) ∧
      Disjoint (linkVerts (C 1)) (linkVerts (C 2))

/-! ### `lem:s3-clean-columns` -/

/-- `fig:s3-shift-route` (caption, lines 8585-8591): "One-shift routing in a block, in the proof of
`lem:s3-clean-columns` (with the index `ν` suppressed), for `h = 6` and the matching
`{(a_1,b_1), (a_2,b_5), (a_6,b_6)}` of `fig:s3-oneshift`. Each reference `Y_x` runs from `a_x` to `b_x` (gray
where unused). The column `Z` (light red) meets `Y_1, …, Y_6` in this order, each in a subpath. The identity
pairs are realized by `Y_1` and `Y_6` (blue), and the forward shift `(a_2, b_5)` is realized by
`Y_2[a_2,u] · Z[u,v] · Y_5[v,b_5]` (red), where `u` is the last vertex of `Y_2 ∩ Z` and `v` the first vertex of
`Y_5 ∩ Z`. The segment `Z[u,v]` meets `Y_2` only at `u`, `Y_5` only at `v`, and no `Y_e` with `e < 2` or
`e > 5`. It contains `Y_3 ∩ Z` and `Y_4 ∩ Z`, but the matching has no identity pair `(a_e,b_e)` with
`2 < e < 5`, since it is increasing. References are drawn straight, and the clusters of the block and its
other references are not drawn."

Formalization (for every such configuration in a digraph `F`): six pairwise disjoint paths `Y_x` of `F`
and a path `Z` of `F` meeting them in this order, each in a path; then the walk `Y_2[a_2,u] · Z[u,v] ·
Y_5[v,b_5]` is a path from `a_2 = st(Y_2)` to `b_5 = en(Y_5)` disjoint from `Y_1` and `Y_6`, the segment
meets `Y_2` only at `u`, `Y_5` only at `v`, avoids `Y_1` and `Y_6`, and contains the common vertices of
`Y_3`, `Y_4` with `Z`. (The last clause about identity pairs is `fig_s3_oneshift`.) -/
def fig_s3_shift_route : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (Y : ℕ → List V) (Z : List V) (u v : V),
    (∀ x ∈ Finset.Icc 1 6, IsPath F (Y x)) →
    (∀ x ∈ Finset.Icc 1 6, ∀ x' ∈ Finset.Icc 1 6, x ≠ x' → Disjoint (Y x).toFinset (Y x').toFinset) →
    IsPath F Z → (∀ x ∈ Finset.Icc 1 6, IsPathDigraph ((listGraph (Y x)).inter (listGraph Z))) →
    MeetsInOrder Z (fun x => listGraph (Y x)) 6 →
    IsLastAlong Z (Y 2).toFinset u → IsFirstAlong Z (Y 5).toFinset v →
    IsPath F (shiftWalk (Y 2) Z (Y 5) u v) ∧
    (∃ s, StartsAt (Y 2) s ∧ StartsAt (shiftWalk (Y 2) Z (Y 5) u v) s) ∧
    (∃ t, EndsAt (Y 5) t ∧ EndsAt (shiftWalk (Y 2) Z (Y 5) u v) t) ∧
    Disjoint (shiftWalk (Y 2) Z (Y 5) u v).toFinset (Y 1).toFinset ∧
    Disjoint (shiftWalk (Y 2) Z (Y 5) u v).toFinset (Y 6).toFinset ∧
    (subpath Z u v).toFinset ∩ (Y 2).toFinset = {u} ∧ (subpath Z u v).toFinset ∩ (Y 5).toFinset = {v} ∧
    Disjoint (subpath Z u v).toFinset (Y 1).toFinset ∧ Disjoint (subpath Z u v).toFinset (Y 6).toFinset ∧
    ∀ x ∈ ({3, 4} : Finset ℕ), ∀ y ∈ Y x, y ∈ Z → y ∈ subpath Z u v

/-- `lem:s3-clean-columns` (lines 8598-8602): "Let `h ≥ 4` and `m ≥ 1` be integers, and let `P = (h-1)²+1` and
`b = (h-1)⁴`. Let `(𝓢,𝓟)` be a path of well-linked sets of width `P` in `D` with clusters `S_0, …, S_ℓ`, where
`ℓ + 1 ≥ m(b+1) - 1`. Then there is a path of well-linked sets `(𝓢',𝓟')` of width `h` with `m` clusters
`S'_1, …, S'_m`, each with one-shift routing, such that `D(𝓢',𝓟')` is a subgraph of `D(𝓢,𝓟)`,
`A(S'_1) ⊆ A(S_0)`, and `B(S'_m) ⊆ B(S_ℓ)`."

Formalization: `m(b+1) - 1` is exact in `ℕ` (`m ≥ 1`); the new path is in `D`, with clusters numbered
`1, …, m`; one-shift routing of a cluster as in `def:s3-ordered` (`ClusterHasOneShiftRouting`). -/
def lem_s3_clean_columns : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (h m ℓ : ℕ),
    4 ≤ h → 1 ≤ m → IsWLPath D p ((h - 1) ^ 2 + 1) 0 ℓ → m * ((h - 1) ^ 4 + 1) - 1 ≤ ℓ + 1 →
    ∃ q : WLData V, IsWLPath D q h 1 m ∧ (∀ ν ∈ Finset.Icc 1 m, ClusterHasOneShiftRouting q ν) ∧
      (q.part 1 m).IsSubgraph (p.part 0 ℓ) ∧ q.A 1 ⊆ p.A 0 ∧ q.B m ⊆ p.B ℓ

/-- Proof of `lem:s3-clean-columns`, line 8605: "We cut `(𝓢,𝓟)` into `m` blocks as in `obs:s3-blocks`, with
the intervals `[α_ν, β_ν]` given by `α_ν = (ν-1)(b+1)` for `ν ∈ [m]`, `β_ν = α_ν + b - 1` for `ν < m`, and
`β_m = ℓ`." Tacit claim: these intervals satisfy the hypotheses of `obs:s3-blocks` (`IsBlockIntervals`),
given `h ≥ 4`, `m ≥ 1` and `ℓ + 1 ≥ m(b+1) - 1`. -/
def lem_s3_clean_columns.step_intervals : Prop :=
  ∀ h m ℓ : ℕ, 4 ≤ h → 1 ≤ m → m * ((h - 1) ^ 4 + 1) - 1 ≤ ℓ + 1 →
    IsBlockIntervals ℓ m (cleanAlpha ((h - 1) ^ 4)) (cleanBeta ((h - 1) ^ 4) m ℓ)

/-- Proof of `lem:s3-clean-columns`, line 8606: "Since `ℓ + 1 ≥ m(b+1) - 1`, every block has at least `b`
clusters." Block `ν` has the `β_ν - α_ν + 1` clusters `S_{α_ν}, …, S_{β_ν}` (written `β_ν + 1 - α_ν`). -/
def lem_s3_clean_columns.param_block_size : Prop :=
  ∀ h m ℓ : ℕ, 4 ≤ h → 1 ≤ m → m * ((h - 1) ^ 4 + 1) - 1 ≤ ℓ + 1 → ∀ ν ∈ Finset.Icc 1 m,
    (h - 1) ^ 4 ≤ cleanBeta ((h - 1) ^ 4) m ℓ ν + 1 - cleanAlpha ((h - 1) ^ 4) ν

/-- Proof of `lem:s3-clean-columns`, lines 8607-8610: "In each block `D^ν`, we apply `lem:s3-column` and
obtain `h` reference paths `Y^ν_1, …, Y^ν_h` and a column `Z_ν` that meets them in this order, each of them
in a path. We take the starts and the ends of these reference paths as the interfaces of `D^ν`. By
`obs:s3-blocks`, there are joint linkages between consecutive blocks, and the blocks with these interfaces
and joint linkages form a path of well-linked sets `(𝓢',𝓟')` of width `h` with `m` clusters. By the same
observation, its union is a subgraph of `D(𝓢,𝓟)`, and its outer interfaces are as required."

Formalization: the new path `q` has the blocks `D^ν` as clusters, and for each block the reference paths
`Y ν 1, …, Y ν h` (pairwise disjoint paths of `D^ν`) and the column `Z ν`; the interfaces are the starts and
the ends (`IsOrderOf` of the lists `pathStartsList`, `pathEndsList`: the starts are distinct and form
`A(S'_ν)`, likewise for the ends). -/
def lem_s3_clean_columns.step_columns : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (h m ℓ : ℕ),
    4 ≤ h → 1 ≤ m → IsWLPath D p ((h - 1) ^ 2 + 1) 0 ℓ → m * ((h - 1) ^ 4 + 1) - 1 ≤ ℓ + 1 →
    ∃ (q : WLData V) (Y : ℕ → ℕ → List V) (Z : ℕ → List V),
      IsWLPath D q h 1 m ∧ (q.part 1 m).IsSubgraph (p.part 0 ℓ) ∧ q.A 1 ⊆ p.A 0 ∧ q.B m ⊆ p.B ℓ ∧
      ∀ ν ∈ Finset.Icc 1 m,
        q.S ν = p.part (cleanAlpha ((h - 1) ^ 4) ν) (cleanBeta ((h - 1) ^ 4) m ℓ ν) ∧
        (∀ x ∈ Finset.Icc 1 h, IsPath (q.S ν) (Y ν x)) ∧
        (∀ x ∈ Finset.Icc 1 h, ∀ x' ∈ Finset.Icc 1 h, x ≠ x' →
          Disjoint (Y ν x).toFinset (Y ν x').toFinset) ∧
        IsOrderOf (pathStartsList (Y ν) h) (q.A ν) ∧ IsOrderOf (pathEndsList (Y ν) h) (q.B ν) ∧
        IsPath (q.S ν) (Z ν) ∧
        (∀ x ∈ Finset.Icc 1 h, IsPathDigraph ((listGraph (Y ν x)).inter (listGraph (Z ν)))) ∧
        MeetsInOrder (Z ν) (fun x => listGraph (Y ν x)) h

/-- Proof of `lem:s3-clean-columns`, lines 8616-8622: "We realize the forward shift `(a_c, b_d)` of the
matching, if there is one, by the walk `Y_c[a_c,u] · Z[u,v] · Y_d[v,b_d]`, where `u` is the last vertex of
`Y_c ∩ Z` and `v` the first vertex of `Y_d ∩ Z`. Since `Z` meets `Y_1, …, Y_h` in this order, the segment
`Z[u,v]` meets `Y_c` only at `u`, `Y_d` only at `v`, and no `Y_e` with `e < c` or `e > d`, as shown in
`par:s3-between`. Hence, this walk is a path." (Inside a block `F`, for `1 ≤ c < d ≤ h`.) -/
def lem_s3_clean_columns.step_shift_path : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (h : ℕ) (Y : ℕ → List V) (Z : List V) (c d : ℕ) (u v : V),
    (∀ x ∈ Finset.Icc 1 h, IsPath F (Y x)) →
    (∀ x ∈ Finset.Icc 1 h, ∀ x' ∈ Finset.Icc 1 h, x ≠ x' → Disjoint (Y x).toFinset (Y x').toFinset) →
    IsPath F Z → (∀ x ∈ Finset.Icc 1 h, IsPathDigraph ((listGraph (Y x)).inter (listGraph Z))) →
    MeetsInOrder Z (fun x => listGraph (Y x)) h → 1 ≤ c → c < d → d ≤ h →
    IsLastAlong Z (Y c).toFinset u → IsFirstAlong Z (Y d).toFinset v →
    IsPath F (shiftWalk (Y c) Z (Y d) u v) ∧
    (∃ s, StartsAt (Y c) s ∧ StartsAt (shiftWalk (Y c) Z (Y d) u v) s) ∧
    (∃ t, EndsAt (Y d) t ∧ EndsAt (shiftWalk (Y c) Z (Y d) u v) t)

/-- Proof of `lem:s3-clean-columns`, lines 8623-8624: "Since the matching is increasing, every identity pair
`(a_e, b_e)` satisfies `e < c` or `e > d`, and so its reference `Y_e` avoids `Z[u,v]`. Moreover, `Y_e` is
disjoint from the other references, so it avoids the whole path of the forward shift." Formalization: for
`e ∈ [h]` with `e < c` or `e > d`, `Y_e` is disjoint from the forward-shift path (the first sentence's
"`e < c` or `e > d`" is `def_s3_ordered.identity_outside_shift`). -/
def lem_s3_clean_columns.step_disjoint : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (h : ℕ) (Y : ℕ → List V) (Z : List V) (c d : ℕ) (u v : V),
    (∀ x ∈ Finset.Icc 1 h, IsPath F (Y x)) →
    (∀ x ∈ Finset.Icc 1 h, ∀ x' ∈ Finset.Icc 1 h, x ≠ x' → Disjoint (Y x).toFinset (Y x').toFinset) →
    IsPath F Z → (∀ x ∈ Finset.Icc 1 h, IsPathDigraph ((listGraph (Y x)).inter (listGraph Z))) →
    MeetsInOrder Z (fun x => listGraph (Y x)) h → 1 ≤ c → c < d → d ≤ h →
    IsLastAlong Z (Y c).toFinset u → IsFirstAlong Z (Y d).toFinset v →
    ∀ e ∈ Finset.Icc 1 h, (e < c ∨ d < e) →
      Disjoint (shiftWalk (Y c) Z (Y d) u v).toFinset (Y e).toFinset

/-- Proof of `lem:s3-clean-columns`, lines 8613-8615 and 8625: "We fix a block, we suppress the index `ν`, and
we order its interfaces so that `a_x = st(Y_x)` and `b_x = en(Y_x)` for `x ∈ [h]`. To realize an increasing
partial matching consisting of identity pairs and at most one forward shift, we keep the references of the
identity pairs and reroute only the forward shift. We realize every identity pair `(a_e, b_e)` of the
matching by `Y_e`. ... Thus, every block has one-shift routing".

Formalization: in a digraph `F`, for `h ≥ 1` pairwise disjoint paths `Y_1, …, Y_h` whose starts are
disjoint from their ends (as for references, which run from `A` to `B` of the block), and a path `Z` meeting
them in this order, each in a path, the orders `a = [st(Y_1), …, st(Y_h)]` and `b = [en(Y_1), …, en(Y_h)]`
have one-shift routing in `F`. -/
def lem_s3_clean_columns.step_oneshift : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (h : ℕ) (Y : ℕ → List V) (Z : List V), 1 ≤ h →
    (∀ x ∈ Finset.Icc 1 h, IsPath F (Y x)) →
    (∀ x ∈ Finset.Icc 1 h, ∀ x' ∈ Finset.Icc 1 h, x ≠ x' → Disjoint (Y x).toFinset (Y x').toFinset) →
    Disjoint (pathStartsList Y h).toFinset (pathEndsList Y h).toFinset →
    IsPath F Z → (∀ x ∈ Finset.Icc 1 h, IsPathDigraph ((listGraph (Y x)).inter (listGraph Z))) →
    MeetsInOrder Z (fun x => listGraph (Y x)) h →
    HasOneShiftRouting F (pathStartsList Y h) (pathEndsList Y h)

/-! ### `lem:s3-assembly` -/

/-- `lem:s3-assembly` (lines 8639-8647): "Let `K ≥ 2` be an integer, and let `w_K = (K²-1)²+1` and
`q_K = 2K(K-1)`. Let `(𝓢,𝓟)` be a path of well-linked sets of width `w_K` in `D` whose clusters are, in this
order, `R_0, C_1, R_1, C_2, …, C_{q_K}, R_{q_K}`. Suppose that every active cluster `C_i` contains an
`A(C_i)`-`B(C_i)`-linkage of order `w_K` and a clean column for its paths (see `def:s3-grid`), and that every
buffer `R_i` has increasing linkage through rank `K` for some orders of its interfaces. Then `D(𝓢,𝓟)`
contains an acyclic grid of size `K` rooted in `(𝓢,𝓟)`."

Formalization: clusters `S_0, …, S_{2q}` with `R_i = S_{2i}` (`0 ≤ i ≤ q`) and `C_i = S_{2i-1}` (`1 ≤ i ≤ q`);
"contains" a linkage and a clean column: they are a linkage and a path of `C_i`; the condition on the buffers
holds for every buffer, `R_0` and `R_q` included (as stated). -/
def lem_s3_assembly : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (K : ℕ), 2 ≤ K →
    IsWLPath D p (assemblyW K) 0 (2 * assemblyQ K) →
    (∀ i ∈ Finset.Icc 1 (assemblyQ K), ∃ Lk : Finset (List V),
      IsXYLinkage (p.S (2 * i - 1)) (p.A (2 * i - 1)) (p.B (2 * i - 1)) Lk ∧ Lk.card = assemblyW K ∧
      ∃ T, IsCleanColumn (p.S (2 * i - 1)) Lk T) →
    (∀ i ∈ Finset.Icc 0 (assemblyQ K), ClusterHasIncrLinkage p (2 * i) K) →
    HasRootedGrid p 0 (2 * assemblyQ K) K

/-- Remark after `lem:s3-assembly`, line 8649: "We remark that `w_K` and `q_K` are polynomials in `K` of
degrees `4` and `2`, respectively." Reading as for `thm_stage3.degrees`, on the range `K ≥ 2` of the
lemma. -/
def lem_s3_assembly.param_degrees : Prop :=
  ∃ Pw Pq : Polynomial ℤ, Pw.natDegree = 4 ∧ Pq.natDegree = 2 ∧
    ∀ K : ℕ, 2 ≤ K → Pw.eval (K : ℤ) = (assemblyW K : ℤ) ∧ Pq.eval (K : ℤ) = (assemblyQ K : ℤ)

/-- Remark after `lem:s3-assembly`, line 8650: "Moreover, for `K ≥ 2`, we have `w_K ≥ K² ≥ 2K`." -/
def lem_s3_assembly.param_bounds : Prop :=
  ∀ K : ℕ, 2 ≤ K → K ^ 2 ≤ assemblyW K ∧ 2 * K ≤ K ^ 2

/-- Proof of `lem:s3-assembly`, lines 8728 and 8736, and `fig:s3-marks` (line 8721): "Since `w_K > (K²-1)²`"
and "Since `F_i` has `K² > (K-1)²` tracks" (for `K ≥ 2`). -/
def lem_s3_assembly.param_es : Prop :=
  ∀ K : ℕ, 2 ≤ K → (K ^ 2 - 1) ^ 2 < assemblyW K ∧ (K - 1) ^ 2 < K ^ 2

/-- Proof of `lem:s3-assembly`, lines 8656-8658: "For a track `ρ` of `C_i`, let `ρ⁻` be the path of the
incoming linkage that ends at `st(ρ)`, and let `ρ⁺` be the path of the outgoing linkage that starts at
`en(ρ)`. Let `e⁻(ρ) = st(ρ⁻) ∈ B(R_{i-1})` and `e⁺(ρ) = en(ρ⁺) ∈ A(R_i)`. Note that `e⁻` and `e⁺` are
bijections from `𝓛_i` onto `B(R_{i-1})` and `A(R_i)`, respectively." Formalization: maps with the defining
property of `e⁻`, `e⁺` exist (`IsEndMaps`), and any such maps are bijections onto `B(S_{2i-2})` and
`A(S_{2i})`. -/
def lem_s3_assembly.step_ends : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (K : ℕ) (Lk : ℕ → Finset (List V))
    (T : ℕ → List V),
    AssemblySetting D p K Lk T → ∀ i ∈ Finset.Icc 1 (assemblyQ K),
      (∃ em ep : List V → V, IsEndMaps p i (Lk i) em ep) ∧
      ∀ em ep : List V → V, IsEndMaps p i (Lk i) em ep →
        Set.BijOn em (Lk i : Set (List V)) (p.B (2 * i - 2) : Set V) ∧
        Set.BijOn ep (Lk i : Set (List V)) (p.A (2 * i) : Set V)

/-- Proof of `lem:s3-assembly`, lines 8726-8731: "We treat the indices `i = 1, …, q` in turn, and we keep the
orders of the earlier buffers fixed. We order the tracks of `C_i` according to the order of their images
under `e⁻` in `B(R_{i-1})`, and we compare the resulting sequence of `e⁺` values with the order of `A(R_i)`.
Since `w_K > (K²-1)²`, `lem:erdos-szekeres` gives us `K²` tracks along which this sequence is increasing or
decreasing. In the decreasing case, we reverse both orders of `R_i`, which preserves its routing property
(see `par:s3-reverse-orders`). Thus, we obtain a set `F_i` of `K²` tracks on which `e⁻` and `e⁺` induce the
same order, which we denote by `<_i`. Since the step for a later index reverses only the orders of a later
buffer, all these alignments persist."

Formalization: from buffer orders `aa`, `bb` (with the routing property) and maps `e⁻ = em i`, `e⁺ = ep i`,
there are new buffer orders `aa'`, `bb'` with the routing property and sets `F_i ⊆ 𝓛_i` of `K²` tracks on
which the order of `e⁻` in `bb' (i-1)` (the order of `B(R_{i-1})`) agrees with the order of `e⁺` in `aa' i`
(the order of `A(R_i)`). -/
def lem_s3_assembly.step_align : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (K : ℕ) (Lk : ℕ → Finset (List V))
    (T : ℕ → List V) (aa bb : ℕ → List V) (em ep : ℕ → List V → V),
    AssemblySetting D p K Lk T → BufferOrders p K aa bb →
    (∀ i ∈ Finset.Icc 1 (assemblyQ K), IsEndMaps p i (Lk i) (em i) (ep i)) →
    ∃ aa' bb' : ℕ → List V, BufferOrders p K aa' bb' ∧ ∃ Fs : ℕ → Finset (List V),
      ∀ i ∈ Finset.Icc 1 (assemblyQ K), Fs i ⊆ Lk i ∧ (Fs i).card = K ^ 2 ∧
        ∀ ρ ∈ Fs i, ∀ ρ' ∈ Fs i,
          ((bb' (i - 1)).idxOf (em i ρ) < (bb' (i - 1)).idxOf (em i ρ') ↔
            (aa' i).idxOf (ep i ρ) < (aa' i).idxOf (ep i ρ'))

/-- Proof of `lem:s3-assembly`, lines 8734-8738: "By the definition of a clean column, the column `T_i` meets
every track of `F_i` in a path. These paths are disjoint, since the tracks are, and so they are ordered on
`T_i` by `obs:subpath`(ii). Since `F_i` has `K² > (K-1)²` tracks, `lem:erdos-szekeres` shows that `T_i` meets
`K` of them in increasing or decreasing order with respect to `<_i`. Accordingly, we say that the direction
of `C_i` is increasing or decreasing. These `K` tracks are the marks of `C_i`, and we list them as
`μ^i_1 <_i ⋯ <_i μ^i_K`."

Formalization (one cluster): `ord` ranks the tracks by `<_i` (injective on `F_i`); there are marks
`μ_1, …, μ_K ∈ F_i` with `μ_1 <_i ⋯ <_i μ_K` such that `T` meets `μ_1, …, μ_K` in this order (increasing
direction) or `μ_K, …, μ_1` in this order (decreasing direction). Any set of more than `(K-1)²` such tracks
suffices. `K ≥ 2` is the range of the lemma (line 8640). -/
def lem_s3_assembly.step_marks : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (T : List V) (Fs : Finset (List V)) (ord : List V → ℕ)
    (K : ℕ),
    2 ≤ K → IsPath F T → (∀ ρ ∈ Fs, IsPath F ρ) →
    (∀ ρ ∈ Fs, ∀ ρ' ∈ Fs, ρ ≠ ρ' → Disjoint ρ.toFinset ρ'.toFinset) →
    (∀ ρ ∈ Fs, IsPathDigraph ((listGraph ρ).inter (listGraph T))) →
    Set.InjOn ord (Fs : Set (List V)) → (K - 1) ^ 2 < Fs.card →
    ∃ μ : ℕ → List V, (∀ z ∈ Finset.Icc 1 K, μ z ∈ Fs) ∧
      (∀ z z', 1 ≤ z → z < z' → z' ≤ K → ord (μ z) < ord (μ z')) ∧
      (MeetsInOrder T (fun z => listGraph (μ z)) K ∨ MeetsInOrder T (fun z => listGraph (μ (K + 1 - z))) K)

/-- Proof of `lem:s3-assembly`, lines 8739-8742: "Consider two marks that are consecutive in the order in
which `T_i` meets them. The segment of `T_i` from its last vertex on the first of these marks to its first
vertex on the second joins these two marks. Since these two marks are consecutive in this order, the segment
meets the union of the marks only at its ends, as shown in `par:s3-between`. We call such a segment a
connection of `C_i`." Formalization: `Q = T_i` meets the marks `X_1, …, X_r` in this order; for consecutive
`X_c`, `X_{c+1}`, the segment `Q[u,v]` is defined (`u` precedes `v`) and meets `⋃ V(X_e)` only in `u` and `v`. -/
def lem_s3_assembly.step_connections : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V) (X : ℕ → Digraph V) (r c : ℕ) (u v : V),
    IsPath D Q → MeetsInOrder Q X r → 1 ≤ c → c < r →
    IsLastAlong Q (X c).verts u → IsFirstAlong Q (X (c + 1)).verts v →
    Precedes Q u v ∧ ∀ y ∈ subpath Q u v, ∀ e ∈ Finset.Icc 1 r, y ∈ (X e).verts → y = u ∨ y = v

/-- Proof of `lem:s3-assembly`, line 8744: "Since there are `q` active clusters, at least `q/2 = K(K-1)` of
them have the same direction." The direction is a Boolean `dir i` for `i ∈ [q]`. -/
def lem_s3_assembly.step_direction : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ dir : ℕ → Bool, ∃ b : Bool,
    assemblyQ K / 2 = K * (K - 1) ∧
    K * (K - 1) ≤ ((Finset.Icc 1 (assemblyQ K)).filter (fun i => dir i = b)).card

/-- Proof of `lem:s3-assembly`, lines 8745-8746: "If this direction is decreasing, then we reverse both orders
of every buffer and renumber all marks in reverse order. The routing properties and the alignments persist,
and these clusters now have the increasing direction." Formalization of the order part (the routing part is
`par:s3-reverse-orders`): if `f` and `g` induce the same order on `F_i` with respect to the orders `a` and
`b`, then they also do with respect to the reversed orders, and reversing `a` reverses this order (so that
the marks, renumbered in reverse order, are again increasing). -/
def lem_s3_assembly.step_reverse : Prop :=
  ∀ (V : Type) [DecidableEq V] (a b : List V) (Fs : Finset (List V)) (f g : List V → V),
    a.Nodup → b.Nodup → (∀ ρ ∈ Fs, f ρ ∈ a ∧ g ρ ∈ b) →
    (∀ ρ ∈ Fs, ∀ ρ' ∈ Fs, (a.idxOf (f ρ) < a.idxOf (f ρ') ↔ b.idxOf (g ρ) < b.idxOf (g ρ'))) →
    (∀ ρ ∈ Fs, ∀ ρ' ∈ Fs,
      (a.reverse.idxOf (f ρ) < a.reverse.idxOf (f ρ') ↔ b.reverse.idxOf (g ρ) < b.reverse.idxOf (g ρ'))) ∧
    (∀ ρ ∈ Fs, ∀ ρ' ∈ Fs, (a.idxOf (f ρ) < a.idxOf (f ρ') ↔ a.reverse.idxOf (f ρ') < a.reverse.idxOf (f ρ)))

/-- Proof of `lem:s3-assembly`, lines 8747-8748: "We choose `K(K-1)` of these clusters and denote their indices
by `i(y,x)`, in the order of the path, first by `y ∈ [K]` and then by `x ∈ [K-1]`." From a set `I ⊆ [q]` of at
least `K(K-1)` indices, a lexicographically increasing selection `i(y,x) ∈ I` (`AssemblySelection`). -/
def lem_s3_assembly.step_select : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ I : Finset ℕ, I ⊆ Finset.Icc 1 (assemblyQ K) → K * (K - 1) ≤ I.card →
    ∃ sel : ℕ → ℕ → ℕ, AssemblySelection K sel ∧
      ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1), sel y x ∈ I

/-- Proof of `lem:s3-assembly`, lines 8750-8756: "In each internal buffer `R_i`, the pairs
`(e⁺(μ^i_z), e⁻(μ^{i+1}_z))`, `z ∈ [K]`, form an increasing partial matching of rank `K`, because both lists
of endpoints follow the order of the marks. Since `R_i` has increasing linkage through rank `K`, we realize
these pairs by a linkage in `R_i`." Formalization (one buffer `F` with orders `a`, `b`): if `xs z = e⁺(μ^i_z)`
increase in the order `a` and `ys z = e⁻(μ^{i+1}_z)` increase in the order `b`, the pairs form an increasing
partial matching of rank `K`, and it is realized in `F`. -/
def lem_s3_assembly.step_buffer_matching : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (a b : List V) (K : ℕ) (xs ys : ℕ → V),
    HasIncrLinkageThrough F a b K → (∀ z ∈ Finset.Icc 1 K, xs z ∈ a ∧ ys z ∈ b) →
    (∀ z z', 1 ≤ z → z < z' → z' ≤ K → a.idxOf (xs z) < a.idxOf (xs z')) →
    (∀ z z', 1 ≤ z → z < z' → z' ≤ K → b.idxOf (ys z) < b.idxOf (ys z')) →
    IsPartialMatching a b ((Finset.Icc 1 K).image (fun z => (xs z, ys z))) ∧
    IsIncreasingMatching a b ((Finset.Icc 1 K).image (fun z => (xs z, ys z))) ∧
    ((Finset.Icc 1 K).image (fun z => (xs z, ys z))).card = K ∧
    IsRealizedIn F ((Finset.Icc 1 K).image (fun z => (xs z, ys z)))

/-- Proof of `lem:s3-assembly`, line 8757: "In the two outer buffers, we join the `K` prescribed inner ends to
subsets of `A(R_0)` and of `B(R_q)`, respectively, by well-linkedness." (`K ≤ w_K`.) -/
def lem_s3_assembly.step_outer : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (K : ℕ) (Lk : ℕ → Finset (List V))
    (T : ℕ → List V),
    AssemblySetting D p K Lk T →
    (∀ Y ⊆ p.B 0, Y.card = K → ∃ X ⊆ p.A 0, ∃ Lo, IsXYLinkage (p.S 0) X Y Lo ∧ Lo.card = K) ∧
    (∀ X ⊆ p.A (2 * assemblyQ K), X.card = K → ∃ Y ⊆ p.B (2 * assemblyQ K), ∃ Lo,
      IsXYLinkage (p.S (2 * assemblyQ K)) X Y Lo ∧ Lo.card = K)

/-- Proof of `lem:s3-assembly`, lines 8758-8760: "Using `lem:s3-parts`(iii), we concatenate these buffer paths,
the marks, and their incoming and outgoing linkage paths, and we obtain disjoint rows `U_1, …, U_K` from
`A(R_0)` to `B(R_q)`, with `U_z ∩ C_i = μ^i_z`. Each row traverses the clusters in the order of the path, and
its segment between two clusters lies in the part between them. Consequently, a connection of `C_i` from
`μ^i_x` to `μ^i_{x+1}` meets `U_x` only at its start, `U_{x+1}` only at its end, and no other row."
Formalization: from the marks `μ` and the buffer paths `Bp` (`AssemblyBufferPaths`), rows with the properties
`AssemblyRows` exist. -/
def lem_s3_assembly.step_rows : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (K : ℕ) (Lk : ℕ → Finset (List V))
    (T : ℕ → List V) (em ep : ℕ → List V → V) (μ Bp : ℕ → ℕ → List V),
    AssemblySetting D p K Lk T → (∀ i ∈ Finset.Icc 1 (assemblyQ K), IsEndMaps p i (Lk i) (em i) (ep i)) →
    AssemblyMarks K Lk μ → AssemblyBufferPaths p K em ep μ Bp →
    ∃ U : ℕ → List V, AssemblyRows p K T μ U

/-- Proof of `lem:s3-assembly`, lines 8801-8804: "The row segments are well defined, since the start of each
of them lies in an earlier cluster than its end. The connections lie in distinct clusters and meet the rows
only at their prescribed ends, and so `Z_y` is a path. Moreover, `Z_y` lies in the part from `C_{i(y,1)}` to
`C_{i(y,K-1)}`. These parts are disjoint and ordered by `y`, and hence the columns are disjoint and ordered
along every row."

Formalization: rows `U` as in `AssemblyRows`, the selection `i(y,x) = sel y x` of clusters whose clean
columns meet their marks in increasing order, the connections `J y x` (`AssemblyConnections`), and the
columns `Z_y = assemblyColumn U (J y) K`. Claimed: `en(J_{y,x-1})` precedes `st(J_{y,x})` on `U_x`; `Z_y` is a
path of `D_{2i(y,1)-1, 2i(y,K-1)-1}`; the columns are pairwise disjoint; and along every row `U_x`, every
vertex shared with `Z_y` precedes every vertex shared with `Z_{y'}` for `y < y'`. -/
def lem_s3_assembly.step_columns : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (K : ℕ) (Lk : ℕ → Finset (List V))
    (T : ℕ → List V) (μ : ℕ → ℕ → List V) (U : ℕ → List V) (sel : ℕ → ℕ → ℕ) (J : ℕ → ℕ → List V),
    AssemblySetting D p K Lk T → AssemblyMarks K Lk μ → AssemblyRows p K T μ U →
    AssemblySelection K sel →
    (∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1),
      MeetsInOrder (T (sel y x)) (fun z => listGraph (μ (sel y x) z)) K) →
    AssemblyConnections T μ sel J K →
    (∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 2 (K - 1),
      ∃ s t, EndsAt (J y (x - 1)) s ∧ StartsAt (J y x) t ∧ Precedes (U x) s t) ∧
    (∀ y ∈ Finset.Icc 1 K,
      IsPath (p.part (2 * sel y 1 - 1) (2 * sel y (K - 1) - 1)) (assemblyColumn U (J y) K)) ∧
    (∀ y ∈ Finset.Icc 1 K, ∀ y' ∈ Finset.Icc 1 K, y ≠ y' →
      Disjoint (assemblyColumn U (J y) K).toFinset (assemblyColumn U (J y') K).toFinset) ∧
    (∀ x ∈ Finset.Icc 1 K, ∀ y y', 1 ≤ y → y < y' → y' ≤ K →
      ∀ a ∈ assemblyColumn U (J y) K, a ∈ U x → ∀ c ∈ assemblyColumn U (J y') K, c ∈ U x →
        Precedes (U x) a c)

/-- Proof of `lem:s3-assembly`, lines 8806-8808: "The intersection of `Z_y` with `U_1` is its first vertex, its
intersection with `U_K` is its last vertex, and its intersection with `U_x`, for `2 ≤ x ≤ K-1`, is the path
`U^y_x`. These intersections occur along `Z_y` in the order of the rows. Hence, the rows `U_1, …, U_K` and the
columns `Z_1, …, Z_K` satisfy conditions (W1)-(W3) of `def:s3-grid`, and they form an acyclic grid of size `K`
in `D(𝓢,𝓟)` rooted in `(𝓢,𝓟)`, as desired." Formalization of the first two sentences (same hypotheses as
`step_columns`); the intersections are subgraph intersections, a single vertex being the trivial path
`[s]`; `U^y_x = segBetween (U x) (J y (x-1)) (J y x)`. The last sentence is the conclusion of the lemma. -/
def lem_s3_assembly.step_grid : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (K : ℕ) (Lk : ℕ → Finset (List V))
    (T : ℕ → List V) (μ : ℕ → ℕ → List V) (U : ℕ → List V) (sel : ℕ → ℕ → ℕ) (J : ℕ → ℕ → List V),
    AssemblySetting D p K Lk T → AssemblyMarks K Lk μ → AssemblyRows p K T μ U →
    AssemblySelection K sel →
    (∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 (K - 1),
      MeetsInOrder (T (sel y x)) (fun z => listGraph (μ (sel y x) z)) K) →
    AssemblyConnections T μ sel J K →
    ∀ y ∈ Finset.Icc 1 K,
      (∃ s, StartsAt (assemblyColumn U (J y) K) s ∧
        (listGraph (U 1)).inter (listGraph (assemblyColumn U (J y) K)) = listGraph [s]) ∧
      (∃ t, EndsAt (assemblyColumn U (J y) K) t ∧
        (listGraph (U K)).inter (listGraph (assemblyColumn U (J y) K)) = listGraph [t]) ∧
      (∀ x ∈ Finset.Icc 2 (K - 1), (listGraph (U x)).inter (listGraph (assemblyColumn U (J y) K)) =
        listGraph (segBetween (U x) (J y (x - 1)) (J y x))) ∧
      MeetsInOrder (assemblyColumn U (J y) K) (fun x => listGraph (U x)) K

/-- `fig:s3-marks` (caption, lines 8713-8722): "Tracks, marks, and connections of one active cluster `C_i` in
the proof of `lem:s3-assembly`, with `8` tracks, `5` kept tracks, and `3` marks in place of `w_K`, `K²`, and
`K`. The numbers are the positions in the orders of `B(R_{i-1})` (left) and `A(R_i)` (right). ... The tracks
appear from top to bottom in the order in which the clean column `T_i` (light red) meets them ... On the kept
tracks (blue), which form `F_i`, the maps `e⁻` and `e⁺` induce the same order `<_i`, and so two kept tracks
cross on the left exactly when they cross on the right. Along `T_i`, the kept tracks have the positions
`3,1,6,2,5` in `B(R_{i-1})`, and the increasing subsequence `1,2,5` gives the marks `μ^i_1 <_i μ^i_2 <_i μ^i_3`
(thick blue). Hence, the direction of `C_i` is increasing, and no two marks cross. ... In the proof,
`lem:erdos-szekeres` gives `K²` kept tracks since `w_K > (K²-1)²`, and then `K` marks since `K² > (K-1)²`. The
positions are sample data, and the shapes are schematic."

Formalization of the sample data, read from the drawing commands of the figure (lines 8683-8709; the LaTeX
comment above the drawing is not used). The clean column `T_i` (lines 8683-8685) descends through the track
heights `3.15, 2.70, …, 0`, so it meets the tracks `t = 1, …, 8` drawn at the heights `0.45(8-t)` (lines
8689-8696) in the order `1, …, 8`. Each track is drawn from the vertex of `B(R_{i-1})` at the height
`0.45(8-k)` labelled `k` (lines 8704-8709) to the vertex of `A(R_i)` at a height `0.45(8-k')` labelled `k'`,
which gives the `e⁻` positions `3,4,1,6,7,2,5,8` and the `e⁺` positions `5,1,2,8,3,4,7,6` of the tracks
`1, …, 8`. The kept tracks (styles `tkept` and `tmark`) are `{1,3,4,6,7}`, and the marks (style `tmark`,
labelled `μ^i_1, μ^i_2, μ^i_3` at lines 8697-8699) are the tracks `3, 6, 7`. Claimed: on the kept tracks
`e⁻` and `e⁺` induce the same order; two kept tracks cross on the left (their `T_i`-order and `e⁻`-order
differ) iff they cross on the right; along `T_i` the kept tracks have the `e⁻` positions `3,1,6,2,5`; the
marks have `e⁻` positions `1,2,5` and are met by `T_i` in the order of `<_i` (increasing direction, no two
marks cross); the counts are `8`, `5`, `3`. The last sentence of the caption is
`lem_s3_assembly.param_es`.

Caption sentences not formalized on the sample data: "Each track `ρ` is drawn together with the paths `ρ⁻`
from `e⁻(ρ)` and `ρ⁺` to `e⁺(ρ)`" describes the drawing (`e⁻`, `e⁺` are defined at lines 8656-8658; that they
are bijections is `lem_s3_assembly.step_ends`); "`T_i` meets each of them in a path" is the definition of a
clean column (`IsCleanColumn`); and "The connections (red) are the segments of `T_i` between consecutive
marks, and they meet the marks only at their ends but may meet other tracks, kept or discarded (gray)" is
the general claim `lem_s3_assembly.step_connections` (with `par_s3_between`), whose "may meet other tracks"
asserts nothing. The figure's data are positions only, with no vertices, so these sentences have no
instance on the data. -/
def fig_s3_marks : Prop :=
  let em : ℕ → ℕ := fun t => [0, 3, 4, 1, 6, 7, 2, 5, 8].getD t 0
  let ep : ℕ → ℕ := fun t => [0, 5, 1, 2, 8, 3, 4, 7, 6].getD t 0
  let kept : Finset ℕ := {1, 3, 4, 6, 7}
  let marks : Finset ℕ := {3, 6, 7}
  (∀ s ∈ kept, ∀ t ∈ kept, (em s < em t ↔ ep s < ep t)) ∧
  (∀ s ∈ kept, ∀ t ∈ kept, s < t → (em t < em s ↔ ep t < ep s)) ∧
  [1, 3, 4, 6, 7].map em = [3, 1, 6, 2, 5] ∧ [3, 6, 7].map em = [1, 2, 5] ∧
  marks ⊆ kept ∧ (∀ s ∈ marks, ∀ t ∈ marks, (s < t ↔ em s < em t)) ∧
  (Finset.Icc 1 8).card = 8 ∧ kept.card = 5 ∧ marks.card = 3

/-- `fig:s3-column` (caption, lines 8783-8787): "A column `Z_y` (red) for `K = 3`, which uses the active
clusters `C_i` and `C_{i'}`, where `i = i(y,1)` and `i' = i(y,2)`. The rows `U_1`, `U_2`, and `U_3` are in blue,
and the buffers are shaded in a darker gray than the active clusters. The connection `J_{y,1}` in `C_i` passes
from `U_1` to `U_2`. The column then follows the segment `U^y_2` of `U_2` through the clusters in between, and
the connection `J_{y,2}` in `C_{i'}` passes from `U_2` to `U_3`. The rows are drawn straight, although the
buffers may reroute them while preserving their order."

Formalization, in the setting of the proof of `lem:s3-assembly` at `K = 3` (the hypotheses of
`lem_s3_assembly.step_grid` with `K = 3`), for every `y ∈ [3]`, with `C_i = S_{2i-1}`, `i = sel y 1` and
`i' = sel y 2`: the column is `Z_y = J_{y,1} · U^y_2 · J_{y,2}` (definition, lines 8794-8798); "`J_{y,1}` in
`C_i` passes from `U_1` to `U_2`": `J_{y,1}` is a path of `C_i` that starts on `U_1` and ends on `U_2`, and
likewise `J_{y,2}` is a path of `C_{i'}` from a vertex of `U_2` to a vertex of `U_3`; "the segment `U^y_2` of
`U_2` through the clusters in between": `U^y_2 = U_2[en(J_{y,1}), st(J_{y,2})]` with `en(J_{y,1})` preceding
`st(J_{y,2})` on `U_2`, and it is a path of the part `D_{2i-1, 2i'-1}` from `C_i` to `C_{i'}`. The first
sentence of the caption is this setting (`K = 3`, `i = i(y,1)`, `i' = i(y,2)`); the second and the last
describe the drawing. -/
def fig_s3_column : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (Lk : ℕ → Finset (List V))
    (T : ℕ → List V) (μ : ℕ → ℕ → List V) (U : ℕ → List V) (sel : ℕ → ℕ → ℕ) (J : ℕ → ℕ → List V),
    AssemblySetting D p 3 Lk T → AssemblyMarks 3 Lk μ → AssemblyRows p 3 T μ U →
    AssemblySelection 3 sel →
    (∀ y ∈ Finset.Icc 1 3, ∀ x ∈ Finset.Icc 1 2,
      MeetsInOrder (T (sel y x)) (fun z => listGraph (μ (sel y x) z)) 3) →
    AssemblyConnections T μ sel J 3 →
    ∀ y ∈ Finset.Icc 1 3,
      assemblyColumn U (J y) 3 = concat (concat (J y 1) (segBetween (U 2) (J y 1) (J y 2))) (J y 2) ∧
      (IsPath (p.S (2 * sel y 1 - 1)) (J y 1) ∧ (∃ s ∈ U 1, StartsAt (J y 1) s) ∧
        ∃ t ∈ U 2, EndsAt (J y 1) t) ∧
      (IsPath (p.S (2 * sel y 2 - 1)) (J y 2) ∧ (∃ s ∈ U 2, StartsAt (J y 2) s) ∧
        ∃ t ∈ U 3, EndsAt (J y 2) t) ∧
      (∃ s t, EndsAt (J y 1) s ∧ StartsAt (J y 2) t ∧ Precedes (U 2) s t ∧
        segBetween (U 2) (J y 1) (J y 2) = subpath (U 2) s t) ∧
      IsPath (p.part (2 * sel y 1 - 1) (2 * sel y 2 - 1)) (segBetween (U 2) (J y 1) (J y 2))

end Paper.Statements
