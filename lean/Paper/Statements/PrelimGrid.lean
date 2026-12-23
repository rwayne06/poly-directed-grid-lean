import Paper.Defs.PrelimWL

/-!
# Claims of Sections 3.5-3.7 (`sec:prelim-expansions`, `sec:prelim-dtw`, `sec:prelim-grid`,
lines 3738-4040)

Expansions and the digraph `H(w,ℓ)`, directed treewidth and the result that starts Stage 1
(`prop:linked-path`, with `rem:clms`), butterfly minors, the cylindrical grid, and the lower bound
`prop:grid-lower-bound`.
-/

namespace Paper.Statements

open Paper.Defs

/-! ## Section 3.5: expansions and `H(w,ℓ)` -/

/-- Line 3765, the reason given: "since its three classes of arcs are disjoint". Formalization: for
`w, ℓ ≥ 1` (`def:Hwl`) and every choice of the bijections `χ_j` (given by `σ`), the arc set of `H(w,ℓ)`
is the union of the three classes of `def:Hwl` (`HwlArcsIn`, `HwlArcsChi`, `HwlArcsRet`), which are
pairwise disjoint and have `(ℓ+1)w²`, `ℓw` and `w²` arcs. -/
def sec_prelim_expansions.Hwl_counts.classes : Prop :=
  ∀ (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w)), 1 ≤ w → 1 ≤ ℓ →
    (Hwl w ℓ σ).arcs = HwlArcsIn w ℓ ∪ HwlArcsChi w ℓ σ ∪ HwlArcsRet w ℓ ∧
    Disjoint (HwlArcsIn w ℓ) (HwlArcsChi w ℓ σ) ∧ Disjoint (HwlArcsIn w ℓ) (HwlArcsRet w ℓ) ∧
    Disjoint (HwlArcsChi w ℓ σ) (HwlArcsRet w ℓ) ∧
    (HwlArcsIn w ℓ).card = (ℓ + 1) * w ^ 2 ∧ (HwlArcsChi w ℓ σ).card = ℓ * w ∧
    (HwlArcsRet w ℓ).card = w ^ 2

/-- Line 3765: "The digraph `H(w,ℓ)` has `2(ℓ+1)w` vertices and `(ℓ+1)w² + ℓw + w²` arcs, since its
three classes of arcs are disjoint." For `w, ℓ ≥ 1` and every choice of the bijections `χ_j`. -/
def sec_prelim_expansions.Hwl_counts : Prop :=
  ∀ (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w)), 1 ≤ w → 1 ≤ ℓ →
    (Hwl w ℓ σ).verts.card = 2 * (ℓ + 1) * w ∧
    (Hwl w ℓ σ).arcs.card = (ℓ + 1) * w ^ 2 + ℓ * w + w ^ 2

/-- `eq:Hwl-count` (lines 3766-3769): "Hence, since `w, ℓ ≥ 1`, we have
`k_{H(w,ℓ)} = 2(ℓ+1)w + (ℓ+2)w² + ℓw ≤ 4w²ℓ + 3w²ℓ + w²ℓ = 8w²ℓ`." All quantities are natural numbers
(no subtraction occurs). -/
def eq_Hwl_count : Prop :=
  ∀ (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w)), 1 ≤ w → 1 ≤ ℓ →
    kH (Hwl w ℓ σ) = 2 * (ℓ + 1) * w + (ℓ + 2) * w ^ 2 + ℓ * w ∧
    2 * (ℓ + 1) * w + (ℓ + 2) * w ^ 2 + ℓ * w ≤ 4 * w ^ 2 * ℓ + 3 * w ^ 2 * ℓ + w ^ 2 * ℓ ∧
    4 * w ^ 2 * ℓ + 3 * w ^ 2 * ℓ + w ^ 2 * ℓ = 8 * w ^ 2 * ℓ

/-- `lem:read-path` (lines 3773-3776): "Let `w, ℓ ≥ 1` be integers. An `H(w,ℓ)`-expansion in a digraph
`D` contains a path of well-linked sets of width `w` and length `ℓ` that is good in `D`."

Formalization: for every choice of the bijections `χ_j` (`σ`, line 3756) and every `H(w,ℓ)`-expansion
`(Z, R)` in `D`, there is a path of well-linked sets with clusters `S_0, …, S_ℓ` of width `w` in the
union `U` of the expansion (`expansionUnion`; reading of "contains", settled by the proof, line 3800:
"a path of well-linked sets ... in `U` that is good in `U`, and hence a good path in `D`") that is good
in `D`. Reading of `def:Hwl`: the sets `I_j`, `O_j` are the fixed vertex sets `HwlI w j`, `HwlO w j` of
`Hwl w ℓ σ`, and the bijections `χ_j` are given by `σ`. Any other choice of pairwise disjoint sets of
size `w` and of bijections gives a digraph isomorphic to `Hwl w ℓ σ` for some `σ` (label `I_j` and `O_j`
by `0, …, w−1`), and an `H`-expansion is an `H'`-expansion for an isomorphic `H'` after renaming the
indices of `Z` and `R`; so quantifying over all `σ` covers every choice. -/
def lem_read_path : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w))
    (Z : ℕ × Bool × ℕ → Digraph V) (R : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → List V),
    1 ≤ w → 1 ≤ ℓ → IsExpansion (Hwl w ℓ σ) D Z R →
    ∃ p : WLData V, IsWLPath (expansionUnion (Hwl w ℓ σ) Z R) p w 0 ℓ ∧ IsGoodWLPath D p w 0 ℓ

/-- Proof of `lem:read-path`, lines 3779-3781: "Let `Z_v` and `R_{uv}` be the subgraphs and paths of the
expansion, and let `U` be their union. For `0 ≤ j ≤ ℓ`, let `S_j` be the union of the subgraphs `Z_v`
with `v ∈ I_j ∪ O_j` and of the paths `R_{ab}` with `a ∈ I_j` and `b ∈ O_j`. The subgraphs
`S_0, …, S_ℓ` are the clusters of our path, and they are pairwise disjoint by `def:expansion`."
Formalization: `S_j = readCluster Z R w j` is a subgraph of `U` (tacit: "subgraphs"), and the `S_j`,
`0 ≤ j ≤ ℓ`, are pairwise disjoint. -/
def lem_read_path.step_clusters : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w))
    (Z : ℕ × Bool × ℕ → Digraph V) (R : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → List V),
    1 ≤ w → 1 ≤ ℓ → IsExpansion (Hwl w ℓ σ) D Z R →
    (∀ j, j ≤ ℓ → (readCluster Z R w j).IsSubgraph (expansionUnion (Hwl w ℓ σ) Z R)) ∧
    ∀ j j', j ≤ ℓ → j' ≤ ℓ → j ≠ j' → VDisjoint (readCluster Z R w j) (readCluster Z R w j')

/-- Proof of `lem:read-path`, line 3787 (the possibility of the choice): "We choose `A(S_0)` and `B(S_ℓ)`
arbitrarily such that `A(S_0)` has one vertex in each subgraph `Z_v` with `v ∈ I_0`, and `B(S_ℓ)` has one
vertex in each subgraph `Z_v` with `v ∈ O_ℓ`." -/
def lem_read_path.step_choose : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w))
    (Z : ℕ × Bool × ℕ → Digraph V) (R : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → List V),
    1 ≤ w → 1 ≤ ℓ → IsExpansion (Hwl w ℓ σ) D Z R →
    ∃ A₀ Bℓ : Finset V, HasOneIn A₀ Z (HwlI w 0) ∧ HasOneIn Bℓ Z (HwlO w ℓ)

/-- Proof of `lem:read-path`, lines 3782-3789: "For `j < ℓ`, we let `𝓟_j = {R_{bχ_j(b)} | b ∈ O_j}`,
`B(S_j) = st(𝓟_j)`, `A(S_{j+1}) = en(𝓟_j)`. We choose `A(S_0)` and `B(S_ℓ)` [as in
`lem_read_path.step_choose`]. Thus, since each `χ_j` is a bijection, every `A(S_j)` has one vertex in
each subgraph `Z_v` with `v ∈ I_j`, and every `B(S_j)` has one vertex in each subgraph `Z_v` with
`v ∈ O_j`. By `def:expansion` and by the choice of the clusters, the linkages `𝓟_j` are pairwise
disjoint, and their paths meet the clusters only in their end vertices."

Formalization: for `p = readPath …` (the data defined in the proof): the interfaces have one vertex in
each `Z_v` of their class; each `𝓟_j` (`j < ℓ`) is a `B(S_j)`-`A(S_{j+1})`-linkage of order `w` in `U`
(implicit in "`𝓟_j = {R_{bχ_j(b)} | b ∈ O_j}`" with `|O_j| = w`); the `𝓟_j` are pairwise disjoint; and
their paths meet the clusters `S_0, …, S_ℓ` only in their end vertices. -/
def lem_read_path.step_linkages : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w))
    (Z : ℕ × Bool × ℕ → Digraph V) (R : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → List V)
    (A₀ Bℓ : Finset V),
    1 ≤ w → 1 ≤ ℓ → IsExpansion (Hwl w ℓ σ) D Z R →
    HasOneIn A₀ Z (HwlI w 0) → HasOneIn Bℓ Z (HwlO w ℓ) →
    ∀ p, p = readPath Z R w ℓ σ A₀ Bℓ →
      (∀ j, j ≤ ℓ → HasOneIn (p.A j) Z (HwlI w j) ∧ HasOneIn (p.B j) Z (HwlO w j)) ∧
      (∀ j, j < ℓ →
        IsXYLinkage (expansionUnion (Hwl w ℓ σ) Z R) (p.B j) (p.A (j + 1)) (p.P j) ∧
        (p.P j).card = w) ∧
      (∀ j j', j < ℓ → j' < ℓ → j ≠ j' → Disjoint (linkVerts (p.P j)) (linkVerts (p.P j'))) ∧
      (∀ j, j < ℓ → ∀ Q ∈ p.P j, MeetsOnlyInEnds Q (clusterVerts p 0 ℓ))

/-- Proof of `lem:read-path`, line 3792 (existence part): "For a pair of vertices `x ∈ Z_a` and
`y ∈ Z_b`, where `a ∈ I_j` and `b ∈ O_j`, we choose a path `Q` in `Z_a` from `x` to `st(R_{ab})` and a
path `Q'` in `Z_b` from `en(R_{ab})` to `y`, which exist since `Z_a` and `Z_b` are strongly connected."
Stated for every arc `ab` of any digraph `H` with an `H`-expansion, since line 3799 applies "the same
construction to the paths `R_{vu}`" of the arcs from `O_ℓ` to `I_0`. -/
def lem_read_path.step_route_exists : Prop :=
  ∀ (V W : Type) [DecidableEq V] [DecidableEq W] (H : Digraph W) (D : Digraph V)
    (Z : W → Digraph V) (R : W × W → List V), IsExpansion H D Z R → ∀ e ∈ H.arcs,
    (∀ x ∈ (Z e.1).verts, ∃ Q, IsPath (Z e.1) Q ∧ StartsAt Q x ∧ ∃ s, EndsAt Q s ∧ StartsAt (R e) s) ∧
    (∀ y ∈ (Z e.2).verts, ∃ Q', IsPath (Z e.2) Q' ∧ EndsAt Q' y ∧ ∃ t, EndsAt (R e) t ∧ StartsAt Q' t)

/-- Proof of `lem:read-path`, lines 3793-3795: "Then we route `x` to `y` along the walk
`Q · R_{ab} · Q'`. Since `Z_a` and `Z_b` are disjoint and `R_{ab}` meets them only in its end vertices,
two of the paths `Q`, `R_{ab}`, and `Q'` meet only if they are consecutive, and then only in their
common end vertex. Thus, this walk is a path in `S_j`."

Formalization (for any arc `e = ab` of any `H`, as in `lem_read_path.step_route_exists`): the walk
`Q · R_e · Q'` is a path of the digraph `Z_a ∪ R_e ∪ Z_b` (which is a subgraph of `S_j` when
`a ∈ I_j, b ∈ O_j`, and of `U` in general). -/
def lem_read_path.step_route : Prop :=
  ∀ (V W : Type) [DecidableEq V] [DecidableEq W] (H : Digraph W) (D : Digraph V)
    (Z : W → Digraph V) (R : W × W → List V), IsExpansion H D Z R → ∀ e ∈ H.arcs,
    ∀ Q Q', IsPath (Z e.1) Q → IsPath (Z e.2) Q' →
      (∃ s, EndsAt Q s ∧ StartsAt (R e) s) → (∃ t, EndsAt (R e) t ∧ StartsAt Q' t) →
      IsPath (((Z e.1).union (listGraph (R e))).union (Z e.2)) (concat (concat Q (R e)) Q')

/-- Proof of `lem:read-path`, line 3796: "Different pairs use distinct subgraphs `Z_v` and distinct
paths of the expansion, and each `R_{ab}` meets the subgraphs `Z_v` only in its two end vertices
(`def:expansion`), so the routes of different pairs are disjoint."

Formalization: for arcs `e = ab` and `f = a'b'` of `H` with four distinct ends in the pattern of two
different pairs (`a ≠ a'`, `b ≠ b'`, `a ≠ b'`, `b ≠ a'`; for `a, a' ∈ I_j` and `b, b' ∈ O_j` the last two
hold automatically), the routes `Q · R_e · Q'` and `Q₁ · R_f · Q₁'` with `Q, Q', Q₁, Q₁'` paths in
`Z_a, Z_b, Z_{a'}, Z_{b'}` have no common vertex. -/
def lem_read_path.step_routes_disjoint : Prop :=
  ∀ (V W : Type) [DecidableEq V] [DecidableEq W] (H : Digraph W) (D : Digraph V)
    (Z : W → Digraph V) (R : W × W → List V), IsExpansion H D Z R →
    ∀ e ∈ H.arcs, ∀ f ∈ H.arcs, e.1 ≠ f.1 → e.2 ≠ f.2 → e.1 ≠ f.2 → e.2 ≠ f.1 →
    ∀ Q Q' Q₁ Q₁', IsPath (Z e.1) Q → IsPath (Z e.2) Q' → IsPath (Z f.1) Q₁ → IsPath (Z f.2) Q₁' →
      Disjoint (concat (concat Q (R e)) Q').toFinset (concat (concat Q₁ (R f)) Q₁').toFinset

/-- Proof of `lem:read-path`, lines 3791 and 3797: "To link in `S_j` a subset of `A(S_j)` to a subset of
`B(S_j)` of the same size, we pair the vertices of the two subsets arbitrarily. ... Hence, every cluster
`S_j` has disjoint interfaces `A(S_j)` and `B(S_j)` of size `w`, and `A(S_j)` is well-linked to `B(S_j)`
in `S_j`, as required." (For `p = readPath …`, `0 ≤ j ≤ ℓ`.) -/
def lem_read_path.step_cluster_wl : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w))
    (Z : ℕ × Bool × ℕ → Digraph V) (R : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → List V)
    (A₀ Bℓ : Finset V),
    1 ≤ w → 1 ≤ ℓ → IsExpansion (Hwl w ℓ σ) D Z R →
    HasOneIn A₀ Z (HwlI w 0) → HasOneIn Bℓ Z (HwlO w ℓ) →
    ∀ p, p = readPath Z R w ℓ σ A₀ Bℓ → ∀ j, j ≤ ℓ →
      p.A j ⊆ (p.S j).verts ∧ p.B j ⊆ (p.S j).verts ∧ Disjoint (p.A j) (p.B j) ∧
      (p.A j).card = w ∧ (p.B j).card = w ∧ WellLinkedTo (p.S j) (p.A j) (p.B j)

/-- Proof of `lem:read-path`, line 3799: "Since `H(w,ℓ)` has an arc `vu` for all `v ∈ O_ℓ` and
`u ∈ I_0`, we can apply the same construction to the paths `R_{vu}` instead of the paths `R_{ab}`, and
we obtain that `B(S_ℓ)` is well-linked to `A(S_0)` in `U`." (For `p = readPath …`.) -/
def lem_read_path.step_good : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w))
    (Z : ℕ × Bool × ℕ → Digraph V) (R : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → List V)
    (A₀ Bℓ : Finset V),
    1 ≤ w → 1 ≤ ℓ → IsExpansion (Hwl w ℓ σ) D Z R →
    HasOneIn A₀ Z (HwlI w 0) → HasOneIn Bℓ Z (HwlO w ℓ) →
    ∀ p, p = readPath Z R w ℓ σ A₀ Bℓ →
      WellLinkedTo (expansionUnion (Hwl w ℓ σ) Z R) (p.B ℓ) (p.A 0)

/-! ## Section 3.6: directed treewidth -/

/-- `def:dtw` (line 3815), well-definedness: "The directed treewidth `dtw(D)` is the minimum width of an
arboreal decomposition of `D`." Formalization: for `D` with a vertex, the minimum exists and is the
value `dtw D` of the definition (an infimum in `ℤ`): some arboreal decomposition has width `dtw D`, and
every arboreal decomposition has width at least `dtw D`. -/
def def_dtw.wd : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), D.verts.Nonempty →
    (∃ Y Θ Ω, IsArborealDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω = dtw D) ∧
    ∀ Y Θ Ω, IsArborealDecomp D Y Θ Ω → dtw D ≤ decompWidth Y Θ Ω

/-- `fig:normal` (caption, line 3880): "(a) An arborescence `Y` with root `r`, an arc `e` (blue) with
head `z`, and the subtree below `e` (gray), which consists of `z` and its out-neighbors `y_1` and `y_2`."
Formalization on the drawn arborescence `figNormalY` (`r = 0`, `e = (0,2)`, `z = 2`, `y_1 = 3`,
`y_2 = 4`): it is an arborescence with root `0`, and the subtree below `e` is `{z, y_1, y_2}`, which is
`z` together with its out-neighbours. -/
def fig_normal.subtree : Prop :=
  IsArborescence figNormalY 0 ∧ subtreeBelow figNormalY (0, 2) = {2, 3, 4} ∧
    subtreeBelow figNormalY (0, 2) = insert 2 (figNormalY.verts.filter (fun y => (2, y) ∈ figNormalY.arcs))

/-- `fig:normal` (caption, lines 3883-3884): "The set `V_z` is `Θ_e`-normal, that is, `D` contains no
walk like the purple one ..., which avoids `Θ_e` (blue), starts and ends in `V_z`, and uses a vertex
outside `Θ_e ∪ V_z`. In other words, every walk that leaves `V_z` and returns to it meets `Θ_e`."

Formalization of the reformulation: for `Θ, Ω ⊆ V(D)` with `Ω ∩ Θ = ∅`, `Ω` is `Θ`-normal iff every walk
of `D` that starts and ends in `Ω` and has a vertex outside `Ω` ("leaves `V_z` and returns to it") has a
vertex in `Θ`. -/
def fig_normal.reformulation : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Θ Ω : Finset V), Θ ⊆ D.verts → Ω ⊆ D.verts →
    Disjoint Ω Θ →
    (IsNormal D Θ Ω ↔ ∀ W, IsWalk D W → (∃ x ∈ Ω, StartsAt W x) → (∃ y ∈ Ω, EndsAt W y) →
      (∃ u ∈ W, u ∉ Ω) → ∃ t ∈ W, t ∈ Θ)

/-- `fig:normal` (caption, line 3885): "Hence, every cycle of `D - Θ_e` that meets `V_z` lies in `V_z`,
as used in the proof of `prop:cycle-packing`." Formalization: for every `Θ`-normal set `Ω`, every cycle
of `D - Θ` with a vertex in `Ω` has all its vertices in `Ω`. -/
def fig_normal.cycle_in_normal : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Θ Ω : Finset V), IsNormal D Θ Ω →
    ∀ C, IsCycle (D.deleteVerts Θ) C → (∃ v ∈ C, v ∈ Ω) → ∀ v ∈ C, v ∈ Ω

/-- `prop:linked-path` (lines 3896-3899), cited from [CLMS22, theorems 2.17 and 2.23], combined as in
[CLNS26, Proposition 3.5]: "Let `N ≥ 2` be an integer. If `dtw(D) ≥ 3(N+1)(⌊N/2⌋+1) - 4`, then `D`
contains a path `P` and a linked set `A` in `D` with `A ⊆ V(P)` and `|A| = N`."

Formalization: the threshold is computed in `ℤ` (`⌊N/2⌋ = N / 2` in `ℕ`); `P` is a path of `D`. -/
def prop_linked_path : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (N : ℕ), 2 ≤ N →
    3 * ((N : ℤ) + 1) * (((N / 2 : ℕ) : ℤ) + 1) - 4 ≤ dtw D →
    ∃ (P : List V) (A : Finset V), IsPath D P ∧ IsLinkedSet D A ∧ A ⊆ P.toFinset ∧ A.card = N

/-- `rem:clms` (line 3902), first part: "The `Z`-guarded sets ... of [CLMS22, definitions 2.2, 2.3 and
2.5] are the `Z`-normal sets (required to be disjoint from `Z`) ... of `def:dtw`." Formalization: for
`Z, S ⊆ V(D)`, `S` is `Z`-guarded in the sense of CLMS22 iff it is `Z`-normal (`IsNormal`, which
includes `S ∩ Z = ∅`). -/
def rem_clms.guarded_iff_normal : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Z S : Finset V), Z ⊆ D.verts → S ⊆ D.verts →
    (CLMS22.IsGuarded D Z S ↔ IsNormal D Z S)

/-- `rem:clms` (line 3902), the arborescences underlying "the ... arboreal decompositions ... of
[CLMS22, definitions 2.2, 2.3 and 2.5] are the ... arboreal decompositions ... of `def:dtw`": an
arborescence with root `r₀` in the sense of CLMS22 (an orientation of a tree with paths from the root)
is the same as one in the sense of `def:dtw`. -/
def rem_clms.arborescence_iff : Prop :=
  ∀ (R : Digraph ℕ) (r₀ : ℕ), CLMS22.IsArborescence R r₀ ↔ IsArborescence R r₀

/-- `rem:clms` (line 3903): "Moreover, the relation `r > e` used in these definitions means that `r`
lies in the subtree below `e`." (For an arborescence `R`, an arc `e` and a vertex `r` of `R`.) -/
def rem_clms.gt_iff_subtree : Prop :=
  ∀ (R : Digraph ℕ) (r₀ : ℕ), IsArborescence R r₀ → ∀ e ∈ R.arcs, ∀ r ∈ R.verts,
    (CLMS22.GtArc R r e ↔ r ∈ subtreeBelow R e)

/-- `rem:clms` (line 3902): "The ... arboreal decompositions ... of [CLMS22, definitions 2.2, 2.3 and
2.5] are the ... arboreal decompositions ... of `def:dtw`." -/
def rem_clms.arboreal_iff : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (R : Digraph ℕ) (X : ℕ × ℕ → Finset V)
    (W : ℕ → Finset V), CLMS22.IsArborealDecomp D R X W ↔ IsArborealDecomp D R X W

/-- `rem:clms` (line 3902): "The ... width ... of [CLMS22, Definition 2.5] [is the] width ... of
`def:dtw`": for an arboreal decomposition, the width in the sense of CLMS22 ("the least integer `k`
such that ... `width(r) ≤ k + 1`") is `decompWidth`. -/
def rem_clms.width_eq : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (R : Digraph ℕ) (X : ℕ × ℕ → Finset V)
    (W : ℕ → Finset V), IsArborealDecomp D R X W → CLMS22.IsWidth R X W (decompWidth R X W)

/-- `rem:clms` (line 3902): "The ... directed treewidth of [CLMS22, Definition 2.5] [is the] directed
treewidth of `def:dtw`." Formalization: for `D` with a vertex (CLMS22 defines no value for the empty
digraph, which has no arboreal decomposition), `dtw D` is the least integer `k` such that `D` has an
arboreal decomposition of width `k` in the sense of CLMS22. -/
def rem_clms.dtw_eq : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), D.verts.Nonempty → CLMS22.IsDtw D (dtw D)

/-- `rem:clms` (line 3904): "The well-linked sets of [CLMS22, Definition 2.8], like those of [CLNS26,
Definition 3.4], are our linked sets." (For `A ⊆ V(D)`, as in both definitions.) -/
def rem_clms.wl_iff_linked : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V), A ⊆ D.verts →
    (CLMS22.IsWellLinked D A ↔ IsLinkedSet D A) ∧ (CLNS26.IsWellLinked D A ↔ IsLinkedSet D A)

/-- `rem:clms` (line 3907): "A nice arboreal decomposition in the sense of [CLMS22, Definition 2.4] is
in particular an arboreal decomposition" (in the sense of `def:dtw`). -/
def rem_clms.nice_is_arboreal : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (R : Digraph ℕ) (X : ℕ × ℕ → Finset V)
    (W : ℕ → Finset V), CLMS22.IsNiceArborealDecomp D R X W → IsArborealDecomp D R X W

/-- `rem:clms` (lines 3906 and 3908): with `g(N) = (N+1)(⌊N/2⌋+1) - 1` (`clmsG`),
"`3g(N) - 2 = 3(N+1)(⌊N/2⌋+1) - 5`". Computed in `ℤ`, for every natural number `N`. -/
def rem_clms.width_arith : Prop :=
  ∀ N : ℕ, 3 * (clmsG N : ℤ) - 2 = 3 * ((N : ℤ) + 1) * (((N / 2 : ℕ) : ℤ) + 1) - 5

/-- `rem:clms` (line 3908): "By [CLMS22, Theorem 2.17] with `k = g(N)`, the digraph `D` has either a nice
arboreal decomposition of width at most `3g(N)-2 = 3(N+1)(⌊N/2⌋+1)-5` or a set of `2g(N)-1` vertices
that is `(g(N)-1, g(N)-1)`-linked in the sense of [CLMS22, Definition 2.16]."

Formalization: for `N ≥ 2` (the range of `prop:linked-path`) and `D` with a vertex (a reading: CLMS22's
statement presupposes a digraph with a vertex, see `Paper.Cited.CLMS22_thm_2_17`); widths in the sense
of CLMS22 (`CLMS22.IsWidth`). The ℕ-subtractions `2g(N) - 1` and `g(N) - 1` are not truncated, as
`g(N) ≥ 5`. -/
def rem_clms.dichotomy : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (N : ℕ), 2 ≤ N → D.verts.Nonempty →
    (∃ R X W, CLMS22.IsNiceArborealDecomp D R X W ∧
      ∃ k₀ : ℤ, CLMS22.IsWidth R X W k₀ ∧ k₀ ≤ 3 * (clmsG N : ℤ) - 2) ∨
    ∃ T, T ⊆ D.verts ∧ T.card = 2 * clmsG N - 1 ∧ CLMS22.IsKRLinked D T (clmsG N - 1) (clmsG N - 1)

/-- `rem:clms` (line 3909): "The hypothesis of `prop:linked-path` excludes the first case": if
`N ≥ 2` and `dtw(D) ≥ 3(N+1)(⌊N/2⌋+1) - 4`, then `D` has no nice arboreal decomposition (in the sense of
CLMS22) of width at most `3g(N) - 2`. -/
def rem_clms.exclude : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (N : ℕ), 2 ≤ N →
    3 * ((N : ℤ) + 1) * (((N / 2 : ℕ) : ℤ) + 1) - 4 ≤ dtw D →
    ¬ ∃ R X W, CLMS22.IsNiceArborealDecomp D R X W ∧
      ∃ k₀ : ℤ, CLMS22.IsWidth R X W k₀ ∧ k₀ ≤ 3 * (clmsG N : ℤ) - 2

/-- `rem:clms` (line 3910): "In the second case, [CLMS22, Theorem 2.23] with `k = N` gives us the path
`P` and the linked set `A` of `prop:linked-path`." Formalization: for `N ≥ 2`, if `D` has a
`(g(N)-1, g(N)-1)`-linked set of `2g(N) - 1` vertices, then `D` contains a path `P` and a linked set `A`
in `D` with `A ⊆ V(P)` and `|A| = N`. -/
def rem_clms.second_case : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (N : ℕ), 2 ≤ N →
    (∃ T, T ⊆ D.verts ∧ T.card = 2 * clmsG N - 1 ∧
      CLMS22.IsKRLinked D T (clmsG N - 1) (clmsG N - 1)) →
    ∃ (P : List V) (A : Finset V), IsPath D P ∧ IsLinkedSet D A ∧ A ⊆ P.toFinset ∧ A.card = N

/-! ## Section 3.7: butterfly minors and the cylindrical grid -/

/-- `fig:butterfly` (caption, lines 3968-3970): "Butterfly contraction of the arc `uv` (red) of a digraph
`F` (left), where `uv` is the only arc of `F` leaving `u` but not the only arc of `F` entering `v`. The
arc `uv` is deleted, the vertices `u` and `v` are identified into a new vertex `x` (red), and every other
arc of `F` with an end in `{u,v}` gets `x` as this end. The two arcs `cu` and `cv` (blue) become two
parallel arcs from `c` to `x`, which are replaced by the single arc `cx` (blue) of the resulting digraph
(right)."

Formalization on the drawn digraphs (`figButterflyF`, `figButterflyRes`; `c = 2`, `u = 5`, `v = 6`,
`x = 7`): `uv` is an arc, the only one leaving `u` and not the only one entering `v`; the identification
(`mergeInto u v`, which keeps the name `u` for the new vertex) sends `cu` and `cv` to the same pair; and
the butterfly contraction of `uv` is isomorphic to the right digraph. -/
def fig_butterfly : Prop :=
  ∃ h : (5, 6) ∈ figButterflyF.arcs,
    (∀ e ∈ figButterflyF.arcs, e.1 = 5 → e = (5, 6)) ∧
    ¬ (∀ e ∈ figButterflyF.arcs, e.2 = 6 → e = (5, 6)) ∧
    (mergeInto 5 6 2, mergeInto 5 6 5) = (mergeInto 5 6 2, mergeInto 5 6 6) ∧
    IsIso (contract figButterflyF 5 6 h) figButterflyRes

/-- `par:butterfly-compose` (lines 3974-3976), first sentence: "Allowing deletions of vertices and arcs
between butterfly contractions does not change the notion of `def:butterfly`." Formalization: `M` is a
butterfly minor of `D` iff a digraph isomorphic to `M` arises from `D` by a finite sequence of deletions
(passing to subgraphs) and butterfly contractions (`IsButterflyMinorOps`). -/
def par_butterfly_compose : Prop :=
  ∀ (V W : Type) [DecidableEq V] (M : Digraph W) (D : Digraph V),
    IsButterflyMinorOps M D ↔ IsButterflyMinor M D

/-- Justification of `par:butterfly-compose`, line 3979: "Indeed, a deletion that follows a butterfly
contraction can be made before it, by deleting the preimages of the deleted arcs or vertices instead."

Formalization: if `uv` satisfies the degree condition in `F` and `G'` is a subgraph of the contraction
that keeps the new vertex (represented by `u`), then there is a subgraph `F'` of `F` that still contains
`uv`, in which `uv` still satisfies the degree condition, and whose butterfly contraction of `uv` is
`G'`. -/
def par_butterfly_compose.step_swap : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (u v : V) (h : (u, v) ∈ F.arcs),
    IsContractibleArc F u v → ∀ G' : Digraph V, G'.IsSubgraph (contract F u v h) → u ∈ G'.verts →
    ∃ (F' : Digraph V) (h' : (u, v) ∈ F'.arcs),
      F'.IsSubgraph F ∧ IsContractibleArc F' u v ∧ contract F' u v h' = G'

/-- Justification of `par:butterfly-compose`, line 3980: "If the new vertex of the contraction is deleted,
then we delete both of its preimage vertices and omit the contraction." Formalization: a subgraph `G'`
of the contraction that does not contain the new vertex (represented by `u`) is a subgraph of
`F - {u, v}`. -/
def par_butterfly_compose.step_delete_new : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (u v : V) (h : (u, v) ∈ F.arcs),
    ∀ G' : Digraph V, G'.IsSubgraph (contract F u v h) → u ∉ G'.verts → G'.IsSubgraph (F.deleteVerts {u, v})

/-- Justification of `par:butterfly-compose`, line 3981: "Since deletions preserve the degree condition
of every contraction that is not omitted, we can repeat this exchange and move all deletions to the
beginning." Formalization: every finite sequence of deletions and butterfly contractions from `F` to `G`
can be replaced by passing to a subgraph `F'` of `F` followed by butterfly contractions from `F'` to
`G`. -/
def par_butterfly_compose.step_iterate : Prop :=
  ∀ (V : Type) [DecidableEq V] (F G : Digraph V), ButterflyOps F G →
    ∃ F', F'.IsSubgraph F ∧ ButterflyContracts F' G

/-- Tacit step of the transitivity in `par:butterfly-compose` (line 3976): butterfly minors are invariant
under isomorphism of the host, so a butterfly minor `N` of a digraph `M` isomorphic to `G` is a
butterfly minor of `G` (the subgraph of `M` and the contractions are transported along the isomorphism).
Needed because the definition of butterfly minors is up to isomorphism. -/
def par_butterfly_compose.iso_transport : Prop :=
  ∀ (V W X : Type) [DecidableEq V] [DecidableEq W] (G : Digraph V) (M : Digraph W) (N : Digraph X),
    IsIso G M → IsButterflyMinor N M → IsButterflyMinor N G

/-- `par:butterfly-compose` (line 3976): "In particular, the relation of being a butterfly minor is
transitive." -/
def par_butterfly_compose.trans : Prop :=
  ∀ (V W X : Type) [DecidableEq V] [DecidableEq W] (D : Digraph V) (M : Digraph W) (N : Digraph X),
    IsButterflyMinor M D → IsButterflyMinor N M → IsButterflyMinor N D

/-- Line 3994: "Note that the path `P_j` meets the cycles in the order `C_1, …, C_k` if `j` is odd, and in
the order `C_k, …, C_1` if `j` is even." Formalization: for a cylindrical grid of order `k` with data
`C, P, v` and a list `q` describing the path `P_j`, the common vertices `v_{i,j}` of `P_j` with the cycles
occur along `q` in increasing order of `i` for odd `j` and in decreasing order for even `j`. -/
def sec_prelim_grid.path_order : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (k : ℕ) (C P : ℕ → Digraph V) (v : ℕ → ℕ → V),
    2 ≤ k → IsCylGridData F k C P v →
    ∀ j ∈ Finset.Icc 1 (2 * k), ∀ q, IsPath F q → P j = listGraph q →
    ∀ i ∈ Finset.Icc 1 k, ∀ i' ∈ Finset.Icc 1 k, i < i' →
      (j % 2 = 1 → Precedes q (v i j) (v i' j)) ∧ (j % 2 = 0 → Precedes q (v i' j) (v i j))

/-- Line 3995: "Since the cycles are pairwise disjoint, and so are the paths, the vertices `v_{i,j}` are
pairwise distinct." (`i ∈ [k]`, `j ∈ [2k]`.) -/
def sec_prelim_grid.vertices_distinct : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (k : ℕ) (C P : ℕ → Digraph V) (v : ℕ → ℕ → V),
    2 ≤ k → IsCylGridData F k C P v →
    ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 (2 * k), ∀ i' ∈ Finset.Icc 1 k,
      ∀ j' ∈ Finset.Icc 1 (2 * k), v i j = v i' j' → i = i' ∧ j = j'

/-- Line 3996: "Moreover, the grid has no other vertices, and its arcs are determined by the indices of
their ends." Formalization: `V(F) = {v_{i,j} | i ∈ [k], j ∈ [2k]}`, and `v_{i,j} v_{i',j'}` is an arc of
`F` iff `(i,j)(i',j')` is an arc of `G_k` (`cylGridArcs k`, the arcs listed in `def:cyl-grid`). -/
def sec_prelim_grid.no_other : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (k : ℕ) (C P : ℕ → Digraph V) (v : ℕ → ℕ → V),
    2 ≤ k → IsCylGridData F k C P v →
    F.verts = (Finset.Icc 1 k ×ˢ Finset.Icc 1 (2 * k)).image (fun t => v t.1 t.2) ∧
    ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 (2 * k), ∀ i' ∈ Finset.Icc 1 k,
      ∀ j' ∈ Finset.Icc 1 (2 * k), ((v i j, v i' j') ∈ F.arcs ↔ ((i, j), (i', j')) ∈ cylGridArcs k)

/-- Line 3997: "Hence, any two cylindrical grids of order `k` are isomorphic via the map that sends the
vertex `v_{i,j}` of one grid to the vertex `v_{i,j}` of the other." -/
def sec_prelim_grid.iso_unique : Prop :=
  ∀ (V W : Type) [DecidableEq V] [DecidableEq W] (F : Digraph V) (F' : Digraph W) (k : ℕ)
    (C P : ℕ → Digraph V) (v : ℕ → ℕ → V) (C' P' : ℕ → Digraph W) (v' : ℕ → ℕ → W),
    2 ≤ k → IsCylGridData F k C P v → IsCylGridData F' k C' P' v' →
    ∃ f : V → W, Set.BijOn f F.verts F'.verts ∧
      (∀ a ∈ F.verts, ∀ b ∈ F.verts, ((a, b) ∈ F.arcs ↔ (f a, f b) ∈ F'.arcs)) ∧
      ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 (2 * k), f (v i j) = v' i j

/-- Line 3998: "We therefore write `G_k` for the cylindrical grid of order `k`." Formalization: for
`k ≥ 2`, the concrete digraph `cylGrid k` (the paper's `G_k`, with `v_{i,j} = (i,j)`) is a cylindrical
grid of order `k`, and every cylindrical grid of order `k` is isomorphic to it. -/
def sec_prelim_grid.Gk : Prop :=
  ∀ k : ℕ, 2 ≤ k → IsCylGrid (cylGrid k) k ∧
    ∀ (V : Type) [DecidableEq V] (F : Digraph V), IsCylGrid F k → IsIso F (cylGrid k)

/-- Tacit (used in the proof of `prop:grid-lower-bound`, line 4038, and of the remark after
`prop:rst-lower`): [Diestel17, Section 1.7], p. 20: "Since branch sets can be singletons, every subgraph
of a graph is also its minor." Formalization: if `X` maps injectively into `Y` and adjacent vertices go
to adjacent vertices (`X` is isomorphic to a subgraph of `Y`), then `X` is a minor of `Y`. -/
def sec_prelim_grid.subgraph_is_minor : Prop :=
  ∀ (W W' : Type) (X : SimpleGraph W) (Y : SimpleGraph W') (f : W → W'), Function.Injective f →
    (∀ a b, X.Adj a b → Y.Adj (f a) (f b)) → IsMinor X Y

/-- Tacit (used in the proof of `prop:grid-lower-bound`, lines 4036 and 4038): [Diestel17,
Proposition 1.7.1]: "The minor relation ... [is a partial ordering] on the class of finite graphs, i.e.
[it is] reflexive, antisymmetric and transitive." Formalization: transitivity, for finite graphs. -/
def sec_prelim_grid.minor_trans : Prop :=
  ∀ (W₁ W₂ W₃ : Type) [Finite W₁] [Finite W₂] [Finite W₃] (X : SimpleGraph W₁) (Y : SimpleGraph W₂)
    (Z : SimpleGraph W₃), IsMinor X Y → IsMinor Y Z → IsMinor X Z

/-- Tacit (remark after `prop:rst-lower`, line 4014, "fewer than `k²` vertices, so it has no `k × k`
grid as a minor"): a minor of a finite graph has at most as many vertices as that graph. -/
def sec_prelim_grid.minor_card : Prop :=
  ∀ (W W' : Type) [Fintype W] [Fintype W'] (X : SimpleGraph W) (Y : SimpleGraph W'),
    IsMinor X Y → Fintype.card W ≤ Fintype.card W'

/-- `prop:rst-lower` (lines 4008-4010), cited from [RST94, Section 1]: "There is a constant `c > 0` such
that, for every integer `k ≥ 2`, some undirected graph of treewidth at least `ck² log k` has no `k × k`
grid as a minor." Formalization: `HasRSTGraph c k` (finite simple graphs, Diestel's treewidth and
minors, natural logarithm). The source's graphs may have loops and multiple edges
(`Paper.Cited.RST94_sec_1`); the passage to simple graphs is `prop_rst_lower.simplify_tw` and
`prop_rst_lower.simplify_minor`, and the range `k ≥ 2` comes from `prop_rst_lower.extend_range`. -/
def prop_rst_lower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k → HasRSTGraph c k

/-- Tacit in `prop:rst-lower` (lines 4008-4010), which restates [RST94, Section 1] for the paper's
undirected graphs (Diestel's, simple; line 4003), while RST94's graphs "are finite and may have loops or
multiple edges" (RST94, p. 323): the simplification of a graph in the sense of RST94 (loops removed,
parallel edges merged; `RST94.simplification`) has the same tree-width. Formalization: Diestel's
tree-width `tw` of the simplification equals RST94's tree-width `RST94.tw` of the graph (the two
definitions of a tree-decomposition differ only in that RST94 asks for the ends of every edge, loops and
parallel edges included, to lie in a common bag). -/
def prop_rst_lower.simplify_tw : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (E : Type) [Fintype E] (ends : E → Sym2 W),
    tw (RST94.simplification ends) = RST94.tw ends

/-- Tacit in `prop:rst-lower` (lines 4008-4010), as for `prop_rst_lower.simplify_tw`: if the
simplification of a graph in the sense of RST94 has the `g × g` grid as a minor (Diestel's minors,
`IsMinor`), then the graph has a `g × g` grid minor in the sense of RST94 (a minor "obtained from a
subgraph of `G` by contracting edges" and isomorphic to the grid, `RST94.HasGridMinor`). Hence the
simplification of a witness of `RST94_sec_1` has no `g × g` grid as a minor. For `g ≥ 1` (see
`RST94.HasGridMinor`). -/
def prop_rst_lower.simplify_minor : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (E : Type) [Fintype E] (ends : E → Sym2 W) (g : ℕ),
    1 ≤ g → IsMinor (gridGraph g) (RST94.simplification ends) → RST94.HasGridMinor ends g

/-- Remark after `prop:rst-lower` (line 4013): "If the statement holds with the constant `c` for every
`k ≥ k_0`, where `k_0 ≥ 2` is an integer, then it holds for every `k ≥ 2` with any constant
`c' ∈ (0,c]` such that `c' k_0² log k_0 ≤ 1`." (For `c > 0`.) -/
def prop_rst_lower.extend_range : Prop :=
  ∀ (c : ℝ) (k₀ : ℕ), 0 < c → 2 ≤ k₀ → (∀ k : ℕ, k₀ ≤ k → HasRSTGraph c k) →
    ∀ c' : ℝ, 0 < c' → c' ≤ c → c' * ((k₀ : ℝ) ^ 2 * Real.log k₀) ≤ 1 →
    ∀ k : ℕ, 2 ≤ k → HasRSTGraph c' k

/-- Remark after `prop:rst-lower`, line 4013, tacit: a constant `c'` as required exists ("with any
constant `c' ∈ (0,c]` such that `c' k_0² log k_0 ≤ 1`"; the statement of `prop:rst-lower` needs one). -/
def prop_rst_lower.exists_small_const : Prop :=
  ∀ (c : ℝ) (k₀ : ℕ), 0 < c → 2 ≤ k₀ →
    ∃ c' : ℝ, 0 < c' ∧ c' ≤ c ∧ c' * ((k₀ : ℝ) ^ 2 * Real.log k₀) ≤ 1

/-- Remark after `prop:rst-lower`, line 4014: "Indeed, for `2 ≤ k < k_0`, we have
`c'k² log k < c'k_0² log k_0 ≤ 1`" (the first inequality, for `c' > 0`). -/
def prop_rst_lower.extend_range.arith : Prop :=
  ∀ (c' : ℝ) (k k₀ : ℕ), 0 < c' → 2 ≤ k → k < k₀ →
    c' * ((k : ℝ) ^ 2 * Real.log k) < c' * ((k₀ : ℝ) ^ 2 * Real.log k₀)

/-- Remark after `prop:rst-lower`, line 4014: "the graph with two vertices and one edge has treewidth
`1`" (the complete graph on two vertices). -/
def prop_rst_lower.extend_range.K2_tw : Prop :=
  tw (⊤ : SimpleGraph (Fin 2)) = 1

/-- Remark after `prop:rst-lower`, line 4014: "[the graph with two vertices and one edge has] fewer than
`k²` vertices, so it has no `k × k` grid as a minor" (for `k ≥ 2`). -/
def prop_rst_lower.extend_range.K2_no_grid : Prop :=
  ∀ k : ℕ, 2 ≤ k → ¬ IsMinor (gridGraph k) (⊤ : SimpleGraph (Fin 2))

/-- `prop:dtw-bidirected` (lines 4018-4021), cited from [Johnson2001, (2.1)]: "Let `U` be an undirected
graph, and let `↔U` be the digraph obtained from `U` by replacing each edge `uv` by the two arcs `uv` and
`vu`. Then `dtw(↔U) = tw(U)`." Formalization: finite simple graphs `U` (Diestel's graphs), `↔U` is
`bidirected U`, `tw` is Diestel's treewidth; the empty graph is included (both sides are `-1`). -/
def prop_dtw_bidirected : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (U : SimpleGraph W), dtw (bidirected U) = tw U

/-- Tacit in `def:dtw` ("Directed treewidth [Johnson2001]") and `prop:dtw-bidirected`: for a digraph with
a vertex, the paper's `dtw(D)` is the tree-width of `D` in the sense of Johnson, Robertson, Seymour and
Thomas (whose arborescences are defined by unique walks from the root, see `JRST.IsArborescence`). -/
def prop_dtw_bidirected.jrst_dtw : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), D.verts.Nonempty → JRST.IsTreeWidth D (dtw D)

/-- Tacit in `prop:dtw-bidirected`: the case of the graph without vertices, which [Johnson2001, (2.1)]
does not cover (the null digraph has no arboreal decomposition); by the conventions `dtw = -1` for a
digraph without vertices and Diestel's treewidth, both sides are equal. -/
def prop_dtw_bidirected.empty : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W], IsEmpty W → ∀ U : SimpleGraph W, dtw (bidirected U) = tw U

/-- `prop:grid-lower-bound` (lines 4025-4031): "Let `f` be a function such that, for every integer
`k ≥ 2`, every digraph of directed treewidth at least `f(k)` contains `G_k` as a butterfly minor. Then
`f(k) = Ω(k² log k)`."

Formalization: `f : ℕ → ℝ` (its values at `k < 2` are not used); "every digraph" ranges over all
digraphs on all vertex types; `Ω(k² log k)` is read as: there is `c > 0` with `f(k) ≥ c k² log k` for
every integer `k ≥ 2` (reading: the proof, line 4039, "As this holds for every integer `k ≥ 2`, we have
`f(k) = Ω(k² log k)`", establishes the bound on the whole range `k ≥ 2`, which implies the asymptotic
reading "for all sufficiently large `k`"; both readings are true). Natural logarithm (the base only
changes `c`). -/
def prop_grid_lower_bound : Prop :=
  ∀ f : ℕ → ℝ,
    (∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V),
      f k ≤ (dtw D : ℝ) → IsButterflyMinor (cylGrid k) D) →
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k → c * ((k : ℝ) ^ 2 * Real.log k) ≤ f k

/-- Proof of `prop:grid-lower-bound`, line 4036, first part: "When we pass to underlying graphs, every
subgraph of `↔U` becomes a subgraph of `U`". Formalization: for a subgraph `F` of `↔U`, every edge of the
underlying graph of `F` (on `V(F)`) is an edge of `U` between the same vertices. -/
def prop_grid_lower_bound.step_sub : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (U : SimpleGraph W) (F : Digraph W),
    F.IsSubgraph (bidirected U) → ∀ a b : F.verts, (underlying F).Adj a b → U.Adj a.1 b.1

/-- Proof of `prop:grid-lower-bound`, line 4036, second part: "When we pass to underlying graphs, [...]
every butterfly contraction becomes an edge contraction, so the underlying graph of every butterfly minor
of `↔U` is a minor of `U`."

Formalization, for a butterfly contractible arc `uv` of a digraph `F` (`def:butterfly`; `contract F u v h`
represents the new vertex by `u`, see `contract`), two conjuncts.
* The second conjunct is the step itself: the underlying graph of the contraction is the graph obtained
  from the underlying graph of `F` by contracting the edge `uv`. Its vertex set is `V(F) ∖ {v}` (the
  vertex set of `contract F u v h`), with `u` standing for the merged vertex; two distinct vertices `a, b`
  are adjacent if and only if some edge `a'b'` of the underlying graph of `F` is sent to `ab` by the
  merging map `mergeInto u v` (which sends `v` to `u` and fixes every other vertex). So the edges are the
  images of the edges of the underlying graph of `F`; the edge `uv` itself becomes a loop and is dropped
  (condition `a ≠ b`), and images that coincide give a single edge (adjacency is a relation), so the
  result has no loops and no parallel edges. This is the graph `G/e` of [Diestel17, 5th edition,
  Section 1.7] ("`X = G/e` arises from `G` by contracting the edge `e`"), with `u` for Diestel's `v_e`.
* The first conjunct is the consequence that the proof draws ("so the underlying graph of every butterfly
  minor of `↔U` is a minor of `U`"), which is what `step_underlying_minor` uses: the underlying graph of
  the contraction is a minor of the underlying graph of `F` (`IsMinor`; it follows from the second
  conjunct, with the branch set `{u, v}` for the merged vertex and singletons otherwise).

The second conjunct does not use that the arc is contractible (it holds for every arc `uv`); the
hypothesis is kept because the paper's sentence is about butterfly contractions. -/
def prop_grid_lower_bound.step_contract : Prop :=
  ∀ (X : Type) [DecidableEq X] (F : Digraph X) (u v : X) (h : (u, v) ∈ F.arcs),
    IsContractibleArc F u v →
      IsMinor (underlying (contract F u v h)) (underlying F) ∧
      ∀ a b : (contract F u v h).verts,
        ((underlying (contract F u v h)).Adj a b ↔
          a ≠ b ∧ ∃ a' b' : F.verts, mergeInto u v a'.1 = a.1 ∧ mergeInto u v b'.1 = b.1 ∧
            (underlying F).Adj a' b')

/-- Tacit in the proof of `prop:grid-lower-bound` (line 4036): butterfly minors are defined up to
isomorphism, and isomorphic digraphs have isomorphic underlying graphs; formalization: if `G` is
isomorphic to `M`, then the underlying graph of `M` is a minor of the underlying graph of `G`. -/
def prop_grid_lower_bound.step_iso : Prop :=
  ∀ (X Y : Type) [DecidableEq X] [DecidableEq Y] (G : Digraph X) (M : Digraph Y),
    IsIso G M → IsMinor (underlying M) (underlying G)

/-- Proof of `prop:grid-lower-bound`, line 4036, conclusion: "so the underlying graph of every butterfly
minor of `↔U` is a minor of `U`." -/
def prop_grid_lower_bound.step_underlying_minor : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (U : SimpleGraph W) (Y : Type) [DecidableEq Y]
    (M : Digraph Y), IsButterflyMinor M (bidirected U) → IsMinor (underlying M) U

/-- Proof of `prop:grid-lower-bound`, line 4037: "The underlying graph of `G_k` contains a `k × k` grid,
formed by the vertices `v_{i,j}` with `i, j ∈ [k]` and the edges between two of them whose indices differ
by one in one coordinate and agree in the other." Formalization: the map sending the vertex `(i, j)` of
the `k × k` grid (`gridGraph k`, indices from `0`) to the vertex `v_{i+1,j+1} = (i+1, j+1)` of `G_k` sends
edges of the grid to edges of the underlying graph of `G_k` (`k ≥ 2`). -/
def prop_grid_lower_bound.step_grid_in_Gk : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ g : Fin k × Fin k → (cylGrid k).verts,
    (∀ x, (g x : ℕ × ℕ) = (x.1.val + 1, x.2.val + 1)) ∧
    ∀ x y, (gridGraph k).Adj x y → (underlying (cylGrid k)).Adj (g x) (g y)

/-- Proof of `prop:grid-lower-bound`, line 4038, first part: "Since `U` has no such grid as a minor,
`G_k` is not a butterfly minor of `↔U`". -/
def prop_grid_lower_bound.step_not_minor : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (W : Type) [Fintype W] [DecidableEq W] (U : SimpleGraph W),
    ¬ IsMinor (gridGraph k) U → ¬ IsButterflyMinor (cylGrid k) (bidirected U)

end Paper.Statements
