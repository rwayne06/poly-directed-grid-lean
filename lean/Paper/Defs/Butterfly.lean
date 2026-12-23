import Paper.Defs.Digraph

/-!
# Butterfly minors and the cylindrical grid (Section 3.7, `sec:prelim-grid`)
-/

namespace Paper.Defs

variable {V : Type} [DecidableEq V]

/-- Isomorphism of digraphs (used in `def:butterfly`, "a digraph isomorphic to `M`", and after
`def:cyl-grid`): a map `f` that is a bijection from `V(F)` onto `V(M)` such that, for all vertices
`a, b` of `F`, `(a,b)` is an arc of `F` if and only if `(f a, f b)` is an arc of `M`. -/
def IsIso {W : Type} (F : Digraph V) (M : Digraph W) : Prop :=
  ∃ f : V → W, Set.BijOn f F.verts M.verts ∧
    ∀ a ∈ F.verts, ∀ b ∈ F.verts, ((a, b) ∈ F.arcs ↔ (f a, f b) ∈ M.arcs)

/-- `def:butterfly`: "Let `F` be a digraph, and let `uv` be an arc of `F` such that `uv` is the only
arc of `F` leaving `u` or the only arc of `F` entering `v`." -/
def IsContractibleArc (F : Digraph V) (u v : V) : Prop :=
  (u, v) ∈ F.arcs ∧ ((∀ e ∈ F.arcs, e.1 = u → e = (u, v)) ∨ (∀ e ∈ F.arcs, e.2 = v → e = (u, v)))

/-- The map identifying `v` with `u` (used by `contract`). -/
def mergeInto (u v x : V) : V := if x = v then u else x

/-- `def:butterfly`: "Butterfly contracting `uv` means deleting `uv`, identifying `u` and `v` into one
new vertex (so that every other arc of `F` with an end in `{u,v}` gets the new vertex as this end),
and then deleting loops and replacing parallel arcs by single arcs."

Formalization: the new vertex is represented by `u` (the vertex `v` is removed, and every end `v` of
an arc becomes `u`). This changes the result only by an isomorphism (renaming the new vertex), and
butterfly minors are defined up to isomorphism. Parallel arcs disappear automatically since arcs
form a set; loops are removed by the filter. Requires `(u,v) ∈ E(F)`, so `u ≠ v` and `u ∈ V(F)`. -/
def contract (F : Digraph V) (u v : V) (h : (u, v) ∈ F.arcs) : Digraph V where
  verts := F.verts.erase v
  arcs := (((F.arcs.erase (u, v)).image
      (fun e => (mergeInto u v e.1, mergeInto u v e.2))).filter (fun e => e.1 ≠ e.2))
  arcs_sub := by
    have hu : u ∈ F.verts := (F.arcs_sub _ h).1
    have huv : u ≠ v := F.loopless _ h
    have key : ∀ x ∈ F.verts, mergeInto u v x ∈ F.verts.erase v := by
      intro x hx
      unfold mergeInto
      split_ifs with hxv
      · exact Finset.mem_erase.2 ⟨huv, hu⟩
      · exact Finset.mem_erase.2 ⟨hxv, hx⟩
    intro e he
    simp only [Finset.mem_filter, Finset.mem_image] at he
    obtain ⟨⟨f, hf, rfl⟩, -⟩ := he
    have hf' := F.arcs_sub f (Finset.mem_of_mem_erase hf)
    exact ⟨key _ hf'.1, key _ hf'.2⟩
  loopless := fun e he => (Finset.mem_filter.1 he).2

/-- `def:butterfly`: "a finite sequence of butterfly contractions. Here, the degree condition on each
contracted arc is checked in the digraph at hand when that arc is contracted."
`ButterflyContracts F G` says that `G` arises from `F` by a finite (possibly empty) sequence of
butterfly contractions. -/
inductive ButterflyContracts : Digraph V → Digraph V → Prop
  | refl (F : Digraph V) : ButterflyContracts F F
  | step (F G : Digraph V) (u v : V) (h : (u, v) ∈ F.arcs) (hc : IsContractibleArc F u v) :
      ButterflyContracts (contract F u v h) G → ButterflyContracts F G

/-- `def:butterfly`: "A digraph `M` is a butterfly minor of a digraph `D`, and `D` contains `M` as a
butterfly minor, if a digraph isomorphic to `M` arises from a subgraph of `D` by a finite sequence of
butterfly contractions." Here `M` may live on another vertex type `W`. -/
def IsButterflyMinor {W : Type} (M : Digraph W) (D : Digraph V) : Prop :=
  ∃ F G : Digraph V, F.IsSubgraph D ∧ ButterflyContracts F G ∧ IsIso G M

/-- The arcs of the cylindrical grid `G_k` (see `cylGrid`). -/
def cylGridArcs (k : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Finset.Icc 1 k) ×ˢ (Finset.Icc 1 (2 * k - 1))).image (fun t => ((t.1, t.2), (t.1, t.2 + 1))) ∪
  (Finset.Icc 1 k).image (fun i => ((i, 2 * k), (i, 1))) ∪
  (((Finset.Icc 1 (k - 1)) ×ˢ (Finset.Icc 1 (2 * k))).filter (fun t => t.2 % 2 = 1)).image
      (fun t => ((t.1, t.2), (t.1 + 1, t.2))) ∪
  (((Finset.Icc 1 (k - 1)) ×ˢ (Finset.Icc 1 (2 * k))).filter (fun t => t.2 % 2 = 0)).image
      (fun t => ((t.1 + 1, t.2), (t.1, t.2)))

/-- `def:cyl-grid` (the digraph `G_k`): the cylindrical grid of order `k` with vertices
`v_{i,j} = (i, j)` for `i ∈ [k]`, `j ∈ [2k]`, the cycle arcs `v_{i,j} v_{i,j+1}` (`j ∈ [2k-1]`) and
`v_{i,2k} v_{i,1}`, and the path arcs `v_{i,j} v_{i+1,j}` for odd `j` and `v_{i+1,j} v_{i,j}` for even
`j` (`i ∈ [k-1]`). The paper writes `G_k` for this digraph, after showing that all cylindrical grids
of order `k` (`IsCylGrid`) are isomorphic; that claim is a statement of `Paper.Statements`. Intended
for `k ≥ 2` ("Let `k ≥ 2` be an integer"). -/
def cylGrid (k : ℕ) : Digraph (ℕ × ℕ) where
  verts := (Finset.Icc 1 k) ×ˢ (Finset.Icc 1 (2 * k))
  arcs := cylGridArcs k
  arcs_sub := by
    intro e he
    simp only [cylGridArcs, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc] at he ⊢
    rcases he with ((⟨t, ht, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;>
      simp only <;> omega
  loopless := by
    intro e he
    simp only [cylGridArcs, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc] at he
    rcases he with ((⟨t, ht, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;>
      simp only [ne_eq, Prod.mk.injEq] <;> omega

/-- `def:cyl-grid`: "Let `k ≥ 2` be an integer. A cylindrical grid of order `k` is a digraph that is
the union of `k` pairwise disjoint cycles `C₁, …, C_k` and of `2k` pairwise disjoint paths
`P₁, …, P_{2k}` such that
* for all `i ∈ [k]` and `j ∈ [2k]`, the cycle `C_i` and the path `P_j` have exactly one common vertex
  `v_{i,j}`;
* for every `i ∈ [k]`, the cycle `C_i` has the vertices `v_{i,1}, …, v_{i,2k}`, the arcs
  `v_{i,j} v_{i,j+1}` for `j ∈ [2k-1]`, and the arc `v_{i,2k} v_{i,1}`; and
* for every `j ∈ [2k]`, the path `P_j` has the vertices `v_{1,j}, …, v_{k,j}`, and its arcs are
  `v_{i,j} v_{i+1,j}` for `i ∈ [k-1]` if `j` is odd, and `v_{i+1,j} v_{i,j}` for `i ∈ [k-1]` if `j` is
  even."

Formalization: the cycles `C i` (`i ∈ [k]`) and paths `P j` (`j ∈ [2k]`) are subgraphs (digraphs) of
the ambient type, `F` is their union, and `v i j` is the common vertex. "The cycle `C_i` has the
vertices ... and the arcs ..." is read as: these are exactly its vertices and arcs (a cycle has no
other arcs, by the definition of a cycle in Section 3.1); likewise for the paths. The pairwise
disjointness of the cycles and of the paths and the conditions "`C_i` is a cycle", "`P_j` is a path"
are stated as in the paper; they are not implied by the lists of vertices and arcs, which alone do not
force the `v_{i,j}` to be distinct. As the paper says (line 3995), it is the disjointness that makes
the vertices `v_{i,j}` pairwise distinct (`sec_prelim_grid.vertices_distinct`). -/
def IsCylGrid (F : Digraph V) (k : ℕ) : Prop :=
  2 ≤ k ∧ ∃ (C P : ℕ → Digraph V) (v : ℕ → ℕ → V),
    F = Digraph.union (Digraph.biUnion (Finset.Icc 1 k) C) (Digraph.biUnion (Finset.Icc 1 (2 * k)) P) ∧
    (∀ i ∈ Finset.Icc 1 k, ∃ c, IsCycle F c ∧ C i = cycleGraph c) ∧
    (∀ j ∈ Finset.Icc 1 (2 * k), ∃ q, IsPath F q ∧ P j = listGraph q) ∧
    (∀ i ∈ Finset.Icc 1 k, ∀ i' ∈ Finset.Icc 1 k, i ≠ i' → VDisjoint (C i) (C i')) ∧
    (∀ j ∈ Finset.Icc 1 (2 * k), ∀ j' ∈ Finset.Icc 1 (2 * k), j ≠ j' → VDisjoint (P j) (P j')) ∧
    (∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 (2 * k), (C i).verts ∩ (P j).verts = {v i j}) ∧
    (∀ i ∈ Finset.Icc 1 k,
      (C i).verts = (Finset.Icc 1 (2 * k)).image (v i) ∧
      (C i).arcs = (Finset.Icc 1 (2 * k - 1)).image (fun j => (v i j, v i (j + 1))) ∪
        {(v i (2 * k), v i 1)}) ∧
    (∀ j ∈ Finset.Icc 1 (2 * k),
      (P j).verts = (Finset.Icc 1 k).image (fun i => v i j) ∧
      (P j).arcs = if j % 2 = 1 then (Finset.Icc 1 (k - 1)).image (fun i => (v i j, v (i + 1) j))
        else (Finset.Icc 1 (k - 1)).image (fun i => (v (i + 1) j, v i j)))

end Paper.Defs
