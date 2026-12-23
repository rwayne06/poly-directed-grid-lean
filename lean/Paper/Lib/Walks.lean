import Paper.Lib.Basic
import Mathlib.Data.List.Infix

/-!
# Helpers: digraphs, walks and paths

General lemmas about the core definitions of `Paper.Defs.Digraph` (helpers for the proofs). A helper
never states a claim of the paper: the lemmas whose content is a claim of Section 3.1 (or a conjunct
or strengthening of one) take that claim as their first argument `hC` and are derived from it, so
that every proof using them has the claim among its hypotheses:
* `IsSubgraph.rev`, `rev_isSubgraph_rev_iff`, `rev_isSubgraph_iff`: `sec_prelim_digraphs.rev_subgraph`;
* `IsWalk.reverse`, `isWalk_reverse_rev`, `isWalk_rev_iff`: `sec_prelim_digraphs.rev_walk`;
* `IsPath.reverse`, `isPath_reverse_rev`, `isPath_rev_iff`: `sec_prelim_digraphs.rev_path`;
* `IsWalk.concat`, `StartsAt.concat`, `EndsAt.concat` (and `IsPath.concat`, which uses them):
  `sec_prelim_digraphs.concat_wd`;
* `IsPath.listGraph_isSubgraph`: `sec_prelim_digraphs.path_subgraph`;
* `IsCycle.cycleGraph_isSubgraph`: `sec_prelim_digraphs.cycle_subgraph`;
* `isPath_singleton_iff`: `sec_prelim_digraphs.trivial_path`.
Lemmas about list operations (`++`, `take`, `drop`, `reverse`, first and last entries, membership)
that hold for all lists, and the defining equations of the core definitions, are not claims of the
paper: for instance the first and last vertices, the vertex set and the inner vertices of a reversed
list (the list-level parts of `sec_prelim_digraphs.rev_path`, which hold for every list), whereas the
first and last vertices of `Q₁ · Q₂` are part of the well-definedness claim
`sec_prelim_digraphs.concat_wd` of the notation and are derived from it. The other lemmas:
* simp lemmas for the vertices and arcs of `induce`, `deleteVerts`, `deleteArc`, `rev`, `inter`,
  `union`, `biUnion`, `empty`, `listGraph`, `cycleGraph`, and the subgraph order;
* `StartsAt` and `EndsAt` (first and last vertices), concatenation `concat`, the arcs `listArcs`
  traversed by a list;
* walks and paths: singletons, `cons`, `append`, `concat`, infixes of walks (`IsWalk.infix`,
  `IsWalk.take`, `IsWalk.drop`; the paper states nothing about contiguous parts of walks), reversal,
  induced subgraphs and deletion, monotonicity.
That a non-empty contiguous part of a path, in particular an initial or final segment, is a path is
the content of the claim `sec_prelim_digraphs.subpath_wd` (the subpath `Q[u,v]` is a path): there is
no unconditional lemma for it here. It is derived from the claim in `Paper.Lib.PrelimDigraphs`
(`isPath_of_infix`, `isPath_take`, `isPath_drop`, which take the claim as their first argument).

Notation: lemmas about a predicate `P` of `Paper.Defs` are named `P.foo` in the namespace
`Paper.Lib`; since dot notation does not reach this namespace, they are applied as `P.foo h`
(with `open Paper.Lib`).
-/

namespace Paper.Lib

open Paper.Defs

variable {V : Type}

/-! ### Digraphs: vertices and arcs of the constructions -/

namespace Digraph

/-- Two digraphs with the same vertices and arcs are equal (iff version of `Digraph.ext'`). -/
theorem ext_iff' {D D' : Digraph V} : D = D' ↔ D.verts = D'.verts ∧ D.arcs = D'.arcs :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => Digraph.ext' h.1 h.2⟩

/-- The tail of an arc is a vertex. -/
theorem fst_mem_verts {D : Digraph V} {e : V × V} (he : e ∈ D.arcs) : e.1 ∈ D.verts :=
  (D.arcs_sub e he).1

/-- The head of an arc is a vertex. -/
theorem snd_mem_verts {D : Digraph V} {e : V × V} (he : e ∈ D.arcs) : e.2 ∈ D.verts :=
  (D.arcs_sub e he).2

/-- The tail of an arc `(u, v)` is a vertex. -/
theorem tail_mem_verts {D : Digraph V} {u v : V} (he : (u, v) ∈ D.arcs) : u ∈ D.verts :=
  (D.arcs_sub _ he).1

/-- The head of an arc `(u, v)` is a vertex. -/
theorem head_mem_verts {D : Digraph V} {u v : V} (he : (u, v) ∈ D.arcs) : v ∈ D.verts :=
  (D.arcs_sub _ he).2

/-- The two ends of an arc are distinct. -/
theorem ne_of_mem_arcs {D : Digraph V} {u v : V} (he : (u, v) ∈ D.arcs) : u ≠ v :=
  D.loopless _ he

/-- The empty digraph has no vertices. -/
@[simp] theorem empty_verts : (Digraph.empty : Digraph V).verts = ∅ := rfl

/-- The empty digraph has no arcs. -/
@[simp] theorem empty_arcs : (Digraph.empty : Digraph V).arcs = ∅ := rfl

end Digraph

section DigraphBasics

variable [DecidableEq V]

namespace Digraph

/-- `V(D[X]) = V(D) ∩ X`. -/
@[simp] theorem induce_verts (D : Digraph V) (X : Finset V) : (D.induce X).verts = D.verts ∩ X :=
  rfl

/-- `E(D[X])`: the arcs of `D` with both ends in `X`. -/
@[simp] theorem induce_arcs (D : Digraph V) (X : Finset V) :
    (D.induce X).arcs = D.arcs.filter (fun e => e.1 ∈ X ∧ e.2 ∈ X) := rfl

/-- Arcs of `D[X]`: the arcs of `D` with both ends in `X`. -/
theorem mem_induce_arcs {D : Digraph V} {X : Finset V} {e : V × V} :
    e ∈ (D.induce X).arcs ↔ e ∈ D.arcs ∧ e.1 ∈ X ∧ e.2 ∈ X := Finset.mem_filter

/-- `V(D - X) = V(D) ∖ X`. -/
@[simp] theorem deleteVerts_verts (D : Digraph V) (X : Finset V) :
    (D.deleteVerts X).verts = D.verts \ X := by
  ext v; simp [Digraph.deleteVerts, Digraph.induce]

/-- Arcs of `D - X`: the arcs of `D` with no end in `X`. -/
theorem mem_deleteVerts_arcs {D : Digraph V} {X : Finset V} {e : V × V} :
    e ∈ (D.deleteVerts X).arcs ↔ e ∈ D.arcs ∧ e.1 ∉ X ∧ e.2 ∉ X := by
  simp only [Digraph.deleteVerts, Digraph.induce, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨he, ⟨-, h1⟩, ⟨-, h2⟩⟩; exact ⟨he, h1, h2⟩
  · rintro ⟨he, h1, h2⟩; exact ⟨he, ⟨fst_mem_verts he, h1⟩, ⟨snd_mem_verts he, h2⟩⟩

/-- `E(D - X)`: the arcs of `D` with no end in `X`. -/
@[simp] theorem deleteVerts_arcs (D : Digraph V) (X : Finset V) :
    (D.deleteVerts X).arcs = D.arcs.filter (fun e => e.1 ∉ X ∧ e.2 ∉ X) := by
  ext e; rw [mem_deleteVerts_arcs, Finset.mem_filter]

/-- `V(D - e) = V(D)`. -/
@[simp] theorem deleteArc_verts (D : Digraph V) (e : V × V) : (D.deleteArc e).verts = D.verts := rfl

/-- `E(D - e) = E(D) ∖ {e}`. -/
@[simp] theorem deleteArc_arcs (D : Digraph V) (e : V × V) :
    (D.deleteArc e).arcs = D.arcs.erase e := rfl

/-- `V(D^rev) = V(D)`. -/
@[simp] theorem rev_verts (D : Digraph V) : D.rev.verts = D.verts := rfl

/-- `E(D^rev)`: the reversed arcs of `D`. -/
theorem rev_arcs (D : Digraph V) : D.rev.arcs = D.arcs.image Prod.swap := rfl

/-- Arcs of `D^rev`: the reversed arcs of `D`. -/
@[simp] theorem mem_rev_arcs {D : Digraph V} {e : V × V} : e ∈ D.rev.arcs ↔ e.swap ∈ D.arcs := by
  simp only [rev_arcs, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩; simpa using hf
  · intro h; exact ⟨e.swap, h, Prod.swap_swap e⟩

/-- `(u, v)` is an arc of `D^rev` iff `(v, u)` is an arc of `D`. -/
@[simp] theorem mk_mem_rev_arcs {D : Digraph V} {u v : V} : (u, v) ∈ D.rev.arcs ↔ (v, u) ∈ D.arcs :=
  mem_rev_arcs

/-- Reversing twice gives the digraph back. -/
@[simp] theorem rev_rev (D : Digraph V) : D.rev.rev = D := by
  refine Digraph.ext' rfl ?_
  ext e; rw [mem_rev_arcs, mem_rev_arcs, Prod.swap_swap]

/-- Reversal is injective. -/
theorem rev_injective : Function.Injective (Digraph.rev : Digraph V → Digraph V) :=
  fun D D' h => by rw [← rev_rev D, h, rev_rev]

/-- Reversal is injective (iff form). -/
@[simp] theorem rev_inj {D D' : Digraph V} : D.rev = D'.rev ↔ D = D' := rev_injective.eq_iff

/-- `V(F₁ ∩ F₂) = V(F₁) ∩ V(F₂)`. -/
@[simp] theorem inter_verts (F₁ F₂ : Digraph V) : (F₁.inter F₂).verts = F₁.verts ∩ F₂.verts := rfl

/-- `E(F₁ ∩ F₂) = E(F₁) ∩ E(F₂)`. -/
@[simp] theorem inter_arcs (F₁ F₂ : Digraph V) : (F₁.inter F₂).arcs = F₁.arcs ∩ F₂.arcs := rfl

/-- `V(F₁ ∪ F₂) = V(F₁) ∪ V(F₂)`. -/
@[simp] theorem union_verts (F₁ F₂ : Digraph V) : (F₁.union F₂).verts = F₁.verts ∪ F₂.verts := rfl

/-- `E(F₁ ∪ F₂) = E(F₁) ∪ E(F₂)`. -/
@[simp] theorem union_arcs (F₁ F₂ : Digraph V) : (F₁.union F₂).arcs = F₁.arcs ∪ F₂.arcs := rfl

/-- The vertices of a union of a family: the union of the vertex sets. -/
@[simp] theorem biUnion_verts {ι : Type} (s : Finset ι) (f : ι → Digraph V) :
    (Digraph.biUnion s f).verts = s.biUnion (fun i => (f i).verts) := rfl

/-- The arcs of a union of a family: the union of the arc sets. -/
@[simp] theorem biUnion_arcs {ι : Type} (s : Finset ι) (f : ι → Digraph V) :
    (Digraph.biUnion s f).arcs = s.biUnion (fun i => (f i).arcs) := rfl

/-- Inducing on a superset of the vertex set changes nothing. -/
theorem induce_of_verts_subset {D : Digraph V} {X : Finset V} (h : D.verts ⊆ X) :
    D.induce X = D := by
  refine Digraph.ext' (Finset.inter_eq_left.2 h) ?_
  ext e
  rw [mem_induce_arcs]
  exact ⟨fun h' => h'.1, fun he => ⟨he, h (fst_mem_verts he), h (snd_mem_verts he)⟩⟩

/-- `D[V(D)] = D`. -/
@[simp] theorem induce_verts_self (D : Digraph V) : D.induce D.verts = D :=
  induce_of_verts_subset subset_rfl

/-- `D - ∅ = D`. -/
@[simp] theorem deleteVerts_empty (D : Digraph V) : D.deleteVerts ∅ = D := by
  simp [Digraph.deleteVerts]

/-- Inducing twice is inducing on the intersection. -/
theorem induce_induce (D : Digraph V) (X Y : Finset V) :
    (D.induce X).induce Y = D.induce (X ∩ Y) := by
  refine Digraph.ext' ?_ ?_
  · simp [Finset.inter_assoc]
  · ext e; simp only [mem_induce_arcs, Finset.mem_inter]; tauto

/-- Deleting twice is deleting the union. -/
theorem deleteVerts_deleteVerts (D : Digraph V) (X Y : Finset V) :
    (D.deleteVerts X).deleteVerts Y = D.deleteVerts (X ∪ Y) := by
  refine Digraph.ext' ?_ ?_
  · ext v; simp only [deleteVerts_verts, Finset.mem_sdiff, Finset.mem_union]; tauto
  · ext e; simp only [mem_deleteVerts_arcs, Finset.mem_union]; tauto

/-- `D - X = D[V(D) ∖ X]` (definition). -/
theorem deleteVerts_eq_induce (D : Digraph V) (X : Finset V) :
    D.deleteVerts X = D.induce (D.verts \ X) := rfl

/-- Reversal commutes with inducing. -/
theorem induce_rev (D : Digraph V) (X : Finset V) : (D.induce X).rev = D.rev.induce X := by
  refine Digraph.ext' rfl ?_
  ext e; simp only [mem_rev_arcs, mem_induce_arcs, Prod.fst_swap, Prod.snd_swap]; tauto

/-- Reversal commutes with deleting vertices. -/
theorem deleteVerts_rev (D : Digraph V) (X : Finset V) :
    (D.deleteVerts X).rev = D.rev.deleteVerts X := by
  rw [deleteVerts_eq_induce, induce_rev]; rfl

/-- Reversal commutes with deleting an arc (the reversed arc). -/
theorem deleteArc_rev (D : Digraph V) (e : V × V) :
    (D.deleteArc e).rev = D.rev.deleteArc e.swap := by
  refine Digraph.ext' rfl ?_
  ext f
  simp only [mem_rev_arcs, deleteArc_arcs, Finset.mem_erase]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (by rw [h, Prod.swap_swap]), h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (by rw [← h, Prod.swap_swap]), h2⟩

/-- Reversal commutes with unions. -/
theorem union_rev (F₁ F₂ : Digraph V) : (F₁.union F₂).rev = F₁.rev.union F₂.rev := by
  refine Digraph.ext' rfl ?_
  ext e; simp [mem_rev_arcs]

/-- Reversal commutes with intersections. -/
theorem inter_rev (F₁ F₂ : Digraph V) : (F₁.inter F₂).rev = F₁.rev.inter F₂.rev := by
  refine Digraph.ext' rfl ?_
  ext e; simp [mem_rev_arcs]

/-- Reversal commutes with unions of families. -/
theorem biUnion_rev {ι : Type} (s : Finset ι) (f : ι → Digraph V) :
    (Digraph.biUnion s f).rev = Digraph.biUnion s (fun i => (f i).rev) := by
  refine Digraph.ext' rfl ?_
  ext e; simp [mem_rev_arcs]

end Digraph

/-! ### The subgraph order -/

omit [DecidableEq V] in
/-- The subgraph relation is antisymmetric. -/
theorem IsSubgraph.antisymm {F D : Digraph V} (h₁ : F.IsSubgraph D) (h₂ : D.IsSubgraph F) : F = D :=
  Digraph.ext' (Finset.Subset.antisymm h₁.1 h₂.1) (Finset.Subset.antisymm h₁.2 h₂.2)

omit [DecidableEq V] in
/-- `F` is a subgraph of `D` iff both its vertex and arc sets are contained in those of `D`. -/
theorem isSubgraph_iff {F D : Digraph V} : F.IsSubgraph D ↔ F.verts ⊆ D.verts ∧ F.arcs ⊆ D.arcs :=
  Iff.rfl

omit [DecidableEq V] in
/-- A vertex of a subgraph is a vertex. -/
theorem IsSubgraph.mem_verts {F D : Digraph V} (h : F.IsSubgraph D) {v : V} (hv : v ∈ F.verts) :
    v ∈ D.verts := h.1 hv

omit [DecidableEq V] in
/-- An arc of a subgraph is an arc. -/
theorem IsSubgraph.mem_arcs {F D : Digraph V} (h : F.IsSubgraph D) {e : V × V} (he : e ∈ F.arcs) :
    e ∈ D.arcs := h.2 he

/-- `D[X] ⊆ D`. -/
theorem induce_isSubgraph (D : Digraph V) (X : Finset V) : (D.induce X).IsSubgraph D :=
  ⟨Finset.inter_subset_left, Finset.filter_subset _ _⟩

/-- `D - X ⊆ D`. -/
theorem deleteVerts_isSubgraph (D : Digraph V) (X : Finset V) : (D.deleteVerts X).IsSubgraph D :=
  induce_isSubgraph D _

/-- `D - e ⊆ D`. -/
theorem deleteArc_isSubgraph (D : Digraph V) (e : V × V) : (D.deleteArc e).IsSubgraph D :=
  ⟨subset_rfl, Finset.erase_subset _ _⟩

/-- Inducing is monotone in the vertex set. -/
theorem induce_mono (D : Digraph V) {X Y : Finset V} (h : X ⊆ Y) :
    (D.induce X).IsSubgraph (D.induce Y) :=
  ⟨Finset.inter_subset_inter_left h, fun e he => by
    rw [Digraph.mem_induce_arcs] at he ⊢; exact ⟨he.1, h he.2.1, h he.2.2⟩⟩

/-- Inducing is monotone in the digraph. -/
theorem IsSubgraph.induce {F D : Digraph V} (h : F.IsSubgraph D) (X : Finset V) :
    (F.induce X).IsSubgraph (D.induce X) :=
  ⟨Finset.inter_subset_inter_right h.1, fun e he => by
    rw [Digraph.mem_induce_arcs] at he ⊢; exact ⟨h.2 he.1, he.2⟩⟩

/-- Deleting more vertices gives a smaller digraph. -/
theorem deleteVerts_anti (D : Digraph V) {X Y : Finset V} (h : X ⊆ Y) :
    (D.deleteVerts Y).IsSubgraph (D.deleteVerts X) :=
  induce_mono D (Finset.sdiff_subset_sdiff subset_rfl h)

/-- Deleting vertices is monotone in the digraph. -/
theorem IsSubgraph.deleteVerts {F D : Digraph V} (h : F.IsSubgraph D) (X : Finset V) :
    (F.deleteVerts X).IsSubgraph (D.deleteVerts X) := by
  refine ⟨?_, fun _ he => ?_⟩
  · simp only [Digraph.deleteVerts_verts]; exact Finset.sdiff_subset_sdiff h.1 subset_rfl
  · rw [Digraph.mem_deleteVerts_arcs] at he ⊢; exact ⟨h.2 he.1, he.2⟩

/-- A subgraph of `D` all of whose vertices lie in `X` is a subgraph of `D[X]`. -/
theorem IsSubgraph.induce_of_subset {F D : Digraph V} {X : Finset V} (h : F.IsSubgraph D)
    (hX : F.verts ⊆ X) : F.IsSubgraph (D.induce X) :=
  ⟨Finset.subset_inter h.1 hX, fun _ he => Digraph.mem_induce_arcs.2
    ⟨h.2 he, hX (Digraph.fst_mem_verts he), hX (Digraph.snd_mem_verts he)⟩⟩

/-- Subgraphs of `D[X]`: the subgraphs of `D` with vertices in `X`. -/
theorem isSubgraph_induce_iff {F D : Digraph V} {X : Finset V} :
    F.IsSubgraph (D.induce X) ↔ F.IsSubgraph D ∧ F.verts ⊆ X :=
  ⟨fun h => ⟨IsSubgraph.trans h (induce_isSubgraph D X),
      fun _ hv => (Finset.mem_inter.1 (h.1 hv)).2⟩,
    fun h => IsSubgraph.induce_of_subset h.1 h.2⟩

/-- Subgraphs of `D - X`: the subgraphs of `D` avoiding `X`. -/
theorem isSubgraph_deleteVerts_iff {F D : Digraph V} {X : Finset V} :
    F.IsSubgraph (D.deleteVerts X) ↔ F.IsSubgraph D ∧ Disjoint F.verts X := by
  rw [Digraph.deleteVerts_eq_induce, isSubgraph_induce_iff]
  constructor
  · rintro ⟨h, hX⟩
    exact ⟨h, Finset.disjoint_left.2 fun v hv hvX => (Finset.mem_sdiff.1 (hX hv)).2 hvX⟩
  · rintro ⟨h, hX⟩
    exact ⟨h, fun v hv => Finset.mem_sdiff.2 ⟨h.1 hv, Finset.disjoint_left.1 hX hv⟩⟩

/-- `F₁ ⊆ F₁ ∪ F₂`. -/
theorem isSubgraph_union_left (F₁ F₂ : Digraph V) : F₁.IsSubgraph (F₁.union F₂) :=
  ⟨Finset.subset_union_left, Finset.subset_union_left⟩

/-- `F₂ ⊆ F₁ ∪ F₂`. -/
theorem isSubgraph_union_right (F₁ F₂ : Digraph V) : F₂.IsSubgraph (F₁.union F₂) :=
  ⟨Finset.subset_union_right, Finset.subset_union_right⟩

/-- The union of two subgraphs of `D` is a subgraph of `D`. -/
theorem union_isSubgraph {F₁ F₂ D : Digraph V} (h₁ : F₁.IsSubgraph D) (h₂ : F₂.IsSubgraph D) :
    (F₁.union F₂).IsSubgraph D :=
  ⟨Finset.union_subset h₁.1 h₂.1, Finset.union_subset h₁.2 h₂.2⟩

/-- `F₁ ∪ F₂ ⊆ D` iff `F₁ ⊆ D` and `F₂ ⊆ D`. -/
theorem union_isSubgraph_iff {F₁ F₂ D : Digraph V} :
    (F₁.union F₂).IsSubgraph D ↔ F₁.IsSubgraph D ∧ F₂.IsSubgraph D :=
  ⟨fun h => ⟨IsSubgraph.trans (isSubgraph_union_left F₁ F₂) h,
      IsSubgraph.trans (isSubgraph_union_right F₁ F₂) h⟩,
    fun h => union_isSubgraph h.1 h.2⟩

/-- `F₁ ∩ F₂ ⊆ F₁`. -/
theorem inter_isSubgraph_left (F₁ F₂ : Digraph V) : (F₁.inter F₂).IsSubgraph F₁ :=
  ⟨Finset.inter_subset_left, Finset.inter_subset_left⟩

/-- `F₁ ∩ F₂ ⊆ F₂`. -/
theorem inter_isSubgraph_right (F₁ F₂ : Digraph V) : (F₁.inter F₂).IsSubgraph F₂ :=
  ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩

/-- A common subgraph of `F₁` and `F₂` is a subgraph of `F₁ ∩ F₂`. -/
theorem isSubgraph_inter {F F₁ F₂ : Digraph V} (h₁ : F.IsSubgraph F₁) (h₂ : F.IsSubgraph F₂) :
    F.IsSubgraph (F₁.inter F₂) :=
  ⟨Finset.subset_inter h₁.1 h₂.1, Finset.subset_inter h₁.2 h₂.2⟩

/-- Every member of a family is a subgraph of the union of the family. -/
theorem isSubgraph_biUnion {ι : Type} {s : Finset ι} {f : ι → Digraph V} {i : ι} (hi : i ∈ s) :
    (f i).IsSubgraph (Digraph.biUnion s f) :=
  ⟨Finset.subset_biUnion_of_mem (fun i => (f i).verts) hi,
    Finset.subset_biUnion_of_mem (fun i => (f i).arcs) hi⟩

/-- The union of a family of subgraphs of `D` is a subgraph of `D`. -/
theorem biUnion_isSubgraph {ι : Type} {s : Finset ι} {f : ι → Digraph V} {D : Digraph V}
    (h : ∀ i ∈ s, (f i).IsSubgraph D) : (Digraph.biUnion s f).IsSubgraph D :=
  ⟨Finset.biUnion_subset.2 fun i hi => (h i hi).1, Finset.biUnion_subset.2 fun i hi => (h i hi).2⟩

/-- The union of a family is a subgraph of `D` iff each member is. -/
theorem biUnion_isSubgraph_iff {ι : Type} {s : Finset ι} {f : ι → Digraph V} {D : Digraph V} :
    (Digraph.biUnion s f).IsSubgraph D ↔ ∀ i ∈ s, (f i).IsSubgraph D :=
  ⟨fun h _ hi => IsSubgraph.trans (isSubgraph_biUnion hi) h, biUnion_isSubgraph⟩

/-- The union over a smaller index set is a subgraph. -/
theorem biUnion_mono {ι : Type} {s t : Finset ι} (f : ι → Digraph V) (h : s ⊆ t) :
    (Digraph.biUnion s f).IsSubgraph (Digraph.biUnion t f) :=
  biUnion_isSubgraph fun _ hi => isSubgraph_biUnion (h hi)

/-- `F^rev ⊆ D^rev` for `F ⊆ D` (derived from the claim `sec_prelim_digraphs.rev_subgraph`). -/
theorem IsSubgraph.rev (hC : Paper.Statements.sec_prelim_digraphs.rev_subgraph) {F D : Digraph V}
    (h : F.IsSubgraph D) : F.rev.IsSubgraph D.rev :=
  hC V D F h

/-- `F^rev ⊆ D^rev` iff `F ⊆ D` (derived from the claim `sec_prelim_digraphs.rev_subgraph`). -/
theorem rev_isSubgraph_rev_iff (hC : Paper.Statements.sec_prelim_digraphs.rev_subgraph)
    {F D : Digraph V} : F.rev.IsSubgraph D.rev ↔ F.IsSubgraph D :=
  ⟨fun h => by simpa using IsSubgraph.rev hC h, IsSubgraph.rev hC⟩

/-- `F^rev ⊆ D` iff `F ⊆ D^rev` (derived from the claim `sec_prelim_digraphs.rev_subgraph`). -/
theorem rev_isSubgraph_iff (hC : Paper.Statements.sec_prelim_digraphs.rev_subgraph)
    {F D : Digraph V} : F.rev.IsSubgraph D ↔ F.IsSubgraph D.rev := by
  rw [← rev_isSubgraph_rev_iff hC, Digraph.rev_rev]

omit [DecidableEq V] in
/-- The empty digraph is a subgraph of every digraph. -/
theorem empty_isSubgraph (D : Digraph V) : (Digraph.empty : Digraph V).IsSubgraph D :=
  ⟨Finset.empty_subset _, Finset.empty_subset _⟩

omit [DecidableEq V] in
/-- A subgraph of `D` with the vertices of `D` and all arcs between them is `D`. -/
theorem IsSubgraph.eq_of_verts_arcs {F D : Digraph V} (h : F.IsSubgraph D) (hv : D.verts ⊆ F.verts)
    (ha : D.arcs ⊆ F.arcs) : F = D :=
  IsSubgraph.antisymm h ⟨hv, ha⟩

/-- Disjointness of digraphs is symmetric. -/
theorem VDisjoint.symm {F₁ F₂ : Digraph V} (h : VDisjoint F₁ F₂) : VDisjoint F₂ F₁ :=
  Disjoint.symm h

/-- Subgraphs of disjoint digraphs are disjoint. -/
theorem VDisjoint.mono {F₁ F₂ G₁ G₂ : Digraph V} (h : VDisjoint G₁ G₂) (h₁ : F₁.IsSubgraph G₁)
    (h₂ : F₂.IsSubgraph G₂) : VDisjoint F₁ F₂ :=
  Disjoint.mono h₁.1 h₂.1 h

end DigraphBasics

/-! ### First and last vertices -/

section Ends

variable {W W₁ W₂ Q Q₁ Q₂ : List V} {a b u v x y : V}

/-- `StartsAt W x` means `W.head? = some x`. -/
theorem startsAt_iff_head? : StartsAt W x ↔ W.head? = some x := Iff.rfl

/-- `EndsAt W y` means `W.getLast? = some y`. -/
theorem endsAt_iff_getLast? : EndsAt W y ↔ W.getLast? = some y := Iff.rfl

/-- The empty list has no first vertex. -/
@[simp] theorem not_startsAt_nil (x : V) : ¬ StartsAt [] x := by simp [StartsAt]

/-- The empty list has no last vertex. -/
@[simp] theorem not_endsAt_nil (x : V) : ¬ EndsAt [] x := by simp [EndsAt]

/-- The first vertex of `a :: W` is `a`. -/
@[simp] theorem startsAt_cons : StartsAt (a :: W) x ↔ a = x := by simp [StartsAt]

/-- The last vertex of `[a]` is `a`. -/
@[simp] theorem endsAt_singleton : EndsAt [a] x ↔ a = x := by simp [EndsAt]

/-- The last vertex of `a :: W` for non-empty `W` is the last vertex of `W`. -/
theorem endsAt_cons_of_ne_nil (h : W ≠ []) : EndsAt (a :: W) x ↔ EndsAt W x := by
  obtain ⟨c, W, rfl⟩ := List.exists_cons_of_ne_nil h
  simp [EndsAt, List.getLast?_cons]

/-- The last vertex of `a :: b :: W` is the last vertex of `b :: W`. -/
@[simp] theorem endsAt_cons_cons : EndsAt (a :: b :: W) x ↔ EndsAt (b :: W) x :=
  endsAt_cons_of_ne_nil (List.cons_ne_nil b W)

/-- A list with a first vertex is non-empty. -/
theorem StartsAt.ne_nil (h : StartsAt W x) : W ≠ [] := by rintro rfl; simp at h

/-- A list with a last vertex is non-empty. -/
theorem EndsAt.ne_nil (h : EndsAt W x) : W ≠ [] := by rintro rfl; simp at h

/-- The first vertex is a vertex of the list. -/
theorem StartsAt.mem (h : StartsAt W x) : x ∈ W := List.mem_of_mem_head? h

/-- The last vertex is a vertex of the list. -/
theorem EndsAt.mem (h : EndsAt W x) : x ∈ W := List.mem_of_getLast? h

/-- The first vertex is unique. -/
theorem StartsAt.unique (h : StartsAt W x) (h' : StartsAt W y) : x = y :=
  Option.some_injective _ (h.symm.trans h')

/-- The last vertex is unique. -/
theorem EndsAt.unique (h : EndsAt W x) (h' : EndsAt W y) : x = y :=
  Option.some_injective _ (h.symm.trans h')

/-- A non-empty list starts at its head. -/
theorem startsAt_head (h : W ≠ []) : StartsAt W (W.head h) := List.head?_eq_some_head h

/-- A non-empty list ends at its last entry. -/
theorem endsAt_getLast (h : W ≠ []) : EndsAt W (W.getLast h) := List.getLast?_eq_some_getLast h

/-- A non-empty list has a first vertex. -/
theorem exists_startsAt (h : W ≠ []) : ∃ x, StartsAt W x := ⟨_, startsAt_head h⟩

/-- A non-empty list has a last vertex. -/
theorem exists_endsAt (h : W ≠ []) : ∃ x, EndsAt W x := ⟨_, endsAt_getLast h⟩

/-- The head of a list starting at `x` is `x`. -/
theorem StartsAt.head_eq (h : StartsAt W x) : W.head (StartsAt.ne_nil h) = x :=
  StartsAt.unique (startsAt_head _) h

/-- The last entry of a list ending at `x` is `x`. -/
theorem EndsAt.getLast_eq (h : EndsAt W x) : W.getLast (EndsAt.ne_nil h) = x :=
  EndsAt.unique (endsAt_getLast _) h

/-- A list starting at `x` is `x :: W.tail`. -/
theorem StartsAt.eq_cons (h : StartsAt W x) : W = x :: W.tail := by
  cases W with
  | nil => simp at h
  | cons c W => simp at h; simp [h]

/-- A list ending at `y` is `W.dropLast ++ [y]`. -/
theorem EndsAt.eq_dropLast_append (h : EndsAt W y) : W = W.dropLast ++ [y] := by
  conv_lhs => rw [← List.dropLast_append_getLast (EndsAt.ne_nil h)]
  rw [EndsAt.getLast_eq h]

/-- `st(W^rev) = en(W)`. -/
@[simp] theorem startsAt_reverse : StartsAt W.reverse x ↔ EndsAt W x := by
  simp [StartsAt, EndsAt, List.head?_reverse]

/-- `en(W^rev) = st(W)`. -/
@[simp] theorem endsAt_reverse : EndsAt W.reverse x ↔ StartsAt W x := by
  simp [StartsAt, EndsAt, List.getLast?_reverse]

/-- `st(W^rev) = en(W)` (with `walkRev`). -/
@[simp] theorem startsAt_walkRev : StartsAt (walkRev W) x ↔ EndsAt W x := startsAt_reverse

/-- `en(W^rev) = st(W)` (with `walkRev`). -/
@[simp] theorem endsAt_walkRev : EndsAt (walkRev W) x ↔ StartsAt W x := endsAt_reverse

/-- `walkRev` is `List.reverse`. -/
@[simp] theorem walkRev_eq_reverse (W : List V) : walkRev W = W.reverse := rfl

/-- Appending at the end does not change the first vertex. -/
theorem StartsAt.append (h : StartsAt W₁ x) (W₂ : List V) : StartsAt (W₁ ++ W₂) x := by
  obtain ⟨c, W, rfl⟩ := List.exists_cons_of_ne_nil (StartsAt.ne_nil h)
  simpa using h

/-- Prepending does not change the last vertex. -/
theorem EndsAt.append (h : EndsAt W₂ y) (W₁ : List V) : EndsAt (W₁ ++ W₂) y := by
  unfold EndsAt at h ⊢
  rw [List.getLast?_append, h]; rfl

/-- The first vertex of `W₁ ++ W₂` for non-empty `W₁` is that of `W₁`. -/
theorem startsAt_append_of_ne_nil (h : W₁ ≠ []) : StartsAt (W₁ ++ W₂) x ↔ StartsAt W₁ x := by
  obtain ⟨c, W, rfl⟩ := List.exists_cons_of_ne_nil h
  simp

/-- The last vertex of `W₁ ++ W₂` for non-empty `W₂` is that of `W₂`. -/
theorem endsAt_append_of_ne_nil (h : W₂ ≠ []) : EndsAt (W₁ ++ W₂) y ↔ EndsAt W₂ y := by
  rw [← startsAt_reverse, List.reverse_append, startsAt_append_of_ne_nil (by simpa using h),
    startsAt_reverse]

/-- A non-empty initial segment has the same first vertex. -/
theorem startsAt_take {n : ℕ} (hn : n ≠ 0) : StartsAt (W.take n) x ↔ StartsAt W x := by
  simp [StartsAt, List.head?_take, hn]

/-- A non-empty final segment has the same last vertex. -/
theorem endsAt_drop {n : ℕ} (hn : n < W.length) : EndsAt (W.drop n) x ↔ EndsAt W x := by
  simp [EndsAt, List.getLast?_drop, Nat.not_le.2 hn]

/-- The first vertex of `W.drop n` is the entry `n` of `W`. -/
theorem startsAt_drop {n : ℕ} : StartsAt (W.drop n) x ↔ W[n]? = some x := by
  simp [StartsAt, List.head?_drop]

/-- The last vertex of `W.take n` (for `0 < n ≤ |W|`) is the entry `n - 1` of `W`. -/
theorem endsAt_take {n : ℕ} (hn : n ≠ 0) (hnW : n ≤ W.length) :
    EndsAt (W.take n) x ↔ W[n - 1]? = some x := by
  have : W[n - 1]? = some W[n - 1] := List.getElem?_eq_getElem (by omega)
  simp [EndsAt, List.getLast?_take, hn, this]

/-- `Q₁ · Q₂ = Q₁ ++ Q₂.tail` (definition). -/
@[simp] theorem concat_eq (Q₁ Q₂ : List V) : concat Q₁ Q₂ = Q₁ ++ Q₂.tail := rfl

/-- The vertices of `Q₁ · Q₂` are those of `Q₁` and of `Q₂`. -/
theorem mem_concat (h₁ : EndsAt Q₁ x) (h₂ : StartsAt Q₂ x) :
    v ∈ concat Q₁ Q₂ ↔ v ∈ Q₁ ∨ v ∈ Q₂ := by
  rw [concat_eq, List.mem_append]
  conv_rhs => rw [StartsAt.eq_cons h₂, List.mem_cons]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rintro (h | rfl | h)
    · exact Or.inl h
    · exact Or.inl (EndsAt.mem h₁)
    · exact Or.inr h

/-- `Q · [x] = Q`. -/
@[simp] theorem concat_singleton_right (Q : List V) (x : V) : concat Q [x] = Q := by simp

/-- `[x] · Q = Q` if `Q` starts at `x`. -/
theorem concat_singleton_left (h : StartsAt Q x) : concat [x] Q = Q := by
  rw [concat_eq, List.singleton_append, ← StartsAt.eq_cons h]

/-- Concatenation is associative (for a non-empty middle walk). -/
theorem concat_assoc (Q₁ : List V) {Q₂ : List V} (Q₃ : List V) (h : Q₂ ≠ []) :
    concat (concat Q₁ Q₂) Q₃ = concat Q₁ (concat Q₂ Q₃) := by
  obtain ⟨c, Q, rfl⟩ := List.exists_cons_of_ne_nil h
  simp

/-- The length of `Q₁ · Q₂`. -/
theorem length_concat (Q₁ : List V) (h : Q₂ ≠ []) :
    (concat Q₁ Q₂).length = Q₁.length + Q₂.length - 1 := by
  obtain ⟨c, Q, rfl⟩ := List.exists_cons_of_ne_nil h
  simp

/-- `(Q₁ · Q₂)^rev = Q₂^rev · Q₁^rev`. -/
theorem reverse_concat (h₁ : EndsAt Q₁ x) (h₂ : StartsAt Q₂ x) :
    (concat Q₁ Q₂).reverse = concat Q₂.reverse Q₁.reverse := by
  rw [EndsAt.eq_dropLast_append h₁, StartsAt.eq_cons h₂]
  simp

end Ends

/-! ### The arcs of a list -/

section ListArcs

variable {W W' Q₁ Q₂ : List V} {a b x : V} {e : V × V}

/-- The empty list traverses no arcs. -/
@[simp] theorem listArcs_nil : listArcs ([] : List V) = [] := rfl

/-- A trivial walk traverses no arcs. -/
@[simp] theorem listArcs_singleton (a : V) : listArcs [a] = [] := rfl

/-- The arcs traversed by `a :: b :: W`: `ab`, then those of `b :: W`. -/
@[simp] theorem listArcs_cons_cons (a b : V) (W : List V) :
    listArcs (a :: b :: W) = (a, b) :: listArcs (b :: W) := rfl

/-- The number of arcs traversed is the length `|W| - 1`. -/
@[simp] theorem length_listArcs (W : List V) : (listArcs W).length = W.length - 1 := by
  simp [listArcs]

/-- `(a, b)` is traversed by `W` iff `a, b` are consecutive entries of `W`. -/
theorem mem_listArcs_iff_infix : (a, b) ∈ listArcs W ↔ [a, b] <:+: W := by
  induction W with
  | nil => simp
  | cons c W ih =>
    cases W with
    | nil =>
      simp only [listArcs_singleton, List.not_mem_nil, false_iff]
      intro h; have := h.length_le; simp at this
    | cons d W =>
      rw [listArcs_cons_cons, List.mem_cons, ih]
      constructor
      · rintro (h | h)
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact (List.prefix_append [a, b] W).isInfix
        · exact List.infix_cons h
      · intro h
        rcases List.infix_cons_iff.1 h with h | h
        · left
          rw [List.cons_prefix_cons, List.cons_prefix_cons] at h
          rw [h.1, h.2.1]
        · exact Or.inr h

/-- Membership in `listArcs` as an infix. -/
theorem mem_listArcs : e ∈ listArcs W ↔ [e.1, e.2] <:+: W := mem_listArcs_iff_infix

/-- The arcs traversed by an infix are traversed by the list. -/
theorem listArcs_subset_of_infix (h : W' <:+: W) : listArcs W' ⊆ listArcs W :=
  fun _ he => mem_listArcs.2 ((mem_listArcs.1 he).trans h)

/-- The tail of a traversed arc is an entry. -/
theorem fst_mem_of_mem_listArcs (he : e ∈ listArcs W) : e.1 ∈ W :=
  (mem_listArcs.1 he).subset (by simp)

/-- The head of a traversed arc is an entry. -/
theorem snd_mem_of_mem_listArcs (he : e ∈ listArcs W) : e.2 ∈ W :=
  (mem_listArcs.1 he).subset (by simp)

/-- The arcs traversed by the reversed list are the reversed arcs. -/
theorem mem_listArcs_reverse : e ∈ listArcs W.reverse ↔ e.swap ∈ listArcs W := by
  rw [mem_listArcs, mem_listArcs, ← List.reverse_infix]
  simp

/-- The arcs traversed by `W₁ ++ W₂`. -/
theorem mem_listArcs_append {W₁ W₂ : List V} :
    e ∈ listArcs (W₁ ++ W₂) ↔ e ∈ listArcs W₁ ∨ e ∈ listArcs W₂ ∨
      (W₁.getLast? = some e.1 ∧ W₂.head? = some e.2) := by
  induction W₁ with
  | nil => simp
  | cons c W₁ ih =>
    cases W₁ with
    | nil =>
      cases W₂ with
      | nil => simp
      | cons d W₂ =>
        simp only [List.cons_append, List.nil_append, listArcs_cons_cons, List.mem_cons,
          listArcs_singleton, List.not_mem_nil, false_or, List.getLast?_singleton,
          List.head?_cons, Option.some.injEq]
        constructor
        · rintro (rfl | h)
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inl h
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inr h
          · exact Or.inl (by rw [h1, h2])
    | cons d W₁ =>
      rw [List.cons_append, List.cons_append, listArcs_cons_cons, List.mem_cons, ← List.cons_append,
        ih, listArcs_cons_cons, List.mem_cons, List.getLast?_cons_cons]
      tauto

/-- The arcs traversed by `Q₁ · Q₂` are those traversed by `Q₁` and by `Q₂`. -/
theorem mem_listArcs_concat (h₁ : EndsAt Q₁ x) (h₂ : StartsAt Q₂ x) :
    e ∈ listArcs (concat Q₁ Q₂) ↔ e ∈ listArcs Q₁ ∨ e ∈ listArcs Q₂ := by
  rw [StartsAt.eq_cons h₂]
  rw [concat_eq, List.tail_cons, mem_listArcs_append]
  cases hQ : Q₂.tail with
  | nil => simp
  | cons d T =>
    rw [listArcs_cons_cons, List.mem_cons]
    have hl : Q₁.getLast? = some x := h₁
    simp only [hl, List.head?_cons, Option.some.injEq]
    constructor
    · rintro (h | h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (by rw [h1, h2]))
    · rintro (h | rfl | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl h)

/-- A chain condition on a list is a condition on all traversed arcs. -/
theorem isChain_iff_listArcs {R : V → V → Prop} :
    W.IsChain R ↔ ∀ e ∈ listArcs W, R e.1 e.2 := by
  induction W with
  | nil => simp
  | cons c W ih =>
    cases W with
    | nil => simp
    | cons d W => rw [List.isChain_cons_cons, ih, listArcs_cons_cons, List.forall_mem_cons]

end ListArcs

/-! ### Walks -/

section Walks

variable {D D' : Digraph V} {W W' W₁ W₂ : List V} {a b u v x y : V} {e : V × V}

/-- A walk in terms of its traversed arcs. -/
theorem isWalk_iff_listArcs :
    IsWalk D W ↔ W ≠ [] ∧ (∀ v ∈ W, v ∈ D.verts) ∧ ∀ e ∈ listArcs W, e ∈ D.arcs := by
  unfold IsWalk; rw [isChain_iff_listArcs]

/-- A walk is non-empty. -/
theorem IsWalk.ne_nil (h : IsWalk D W) : W ≠ [] := h.1

/-- The vertices of a walk are vertices of the digraph. -/
theorem IsWalk.mem_verts (h : IsWalk D W) (hv : v ∈ W) : v ∈ D.verts := h.2.1 v hv

/-- Consecutive vertices of a walk form arcs. -/
theorem IsWalk.isChain (h : IsWalk D W) : W.IsChain (fun u v => (u, v) ∈ D.arcs) := h.2.2

/-- The arcs traversed by a walk are arcs of the digraph. -/
theorem IsWalk.mem_arcs (h : IsWalk D W) (he : e ∈ listArcs W) : e ∈ D.arcs :=
  (isWalk_iff_listArcs.1 h).2.2 e he

/-- A trivial walk `[v]` is a walk of `D` iff `v ∈ V(D)`. -/
@[simp] theorem isWalk_singleton_iff : IsWalk D [v] ↔ v ∈ D.verts :=
  ⟨fun h => IsWalk.mem_verts h (List.mem_singleton_self v), isWalk_singleton⟩

/-- `u, v, …` is a walk iff `uv` is an arc and `v, …` is a walk. -/
theorem isWalk_cons_cons {W : List V} :
    IsWalk D (u :: v :: W) ↔ (u, v) ∈ D.arcs ∧ IsWalk D (v :: W) := by
  unfold IsWalk
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, List.mem_cons, forall_eq_or_imp, true_and,
    List.isChain_cons_cons]
  constructor
  · rintro ⟨⟨-, hv⟩, h1, h2⟩; exact ⟨h1, hv, h2⟩
  · rintro ⟨h1, hv, h2⟩; exact ⟨⟨Digraph.tail_mem_verts h1, hv⟩, h1, h2⟩

/-- `[u, v]` is a walk iff `uv` is an arc. -/
theorem isWalk_pair : IsWalk D [u, v] ↔ (u, v) ∈ D.arcs := by
  rw [isWalk_cons_cons, isWalk_singleton_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, Digraph.head_mem_verts h⟩⟩

/-- Prepending the tail of an arc to a walk starting at its head gives a walk. -/
theorem IsWalk.cons (h : IsWalk D W) (hW : StartsAt W v) (huv : (u, v) ∈ D.arcs) :
    IsWalk D (u :: W) := by
  rw [StartsAt.eq_cons hW] at h ⊢
  exact isWalk_cons_cons.2 ⟨huv, h⟩

/-- Removing the first vertex of a walk with at least two vertices gives a walk. -/
theorem IsWalk.of_cons (h : IsWalk D (u :: W)) (hW : W ≠ []) : IsWalk D W := by
  obtain ⟨c, W, rfl⟩ := List.exists_cons_of_ne_nil hW
  exact (isWalk_cons_cons.1 h).2

/-- The join of two walks along an arc from the end of the first to the start of the second. -/
theorem IsWalk.append (h₁ : IsWalk D W₁) (h₂ : IsWalk D W₂) (hx : EndsAt W₁ x) (hy : StartsAt W₂ y)
    (hxy : (x, y) ∈ D.arcs) : IsWalk D (W₁ ++ W₂) := by
  refine ⟨by simp [IsWalk.ne_nil h₁], fun v hv => ?_,
    List.isChain_append.2 ⟨IsWalk.isChain h₁, IsWalk.isChain h₂, ?_⟩⟩
  · rcases List.mem_append.1 hv with hv | hv
    · exact IsWalk.mem_verts h₁ hv
    · exact IsWalk.mem_verts h₂ hv
  · intro a ha b hb
    have ha' : a = x := Option.some_injective _ (ha.symm.trans hx)
    have hb' : b = y := Option.some_injective _ (hb.symm.trans hy)
    subst ha' hb'; exact hxy

/-- The concatenation `Q₁ · Q₂` of walks with `en(Q₁) = st(Q₂)` is a walk (derived from the claim
`sec_prelim_digraphs.concat_wd`). -/
theorem IsWalk.concat (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) (h₁ : IsWalk D W₁)
    (h₂ : IsWalk D W₂) (hx₁ : EndsAt W₁ x) (hx₂ : StartsAt W₂ x) : IsWalk D (concat W₁ W₂) := by
  classical
  exact (hC V D W₁ W₂ x h₁ h₂ hx₁ hx₂).1

/-- The first vertex of the concatenation `Q₁ · Q₂` of walks is the first vertex of `Q₁` (derived
from the claim `sec_prelim_digraphs.concat_wd`). -/
theorem StartsAt.concat (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) (h₁ : IsWalk D W₁)
    (h₂ : IsWalk D W₂) (hx₁ : EndsAt W₁ x) (hx₂ : StartsAt W₂ x) (h : StartsAt W₁ a) :
    StartsAt (concat W₁ W₂) a := by
  classical
  exact (hC V D W₁ W₂ x h₁ h₂ hx₁ hx₂).2.1 a h

/-- The last vertex of the concatenation `Q₁ · Q₂` of walks is the last vertex of `Q₂` (derived from
the claim `sec_prelim_digraphs.concat_wd`). -/
theorem EndsAt.concat (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) (h₁ : IsWalk D W₁)
    (h₂ : IsWalk D W₂) (hx₁ : EndsAt W₁ x) (hx₂ : StartsAt W₂ x) (h : EndsAt W₂ b) :
    EndsAt (concat W₁ W₂) b := by
  classical
  exact (hC V D W₁ W₂ x h₁ h₂ hx₁ hx₂).2.2 b h

/-- A non-empty infix (contiguous sublist) of a walk is a walk. -/
theorem IsWalk.infix (h : IsWalk D W) (h' : W' <:+: W) (hne : W' ≠ []) : IsWalk D W' :=
  ⟨hne, fun _ hv => IsWalk.mem_verts h (h'.subset hv), (IsWalk.isChain h).infix h'⟩

/-- A non-empty initial segment of a walk is a walk. -/
theorem IsWalk.take (h : IsWalk D W) {n : ℕ} (hn : n ≠ 0) : IsWalk D (W.take n) :=
  IsWalk.infix h (List.take_prefix n W).isInfix (by simp [hn, IsWalk.ne_nil h])

/-- A non-empty final segment of a walk is a walk. -/
theorem IsWalk.drop (h : IsWalk D W) {n : ℕ} (hn : n < W.length) : IsWalk D (W.drop n) :=
  IsWalk.infix h (List.drop_suffix n W).isInfix (by simp; omega)

/-- The reversed list `W^rev` of a walk of `D` is a walk of `D^rev` (derived from the claim
`sec_prelim_digraphs.rev_walk`). -/
theorem IsWalk.reverse [DecidableEq V] (hC : Paper.Statements.sec_prelim_digraphs.rev_walk)
    (h : IsWalk D W) : IsWalk D.rev W.reverse :=
  hC V D W h

/-- `W^rev` is a walk of `D^rev` iff `W` is a walk of `D` (derived from the claim
`sec_prelim_digraphs.rev_walk`). -/
theorem isWalk_reverse_rev [DecidableEq V] (hC : Paper.Statements.sec_prelim_digraphs.rev_walk) :
    IsWalk D.rev W.reverse ↔ IsWalk D W :=
  ⟨fun h => by simpa using IsWalk.reverse hC h, IsWalk.reverse hC⟩

/-- `W` is a walk of `D^rev` iff `W^rev` is a walk of `D` (derived from the claim
`sec_prelim_digraphs.rev_walk`). -/
theorem isWalk_rev_iff [DecidableEq V] (hC : Paper.Statements.sec_prelim_digraphs.rev_walk) :
    IsWalk D.rev W ↔ IsWalk D W.reverse := by
  conv_lhs => rw [← List.reverse_reverse W]
  exact isWalk_reverse_rev hC

/-- Walks of `D[X]`: the walks of `D` with all vertices in `X`. -/
theorem isWalk_induce_iff [DecidableEq V] {X : Finset V} :
    IsWalk (D.induce X) W ↔ IsWalk D W ∧ ∀ v ∈ W, v ∈ X := by
  simp only [isWalk_iff_listArcs, Digraph.induce_verts, Finset.mem_inter, Digraph.mem_induce_arcs]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨h0, fun v hv => (h1 v hv).1, fun e he => (h2 e he).1⟩, fun v hv => (h1 v hv).2⟩
  · rintro ⟨⟨h0, h1, h2⟩, hX⟩
    exact ⟨h0, fun v hv => ⟨h1 v hv, hX v hv⟩, fun e he =>
      ⟨h2 e he, hX _ (fst_mem_of_mem_listArcs he), hX _ (snd_mem_of_mem_listArcs he)⟩⟩

/-- Walks of `D - X`: the walks of `D` avoiding `X`. -/
theorem isWalk_deleteVerts_iff [DecidableEq V] {X : Finset V} :
    IsWalk (D.deleteVerts X) W ↔ IsWalk D W ∧ ∀ v ∈ W, v ∉ X := by
  rw [Digraph.deleteVerts_eq_induce, isWalk_induce_iff]
  constructor
  · rintro ⟨h, hX⟩; exact ⟨h, fun v hv => (Finset.mem_sdiff.1 (hX v hv)).2⟩
  · rintro ⟨h, hX⟩; exact ⟨h, fun v hv => Finset.mem_sdiff.2 ⟨IsWalk.mem_verts h hv, hX v hv⟩⟩

/-- Two consecutive entries of a walk are distinct. -/
theorem IsWalk.fst_ne_snd (h : IsWalk D W) (he : e ∈ listArcs W) : e.1 ≠ e.2 :=
  D.loopless e (IsWalk.mem_arcs h he)

/-- The vertex set of a walk is contained in the vertex set of the digraph. -/
theorem IsWalk.toFinset_subset [DecidableEq V] (h : IsWalk D W) : W.toFinset ⊆ D.verts :=
  fun _ hv => IsWalk.mem_verts h (List.mem_toFinset.1 hv)

end Walks

/-! ### The digraph formed by a list -/

section ListGraph

variable [DecidableEq V] {D : Digraph V} {W W' : List V} {e : V × V}

/-- The vertices of the subgraph formed by a list are its entries. -/
@[simp] theorem listGraph_verts (W : List V) : (listGraph W).verts = W.toFinset := rfl

/-- Membership in the vertex set of the subgraph formed by a list. -/
theorem mem_listGraph_verts {v : V} : v ∈ (listGraph W).verts ↔ v ∈ W := List.mem_toFinset

/-- The arcs of the subgraph formed by a list: the traversed pairs that are not loops. -/
theorem mem_listGraph_arcs : e ∈ (listGraph W).arcs ↔ e ∈ listArcs W ∧ e.1 ≠ e.2 := by
  simp [listGraph]

/-- For a walk, the arcs of `listGraph W` are exactly the arcs traversed by `W`. -/
theorem IsWalk.mem_listGraph_arcs {D : Digraph V} (h : IsWalk D W) :
    e ∈ (listGraph W).arcs ↔ e ∈ listArcs W :=
  ⟨fun he => (Paper.Lib.mem_listGraph_arcs.1 he).1,
    fun he => Paper.Lib.mem_listGraph_arcs.2 ⟨he, IsWalk.fst_ne_snd h he⟩⟩

/-- When the digraph formed by a list is a subgraph of `D`: all entries are vertices of `D`, and
all traversed pairs of distinct entries are arcs of `D` (unfolding of `listGraph` and `IsSubgraph`;
for a path, the claim `sec_prelim_digraphs.path_subgraph` is the statement that these conditions
hold). -/
theorem listGraph_isSubgraph_iff {D : Digraph V} :
    (listGraph W).IsSubgraph D ↔
      (∀ v ∈ W, v ∈ D.verts) ∧ ∀ e ∈ listArcs W, e.1 ≠ e.2 → e ∈ D.arcs := by
  constructor
  · intro h
    exact ⟨fun v hv => h.1 (mem_listGraph_verts.2 hv),
      fun e he hne => h.2 (Paper.Lib.mem_listGraph_arcs.2 ⟨he, hne⟩)⟩
  · rintro ⟨hv, ha⟩
    exact ⟨fun v hv' => hv v (mem_listGraph_verts.1 hv'),
      fun e he => ha e (Paper.Lib.mem_listGraph_arcs.1 he).1 (Paper.Lib.mem_listGraph_arcs.1 he).2⟩

/-- A walk of `D` is a walk of the subgraph that it forms. -/
theorem IsWalk.isWalk_listGraph (h : IsWalk D W) : IsWalk (listGraph W) W := by
  rw [isWalk_iff_listArcs]
  exact ⟨IsWalk.ne_nil h, fun v hv => mem_listGraph_verts.2 hv,
    fun e he => (IsWalk.mem_listGraph_arcs h).2 he⟩

/-- A non-empty list without repetitions is a path of the digraph that it forms. -/
theorem isPath_listGraph_of_nodup (hne : W ≠ []) (hW : W.Nodup) : IsPath (listGraph W) W := by
  refine ⟨isWalk_iff_listArcs.2 ⟨hne, fun v hv => mem_listGraph_verts.2 hv,
    fun e he => Paper.Lib.mem_listGraph_arcs.2 ⟨he, ?_⟩⟩, hW⟩
  have hnd := (mem_listArcs.1 he).nodup hW
  simpa using hnd

/-- The subgraph formed by an infix is a subgraph of the subgraph formed by the list. -/
theorem listGraph_isSubgraph_of_infix (h : W' <:+: W) : (listGraph W').IsSubgraph (listGraph W) :=
  ⟨fun v hv => mem_listGraph_verts.2 (h.subset (mem_listGraph_verts.1 hv)), fun e he => by
    rw [Paper.Lib.mem_listGraph_arcs] at he ⊢; exact ⟨listArcs_subset_of_infix h he.1, he.2⟩⟩

/-- `listGraph (W^rev) = (listGraph W)^rev`. -/
theorem listGraph_reverse (W : List V) : listGraph W.reverse = (listGraph W).rev := by
  refine Digraph.ext' (by simp) ?_
  ext e
  rw [Digraph.mem_rev_arcs, Paper.Lib.mem_listGraph_arcs, Paper.Lib.mem_listGraph_arcs,
    mem_listArcs_reverse]
  simp [eq_comm]

/-- The vertices of the subgraph formed by a cycle are the entries of its list. -/
@[simp] theorem cycleGraph_verts (C : List V) : (cycleGraph C).verts = C.toFinset := by
  ext v; simp only [cycleGraph, listGraph_verts, List.mem_toFinset, List.mem_append]
  constructor
  · rintro (h | h)
    · exact h
    · exact List.mem_of_mem_take h
  · exact Or.inl

/-- The arcs of the subgraph formed by a cycle: those of the path and the closing arc. -/
theorem IsCycle.mem_cycleGraph_arcs {D : Digraph V} {C : List V} (h : IsCycle D C) :
    e ∈ (cycleGraph C).arcs ↔
      e ∈ listArcs C ∨ (C.getLast? = some e.1 ∧ C.head? = some e.2) := by
  obtain ⟨-, hP, a, b, ha, hb, hab⟩ := h
  have hC : C.take 1 = [b] := by
    obtain ⟨c, T, rfl⟩ := List.exists_cons_of_ne_nil hP.1.1
    simp at hb; simp [hb]
  rw [cycleGraph, Paper.Lib.mem_listGraph_arcs, hC, mem_listArcs_append]
  simp only [listArcs_singleton, List.not_mem_nil, false_or, List.head?_cons, ha, hb,
    Option.some.injEq]
  constructor
  · rintro ⟨h | h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨Or.inl h, IsWalk.fst_ne_snd hP.1 h⟩
    · refine ⟨Or.inr h, ?_⟩
      rw [← h.1, ← h.2]; exact D.loopless _ hab

/-- The subgraph formed by a cycle of `D` is a subgraph of `D` (derived from the claim
`sec_prelim_digraphs.cycle_subgraph`). -/
theorem IsCycle.cycleGraph_isSubgraph (hC : Paper.Statements.sec_prelim_digraphs.cycle_subgraph)
    {D : Digraph V} {C : List V} (h : IsCycle D C) : (cycleGraph C).IsSubgraph D :=
  hC V D C h

end ListGraph

/-! ### Paths -/

section Paths

variable {D D' : Digraph V} {Q Q' Q₁ Q₂ : List V} {a b u v x y : V} {e : V × V}

/-- A path is a walk. -/
theorem IsPath.isWalk (h : IsPath D Q) : IsWalk D Q := h.1

/-- A path has no repeated vertex. -/
theorem IsPath.nodup (h : IsPath D Q) : Q.Nodup := h.2

/-- A path is non-empty. -/
theorem IsPath.ne_nil (h : IsPath D Q) : Q ≠ [] := h.1.1

/-- The vertices of a path are vertices of the digraph. -/
theorem IsPath.mem_verts (h : IsPath D Q) (hv : v ∈ Q) : v ∈ D.verts := IsWalk.mem_verts h.1 hv

/-- The arcs traversed by a path are arcs of the digraph. -/
theorem IsPath.mem_arcs (h : IsPath D Q) (he : e ∈ listArcs Q) : e ∈ D.arcs :=
  IsWalk.mem_arcs h.1 he

/-- A trivial path `[v]` is a path of `D` iff `v ∈ V(D)` (derived from the claim
`sec_prelim_digraphs.trivial_path`). -/
theorem isPath_singleton_iff (hC : Paper.Statements.sec_prelim_digraphs.trivial_path) :
    IsPath D [v] ↔ v ∈ D.verts :=
  ⟨fun h => IsPath.mem_verts h (List.mem_singleton_self v), isPath_singleton hC⟩

/-- `[u, v]` is a path iff `uv` is an arc. -/
theorem isPath_pair : IsPath D [u, v] ↔ (u, v) ∈ D.arcs :=
  ⟨fun h => isWalk_pair.1 h.1, fun h => ⟨isWalk_pair.2 h, by simpa using D.loopless _ h⟩⟩

/-- `u, v, …` is a path iff `uv` is an arc, `u` does not occur later, and `v, …` is a path. -/
theorem isPath_cons_cons {Q : List V} :
    IsPath D (u :: v :: Q) ↔ (u, v) ∈ D.arcs ∧ u ∉ v :: Q ∧ IsPath D (v :: Q) := by
  unfold IsPath
  rw [isWalk_cons_cons, List.nodup_cons]
  tauto

/-- Prepending a new vertex along an arc to a path gives a path. -/
theorem IsPath.cons (h : IsPath D Q) (hQ : StartsAt Q v) (huv : (u, v) ∈ D.arcs) (hu : u ∉ Q) :
    IsPath D (u :: Q) :=
  ⟨IsWalk.cons h.1 hQ huv, List.nodup_cons.2 ⟨hu, h.2⟩⟩

/-- The join of two disjoint paths along an arc is a path. -/
theorem IsPath.append (h₁ : IsPath D Q₁) (h₂ : IsPath D Q₂) (hx : EndsAt Q₁ x) (hy : StartsAt Q₂ y)
    (hxy : (x, y) ∈ D.arcs) (hd : ∀ v ∈ Q₁, v ∉ Q₂) : IsPath D (Q₁ ++ Q₂) :=
  ⟨IsWalk.append h₁.1 h₂.1 hx hy hxy,
    List.nodup_append.2 ⟨h₁.2, h₂.2, fun a ha _ hb hab => hd a ha (hab ▸ hb)⟩⟩

/-- The concatenation `Q₁ · Q₂` of paths with `en(Q₁) = x = st(Q₂)` and no other common vertex is a
path (it is a walk by the claim `sec_prelim_digraphs.concat_wd`, taken as the argument `hC`). -/
theorem IsPath.concat (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) (h₁ : IsPath D Q₁)
    (h₂ : IsPath D Q₂) (hx₁ : EndsAt Q₁ x) (hx₂ : StartsAt Q₂ x) (hd : ∀ v ∈ Q₁, v ∈ Q₂ → v = x) :
    IsPath D (concat Q₁ Q₂) := by
  refine ⟨IsWalk.concat hC h₁.1 h₂.1 hx₁ hx₂, ?_⟩
  have h2 := h₂.2
  rw [StartsAt.eq_cons hx₂, List.nodup_cons] at h2
  rw [concat_eq]
  refine List.nodup_append.2 ⟨h₁.2, h2.2, fun a ha b hb hab => ?_⟩
  subst hab
  have := hd a ha (List.mem_of_mem_tail hb)
  subst this
  exact h2.1 hb

/-- The reversed list `Q^rev` of a path of `D` is a path of `D^rev` (derived from the claim
`sec_prelim_digraphs.rev_path`). -/
theorem IsPath.reverse [DecidableEq V] (hC : Paper.Statements.sec_prelim_digraphs.rev_path)
    (h : IsPath D Q) : IsPath D.rev Q.reverse :=
  (hC V D Q h).1

/-- `Q^rev` is a path of `D^rev` iff `Q` is a path of `D` (derived from the claim
`sec_prelim_digraphs.rev_path`). -/
theorem isPath_reverse_rev [DecidableEq V] (hC : Paper.Statements.sec_prelim_digraphs.rev_path) :
    IsPath D.rev Q.reverse ↔ IsPath D Q :=
  ⟨fun h => by simpa using IsPath.reverse hC h, IsPath.reverse hC⟩

/-- `Q` is a path of `D^rev` iff `Q^rev` is a path of `D` (derived from the claim
`sec_prelim_digraphs.rev_path`). -/
theorem isPath_rev_iff [DecidableEq V] (hC : Paper.Statements.sec_prelim_digraphs.rev_path) :
    IsPath D.rev Q ↔ IsPath D Q.reverse := by
  conv_lhs => rw [← List.reverse_reverse Q]
  exact isPath_reverse_rev hC

/-- Paths of `D[X]`: the paths of `D` with all vertices in `X`. -/
theorem isPath_induce_iff [DecidableEq V] {X : Finset V} :
    IsPath (D.induce X) Q ↔ IsPath D Q ∧ ∀ v ∈ Q, v ∈ X := by
  unfold IsPath; rw [isWalk_induce_iff]; tauto

/-- Paths of `D - X`: the paths of `D` avoiding `X`. -/
theorem isPath_deleteVerts_iff [DecidableEq V] {X : Finset V} :
    IsPath (D.deleteVerts X) Q ↔ IsPath D Q ∧ ∀ v ∈ Q, v ∉ X := by
  unfold IsPath; rw [isWalk_deleteVerts_iff]; tauto

/-- A path has at most `|V(D)|` vertices. -/
theorem IsPath.length_le [DecidableEq V] (h : IsPath D Q) : Q.length ≤ D.verts.card := by
  rw [← List.toFinset_card_of_nodup h.2]
  exact Finset.card_le_card (IsWalk.toFinset_subset h.1)

/-- The subgraph formed by a path of `D` is a subgraph of `D` (derived from the claim
`sec_prelim_digraphs.path_subgraph`). -/
theorem IsPath.listGraph_isSubgraph [DecidableEq V]
    (hC : Paper.Statements.sec_prelim_digraphs.path_subgraph) (h : IsPath D Q) :
    (listGraph Q).IsSubgraph D :=
  hC V D Q h

end Paths

end Paper.Lib
