import Paper.Defs.WellLinked

/-!
# Expansions and the digraph `H(w, ℓ)` (Section 3.5, `sec:prelim-expansions`)
-/

namespace Paper.Defs

variable {V : Type} [DecidableEq V]

/-- `def:expansion`: "Let `H` be a digraph. An `H`-expansion in a digraph `D` consists of pairwise
vertex-disjoint non-empty strongly connected subgraphs `Z_v` for `v ∈ V(H)`, and pairwise
vertex-disjoint paths `R_{uv}` for `uv ∈ E(H)`, such that each path `R_{uv}` starts in `Z_u`, ends in
`Z_v`, and meets `⋃_{x ∈ V(H)} V(Z_x)` exactly in its two end vertices."

Formalization: `IsExpansion H D Z R` with `Z : W → Digraph V` and `R : W × W → List V`, where only the
values at vertices and arcs of `H` matter. Non-emptiness is part of `IsStronglyConnected`. "Meets ...
exactly in its two end vertices" is: every vertex of `R_{uv}` in `⋃ V(Z_x)` is the first or the last
vertex of `R_{uv}` (the two end vertices lie in `Z_u` and `Z_v` by the previous conditions). -/
def IsExpansion {W : Type} [DecidableEq W] (H : Digraph W) (D : Digraph V) (Z : W → Digraph V)
    (R : W × W → List V) : Prop :=
  (∀ v ∈ H.verts, (Z v).IsSubgraph D ∧ IsStronglyConnected (Z v)) ∧
  (∀ u ∈ H.verts, ∀ v ∈ H.verts, u ≠ v → VDisjoint (Z u) (Z v)) ∧
  (∀ e ∈ H.arcs, IsPath D (R e)) ∧
  (∀ e ∈ H.arcs, ∀ f ∈ H.arcs, e ≠ f → Disjoint (R e).toFinset (R f).toFinset) ∧
  (∀ e ∈ H.arcs, (∃ x ∈ (Z e.1).verts, StartsAt (R e) x) ∧ (∃ y ∈ (Z e.2).verts, EndsAt (R e) y) ∧
    ∀ x ∈ R e, x ∈ H.verts.biUnion (fun z => (Z z).verts) → StartsAt (R e) x ∨ EndsAt (R e) x)

/-- `D` contains an `H`-expansion. -/
def HasExpansion {W : Type} [DecidableEq W] (H : Digraph W) (D : Digraph V) : Prop :=
  ∃ Z R, IsExpansion H D Z R

/-- Section 3.5: "For a digraph `H`, let `k_H = |V(H)| + |E(H)|` be the total number of its vertices
and arcs." -/
def kH {W : Type} (H : Digraph W) : ℕ := H.verts.card + H.arcs.card

/-- The vertex set of `H(w,ℓ)` (see `Hwl`): the triples `(j, false, i)` form `I_j` and the triples
`(j, true, i)` form `O_j`, for `0 ≤ j ≤ ℓ` and `0 ≤ i < w`. -/
def HwlVerts (w ℓ : ℕ) : Finset (ℕ × Bool × ℕ) :=
  (Finset.range (ℓ + 1)) ×ˢ (Finset.univ ×ˢ Finset.range w)

/-- The arcs of `H(w,ℓ)` (see `Hwl`), for the bijections `χ_j` given by `σ j`. -/
def HwlArcs (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w)) : Finset ((ℕ × Bool × ℕ) × (ℕ × Bool × ℕ)) :=
  ((Finset.range (ℓ + 1)) ×ˢ (Finset.range w ×ˢ Finset.range w)).image
      (fun t => ((t.1, false, t.2.1), (t.1, true, t.2.2))) ∪
  ((Finset.range ℓ) ×ˢ (Finset.univ : Finset (Fin w))).image
      (fun t => ((t.1, true, (t.2 : ℕ)), (t.1 + 1, false, ((σ t.1 t.2 : Fin w) : ℕ)))) ∪
  (Finset.range w ×ˢ Finset.range w).image (fun t => ((ℓ, true, t.1), (0, false, t.2)))

/-- `def:Hwl`: "Let `w, ℓ ≥ 1` be integers. The vertex set of `H(w,ℓ)` is the union of pairwise
disjoint sets `I_j` and `O_j` for `0 ≤ j ≤ ℓ`, each of size `w`. We fix bijections
`χ_j : O_j → I_{j+1}` for `0 ≤ j < ℓ`. All statements below hold for every choice of these
bijections. The arc set of `H(w,ℓ)` consists of
* the arcs `uv` with `u ∈ I_j` and `v ∈ O_j`, for `0 ≤ j ≤ ℓ`;
* the arcs `vχ_j(v)` with `v ∈ O_j`, for `0 ≤ j < ℓ`; and
* the arcs `vu` with `v ∈ O_ℓ` and `u ∈ I₀`."

Formalization: vertices are triples `(j, b, i)` with `0 ≤ j ≤ ℓ`, `0 ≤ i < w`; `I_j` is `b = false`
and `O_j` is `b = true`. Every bijection `O_j → I_{j+1}` is `(j, true, i) ↦ (j+1, false, σ_j(i))` for
a unique permutation `σ_j` of `{0, …, w-1}`, so the parameter `σ` ranges over all choices of the
bijections `χ_j` (the values `σ j` for `j ≥ ℓ` are not used). -/
def Hwl (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w)) : Digraph (ℕ × Bool × ℕ) where
  verts := HwlVerts w ℓ
  arcs := HwlArcs w ℓ σ
  arcs_sub := by
    intro e he
    simp only [HwlArcs, HwlVerts, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, true_and] at he ⊢
    rcases he with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · exact ⟨⟨ht.1, ht.2.1⟩, ⟨ht.1, ht.2.2⟩⟩
    · exact ⟨⟨by simp only; omega, t.2.2⟩, ⟨by simp only; omega, (σ t.1 t.2).2⟩⟩
    · exact ⟨⟨by simp only; omega, ht.1⟩, ⟨by simp only; omega, ht.2⟩⟩
  loopless := by
    intro e he
    simp only [HwlArcs, Finset.mem_union, Finset.mem_image] at he
    rcases he with (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩) | ⟨t, _, rfl⟩ <;> simp

end Paper.Defs
