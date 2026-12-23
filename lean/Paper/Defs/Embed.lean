import Paper.Defs.Expansion
import Paper.Defs.Prep
import Paper.Defs.Prelim
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The subcubic target `H₃` and the conflict graph of the embedding criterion
(Section 10, `sec:embed`, main.tex lines 6204-6299)

The four theorems of this file (`subcubicLen_ge_three`, `subcubicCycleArc_ne`, `NonIncident.symm`,
`not_nonIncident_self`) are not claims of the paper: they are the proof obligations of the definitions
`H3` (a `Digraph` must be loopless) and `conflictGraph` (a `SimpleGraph` must be symmetric and
irreflexive), stated separately so that these definitions typecheck. The claims of `lem:subcubic`
about `H₃` are in `Paper.Statements` (`lem_subcubic` and its steps).
-/

namespace Paper.Defs

/-! ### The construction of `lem:subcubic` -/

section Subcubic

variable {W : Type} [DecidableEq W]

/-- `lem:subcubic` (main.tex line 6225): "for `v ∈ V(H)`, let `d_v` be the *total degree* of `v`,
that is, the number of arcs of `H` with end `v`."

Formalization: the number of arcs `e` of `H` with `e.1 = v` (tail) or `e.2 = v` (head). An arc has
two distinct ends (no loops), so each arc at `v` is counted once. -/
def totalDeg {U : Type} [DecidableEq U] (H : Digraph U) (v : U) : ℕ :=
  (H.arcs.filter (fun e => e.1 = v ∨ e.2 = v)).card

/-- `lem:subcubic` (main.tex line 6227): "we take a cycle `Z_v` of length `s_v = max(3, d_v)`". -/
def subcubicLen (H : Digraph W) (v : W) : ℕ := max 3 (totalDeg H v)

/-- `lem:subcubic` (main.tex line 6227): "we assign distinct vertices of `Z_v` to the arcs of `H`
with end `v`, in any way."

Formalization: the cycle `Z_v` has the vertices `(v, 0), …, (v, s_v - 1)` (see `subcubicVerts`) and
the arcs `(v, i) → (v, (i + 1) mod s_v)` (see `subcubicCycleArc`); an
assignment gives, for every arc `e` of `H` and every end `v` of `e`, an index `idx e v < s_v` (the
vertex `(v, idx e v)` of `Z_v` assigned to `e`), such that distinct arcs with the common end `v` get
distinct indices. Values of `idx` at non-arcs or at non-ends are irrelevant.

Reading: the paper takes "a cycle `Z_v` of length `s_v` on new vertices"; we fix the cycle
`(v,0) → (v,1) → ⋯ → (v,s_v-1) → (v,0)` and let the assignment be arbitrary. Every choice of a cycle
on `s_v` new vertices together with an assignment is isomorphic to this fixed cycle with some
assignment (rename the vertices of `Z_v` along the cycle), and every claim of the paper about `H₃`
is invariant under isomorphism, so quantifying over all assignments covers all choices. -/
structure SubcubicAssignment (H : Digraph W) where
  /-- `lem:subcubic` (main.tex line 6227): `idx e v` is the index in `Z_v` of the vertex assigned to the
  arc `e` at its end `v`. -/
  idx : W × W → W → ℕ
  /-- `lem:subcubic` (main.tex line 6227): the assigned vertex is a vertex of `Z_v`. -/
  idx_lt : ∀ e ∈ H.arcs, ∀ v, (e.1 = v ∨ e.2 = v) → idx e v < subcubicLen H v
  /-- `lem:subcubic` (main.tex line 6227): "we assign distinct vertices of `Z_v` to the arcs of `H` with
  end `v`": distinct arcs with the common end `v` are assigned distinct vertices of `Z_v`. -/
  idx_inj : ∀ e ∈ H.arcs, ∀ e' ∈ H.arcs, ∀ v, (e.1 = v ∨ e.2 = v) → (e'.1 = v ∨ e'.2 = v) →
    idx e v = idx e' v → e = e'

/-- `lem:subcubic` (main.tex lines 6226-6227): the vertex set of `H₃`, the union of the vertex sets of the cycles `Z_v`, that is,
the pairs `(v, i)` with `v ∈ V(H)` and `0 ≤ i < s_v`. The cycles `Z_v` are pairwise disjoint (they
have distinct first coordinates) and their vertices are "new" (they live in `W × ℕ`). -/
def subcubicVerts (H : Digraph W) : Finset (W × ℕ) :=
  H.verts.biUnion (fun v => (Finset.range (subcubicLen H v)).image (fun i => (v, i)))

/-- `lem:subcubic` (main.tex line 6227): the arc of the cycle `Z_v` that leaves `(v, i)`, namely
`(v, i) → (v, (i + 1) mod s_v)`. The cycle `Z_v` is `(v,0) → (v,1) → ⋯ → (v,s_v-1) → (v,0)`. -/
def subcubicCycleArc (H : Digraph W) (v : W) (i : ℕ) : (W × ℕ) × (W × ℕ) :=
  ((v, i), (v, (i + 1) % subcubicLen H v))

/-- `lem:subcubic` (main.tex line 6227): the arcs of all cycles `Z_v`, `v ∈ V(H)`. -/
def subcubicCycleArcs (H : Digraph W) : Finset ((W × ℕ) × (W × ℕ)) :=
  H.verts.biUnion (fun v => (Finset.range (subcubicLen H v)).image (subcubicCycleArc H v))

/-- `lem:subcubic` (main.tex line 6228): "for every arc `uv` of `H`, we add an arc `R_{uv}`,
which we call an *added arc*, from the vertex of `Z_u` assigned to `uv` to the vertex of `Z_v`
assigned to `uv`." For `e = (u, v)` this is `((u, idx e u), (v, idx e v))`. -/
def addedArc {H : Digraph W} (α : SubcubicAssignment H) (e : W × W) : (W × ℕ) × (W × ℕ) :=
  ((e.1, α.idx e e.1), (e.2, α.idx e e.2))

/-- `lem:subcubic` (main.tex line 6227, `s_v = max(3, d_v)`), helper for the definition of `H3`, not a
claim of the paper: `s_v ≥ 3`, so that the cycles `Z_v` have no loops. -/
theorem subcubicLen_ge_three (H : Digraph W) (v : W) : 3 ≤ subcubicLen H v := le_max_left _ _

/-- `lem:subcubic` (main.tex line 6227), helper for the definition of `H3`, not a claim of the paper:
the arcs of the cycles `Z_v` are not loops. -/
theorem subcubicCycleArc_ne (H : Digraph W) (v : W) (i : ℕ) (hi : i < subcubicLen H v) :
    (subcubicCycleArc H v i).1 ≠ (subcubicCycleArc H v i).2 := by
  have h3 := subcubicLen_ge_three H v
  simp only [subcubicCycleArc, ne_eq, Prod.mk.injEq, true_and]
  intro h
  by_cases hlt : i + 1 < subcubicLen H v
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have : i + 1 = subcubicLen H v := by omega
    rw [this, Nat.mod_self] at h; omega

/-- `lem:subcubic` (main.tex lines 6226-6229): the digraph `H₃` obtained from `H` with the assignment
`α`: its vertices are those of the cycles `Z_v` (`subcubicVerts`), and its arcs are the arcs of the
cycles `Z_v` (`subcubicCycleArcs`) and the added arcs `R_{uv}` (`addedArc`) for `uv ∈ E(H)`.

Formalization: a value of the structure `Digraph` must be loopless; the two proof fields below show
that the constructed arcs have both ends in `V(H₃)` and are not loops (the cycles have length at least
`3`, and an added arc joins the distinct cycles `Z_u` and `Z_v`, as `u ≠ v`). This is the "no loops"
half of the first sentence of the proof of `lem:subcubic`. Since arcs form a set, the construction
identifies coinciding arcs; the claim that no two constructed arcs coincide ("no parallel arcs") is a
claim of `lem:subcubic` (`Paper.Statements.lem_subcubic`). -/
def H3 (H : Digraph W) (α : SubcubicAssignment H) : Digraph (W × ℕ) where
  verts := subcubicVerts H
  arcs := subcubicCycleArcs H ∪ H.arcs.image (addedArc α)
  arcs_sub := by
    intro e he
    rcases Finset.mem_union.1 he with h | h
    · obtain ⟨v, hv, h⟩ := Finset.mem_biUnion.1 h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      have hi' := Finset.mem_range.1 hi
      refine ⟨Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_image.2 ⟨i, hi, rfl⟩⟩,
        Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_image.2 ⟨(i + 1) % subcubicLen H v, ?_, rfl⟩⟩⟩
      exact Finset.mem_range.2 (Nat.mod_lt _ (by omega))
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
      have h1 := (H.arcs_sub f hf).1
      have h2 := (H.arcs_sub f hf).2
      exact ⟨Finset.mem_biUnion.2 ⟨f.1, h1, Finset.mem_image.2 ⟨α.idx f f.1,
          Finset.mem_range.2 (α.idx_lt f hf f.1 (Or.inl rfl)), rfl⟩⟩,
        Finset.mem_biUnion.2 ⟨f.2, h2, Finset.mem_image.2 ⟨α.idx f f.2,
          Finset.mem_range.2 (α.idx_lt f hf f.2 (Or.inr rfl)), rfl⟩⟩⟩
  loopless := by
    intro e he
    rcases Finset.mem_union.1 he with h | h
    · obtain ⟨v, _, h⟩ := Finset.mem_biUnion.1 h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      exact subcubicCycleArc_ne H v i (Finset.mem_range.1 hi)
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
      intro h'
      exact H.loopless f hf (congrArg Prod.fst h')

/-- The arcs of the cycle `Z_v` of `H₃` (`lem:subcubic`, main.tex line 6227), as a set of arcs: `(v,i) → (v,(i+1) mod s_v)`
for `0 ≤ i < s_v`. Used in the proof of `cor:weight` ("the arcs `a` of the cycle `Z_v` of `H₃`"). -/
def subcubicCycleArcsOf (H : Digraph W) (v : W) : Finset ((W × ℕ) × (W × ℕ)) :=
  (Finset.range (subcubicLen H v)).image (subcubicCycleArc H v)

end Subcubic

/-! ### Non-incident arcs and the conflict graph of `cor:weight` -/

/-- `cor:weight` (main.tex line 6258): "non-incident arcs `a` and `b`". Reading: two arcs are
non-incident if they have no common end, that is, the sets `{a.1, a.2}` and `{b.1, b.2}` of their ends
are disjoint. -/
def NonIncident {U : Type} [DecidableEq U] (a b : U × U) : Prop :=
  Disjoint ({a.1, a.2} : Finset U) {b.1, b.2}

/-- `cor:weight` (main.tex line 6267), helper for the definition of `conflictGraph` (symmetry of the
adjacency), not a claim of the paper: non-incidence is symmetric. -/
theorem NonIncident.symm {U : Type} [DecidableEq U] {a b : U × U} (h : NonIncident a b) :
    NonIncident b a := Disjoint.symm h

/-- `cor:weight` (main.tex line 6267), helper for the definition of `conflictGraph` (no loops), not a
claim of the paper: no arc is non-incident to itself. -/
theorem not_nonIncident_self {U : Type} [DecidableEq U] (a : U × U) : ¬ NonIncident a a := by
  intro h
  exact Finset.disjoint_left.1 h (by simp : a.1 ∈ ({a.1, a.2} : Finset U)) (by simp)

/-- The vertex set of the graph `Γ` in the proof of `cor:weight` (main.tex line 6267): "the pairs
`(a,R)` with `a ∈ E(H₃)` and `R ∈ 𝓡_a`". Here `E` is the arc set and `R a` the set of routes of `a`. -/
def conflictVerts {U V : Type} [DecidableEq U] [DecidableEq V] (E : Finset (U × U))
    (R : U × U → Finset (List V)) : Finset ((U × U) × List V) :=
  E.biUnion (fun a => (R a).image (fun Q => (a, Q)))

/-- The graph `Γ` in the proof of `cor:weight` (main.tex line 6267): "Let `Γ` be the graph whose
vertices are the pairs `(a,R)` with `a ∈ E(H₃)` and `R ∈ 𝓡_a`, in which `(a,R)` and `(b,R')` are
adjacent if the arcs `a` and `b` are non-incident and the routes `R` and `R'` meet."

Formalization: a `SimpleGraph` on the finite type of the elements of `conflictVerts E R`. "The routes
`R` and `R'` meet" means that they have a common vertex (as in `meetPairs`). The graph is irreflexive
because an arc is never non-incident to itself (`not_nonIncident_self`), and symmetric. -/
def conflictGraph {U V : Type} [DecidableEq U] [DecidableEq V] (E : Finset (U × U))
    (R : U × U → Finset (List V)) : SimpleGraph (conflictVerts E R) where
  Adj x y := NonIncident x.1.1 y.1.1 ∧ ∃ v ∈ x.1.2, v ∈ y.1.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim fun v hv => ⟨v, hv.2, hv.1⟩⟩⟩
  loopless := ⟨fun _ h => not_nonIncident_self _ h.1⟩

/-- The colour class `V_a = {(a,R) | R ∈ 𝓡_a}` of the graph `Γ` in the proof of `cor:weight`
(main.tex line 6268), as a set of vertices of `conflictGraph E R`. -/
def conflictClass {U V : Type} [DecidableEq U] [DecidableEq V] (E : Finset (U × U))
    (R : U × U → Finset (List V)) (a : U × U) : Finset (conflictVerts E R) :=
  Finset.univ.filter (fun x => x.1.1 = a)

/-! ### The routes of `cor:weight` and the subgraphs `Υ_v` and paths `P_{uv}` of its proof -/

section Routes

variable {U V : Type} [DecidableEq U] [DecidableEq V]

/-- The hypothesis on the routes in `cor:weight` (main.tex lines 6256-6257): "let `p ↦ x_p` be an
injection from `V(H₃)` to `[n]`. For every arc `a = pq` of `H₃`, let `𝓡_a` be a set of `d` paths from
`Dep_{x_p}` to `Arr_{x_q}` that avoid `D_h` for `h ∉ {x_p, x_q}`."

Formalization: for the node system `N` on the nodes `Fin n` (the paper's `[n]`, see `NodeSystem`), the
arc set `E` (the arcs of `H₃`), the map `x` (the injection; its injectivity is a separate hypothesis)
and the routes `R a`: for every arc `a = (p, q) ∈ E`, `R a` has exactly `d` elements ("a set of `d`
paths"), and each of them is a path of `D` that starts in `Dep_{x_p}`, ends in `Arr_{x_q}`, and has no
vertex in the carrier `D_h` of any node `h ∉ {x_p, x_q}` ("avoid": no common vertex). -/
def IsEmbedRoutes {n : ℕ} (D : Digraph V) (N : NodeSystem V n) (E : Finset (U × U))
    (x : U → Fin n) (R : U × U → Finset (List V)) (d : ℕ) : Prop :=
  ∀ a ∈ E, (R a).card = d ∧ ∀ Q ∈ R a, IsPath D Q ∧ IsXYPath (N.dep (x a.1)) (N.arr (x a.2)) Q ∧
    ∀ h : Fin n, h ≠ x a.1 → h ≠ x a.2 → Disjoint Q.toFinset (N.carrier h).verts

end Routes

section Upsilon

variable {W V : Type} [DecidableEq W] [DecidableEq V]

/-- Proof of `cor:weight` (main.tex line 6285): "For `v ∈ V(H)`, let `Υ_v` be the union of the paths
`Q_a` of the arcs `a` of the cycle `Z_v` of `H₃`." Here `Q a` is the path chosen for the arc `a` of
`H₃`; the union is the digraph `D({Q_a})` formed by the vertices and arcs of these paths (Section 3.1). -/
def embedUpsilon (H : Digraph W) (Q : (W × ℕ) × (W × ℕ) → List V) (v : W) : Digraph V :=
  Digraph.biUnion (subcubicCycleArcsOf H v) (fun a => listGraph (Q a))

/-- Proof of `cor:weight` (main.tex lines 6290 and 6295): "let `a = pq` be the added arc for `uv` ...
We let `P_{uv}` be the trim of `Q_a` from `V(Υ_u)` to `V(Υ_v)` (see `def:trim`)." For an arc `e = (u,v)`
of `H` this is `trim (Q (addedArc α e)) V(Υ_u) V(Υ_v)` (`Paper.Defs.trim`). -/
def embedP {H : Digraph W} (α : SubcubicAssignment H) (Q : (W × ℕ) × (W × ℕ) → List V)
    (e : W × W) : List V :=
  trim (Q (addedArc α e)) (embedUpsilon H Q e.1).verts (embedUpsilon H Q e.2).verts

end Upsilon

end Paper.Defs
