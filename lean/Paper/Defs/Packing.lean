import Paper.Defs.Digraph
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Packing and covering cycles (Section 14.1, `def:nu-tau`)
-/

namespace Paper.Defs

variable {V : Type} [DecidableEq V]

/-- A family of pairwise disjoint cycles of `D`: a finite set of lists, each a cycle of `D`
(`IsCycle`), any two distinct of which have no common vertex. (Two lists describing the same cycle
share their vertices, so each cycle occurs at most once.) -/
def IsCyclePacking (D : Digraph V) (C : Finset (List V)) : Prop :=
  (∀ c ∈ C, IsCycle D c) ∧ (C : Set (List V)).Pairwise (fun c c' => Disjoint c.toFinset c'.toFinset)

/-- `def:nu-tau`: "We write `ν(D)` for the maximum number of pairwise disjoint cycles in `D`."
Formalization: the supremum in `ℕ` of the sizes of cycle packings. The set contains `0` (the empty
packing) and is bounded by `|V(D)|` (the cycles of a packing are disjoint and non-empty), so this
supremum is a maximum; this is checked in `Paper.Checks.Core`. -/
noncomputable def nu (D : Digraph V) : ℕ := sSup {n | ∃ C, IsCyclePacking D C ∧ C.card = n}

/-- `def:nu-tau`: "A feedback vertex set of `D` is a set `X ⊆ V(D)` such that `D - X` is acyclic". -/
def IsFeedbackVertexSet (D : Digraph V) (X : Finset V) : Prop :=
  X ⊆ D.verts ∧ IsAcyclic (D.deleteVerts X)

/-- `def:nu-tau`: "we write `τ(D)` for the minimum size of a feedback vertex set of `D`."
Formalization: the infimum in `ℕ`; the set is non-empty since `V(D)` is a feedback vertex set (the
claim after `def:nu-tau`, a statement of `Paper.Statements`). -/
noncomputable def tau (D : Digraph V) : ℕ := sInf {n | ∃ X, IsFeedbackVertexSet D X ∧ X.card = n}

end Paper.Defs
