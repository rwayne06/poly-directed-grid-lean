import Paper.Defs.Digraph
import Paper.Statements.PrelimDigraphs

/-!
# Basic facts about the core definitions

Helpers for the proofs. A helper never states a claim of the paper: a lemma whose content is a claim
(a `Paper.Statements` def, one of its conjuncts, or a strengthening of one) takes that claim as its
first argument `hC` and is derived from it. Here this concerns `isPath_singleton`, which is the
claim `sec_prelim_digraphs.trivial_path` (line 3225: "a single vertex is a path"). A proof that uses
such a lemma therefore has the claim among its hypotheses.
-/

namespace Paper.Lib

open Paper.Defs

variable {V : Type}

theorem Digraph.ext' {D D' : Digraph V} (hv : D.verts = D'.verts) (ha : D.arcs = D'.arcs) :
    D = D' := by
  cases D; cases D'; simp_all

theorem isWalk_singleton {D : Digraph V} {v : V} (hv : v ∈ D.verts) : IsWalk D [v] :=
  ⟨by simp, by simpa using hv, List.isChain_singleton _⟩

/-- The trivial path `[v]` (derived from the claim `sec_prelim_digraphs.trivial_path`). -/
theorem isPath_singleton (hC : Paper.Statements.sec_prelim_digraphs.trivial_path) {D : Digraph V}
    {v : V} (hv : v ∈ D.verts) : IsPath D [v] := by
  classical
  exact hC V D v hv

theorem IsWalk.mono {D D' : Digraph V} (h : D.IsSubgraph D') {W : List V} (hW : IsWalk D W) :
    IsWalk D' W :=
  ⟨hW.1, fun v hv => h.1 (hW.2.1 v hv), hW.2.2.imp (fun _ _ hab => h.2 hab)⟩

theorem IsPath.mono {D D' : Digraph V} (h : D.IsSubgraph D') {Q : List V} (hQ : IsPath D Q) :
    IsPath D' Q :=
  ⟨IsWalk.mono h hQ.1, hQ.2⟩

theorem isSubgraph_refl (D : Digraph V) : D.IsSubgraph D := ⟨subset_rfl, subset_rfl⟩

theorem IsSubgraph.trans {D₁ D₂ D₃ : Digraph V} (h₁ : D₁.IsSubgraph D₂) (h₂ : D₂.IsSubgraph D₃) :
    D₁.IsSubgraph D₃ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

end Paper.Lib
