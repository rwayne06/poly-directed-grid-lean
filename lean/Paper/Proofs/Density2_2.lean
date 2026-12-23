import Paper.Statements.Density
import Paper.Statements.PrelimTextbook
import Paper.Lib.Linkages
import Paper.Lib.Paths

/-!
# Proofs of Section 6 (`sec:density`): second half of the density theorem and corollaries, part 2

The step of the proof of `cor:acyclic` that uses the existence of a topological order
(`sec_prelim_textbook.topological_order`), kept apart because of the imports of
`Paper.Statements.PrelimTextbook`.
-/

open Paper.Defs Paper.Statements

namespace Paper.Proofs

theorem cor_acyclic.time (htop : Paper.Statements.sec_prelim_textbook.topological_order) :
    Paper.Statements.cor_acyclic.time := by
  intro V _ T C T' hT'T hac
  have hsub : (linkGraph (T' ∪ C)).IsSubgraph (linkGraph (T ∪ C)) :=
    Paper.Lib.linkGraph_mono (Finset.union_subset_union hT'T subset_rfl)
  exact htop V _ (Paper.Lib.IsAcyclic.anti hsub hac)

end Paper.Proofs
