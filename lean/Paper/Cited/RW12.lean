import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Cited result: Reed and Wood, the independent-transversal lemma (`prop:indep-transversal`)
-/

namespace Paper.Cited

/-- **Reed and Wood [RW12], Lemma 4.2**, as the source states it. Work: B. A. Reed and D. R. Wood,
*Polynomial treewidth forces a large grid-like-minor*, European J. Combin. 33(3) (2012) 374-379.
Copy consulted: the arXiv preprint arXiv:0809.0724v4 (24 May 2011)
and its LaTeX source `GridMinor.tex`; Lemma 4.2 is in Section 4 ("Independent
Transversals"), printed page 6 (proof on pages 6-7). The published version was not available; the
numbering of Lemmas 4.2 and 4.3 is corroborated by later citations of the published version.
Verbatim:

"Lemma 4.2. Let `V_1, …, V_r` be the colour classes in an `r`-colouring of a graph `H`. For `i ∈ [r]`,
let `n_i := |V_i|`, and let `m_i` be the number of edges with one endpoint in `V_i`. Suppose that
`n_i ≥ 2et` and `m_i ≤ t n_i` for some `t > 0` and for all `i ∈ [r]`. Then there exists an independent
set `{x_1, …, x_r}` of `H` such that each `x_i ∈ V_i`."

Conventions of the source (Section 2, printed page 2): "All graphs considered in this paper are
undirected, simple, and finite. For undefined terminology, see [8]." (Reference [8] of the source is
R. Diestel, *Graph theory*, Graduate Texts in Mathematics 173, Springer, 2nd edn., 2000.)
The source does not define `r`-colouring; by its reference to Diestel, an `r`-colouring is a map
`c : V(H) → [r]` with `c(v) ≠ c(w)` for adjacent `v, w`, and its colour classes are the sets
`c⁻¹(i)`.

Formalization: a finite simple graph is a `SimpleGraph` on a `Fintype` (decidable adjacency, so that
its edge set is a `Finset`); an `r`-colouring is a Mathlib colouring `c : H.Coloring (Fin r)` (a map to
`Fin r` with distinct colours at adjacent vertices; the colour set `[r] = {1, …, r}` is relabelled as
`Fin r = {0, …, r-1}`), and `V_i = c⁻¹(i)`. `e` is `Real.exp 1` and `t` is a positive real number.
"Edges with one endpoint in `V_i`" is read literally as the edges exactly one of whose two endpoints
lies in `V_i` (for a proper colouring no edge has both ends in `V_i`, so this is also the number of
edges with at least one end in `V_i`; that identity is the paper's remark after
`prop:indep-transversal`, `Paper.Statements.sec_embed.rw12_conventions`). The independent set
`{x_1, …, x_r}` with `x_i ∈ V_i` is a family `x : Fin r → U` with `c (x i) = i` whose range is an
independent set of `H`. -/
def RW12_lem_4_2 : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj] (r : ℕ)
    (c : H.Coloring (Fin r)) (t : ℝ), 0 < t →
    (∀ i : Fin r, 2 * Real.exp 1 * t ≤ ((Finset.univ.filter (fun x => c x = i)).card : ℝ)) →
    (∀ i : Fin r,
      ((H.edgeFinset.filter (fun e => (Finset.univ.filter (fun x => x ∈ e ∧ c x = i)).card = 1)).card
        : ℝ) ≤ t * ((Finset.univ.filter (fun x => c x = i)).card : ℝ)) →
    ∃ x : Fin r → U, (∀ i, c (x i) = i) ∧ H.IsIndepSet (Set.range x)

end Paper.Cited
