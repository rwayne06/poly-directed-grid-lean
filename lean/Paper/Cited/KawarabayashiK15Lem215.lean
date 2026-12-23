import Paper.Defs.Time

/-!
# Cited result: Kawarabayashi and Kreutzer, Lemma 2.15 (minimal linkages have few disjoint forward paths)

Cited in Section 4 (lines 4476-4478): "The separators underlying `lem:chain-of-cuts` were observed by
[KawarabayashiK15, Lemma 2.15]." The paper's restatement is `Paper.Statements.sec_time_cuts.kk15_lemma_2_15`.
-/

namespace Paper.Cited

open Paper.Defs

/-- **Kawarabayashi and Kreutzer [KawarabayashiK15], Lemma 2.15**, as the source states it. Work:
K. Kawarabayashi and S. Kreutzer, *The Directed Grid Theorem*. Copy consulted: arXiv:1411.5681v3
(6 May 2022) and its LaTeX source
`directed-grid.tex` (label `lem:no-forward-paths`); Definition 2.13 on
PDF page 9 (printed page 8) and Lemma 2.15 on PDF page 10 (printed page 9). Verbatim:

"Lemma 2.15. Let `G` be a digraph and `H ⊆ G` be a subgraph. Let `𝓛` be an `H`-minimal linkage between
two sets `A` and `B`. Let `P ∈ 𝓛` be a path and let `e ∈ E(P) ∖ E(H)`. Let `P₁, P₂` be the two
components of `P - e` such that the tail of `e` lies in `P₁`. Then there are at most `r := |𝓛|`
pairwise vertex-disjoint paths from `P₁` to `P₂` in `H ∪ 𝓛`."

The source's definitions used (Section 2.2, PDF page 8, printed page 7): "A linkage `𝓟` is a set
of mutually vertex-disjoint directed paths in a digraph. For two vertex sets `Z₁` and `Z₂`, `𝓟` is a `Z₁`-`Z₂`
linkage if each member of `𝓟` is a directed path from a vertex in `Z₁` to a vertex in `Z₂`. The order
of the linkage, denoted by `|𝓟|`, is the number of paths. We write `⋃𝓟` for the subgraph consisting of
the paths in `𝓟`." and (PDF page 9, printed page 8) "Definition 2.13 (minimal linkages). Let `G`
be a digraph and let `H ⊆ G` be a subgraph. Let `𝓛` be a linkage of order `k`, for some `k ≥ 1`, and let `C` be the set of start vertices
of `𝓛` and `D` be the set of endpoints. `𝓛` is minimal with respect to `H`, or `H`-minimal, if for all
edges `e ∈ ⋃_{P ∈ 𝓛} E(P) ∖ E(H)` there is no `C`-`D`-linkage of order `k` in the graph
`(𝓛 ∪ H) - e`." Section 2.1 and Notation 2.1 (PDF page 6, printed page 5): "Unless stated explicitly
otherwise, all paths in this paper are directed. We therefore simply write path for directed path." and
"given a path `Q` and an edge `e ∈ E(Q)`, write 'Let `Q₁` and `Q₂` be subpaths of `Q` such that
`Q = Q₁eQ₂`.' Hereby we define the subpath `Q₁` to be the initial subpath of `Q` up to the tail of `e`
and `Q₂` to be the suffix of `Q` starting at the head of `e`."

Formalization. The source's linkages and `Z₁`-`Z₂` linkages are the core `IsLinkage`/`IsXYLinkage`
(paths of `G`, pairwise vertex-disjoint, finite); "a linkage between two sets `A` and `B`" is read as
an `A`-`B` linkage of `G`. The source's `H`-minimality (Definition 2.13) is `1 ≤ |𝓛|` together with
`IsMinimalWrt H 𝓛`: the graph `𝓛 ∪ H` is `linkUnion 𝓛 H`, `C = starts 𝓛`, `D = ends 𝓛`, `k = |𝓛|`,
and `- e` deletes the edge only; the only difference from the paper's `def:minimal` is the requirement
`k ≥ 1`. For the arc `e = (u,v)` of `P`, the two components of `P - e` are the subpaths `P[st(P), u]`
(the list `P` up to `u`, containing the tail) and `P[v, en(P)]` (from `v` on); "paths from `P₁` to `P₂`"
are `V(P₁)`-`V(P₂)`-paths, and "at most `r` pairwise vertex-disjoint paths ... in `H ∪ 𝓛`" is: every
`V(P₁)`-`V(P₂)`-linkage of `H ∪ 𝓛` has at most `|𝓛|` paths.

Readings. (a) The source does not define "path" beyond the convention quoted above (all paths are
directed); the core `IsPath` is used, which allows trivial (one-vertex) paths, as in the usual
convention. The choice does not matter: `V(P₁) ∩ V(P₂) = ∅`, so no trivial path is a
`V(P₁)`-`V(P₂)`-path, and a trivial path in `𝓛` lies on no arc `e`, while the statement stays true
for linkages `𝓛` with trivial paths (the source's argument does not use non-triviality). (b) The two components of `P - e` are read as the initial subpath of `P` up to the
tail of `e` and the suffix of `P` from the head of `e`, which is the source's own Notation 2.1 quoted
above; in the list `P` this is `P.take (P.idxOf u + 1)` and `P.drop (P.idxOf v)`, since `v` directly
follows `u` on the path `P`. (c) The sets `A` and `B` do not occur in the conclusion; the hypothesis
"between two sets `A` and `B`" is kept as in the source. (Remark on the source's proof, which is not
part of the statement: its first sentence, "there are no `r` pairwise vertex disjoint `A-B` paths in
`(H ∪ 𝓛) - e`", is justified by `H`-minimality only when `A`, `B` are, in effect, `st(𝓛)` and `en(𝓛)`;
the statement is true for all `A`, `B`, by the same argument run with an `st(𝓛)`-`en(𝓛)`-separator, as
the paper describes at line 4478.) -/
def KawarabayashiK15_lem_2_15 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G H : Digraph V) (L : Finset (List V)) (A B : Finset V),
    H.IsSubgraph G → IsXYLinkage G A B L → 1 ≤ L.card → IsMinimalWrt H L →
      ∀ P ∈ L, ∀ e ∈ (listGraph P).arcs, e ∉ H.arcs →
        ∀ L', IsXYLinkage (linkUnion L H) (P.take (P.idxOf e.1 + 1)).toFinset
            (P.drop (P.idxOf e.2)).toFinset L' →
          L'.card ≤ L.card

end Paper.Cited
