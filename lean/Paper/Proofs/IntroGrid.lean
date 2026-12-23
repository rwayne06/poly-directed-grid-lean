import Paper.Statements.Intro
import Paper.Lib.Linkages
import Paper.Lib.WebGrid61

/-!
# Proofs of the claims of line 330: the web of [HKMM26b, Observation 6.1] in the cylindrical grid

Line 330: "If we keep only `h` horizontal paths of the web that they construct in a cylindrical grid
[HKMM26b, Observation 6.1], then these paths form a minimal linkage with respect to the vertical paths,
which is weakly `h`-minimal by [HKMM26b, Observation 2.6]."

* `sec_intro.webs_questions.obs61` ([HKMM26b, Observation 6.1], cited for its construction): proved
  for the construction of its proof, without hypotheses. The web is a split web of `G_{2k}`
  (`Paper.Lib.WebGrid61.obs61_isSplitWeb`), hence a `2`-horizontal web; the minimality, which the source
  asserts with "Hence" and no argument, is proved by the level cut (`Paper.Lib.WebGrid61.obs61_cut`,
  `Paper.Lib.WebGrid61.isMinimalWrt_of_cuts`).
* `sec_intro.webs_questions.grid_web_minimal` (the first half of the sentence): from [HKMM26b,
  Observation 6.1] (`sec_intro.webs_questions.obs61`), whose `2`-horizontal web restricts to the kept
  horizontal paths, and the level cut for the kept paths, which is in neither text.
* `sec_intro.webs_questions.grid_web_weakly_minimal` (the second half of the sentence): from the first
  half (`sec_intro.webs_questions.grid_web_minimal`) and [HKMM26b, Observation 2.6]
  (`sec_intro.webs_questions.obs26`).
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib Paper.Lib.WebSplit Paper.Lib.WebGrid61

/-- [HKMM26b, Observation 6.1], for the web of its proof (`obs61H k`, `obs61V k` in `G_{2k}`, `k ≥ 1`):
a `2`-horizontal web whose horizontal linkage is minimal with respect to the vertical paths, with `k`
horizontal and `k` vertical paths. A cited result proved in Lean, along the source's construction; no
claim of the paper is used.

* `2`-horizontal: the web is a split web of `G_{2k}` (`obs61_isSplitWeb` with all the columns): every
  horizontal path is split between the levels `k + 1` and `k` (the source's `𝓗_1 · 𝓗_2`), every
  vertical path after its whole part on the lower cycle `C_p`, at the position `4k + 1 - 2p`. The
  source splits it earlier, at the end of `𝓥_1` (position `2k + 1`, where `𝓡` begins); the part of
  `C_p` between the two positions meets no horizontal path, so the conditions are the same. They are
  the source's "Note that `𝓥_1` intersects all paths of `𝓗_2`" and "`𝓥_2` intersects all paths of
  `𝓗_1` without intersecting any path of `𝓗_2`". A split web is a `2`-horizontal web
  (`IsSplitWeb.isTwoHorizontalWeb`).
* minimal: the source says "Hence" without an argument. The Lean proof is a cut argument
  (`obs61_cut`, `isMinimalWrt_of_cuts`): for the arc of a horizontal path from level `l + 1` to level
  `l`, the vertices of level `> l` contain all starts and no end, and are left by only `k` arcs of the
  union of the paths (one on each horizontal path), since the arcs of the vertical paths never decrease
  the level; a linkage of order `k` avoiding one of these arcs would need `k` of the remaining `k - 1`.
* `|𝓗| = |𝓥| = k`: `card_obs61H`, `card_obs61V`. -/
theorem sec_intro.webs_questions.obs61 : Paper.Statements.sec_intro.webs_questions.obs61 := by
  intro k hk
  obtain ⟨H1, H2, V1, V2, hw, hH, hV⟩ := obs61_isSplitWeb k hk (Finset.Icc 1 k) subset_rfl
  have h2 := hw.isTwoHorizontalWeb
  rw [hH, hV] at h2
  exact ⟨h2, isMinimalWrt_of_cuts (obs61_cut hk subset_rfl), card_obs61H k, card_obs61V k⟩

/-- Line 330, first half: if only the horizontal paths `𝓗 ⊆ obs61H k` of the web of [HKMM26b,
Observation 6.1] in `G_{2k}` are kept, `𝓗` and the vertical paths `obs61V k` form a `2`-horizontal web
and `𝓗` is minimal with respect to the vertical paths.

The paper's justification is the citation of [HKMM26b, Observation 6.1] (`sec_intro.webs_questions.obs61`,
`h61`) for the web. Two steps are tacit:
* the kept paths and the vertical paths still form a `2`-horizontal web: the decompositions of the web of
  `obs61` restrict (`isTwoHorizontalWebHKMM26b_subset`, applied to the first part of `h61`);
* the minimality of the kept paths: minimality is not inherited by sublinkages in general, so it does not
  follow from the minimality in `h61` (which is not used); it is proved by the same level cut as in
  `obs61`, now for the kept paths (`obs61_cut` for `𝓗`, `isMinimalWrt_of_cuts`): for the arc of a kept
  path from level `l + 1` to level `l`, the vertices of level `> l` are left by only `|𝓗|` arcs of the
  union of the kept and the vertical paths. Neither the paper nor [HKMM26b] gives this argument. -/
theorem sec_intro.webs_questions.grid_web_minimal
    (h61 : Paper.Statements.sec_intro.webs_questions.obs61) :
    Paper.Statements.sec_intro.webs_questions.grid_web_minimal := by
  intro k hk 𝓗 h𝓗
  exact ⟨isTwoHorizontalWebHKMM26b_subset (h61 k hk).1 h𝓗, isMinimalWrt_of_cuts (obs61_cut hk h𝓗)⟩

namespace IntroGrid

/-- A linkage `𝓡` of some digraph is a linkage of the union `D(𝓡 ∪ G)` of its paths and of any
digraph `G`. -/
theorem isLinkage_linkUnion {V : Type} [DecidableEq V] {D G : Digraph V} {R : Finset (List V)}
    (h : IsLinkage D R) : IsLinkage (linkUnion R G) R :=
  ⟨fun Q hQ => IsPath.mono (isSubgraph_union_left _ _) (isPath_linkGraph hQ (h.1 Q hQ)), h.2⟩

end IntroGrid

open IntroGrid in
/-- Line 330, second half: the kept horizontal paths `𝓗 ⊆ obs61H k` of the web of [HKMM26b,
Observation 6.1] in `G_{2k}` form a linkage that is weakly `|𝓗|`-minimal with respect to the vertical
paths. The paper's justification: the first half of the sentence (`𝓗` is a minimal linkage with respect
to the vertical paths, `sec_intro.webs_questions.grid_web_minimal`, `hM`) and [HKMM26b, Observation 2.6]
(`sec_intro.webs_questions.obs26`, `h26`).

Observation 2.6 is applied with the subgraph `H = D(𝓥)` formed by the vertical paths
(`linkGraph (obs61V k)`) and the ambient digraph `D(𝓗 ∪ 𝓥)` (`linkUnion 𝓗 (linkGraph (obs61V k))`), of
which `H` is a subgraph and `𝓗` a linkage (its paths are paths of `G_{2k}`, by the first half, hence
paths of the union of themselves). Neither minimality nor weak minimality depends on the ambient
digraph, so this is the application in the grid that the sentence describes; the choice avoids the
claim that the union of the paths of a linkage of `G_{2k}` is a subgraph of `G_{2k}`
(`sec_prelim_digraphs.path_subgraph`), which the conclusion does not need. -/
theorem sec_intro.webs_questions.grid_web_weakly_minimal
    (hM : Paper.Statements.sec_intro.webs_questions.grid_web_minimal)
    (h26 : Paper.Statements.sec_intro.webs_questions.obs26) :
    Paper.Statements.sec_intro.webs_questions.grid_web_weakly_minimal := by
  intro k hk 𝓗 h𝓗
  obtain ⟨hweb, hmin⟩ := hM k hk 𝓗 h𝓗
  exact h26 (ℕ × ℕ) (linkUnion 𝓗 (linkGraph (obs61V k))) (linkGraph (obs61V k)) 𝓗
    (isSubgraph_union_right _ _) (isLinkage_linkUnion hweb.1.1) hmin

end Paper.Proofs
