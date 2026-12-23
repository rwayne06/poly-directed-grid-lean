# Readings (location | wording | formalized meaning | why the text settles it)


## Section 1 (Introduction)

| location | paper's wording | meaning formalized | why the text settles it |
|---|---|---|---|
| l.312 | "consists of `k` strongly connected subgraphs" | `k` distinct subgraphs of `D` (injective family) | a bramble is a collection of subgraphs, its size "its number of elements" (CLNS26 Section 1, ccb-arxiv.tex l.144, l.164-165), cited at l.313-314. The only claim using it is an existence statement (`sec_intro.bramble_from_grid`): the weaker reading (repetitions allowed) follows from this one, and the stronger reading (pairwise distinct vertex sets) also holds there (explicit bramble of `G_k` has distinct vertex sets, preserved by lifting). All plausible readings give the same truth value. |
| l.312 | "joined by an arc in each direction" | an arc of `D` from each bag to the other | arcs between two bags are not arcs of either bag; CLNS26 Def. 3.2: "arcs in `D`". |
| l.312 | "congestion `c`" | every vertex lies in at most `c` bags | the definition itself ("every vertex lies in at most `c` of them"). |
| l.314 | "cylindrical grid of order `k`" | `G_k = cylGrid k`, `k ≥ 2` | `def:cyl-grid` defines it for `k ≥ 2`; any two are isomorphic (l.3995-3997); butterfly minors are up to isomorphism. |
| CLNS26 l.173 (cited) | "congestion `2`" | at most `2`; congestion = max over vertices of the number of bags (subgraphs) containing the vertex, bags with equal vertex sets counted separately | the definition in force at the cited sentence is the one of CLNS26 Section 1: l.147 "The congestion of a bramble is the maximum number of subgraphs in 𝓑 which contain some vertex of G" with l.165 ("size, order, and congestion ... defined as in the undirected case"); "at most" from l.171 ("congestion at most `c`"), the weaker reading for an existence claim. CLNS26 Def. 3.2 (congestion of the set `{V(B) | B ∈ 𝓑}`) read literally is degenerate (all strong spanning subgraphs of one strong `D[X]` would form a congestion-1 bramble), contradicting l.172. |
| l.321 | `f(k) = O(k^{20 031 568})` | `∃ C ∈ ℕ, ∀ k ≥ 2, f(k) ≤ C k^{20031568}` | for `ℕ → ℕ` functions, `O` as `k → ∞` and uniform `O` on `k ≥ 2` are equivalent (`k^d ≥ 1`); a real constant can be rounded up. |
| l.321, 397 | `dtw(D) ≥ f(k)` | comparison in `ℤ` | `dtw(D) = -1` for the empty digraph (`def:dtw`, l.3816). |
| l.321, 417 | "contains the cylindrical grid of order `k` as a butterfly minor" | `IsButterflyMinor (cylGrid k) D` | the paper writes `G_k` for it (l.3998); `def:butterfly` is up to isomorphism. |
| l.335 | "a polynomial bound exists" (Question 10.1) | `∃ p : Polynomial ℝ, ∀ k D, (k disjoint cycles) ∨ (fvs of size ≤ p(k))` | the question's own wording (quoted); `k` implicitly universal; the coefficient ring does not matter for existence (round `|p_i|` up). |
| l.339, 352 | "`f` is the polynomial that we construct in sec:main" / "the polynomial above" | `p` of `eq:pk` | explicit in the text: these intro sentences restate claims of Sections 14-15 (`sec_main.grid_main_p`, `thm_long_cycle_algorithm`). |
| l.352 (`sec_intro.long_cycle_algorithm`, formalized as `thm_long_cycle_algorithm`) | "for fixed `k` and `ℓ`" (ranges not stated); "in time `n^{O(kℓ+f(r))}`" | ranges `k ≥ 1`, `ℓ ≥ 2` of `thm:long-cycle-algorithm`; `f = p` (`eq:pk`); time bound read as `O(n^{c(kℓ+p(r))})` with a constant factor that may depend on `k, ℓ`; the time bound itself is not formalized (PROMPT §7), only the output and the exponent arithmetic | "(see thm:long-cycle-algorithm)" refers to the theorem, which states these ranges; the excluded values are trivial: `k = 0` (the empty family), and for `ℓ ≤ 1` every cycle has length `≥ 2`, so the problem is the one for `ℓ = 2` with the same `r = max{2,k,⌈ℓ/2⌉}`. The claim is formalized by `thm_long_cycle_algorithm`, whose docstring quotes line 352 and records these readings. |
| l.379-381 | "its paths meet the clusters only in their end vertices" | every vertex a joining path shares with any cluster is its first or last vertex | `obs:wl-basic`(i) uses exactly this phrase for the same condition. |
| l.379-381 | "pairwise disjoint linkages" | vertex sets `V(𝓟_i)` pairwise disjoint | disjoint = vertex-disjoint (l.3215), as in `def:wl-path`. |
| l.379-381 | "`S_i` has two disjoint sets `A(S_i)`, `B(S_i)` of `w` vertices" | disjoint subsets of `V(S_i)` of size `w` | `def:wl-path`: "`A(S_i),B(S_i) ⊆ V(S_i)` of size `w`". |
| l.379-387 | no range for `w`, `ℓ` | intro definitions without range; their agreement with the formal ones stated for `w ≥ 1` and every `ℓ` (for cycles both definitions require `ℓ ≥ 1`, so both sides are false at `ℓ = 0`) | the formal definitions (announced at l.388) have `w ≥ 1`, `ℓ ≥ 0` resp. `ℓ ≥ 1`; "the `ℓ` clusters `S_0,…,S_{ℓ-1}`" needs `ℓ ≥ 1`. |
| l.387 | "meet the path of well-linked sets only in their end vertices" | every vertex shared with the union `D(𝓢,𝓟)` (`p.part 0 (ℓ-1)`) is the first or last vertex | `def:wl-cycle` displays exactly this condition (l.3557-3559). |
| l.383-384 | "That is, the end of the path can be routed back to its beginning" | consequence of goodness: a `B(S_ℓ)`-`A(S_0)`-linkage of order `w` in `D` | the sentence begins with "That is" and restates the definition given in the sentence before it ("`B(S_ℓ)` is well-linked to `A(S_0)` in the whole digraph"), which fixes the notion "good"; this settles "routed back" in the sense of that definition: every subset of `B(S_ℓ)` can be linked to every subset of `A(S_0)` of the same size, and "That is" is then an exact reformulation, true by definition. The Lean states one consequence of goodness, a single linkage of order `w` (the case `X' = B(S_ℓ)`, `Y' = A(S_0)`), which is what the paper uses (`thm:closing`, last assertion) and which holds under any reading of "routed back". The paper uses "route back" for a single linkage elsewhere (l.1320), but here "That is" ties the phrase to the definition just given; read as an equivalence with one linkage of order `w`, the sentence would be false (counterexample with `ℓ = 0`, `w = 3`, in the docstring of `sec_intro_stages.good_routable`, `Paper.Checks.IntroAux.good_routable_converse_fails`), and the text does not support that reading. |
| l.388 | "these three notions" | path, good path, cycle of well-linked sets | the three notions defined in the two preceding paragraphs (l.379-387). |
| l.397 | `g(w,ℓ) = O(w^{4512} ℓ^{5164})` | uniform on `w, ℓ ≥ 1` with one constant | not settled; the uniform reading on the stated range implies the asymptotic readings; values at `w = 0` or `ℓ = 0` are free; the full version gives the uniform form. All readings hold if `thm:stage1` holds. |
| l.407 | `w'(w,ℓ) = O(w^{29}ℓ^{30})`, `ℓ'(w,ℓ) = O(w^{23}ℓ^{24})` | uniform on `w ≥ 1`, `ℓ ≥ 2` | `thm:closing`: "with absolute constants, for all integers `w ≥ 1` and `ℓ ≥ 2`". |
| l.407 | "width at least `w'(w,ℓ)` and length at least `ℓ'(w,ℓ)`" | some `w₁ ≥ w'(w,ℓ)`, `ℓ₁ ≥ ℓ'(w,ℓ)`, good path of width `w₁`, length `ℓ₁` | literal. |
| l.416 | `w(k) = O(k^{20})`, `ℓ(k) = O(k^{58})` | uniform on `k ≥ 2` | equivalent to `k → ∞` (as for `thm:grid-main`). |
| l.397, 407, 416 | `g : ℕ × ℕ → ℕ`; functions named `w'`, `ℓ'`, `w`, `ℓ` | curried `ℕ → ℕ → ℕ`; Lean names `g`, `wthr`, `ℓthr` | naming only. |
| l.317 (`sec_intro.poly_dgt`) | "we show that `f` can be chosen to be a polynomial" | `HasPolynomialDGT`: `∃ p : ℝ[X], ∀ k ≥ 2, ∀ D, p(k) ≤ dtw(D) → G_k ≼ D` | `f` is the function of the DGT as stated at l.300 (range `k ≥ 2`, `dtw` of def:dtw, standard butterfly minors); coefficient ring irrelevant (monotone in the threshold; every real polynomial is bounded by `C k^d` with natural `C` on `k ≥ 1`). |
| l.328-329 (`sec_intro.webs_questions.q62`, `.q64`) | "their questions 6.2 and 6.4 on webs positively, where we restrict the answer to Question 6.4 to the case $c\ge h$" | two claims: `.q62` = `HKMM26bQuestion62Yes`; `.q64` = `HKMM26bQuestion64YesRestricted` (Question 6.4 with its range `c ≥ 1` replaced by `c ≥ h`), derived from `sec_intro.webs_questions.q64_remark` (the remark of HKMM26b restricted as the paper does); HKMM26b's notions (Def. 2.5 weak minimality, Def. 2.10 dtw, Def. 2.15 webs, Def. 4.7 `2`-horizontal webs, Def. 3.15 cycles = `IsWLCycleMod`) | the questions are HKMM26b's; their notions are formalized as the source defines them (docstrings quote them). The sentence asserts both answers; split because the two parts are justified differently. "Restrict the answer to the case `c ≥ h`" keeps the quantifiers of the question (one polynomial for all triples `(h, v, c)`) and only restricts the triples; "positively" = the answer is "yes". The unrestricted Question 6.4 is false (`Paper.Checks.sec_intro_webs_q64_false`, at `(h, v, c) = (2, 3, 1)`, a case with `c < h`). |
| l.328, HKMM26b Q6.2/Q6.4 | "weakly `c`-minimal" (no range of `c`); "length `ℓ` and width `w`" | `c ≥ 1` for Q6.2 (`.q62`) and for the unrestricted Q6.4 (`HKMM26bQuestion64Yes`, not a claim of the paper); for the restricted Q6.4 (`.q64`), every `c ≥ h`, including `c = h = 0` (no reading needed); `w, ℓ ≥ 1`; `h, v ≥ 0` | "separator of size at most `c-1`" is read with `c ≥ 1` for the unrestricted questions (weak 0-minimality is defined, and the reading does not change the truth values). At `c = 0` Q6.4 has answer "no" (a weakly 0-minimal `𝓗` has all arcs in `𝓥`, so a path of `𝓗` meets only one path of `𝓥`); the restriction `c ≥ 1` does not save it: at `c = 1` the answer is also "no" (no 2-horizontal web with `|𝓗| ≥ 2, |𝓥| ≥ 3` or `|𝓗| ≥ 3, |𝓥| ≥ 2` is weakly 1-minimal, `Paper.Checks.no_weakly_one_minimal_web`/`'`; bidirected `K_n` has `dtwHKMM26b ≥ n-1`), so the `c = 0` case is not what makes the unrestricted question fail. These counterexamples have `c < h`; the revised l.328 restricts the answer to `c ≥ h`, the restriction that HKMM26b Obs. 2.6/6.1 give in a grid, as l.330 argues. The restricted claim (`HKMM26bQuestion64YesRestricted`) keeps the paper's range, every `c ≥ h`, without `c ≥ 1`: at `c = h = 0` weak 0-minimality has the meaning of `IsWeaklyMinimalHKMM26b` (all arcs in `H`), the empty `𝓗` qualifies vacuously, and the proof of `sec_intro.webs_questions.q64_remark` covers this case (no horizontal path is kept, and the conditions on `𝓗` hold vacuously); so the statement now covers `c = 0`, and no reading of the range of `c` is needed for this claim. Q6.2 at `c = 1`: hypothesis satisfiable only with `|𝓗| ≤ 1`, `|𝓥| ≤ 1` or `|𝓗| = |𝓥| = 2` (example `Paper.Checks.webExample`); Q6.2 itself is true. `w, ℓ ≥ 1` is the range of def:wl-cycle (HKMM26b Def. 3.15 as the paper reads it). |
| l.329 | "This question asks for a web with at least $h$ horizontal paths, which form a weakly $c$-minimal linkage with respect to its vertical paths (see~\cite[Definition~2.5]{HKMM26b})" | the question as HKMM26b states it: a `2`-horizontal web `(𝓗,𝓥)` with `|𝓗| ≥ h`, `|𝓥| ≥ v`, `𝓗` weakly `c`-minimal with respect to `D(𝓥)` (`IsWeaklyMinimalHKMM26b 𝓗 (linkGraph 𝓥) c`) | the sentence describes the question that l.328 answers ("This question asks"); the two conditions it leaves out (`2`-horizontal, `|𝓥| ≥ v`) are read from the question it paraphrases, not dropped; "Definition 2.5" is HKMM26b's weak minimality. |
| l.328-329, HKMM26b Def. 2.5 | "`L_1 · e · L_2 ∈ 𝓛`", "size at most `k-1`" | prefix/suffix split `P = L₁ ++ L₂` at the arc `e = (u,v)`; `|X| + 1 ≤ k` | HKMM26b's concatenation (p.7); empty `L_1`/`L_2` (allowed by its convention for empty sequences) give the same notion; no truncated subtraction. |
| l.328, HKMM26b Def. 4.7 | "`V_j^x ∩ H_i ⊆ H_i^{c-x} ∪ H_i^{c-x+1}`", "`≠ ∅`" | on vertex sets, `c = 2`, decompositions with shared junction vertex, one per path | arc inclusions follow from vertex inclusions (subpath of a path); concatenation `W_1 · W_2` of HKMM26b p.7. |
| HKMM26b l.3308 (cited remark) | "a polynomial bound for the Directed Grid Theorem"; "the answer to both questions above is “yes”" | `HasPolynomialDGT` (paper's `dtw`, standard butterfly minors, `k ≥ 2`); conclusion restricted to `HKMM26bQuestion62Yes` | only the Q6.2 half is taken as a cited result (weaker than the source); the Q6.4 half is false as the source states it (`Paper.Checks.sec_intro_webs_q64_false`) and, with `thm_grid_main → HasPolynomialDGT`, the full remark would be inconsistent. The paper uses the Q6.4 half only in the case `c ≥ h` (l.328); that restricted form, stated nowhere in HKMM26b, is a claim of the paper (`sec_intro.webs_questions.q64_remark`), not a cited result. Hypothesis: HKMM26b calls KK15's theorem "the Directed Grid Theorem" (abstract l.144-145); with the paper's `dtw` (≥ HKMM26b's, l.10077) the hypothesis is stronger, so the cited statement is weaker; `k ≤ 1` cases are elementary (empty grid; digon in every digraph with a cycle, i.e. of positive dtw), so `k ≥ 2` does not strengthen it; HKMM26b's literal contraction rule (p.8) is not the standard one, and the theorem it refers to uses the standard one. |
| l.330, HKMM26b Obs. 6.1 (cited; `sec_intro.webs_questions.obs61`) | "the web that they construct in a cylindrical grid~\cite[Observation~6.1]{HKMM26b}" | the web constructed in the proof of Obs. 6.1, in `G_{2k}` (`obs61H k`, `obs61V k`, `k ≥ 1`); `.obs61` states Obs. 6.1 for this construction: a `2`-horizontal web of HKMM26b (`IsTwoHorizontalWebHKMM26b`) whose horizontal linkage is minimal with respect to `D(𝓥)`, with `k` horizontal and `k` vertical paths | the sentence refers to the construction ("the web that they construct"), not only to the statement; the formalized claim implies the source's statement for every cylindrical grid of order `2k`, since all of them are isomorphic to `G_{2k}` (l.3995-3998); HKMM26b Def. 2.11 (p.10) has the orientation of def:cyl-grid; order `2k ≥ 2`, as def:cyl-grid requires. |
| HKMM26b Obs. 6.1, its proof (cited; `obs61Hor`, `obs61Ver`) | "`𝓗 = {P_1, P_3, …, P_{2k-1}}`"; "`𝓗_1` contains the subpaths of `𝓗` intersecting `C_{k+1}, C_{k+2}, …, C_{2k}`"; "the `k` paths `P_{2k}, P_{2k+2}, …, P_{4k-2}`"; "from `P_{4k-2}` to `P_{2k-1}`" | every path index shifted by `+1` (modulo `4k`), the cycles keeping their numbers: `𝓗` = the even paths `P_2, …, P_{2k}`, each from `C_{2k}` down to `C_1`; `𝓗_1` = their parts on `C_{k+1}, …, C_{2k}` (first on these paths), `𝓗_2` = their parts on `C_1, …, C_k`; `𝓥_1` runs on `C_p` from `P_2` to `P_{2k+1}` (`p ∈ [k]`); `𝓡` climbs the odd paths `P_{2k+1}, …, P_{4k-1}` and ends on `P_{4k+1} = P_1`; `𝓥_2` continues on `C_{k+p}` from `P_1` to `P_{2k}` | as written, the proof contradicts the orientation of its own Def. 2.11: on the odd paths the part on `C_{k+1}, …, C_{2k}` (called `𝓗_1`) comes last, although `𝓗 = 𝓗_1 · 𝓗_2`; the even paths `P_{2k}, …, P_{4k-2}` of `𝓡` run from `C_{2k}` down to `C_1`, not upward; and `𝓡` ends on `P_{4k}`, while `𝓥_2` starts "from `P_{4k-2}`". The source's Figure 11 draws a consistent web, without labels. The two consistent repairs (shift the path indices; reverse the numbering of the cycles) give webs that the automorphism `v_{i,j} ↦ v_{2k+1-i,j+1}` (positions modulo `4k`) of `G_{2k}` maps onto each other, so the claims do not depend on the choice. |
| HKMM26b Obs. 6.1, its proof (cited; `obs61Ver`) | "we can use each of the `k` paths [...] in order to reroute one path from a vertex of `C_1, C_2, …, C_k` to a vertex of `C_{k+1}, C_{k+2}, …, C_{2k}`" | staircase pairing: the vertical path that starts on `C_p` climbs the path `P_{4k+1-2p}` to `C_{k+p}` | the source does not say which path of `𝓡` uses which climbing path; with one climbing path for each path of `𝓡`, this is the pairing for which the vertical paths are pairwise disjoint (a path that left its cycle before the path starting on a higher cycle would meet it on its climb; the paths must also arrive on the upper cycles in the same order). |
| l.330, HKMM26b Def. 2.4 | "a minimal linkage with respect to the vertical paths" | `IsMinimalWrt (linkGraph 𝓥) 𝓗`: def:minimal with respect to the subgraph `D(𝓥)` formed by the vertical paths | HKMM26b Def. 2.4 (p.7) has the wording of def:minimal (l.4063-4067): `Start(𝓛)`, `End(𝓛)` are the sets of first and last vertices, an `A`-`B`-linkage of HKMM26b (p.7) is a linkage whose paths start in `A` and end in `B`, and "of order `k`" with `k = |𝓛|` is "of order `|𝓡|`"; so the paper's notion is used and no separate notion is defined; "with respect to" a linkage means with respect to the subgraph formed by its paths, as in def:minimal. |
| l.330 (`sec_intro.webs_questions.grid_web_minimal`) | "If we keep only $h$ horizontal paths of the web" | any `h` of the `k` horizontal paths (`𝓗 ⊆ obs61H k`, `h = |𝓗|`, `0 ≤ h ≤ k`), all the vertical paths `obs61V k` kept; the claim includes that the kept paths and the vertical paths still form a `2`-horizontal web | the universal reading implies the existential one ("some `h` of them"), and the cut argument proves it for every set of kept paths, so both readings hold; the sentence removes only horizontal paths; the `2`-horizontality of the reduced web is what Question 6.4 asks for (l.329), and it follows by restricting the decompositions; minimality is not inherited by sublinkages in general, so the claim is about the construction, not a consequence of the statement of Obs. 6.1. |
| l.330 (`sec_intro.webs_questions.grid_web_weakly_minimal`) | "which is weakly $h$-minimal" | `IsWeaklyMinimalHKMM26b 𝓗 (linkGraph (obs61V k)) 𝓗.card` | "which" refers to the minimal linkage formed by the `h` kept paths, so `h = |𝓗|`; weak minimality is HKMM26b Def. 2.5, with the readings of l.328-329. |
| l.330, HKMM26b Obs. 2.6 (cited; `sec_intro.webs_questions.obs26`) | "Let `H` be a subgraph of a digraph `D` and let `𝓛` be a linkage which is `H`-minimal. Then `𝓛` is weakly `|𝓛|`-minimal with respect to `H`." | `H.IsSubgraph D`, `IsLinkage D 𝓛`, `IsMinimalWrt H 𝓛` imply `IsWeaklyMinimalHKMM26b 𝓛 H 𝓛.card` | "a linkage" is a linkage of `D`, the setting of HKMM26b Defs. 2.4 and 2.5 ("A linkage `𝓛` in a digraph `D`"); the source's proof applies its Menger's Theorem (Thm. 2.2), which assumes `|A| = |B|`, to `V(L_1)` and `V(L_2)` without checking it; harmless, since the paper's prop:menger has no such hypothesis. |
| l.328-330 (`sec_intro.webs_questions.q64_remark`) | (the order of the grid is not stated) | the proof takes the grid `G_{2k}` with `k = h + v + 1`, so that `w(h, v, c) = p(2h + 2v + 2)` for the polynomial `p` of the hypothesis | tacit: `k ≥ max(h, v)` is needed (`h` of the `k` horizontal paths are kept, and there are `k` vertical paths), and `k` linear in `h` and `v` keeps `w` polynomial; every such choice works. |

## Section 9, lines 5907-6199


| location | paper's wording | meaning formalized | why the text settles it |
|---|---|---|---|
| l.5920 | "a function ω: V(G) → (0,∞)" | `ω : V → ℝ` with `0 < ω v` for v ∈ V(G) | (0,∞) is the positive reals; values off V(G) unused. |
| l.5926 | "ω(Q) = ∑_{i=0}^m ω(v_i), where every occurrence of a vertex is counted" | sum over the list with multiplicity, real-valued | explicit. |
| l.5928 | "We compute in ℝ ∪ {∞}: every real number is less than ∞, and a sum with a summand ∞ is ∞" | `WithTop ℝ` | `WithTop ℝ` has exactly these order and addition rules. |
| l.5929-5935 | "d_ω(S,v) is the minimum of ω(Q) over all paths Q of G from a vertex of S to v; ... the value is ∞ if there is no such path" | `Finset.min` (in WithTop ℝ) over the finite set of paths of G with st ∈ S, en = v; ⊤ if empty | `Finset.min ∅ = ⊤`; a path "from a vertex of S" constrains only its first vertex (S-T-path convention of §3.1). |
| l.5932 | "d_ω(v,T) is the minimum of ω(Q) − ω(v)" | min over paths with st = v, en ∈ T of the real number ω(Q) − ω(v) | explicit. |
| l.5938-5939 | "shortest S-T-path", "shortest" path from S to v / from v to T | `IsShortestST`, `IsShortestFrom`, `IsShortestTo` (path of G, ends constrained, value = distance) | explicit. |
| l.5948 | "we let φ = d_ω(S,·) and ψ = d_ω(·,T)" | φ = `distFrom G ω S`, ψ = `fun v => distTo G ω v T`; tightness defined directly with these | explicit. |
| l.5960 | "An arc (u,v) of G is φ-tight if φ(v) = φ(u) + ω(v)" | `(u,v) ∈ E(G)` and equality in WithTop ℝ (so ∞ = ∞ + ω(v) counts as tight) | "We compute in ℝ ∪ {∞}" (l.5928); no later claim depends on the infinite case. |
| l.5962 | "A path is φ-tight if all its arcs are φ-tight" | every consecutive pair of the list is φ-tight (trivial paths are tight) | arcs of a path = consecutive pairs (§3.1). |
| l.5967 | "Let U be a union of shortest S-T-paths" | U = `linkGraph 𝒬` (vertices and arcs of the paths only) for a finite set 𝒬 of shortest S-T-paths | D(𝓕) convention of §3.1 ("this union has no other arcs"); every family of paths of G is finite. |
| l.5973 | "every S-T-path in U is shortest" | every path of the digraph U starting in S and ending in T is a shortest S-T-path of G | "in U" = subgraph; "shortest" refers to d_ω in G (def:geo). |
| l.5978 etc. | "Q[st(Q),x]", "Q[x,en(Q)]" | `subpath Q a x`, `subpath Q x b` with `StartsAt Q a`, `EndsAt Q b` | §3.1 subpath notation. |
| l.6019 | "a finite set of q ≥ 1 commodities" | a `Fintype` K with `Fintype.card K = q ≥ 1` | explicit. |
| l.6021 | "linkage of order at least ⌈g/q⌉" | linkage 𝓡 of G with `⌈(g:ℝ)/q⌉₊ ≤ |𝓡|` | ceiling of the real g/q; q ≥ 1. |
| l.6021 | "consisting of shortest S_κ-T_κ-paths for ω" | every path is `IsShortestST G ω (S κ) (T κ)` (distances in G) | def:geo is referenced. |
| l.6026 | "a separate weight f_{κ,R} for each commodity κ and each path R ∈ 𝒬_κ" | `f : K → List V → ℝ`, only values with R ∈ 𝒬_κ used | explicit. |
| l.6035 | "|V(R)|" | `R.toFinset.card` | number of vertices. |
| l.6047 | "∑_v λ_v", "λ_v ≥ 0" | sum over v ∈ V(G); `lam v ≥ 0` for v ∈ V(G) | the capacity constraints are indexed by v ∈ V(G). |
| l.6058 | "G_κ be the union of its paths of positive weight" | `linkGraph` of the R ∈ 𝒬_κ with f κ R > 0 | D(𝓕) convention. |
| l.6078 | "a linkage of φ-tight paths that start in S" | linkage of G, every path φ-tight with st ∈ S | the section's digraph is G (thm:gdl says "linkage in G"). |
| l.6080 | "Φ is non-decreasing along 𝒯" | `NondecAlong Φ R` for every R ∈ 𝒯 (values in WithTop ℝ) | §3.1 defines monotonicity along a path for values in ℝ ∪ {∞}. |
| l.6083 | "for each c ∈ ℝ, the vertices with Φ = c on a path R ..., when present, form a subpath R_c" | `levelSeg Φ c R` (the filtered list) is non-empty → it is a contiguous sublist (`<:+:`) of R; c real (level ∞ excluded) | "c ∈ ℝ"; a subpath is a contiguous part of the path. |
| l.6084 | "The families 𝒯_c and 𝒱_c of the level-c segments" | `levelFamily` = set of the non-empty segments | "when present". |
| l.6085 | "their union" | `linkGraph (𝒯_c ∪ 𝒱_c)` | D(𝓕) convention. |
| l.6114 | "θ ∈ (0,1] such that 1/θ is an integer" | `IsDensDelta θ ∧ θ ≤ 1` | `IsDensDelta` = density hypothesis of eq:dense-params (Density defs). |
| l.6116 | "a = a(θ)", "ν_θ = ν(θ)", "n_*(δ')", "h_M(δ')" | `densA w₀ L θ`, `densNu w₀ L θ`, `densNStar w₀ L δ'`, `densHM w₀ L δ'` (real) | sec:density notation (l.4856-4859). |
| l.6118 | "the parameters at density ν_θ are defined" | `IsDensDelta ν_θ` | the parameters of eq:dense-params require δ > 0 with 1/δ integer. |
| l.6120-6124 | n_A, h_A | real numbers `gdlNA`, `gdlHA`; integrality is the claim `sec_gdl.nA_hA_pos` | as the Density parameters (real-valued). |
| l.6140 | "at least θ|𝒯||𝒱| pairs in 𝒯 × 𝒱 meet" | `θ |𝒯| |𝒱| ≤ |meetPairs 𝒯 𝒱|` (ordered pairs with a common vertex), real inequality | "meet" = common vertex (§3.1). |
| l.6141 | "D(𝒯 ∪ 𝒱) contains a path of well-linked sets ... entered along one of 𝒯 and 𝒱 and missed by the other" | `HasEnteredEither (linkGraph (𝒯 ∪ 𝒱)) w₀ (L − 2) 𝒯 𝒱` (Density defs) | same conclusion as thm:density/cor:acyclic; L ≥ 3 so L − 2 is not truncated. |
| l.6149 | "the n_A rows of 𝒯 that meet the most columns" | `IsTopRows 𝒯 𝒱 𝒯' n` with (n : ℝ) = n_A: 𝒯' ⊆ 𝒯, |𝒯'| = n_A, every row of 𝒯' meets ≥ as many columns (`colDeg`) as every row of 𝒯 ∖ 𝒯' | ties arbitrary; same reading as obs:dens-rows (Density). |
| l.6152 | "the rank of its value of Φ among the finitely many values ..., where ∞ comes last" | `rankTime Φ X v` = number of values of Φ on X smaller than Φ(v) (0-based) | only the order of ranks matters; ⊤ is largest in WithTop ℝ. |
| l.6154 | "Π({i})" | `hitPairs 𝒯' 𝒱 t {i}` | as in thm:density (Density defs). |
| l.5913 | "it applies, in particular, to two co-geodesic linkages" | conclusion of thm:gdl holds for 𝒯, 𝒱 with `AreCoGeodesic G ![𝒯, 𝒱] ![S₁, S₂] ![T₁, T₂]` (one ω for which 𝒯 consists of shortest S₁-T₁-paths and 𝒱 of shortest S₂-T₂-paths; thm:gdl with S = S₁, T = T₂), under thm:gdl's size/density hypotheses | "applies" = its hypotheses on tightness are met; the others must still be assumed. |
| l.5910 | "co-geodesic ... each of them consists of shortest paths between its own pair of vertex sets" | `AreCoGeodesic G 𝓡 S T`: the pairs (S i, T i) are given data, S i, T i ⊆ V(G), one vertex length ω, every path of 𝓡 i a shortest S i-T i-path | every use names the terminal sets; the inclusions are the standing convention of l.5919. |
| l.6178-6182 | "entered along 𝒴_c and missed by 𝒵_c, where {𝒴,𝒵} = {𝒯',𝒱}"; "the paths of 𝒴 that have a level-c segment" | the steps are stated per path of well-linked sets p, for both choices (𝒴,𝒵) = (𝒯',𝒱) and (𝒱,𝒯'); the paths with a level-c segment are `gdlLevelPaths` (levelSeg ≠ []) | "the path of well-linked sets" refers to the one just obtained; a segment exists iff the path has a vertex with Φ = c. |


## Section 4 (sec:time)

| location | paper's wording | meaning formalized | why the text settles it |
|---|---|---|---|
| def:minimal, 4064 | "let R be a linkage" | a linkage of D; every statement assumes `IsLinkage D R` and `G.IsSubgraph D` | "Let G be a subgraph of D" fixes D; every use has R in D |
| def:minimal, 4065 | "`D(R ∪ G) − e`" | delete only the arc e (`deleteArc`), keep all vertices | 3213: "D − e arises from D by deleting e" |
| def:minimal, 4065 | "of order |R|" | exactly |R| | as written |
| 4069, 4106, 4111 | "terminal sets" | set of starts and set of ends (`SameOrderTerminals`) | 4121 "keeps the order, the set of starts, and the set of ends" |
| 4069 | "avoids an arc" | the arc is not an arc of D(L) | a linkage avoiding e is a linkage of Γ − e |
| 4070 | "minimal pair" | ordered pair (R, Q), both linkages of D, R Q-minimal | "If R is Q-minimal for a linkage Q, then we call R,Q a minimal pair" |
| lem:reroute-exists, 4106 | "in D(R ∪ G)" | R' is a linkage of the digraph D(R ∪ G) | paths "in" a digraph are its paths |
| lem:reroute-exists, 4107 | "can be chosen to be G₀-minimal as well" | for every G₀ ⊆ G, one R' that is both | "if a subgraph G₀ ⊆ G is also specified" |
| proof of lem:reroute-exists, 4111 | "minimizes ... and, subject to this, minimizes ... if G₀ is specified" | lexicographic minimization; the unspecified case is G₀ = G | with G₀ = G the second quantity equals the first |
| 4119 | "such a linkage R' is obtained by rerouting" | `IsRerouting`: any R' with the properties of lem:reroute-exists (relation) | "such a linkage" refers to the conclusion of the lemma |
| 4121 | "it may change which start is joined to which end" | there exist an instance and a rerouting in which a start is joined to a different end | the only mathematical content of "may" |
| def:residual, 4133 | "V(N) = V(Γ) × {−,+}" | `V × Bool`, false = −, both copies of every vertex of Γ | as written |
| def:residual, (N2)/(N4) | arcs of E(R) ∩ E(G) | contribute both (v^-,u^+) and (u^+,v^-) | the arcs are "exactly the following", and opposite arcs are allowed (3207-3208) |
| def:residual, 4140 | "seq(R)" | list `v1^-, v1^+, ..., vp^-, vp^+` (`auxSeq`) | as written |
| 4149 | "comes before" | smaller position in seq(R) | as written; positions well defined by 4148 |
| 4153-4154 | the network Γ' and "the flow that sends one unit along each row" | arc set `splitArcs`, capacities `splitCap`, flow 1 on (v^-,v^+) for v ∈ V(R) and on (u^+,v^-) for (u,v) ∈ E(R), else 0 | the row v1..vp becomes v1^- v1^+ ... vp^- vp^+ in Γ' |
| 4155 | "residual network" | BJG (3.7): r_ij = (u_ij − x_ij) + (x_ji − l_ji), A(x) = {ij : r_ij > 0}, l ≡ 0, capacities and flow 0 off the arcs | the paper cites BJG 3.1.2 for this notion |
| def:cuts, 4199 | "let Ω ⊆ V(N)" | `IsClosedSet` and `IsCut` include Ω ⊆ V(N); other statements assume it | standing condition of def:cuts |
| def:cuts, 4207 | "form an initial segment ..., which may be empty or the whole sequence" | ∃ L ≤ |seq(R)|, positions in Ω are exactly those < L | as written |
| lem:order-at-cut (i) | "a path Q of G" | a path of the digraph G (trivial allowed) | 3224-3226 |
| lem:order-at-cut (i),(ii) | "suffix", "prefix" | core `IsSuffixSet`/`IsPrefixSet`, empty set allowed | 3257-3258 |
| lem:order-at-cut (ii) | "namely, if any, the first vertex of R outside Bef(Ω)" | every x ∈ V(R) ∩ X(Ω) satisfies x ∉ Bef(Ω) and all vertices preceding x are in Bef(Ω); plus |V(R) ∩ X(Ω)| ≤ 1 | as written |
| lem:order-at-cut, proof (i), 4263 | "follows" | comes later on Q (`Precedes`), not only the next vertex | "every vertex of Q that follows a vertex in Bef(Ω)" and the suffix conclusion |
| proof of (ii), 4269 | "the last entry of this segment" | last element of the list of entries of seq(R) in Ω | the segment is that list (initial segment) |
| lem:chain-of-cuts, 4346 | "cuts ∅ = Ω0 ⊆ ... ⊆ ΩM = V(N)" | `Ω : ℕ → Finset`, consecutive inclusions, not necessarily strict | as written |
| lem:chain-of-cuts, 4347 | "i ∈ [M]" | 1 ≤ i ≤ M; empty for M = 0 | 3220 defines [s] = [1,s] for s ≥ 1 and [i,j] = ∅ for j < i; for M = 0, V(N) = ∅ and E(R) = ∅, so the condition is vacuous either way |
| proof of lem:chain-of-cuts, 4355 | "at most r − 1 vertices" | |S| + 1 ≤ r | r ≥ 1 since e ∈ E(R) |
| proof, 4359 | "x_R" | relation `IsXR` (x ∈ S on R for R ≠ R_e; v for R_e) | well defined by step 1c |
| proof, 4360 | "reachable from st(R) \ S in Γ − e − S" | from some vertex of st(R)\S by a path of (Γ−e)−S | 3286 (reachable from a set) |
| proof, 4364 | "precede" | strict (`Precedes`) | 3231 |
| proof, 4385 | "order the strong components K1..KM" | `IsComponentOrder`: K1..KM pairwise distinct, exactly the strong components (as vertex sets), arcs between distinct ones go to lower index | as written; existence is the elementary fact of 3444 |
| 4386 | "Ω_i = K1 ∪ ... ∪ Ki" | union over [1,i]; Ω_0 = ∅ | as written |
| 4393 | "N contains no path from u^+ to v^-" | ¬ Reachable N u^+ v^- | 3286 |
| 4470-4471 | "not only the u-v-paths of G that are internally disjoint from the rows" | for G-minimal R and (u,v) ∈ E(R) \ E(G), G has no u-v-path internally disjoint from D(R) | "excludes ... not only" asserts that these are excluded too |
| 4476-4477 | "the part of R before e", "after e" | V(R[st(R),u]) and V(R[v,en(R)]) for e = (u,v) | KK15: "the two components of P − e such that the tail of e lies in P1" |
| 4477 | "D(R ∪ G) contains at most |R| pairwise disjoint paths from A to B" | every A-B-linkage of D(R∪G) has ≤ |R| paths | linkage = set of pairwise disjoint paths (3293) |
| figures | vertex labels and unlabelled vertices | natural numbers as listed in the docstrings; D = Γ ("All of Γ is drawn"); G of fig:minimal = u,g1,g2,v; G of fig:separator-cut and fig:residual-cycle = the ends of the listed arcs; G of fig:residual = the arc (c,w) and its ends (the caption does not exclude other arcs; for every G ∋ (c,w) the corresponding arcs of N are the seven drawn ones) | read from the drawings and captions |
| 4051 | "Each cut", "a small exceptional set" | every cut of N; X(Ω), small since |X(Ω)| ≤ |R| | the sentence invokes lem:order-at-cut |
| fig:simple-row, 4243 | "If the segment ended with a positive copy" | the segment is non-empty and its last entry is a positive copy y^+; stated for the figure's row in every setting where it is a row | counterfactual about the drawn row |
| 4126 | "a nested chain of cuts that separates the tail of every arc of R outside G from its head" | for every (u,v) ∈ E(R) \ E(G), some cut of the chain contains u^+ but not v^- (`lem_chain_of_cuts`) | restates lem:chain-of-cuts, which it cites |
| 4394 | "fig:residual-cycle shows how such a path, closed into a cycle by the arc (v^-,u^+), describes a linkage that has the same order and terminal sets as R and avoids (u,v)" | a description of the figure: formalized by the instance `fig_residual_cycle.residual_cycle` and `fig_residual_cycle.rerouted_linkage`; the general principle (a u^+-v^- path of N yields a linkage of Γ − (u,v) with the same order and terminal sets) is not stated as a claim | the subject is the figure ("shows how"); the paper gives only the example and never uses the general principle; the general reading is also true (existence of the linkage: contrapositive of the one-arc argument of step 1 of lem:chain-of-cuts, via Menger; construction from the cycle: flow augmentation, keeping the paths of a decomposition and discarding cycles; random checks of "G-minimal ⟺ no such path"), so all plausible readings are true and the illustration reading is picked |
| 4480 | "By \zcref{lem:chain-of-cuts}, one nested chain of cuts separates the tail of every arc of $\Rcal$ outside $G$ from its head" | the conclusion of lem:chain-of-cuts: for every arc (u,v) ∈ E(R) \ E(G), some cut Ω_i of the chain has u^+ ∈ Ω_i and v^- ∉ Ω_i | literal: the same wording as the announcement at l.4126 and the statement of the lemma (l.4345-4348); no finding. The previous wording ("arranges the separators of all arcs ... in one nested chain of cuts") admitted stronger readings; they are evaluated in Paper.Checks (section "Line 4480", `lem_chain_of_cuts_literal_chain_fails`/`_exists`) and in tools/time_chain_literal_4479.py |
| 4481 | "the unions of final segments of a topological order of the strong components" | topological order = arcs from earlier to later components, i.e. K_M, ..., K_1; final segments K_i, ..., K_1; unions Ω_i (`lem_chain_of_cuts.step_2_topological_chain`) | the proof (4385-4386) orders the components with arcs from higher to lower index; the overview (617, 642) says the same |
| fig:residual, 4191 | "the corresponding arcs of the residual digraph N (bottom)" | G = the drawn arc (c,w) and its ends; then the seven drawn arcs are all of E(N) | the caption does not exclude other arcs of G; for every G ∋ (c,w) the arcs of N corresponding to R and (c,w) are the seven drawn ones, so every reading is true |
| KK15 Lemma 2.15 (cited) | "path" (undefined in the source beyond "all paths ... are directed") | core `IsPath` (trivial paths allowed) | usual convention; irrelevant since V(P1) ∩ V(P2) = ∅ and the argument does not use non-triviality |
| KK15 Lemma 2.15 (cited) | "the two components of P − e such that the tail of e lies in P1" | P1 = P.take (idxOf u + 1) (initial subpath up to the tail), P2 = P.drop (idxOf v) (suffix from the head) | the source's own Notation 2.1 (PDF p. 6, printed p. 5) |



## Section 5 (Windowed webs and chains)

| location | paper's wording | meaning formalized | why the text settles it |
|---|---|---|---|
| 4514 (def:windowed) | "`I_1,…,I_K`", "`k ∈ [K]`" | windows indexed `1..K` (`Finset.Icc 1 K`); `K = 0` not excluded | `[s] = [1,s]` (3219); nothing in the range depends on `K ≥ 1` (all statements quantify over windows). |
| 4514 | "pairwise disjoint vertex sets `I_1,…,I_K`" | `I_k ⊆ V(D)`, pairwise disjoint for `k ≠ k'` | "vertex sets" of the digraph `D` of the section; applications build windows from vertices of `D` (4977, 7724). |
| 4516 | "the vertices of `a` in `I_k` form a subpath `a[k]` of `a`, possibly empty" | `a[k]` = list of the vertices of `a` in `I_k` in the order of `a`; required to be a contiguous segment (`<:+:`) of `a`; empty piece = `[]` | lines have distinct vertices, so a vertex set forms a subpath iff it is a contiguous block; line 4519 says the empty case is the empty subgraph; the subpath carries the arcs of `a` (paths are subgraphs with their own arcs, 3229). |
| 4516 | "every vertex of `a[k]` precedes every vertex of `a[k']` on `a`" (k < k') | strict `Precedes` | "precedes" is strict (3233). |
| 4525 | "`q` sees `a` before `b`": "`q` meets `a` and `b` and its first vertex on `a` precedes its first vertex on `b`" | `firstOn q a = some u`, `firstOn q b = some v`, `Precedes q u v`; never `(a,a)` | wording; "first vertex on `a`" = first vertex of `q` along `q` that lies on `a`; "precedes" strict (3233). |
| 4527, 4585, 4671 | "We always order a set of lines met by `q` by these vertices"; "position `p` in `Y_c`" | `c.rank a` = number of lines of `Y` seen before `a`; position `p = rank + 1` (from 1) | the state `(c,p-1)` must be "the state immediately before `a`, whose upper part begins with `a`" (4672), so positions start at 1. |
| 4587 | "`Low(c,x)` the set of the first `x` lines of `Y`" | `{a ∈ Y : rank a < x}`; `def_chain.low_wd` proves it is the set of the first `x` lines | the order is a strict linear order (line_order), so the lines with fewer than `x` predecessors are exactly the first `x`. |
| 4583 | "seen by at least `w₀` crossers of `𝒬_k`" | the count `seenBy` includes `q` itself | `q` sees the pair, and it is a crosser of `𝒬_k`. |
| 4586-4590 | "an integer `x` with `0 ≤ x ≤ \|Y\|`"; "A sequence is a list of states ..." | `x : ℕ`, `x ≤ \|Y\|`; a sequence is a `List (WebState V)` of states with consecutive legal transitions (lengths 0, 1 allowed); `(c_i,x_i)`, `0 ≤ i ≤ L`, is `[s 0, …, s L]` | wording. |
| 4633-4634 (lem:prune) | "ordered pair of lines of `𝒴`", "deleting the first line of each rare pair that `q` sees" | rare pairs ⊆ `𝒴 × 𝒴` including `(a,a)`; one simultaneous deletion from `Y(q)`; `w₀-1` in ℕ | the bound `\|𝒴\|²` counts all ordered pairs; "the set obtained from `Y(q)` by deleting" is one operation; `w₀ ≥ 1`. |
| 4496-4497 (section introduction, summary of lem:prune) | "Moreover, the total number of lines deleted over all crossers of a window is bounded independently of the number of these crossers." | the bound `(w₀-1)|𝒴|²` of `lem_prune` on `∑_{q∈𝒬_k} |Y(q) ∖ Y⁻(q)|`; no statement of its own (module docstring of `Paper.Statements.Chains`) | two readings of "the total number of lines deleted": (i) the sum over the crossers, each deleted line counted once for each crosser for which it is deleted, which is what lem:prune bounds and how both applications use it (proof of thm:density, l.5031-5034; proof of thm:hole, l.7830); (ii) the number of distinct lines deleted for some crosser, at most `|𝒴|` and at most the sum. Both are true, and (i), the lemma's, is formalized. "Bounded" excludes only a dependence on the number of crossers: the bound depends on `w₀` and `|𝒴|`, and the largest total does grow with `w₀` (tools/chains_windowed_prune.py). |
| 4657-4660 (lem:levels) | "a set of `M` chains", "one set of at most `y'` lines", "each line lies in at most one chain of each window", "`s ≥ 2Ly'` and `s² > 2w₀L²y'M²`" | `C : Finset`, `M = \|C\|`; `y' : ℝ`; `Ycal ⊆ 𝒜`, `\|Ycal\| ≤ y'`; two chains of `C` with equal windows sharing a line are equal; inequalities in ℝ, as written | type of `y'` not stated; both readings (integer, real) give true statements (the proof works for real `y'`), real chosen (more general; applications use integers). |
| 4684 | "counts the pairs of chains from distinct windows that share a line at the same level" | ordered pairs `(c,c')` with `k_c < k_{c'}` (each unordered pair of chains from distinct windows once) | unordered pairs are counted by `binom(n,2)`; chains sharing a line have distinct windows (hypothesis). |
| 4671 | "`lev_c(a) = λ(c,p-1)`" | `level λ c a = λ ⟨c, c.rank a⟩` | positions start at 1, so `p - 1 = c.rank a` ("the state of `c` immediately before `a`", 4672). |
| 4759-4765 (construction) | "we choose a set `U_i`"; "union of these subpaths `a[k_i]` and of the crossers of `𝒬_{k_i}` that meet them"; "subpaths of the lines `b ∈ U_{i+1}` from the last vertex of `b[k_i]` to the first vertex of `b[k_{i+1}]`" | `U` is an arbitrary admissible choice (universally quantified); `S_i = linkGraph(pieces ∪ crossers meeting a piece)` (no induced arcs); gap = `subpath b (en b[k_i]) (st b[k_{i+1}])` | "for every choice" is the natural reading of "as in the construction above"; union of subgraphs has no other arcs (3307); subpath notation `Q[u,v]` (3234). |
| 4770-4775 (lem:seqpath) | "in the union of the lines and the crossers (hence in `D`)"; "clusters `S_1,…,S_{L-1}` … length `L-2`"; "`A(S_1)` has exactly one vertex, `st(a[k_1])`, on each line `a ∈ U_1`"; "the union of this path" | `W.unionGraph = linkGraph(𝒜 ∪ ⋃_{k∈[K]} 𝒬_k)`; `IsWLPath … 1 (L-1)`; `A(S_1) ∩ V(a) = {st(a[k_1])}`; `p.part 1 (L-1)` | union of subgraphs (3307); index shift allowed (3510); "exactly one vertex, v, on a" = the set of its vertices on `a` is `{v}`; "union" = clusters and joining paths (3504). |
| figures 4530-4745 | fig:windowed (drawing), fig:transition and fig:levels (abstract chains, "sample data") | fig:windowed encoded on `ℕ × ℕ` from the TikZ coordinates (vertices = line ends and common points; crosser ends kept); fig:transition / fig:levels as universal statements over webs, chains (and λ) with the drawn sets, orders and levels, `w₀ = 2` | the caption: "only the windows, the common vertices and arcs, and the order of the vertices ... matter"; "The chains and the levels are sample data" (no specific web is drawn for these two figures). |
| 4521 | "a line may share vertices and arcs with crossers" | existence of a windowed web in which a line and a crosser share an arc | "may" = possibility allowed by the definition. |
| 4667-4668, 4670 (proof of lem:levels) | "`H` ... whose arcs are the legal transitions between these states. ... `H` has no loops"; "`λ(c,x) ≠ λ(c',x')` whenever the transition from `(c,x)` to `(c',x')` is legal" | `statesDigraph`: arcs = legal transitions `(s,s')` between vertices with `s ≠ s'` (a Lean `Digraph` is loopless); `lem_levels.step_H_no_loops` states that this excludes nothing (arcs = all legal transitions between vertices); `IsLevelColouring`: values in `[1,L]` on `V(H)`, distinct at the ends of every legal transition between vertices of `H` (as worded) | the paper's digraphs have no loops, which is why the text asserts that `H` has none before applying `prop:grv`; the condition is the wording of 4670. |
| 4703 (remark after lem:levels) | "any two chains of distinct windows have at most `w₀L` common neighbors ..., and two chains of the same window have none" | two distinct chains `c ≠ c'` of `𝒞` | a chain with a non-empty set has all its pairs `(a, lev_c(a))` as common neighbours with itself, so "none" is false for `c = c'`; "two chains" means two distinct chains. |


## Sections 3.1-3.2

| location | paper's wording | meaning formalized | why the text settles it |
|---|---|---|---|
| l.3222-3229 (all) | walks, paths, cycles | lists of vertices (core); `[v]` is the trivial path | core reading; "a single vertex is a path" (l.3225) |
| l.3216 | "meet" | common vertex (`Meets`, `MeetsSet`) | definition, l.3216 |
| l.3217 (C1) | "(an arc of both has its ends in both)" | for subgraphs of `D`: `F₁∩F₂ ⊆ D` and ends of common arcs in `V(F₁)∩V(F₂)` | the parenthesis justifies that `F₁ ∩ F₂` is a subgraph |
| l.3235 | `Z[u,v]` | `cycleSeg Z u v`: rotate the list of the cycle to `u`, cut after `v`; `[u]` for `u=v` | "starts at u and follows the arcs of Z until it reaches v, and it is the trivial path u if u = v" |
| l.3242-3244 | "a path Y is a subgraph of a path Q"; "`Q ∩ F = Y ∩ F`" | `IsPath D Y`, `listGraph Y ⊆ listGraph Q`; equalities of digraphs (`Digraph.inter`) | l.3226 (path regarded as subgraph); remark l.3249 ("hold for arcs as well as for vertices") |
| l.3245 | "subpaths of a path Q" | `IsSubpath Q Y` (`Y = Q[u,v]`, `u ∈ Q`, `u = v` or `u` precedes `v`) | l.3234 defines "the subpath `Q[u,v]`" |
| l.3259 | `t` "takes values in a linearly ordered set" | `t : V → α` with `[LinearOrder α]`, `α : Type` | the text |
| l.3261 | "it suffices to check" | implication (arc condition ⇒ monotone) | "suffices" |
| l.3268 | "the sets closed under taking earlier vertices" | subsets `X ⊆ V(Q)` closed under predecessors | prefixes are sets of vertices of `Q` |
| l.3270 | `{t<τ}`, `{t=τ}`, `{τ<t≤τ'}` | subsets of `V(Q)` (`Q.toFinset.filter`) | "In the vertex order of a path `Q`" (l.3267) |
| l.3271 | "the same holds with suffixes" | `{t<τ}`, `{t≤τ}` suffixes; levels and `{τ<t≤τ'}` still "empty or the vertex set of a subpath" | differences of nested suffixes are subpaths by (ii) |
| l.3278-3279 | "vertices and arcs of W" | `x ∈ W`, `e ∈ listArcs W` | arcs traversed by a walk (l.3224) |
| l.3293-3296 | linkage, order, `st(𝓡)`, `en(𝓡)` | core `IsLinkage`, `card`, `starts`, `ends` | core |
| l.3302 | "Let `X, Y` be vertex sets" (obs:full-linkage) | `X Y : Finset V` (ambient type), no `⊆ V(D)` | no "of `D`"; the claim does not depend on it |
| l.3314-3319 | def:trim | computed `trim` (junk `[]` outside the hypotheses), hypotheses `TrimHyp`; "the first vertex `y`" quantified universally (unique; exists since `Q` meets `T`) | `def_trim.wd` proves the computed values are the paper's `x`, `y` |
| l.3324 | "for an `S`-`T`-linkage 𝓡, the trims" | `S ∩ T = ∅` assumed | inherited from def:trim ("Let `S` and `T` be disjoint") |
| l.3324 | "meet `S ∪ T` only in their end vertices" | every vertex in `S ∪ T` is first or last vertex | the phrase |
| fig:trim | sample path | `Q = [1..8]`, `S = {2,4,7}`, `T = {6,8}` | the drawing (blue disks v2, v4, v7; orange squares v6, v8) |
| l.3359, 3363 | "vertex sets X, Y of a digraph" | `X, Y ⊆ V(D)` (separator claim, Menger, Pym) | "of a digraph"/"of a digraph F" |
| l.3359, 3365 | "an X-Y-separator ... is a vertex set" | in prop_menger: `Z ⊆ V(F)` | "vertex set" of the digraph; equivalent to all finite `Z` (`Z ∩ V(F)` is a separator) |
| l.3364 | "s ≥ 0 an integer" | `s : ℕ` | |
| l.3371 | `𝓠₁, …, 𝓠_r` | `L : ℕ → Finset (List V)` on `[1,r]`, `r ≥ 1`; `|c-c'| ≥ 2` as `c+2 ≤ c' ∨ c'+2 ≤ c` | "for every `c ∈ [r]`", `𝓠₁` exists |
| l.3373 | "every path of 𝓠_c is the piece Q_c of exactly one of these paths" | `∃! P ∈ K, IsPieceOf L r c R P` | pieces = (index, path) pairs, l.3379 |
| l.3380 | "two distinct pieces" | `(c,R) ≠ (c',R')` | "pieces, that is, the pairs of an index `c` and a path of `𝓠_c`" (l.3379) |
| l.3396-3406 | LP: vectors, `≤`, "optimal solution" | `Fin n → ℝ`, componentwise, feasible minimizer/maximizer (`LPOptimal`, `LPDualOptimal`) | standard; `j ∈ [n]` ↦ `j : Fin n` |
| l.3406 | "Moreover, `(Mᵀπ*-Nᵀλ*)_j = c_j`" | for the `(π*,λ*)` given by the first part (existential) | the sentence names "`(π*,λ*)`", the optimal solution the preceding sentence has just introduced; the other plausible reading (for every primal and every dual optimum) is also true (strong duality + `cᵀx* − (bᵀπ*−hᵀλ*) = (c−Mᵀπ*+Nᵀλ*)ᵀx* + λ*ᵀ(h−Nx*)`, a sum of non-negative terms), so both readings are true and the existential one is chosen (PROMPT §2); stated in the docstring |
| l.3411 | "events in a probability space", `[m]` | measurable sets `E i`, `i ∈ Icc 1 m`; `μ.real (E i) ≤ p` | |
| l.3412 | "mutually independent of the family of the events" | σ-algebra independence: `Indep (generateFrom {E i}) (generateFrom {E j : j ∈ [m] ∖ (Γ_i∪{i})})` | AS08 p.120 ("independent of any Boolean function of those `B_j`"); pairwise independence is refuted (cited-2 §1.5) |
| l.3413 | Euler's number | `Real.exp 1` | |
| l.3420 | "no path with `L+1` vertices"; `λ: V(H) → [L]` | no list path of length `L+1`; `λ : V → ℕ` with values in `Icc 1 L` on `V(H)` | |
| l.3439 | union bound | finite union, probability measure; plus the counting form | the use at l.7595 counts rows |
| l.3439 | law of total probability | finite measurable partition; both `Σ Pr(B∩E_i)` and `Σ Pr(B|E_i)Pr(E_i)` (Mathlib `cond`, `0` when `Pr(E_i)=0`) | MU05 Thm 1.6 form (secondary) |
| l.3439 | "events determined by disjoint sets of independent random choices are mutually independent" | `iIndepFun X`, `A_i` measurable for `⨆_{k∈K_i} σ(X_k)`, `K_i` pairwise disjoint ⇒ `iIndepSet A` | the wording |
| l.3440 | Cauchy-Schwarz | `(Σaᵢbᵢ)² ≤ (Σaᵢ²)(Σbᵢ²)` over finite sums of reals | the forms used at l.4688, 5053 |
| l.3441 | binomial theorem | `(x+y)ⁿ = Σ C(n,k) xᵏ yⁿ⁻ᵏ`, `x,y ∈ ℝ`, `n ∈ ℕ` | only integer exponents used (l.9423) |
| l.3442 | permutations of `[n]`, adjacent transpositions | `Equiv.Perm (Fin n)`, `n ≥ 1`, `swap i (i+1)`; products as lists | `[s]` defined for `s ≥ 1` (l.3219); shift by one preserves adjacency and inversions |
| l.3443 | "injective numbering" | `t : V → ℕ`, injective on `V(D)`, `t(u) < t(v)` on arcs | "numbering" |
| l.3444 | "can be ordered" | a list without repetitions of the vertex sets of all strong components; arcs between distinct ones go forward | "ordered", "earlier ... later" |
| l.3450 | "a graph Γ", "non-empty subgraph", "degree in that subgraph" | Mathlib `SimpleGraph` on a `Fintype W`; `Γ.Subgraph` (not necessarily induced); `ncard` of the neighbour set in the subgraph | Diestel's graphs (the citation); "every non-empty subgraph" literal |
| l.3451 | "proper coloring with d+1 colors", "`|V(Γ)|/(d+1)`" | `Colorable (d+1)`; real division | |
| Cited BJG §1.5 | "no arc from Dj to Di unless j < i" | for `i ≠ j` | arcs inside a component exist; the source calls it an acyclic ordering of the components |
| Cited Diestel 5.2.2 | `max {δ(H) | H ⊆ G}` | over non-empty `H`, `G` non-empty; colouring number dropped (weaker) | `δ` undefined for the empty graph |
| Cited Boyd §5.2.3 | strong duality under (5.27) | affine data only (weaker), (5.27) = feasibility, `p⋆, d⋆ ∈ EReal` | the source's own remark on (5.27) |
| Cited Schrijver 9.1 | "maximum = minimum" | a maximum linkage `R` and a minimum disconnecting `C ⊆ V` with `|R| = |C|` | both extrema exist (finite) |


## Section 6 (Density)

| location | paper's wording | meaning formalized | why the text settles it |
|---|---|---|---|
| l.4830 | "Let `δ>0` be such that `1/δ` is an integer" | `δ : ℝ`, `IsDensDelta δ := 0 < δ ∧ ∃ N : ℤ, 1/δ = N`; parameters are `ℝ`-valued functions of `(w₀, L, δ)` | literal; integrality of `a, K, …` is stated by the paper as facts (l.4845-4846), so it is a claim, not part of the definitions |
| l.4831-4843 | `ν = ε/K = 1/(2^9L²a²)`, etc. | defined by the first expression; the second is `eq_dense_params.closed_forms` | "The closed forms follow from …" (l.4843) presents them as derived |
| l.4847, 4860 | "polynomially bounded in `w₀`, `L`, and `1/δ`, since `a ≤ 4/δ + 2^11 w₀L`" | explicit bounds: each number ≤ its closed form with `a` replaced by `4/δ + 2^11 w₀L` | the sentence's own justification; this is what it proves |
| l.4856-4859 | "`a(w',δ')` … with `L` fixed by the context" | `densA w' L δ'` etc. with `L` an explicit argument; `w' ≥ 1`, `L ≥ 3`, `IsDensDelta δ'` | l.4857 and the section's standing `L ≥ 3` (l.4825) |
| l.4864-4873 | def:entered, clusters `S₁,…,S_p` | clusters `p.S a … p.S b` (any index range), `S₁ = S_a`, `S_p = S_b` | index shift remark l.3510; the theorem's conclusion uses `1 … L-1` |
| l.4867 (D1) | "`A(S₁)` has exactly one vertex on each of `w` paths of `𝓧`" | ∃ `X₁ ⊆ X`, `|X₁| = w`, each `P ∈ X₁` has `|V(P) ∩ A(S₁)| = 1` | literal |
| l.4868-4869 (D2) | "the part of each path named in (D1) … before its vertex in `A(S₁)`" | for every `P ∈ X` and every `c ∈ V(P) ∩ A(S₁)`, every vertex preceding `c` on `P` is outside `V(D(𝓢,𝓟))`; symmetric for `B(S_p)` | rem:dense-D(a) (l.4882-4884): for a linkage satisfying (D1) the named paths are exactly the paths meeting `A(S₁)`, each with one vertex there; (D2) is only used with (D1). "Before/after" strict (l.3233). |
| l.4870 (D3) | "do not meet the path of well-linked sets" | vertex-disjoint from `V(D(𝓢,𝓟))` (clusters and joining paths) | "meet" = common vertex (l.3216); union of the path, l.4869 "in its clusters or on its linkages" |
| l.4923 etc. | "entered along one of `𝓣` and `𝓥` and missed by the other" | `IsEnteredMissed … T C ∨ IsEnteredMissed … C T` for the same path | literal |
| l.4887-4889, 4994 | rem:dense-D(a) "In particular, consider linkages `𝓣' ⊆ 𝓣` and `𝓥`" | stated as written; (O3) uses the general sentence of l.4887 (with `𝓥' ⊆ 𝓥`) | (O3) cites rem:dense-D(a) as a whole |
| l.4890-4892 | rem:dense-D(b) "extended" | maps `φ` (on `𝓧`), `ψ` (on `𝓨`), extensions are paths of some digraph, distinct extensions disjoint, old path a contiguous segment of its extension, added vertices outside `V(D(𝓢,𝓟))` | literal; "subpath" of a path = contiguous segment (obs:subpath (i)) |
| l.4893 | rem:dense-D(c) "prefixes ending at `A(S₁)`", "suffixes starting at `B(S_p)`" | the subpaths `P[st(P),c]`, `P[b,en(P)]` (lists) | "form a linkage" requires paths, not vertex sets |
| l.4912-4913 | "an integer function on `V(𝓣 ∪ 𝓥)`" | `t : V → ℤ` total; only values on `V(𝓣∪𝓥)` used | every condition involves only vertices of rows and columns |
| l.4920 (G3) | "a set `X_i` of at most `ξ` vertices" | `X : Finset V`, `(X.card : ℝ) ≤ ξ`; not required to be inside `V(D)` | shrinking `X` to `X ∩ V(D)` changes nothing; equivalent |
| l.4914-4915, 4922 | "pairs … that have a hit (of time in `J`)" | `(R,Q) ∈ T × C` with a common vertex (with time in `J`) | hit = common vertex (l.3310, l.4914) |
| l.4952 | "an integer `τ₀` below all times" | `τ₀ < t(v)` for all `v ∈ V(𝓣∪𝓥)` | needed for `e((τ₀,∞)) ≥ δ` in l.4954; "below" read as strictly below |
| l.4952 | "the least `τ_i` for which the slot `J_i=(τ_{i-1},τ_i]` satisfies `e(J_i) ≥ ν`" | least integer `τ` with `e(Ioc τ_{i-1} τ) ≥ ν` (`IsLeastEnd`) | literal; integer interval `(a,b]` = `Set.Ioc` over `ℤ` |
| l.4954 | "the set `J` of the remaining times" | `Set.Ioi τ_{i-1}` | the times not in the slots chosen so far (all times exceed `τ₀`) |
| l.4958-4960 | "the sets `X_i` are as in (G3)" | a fixed family `X : ℤ → Finset V` (`G3With`); "first case" = all columns non-decreasing, "second case" its negation | literal |
| l.4977 | "`I_i = {v | t(v) ∈ J_i}`" | vertices of `V(𝓣∪𝓥)` with time in `J_i` | `t` is defined on `V(𝓣∪𝓥)` only |
| l.4978-4981 | window order | the `k`-th window of the web is the slot `order k` (`K+1-k` in the second orientation of the second case, `k` otherwise) | literal |
| l.4998 | "the number of crossers meeting `x` in this slot" | crossers `b` with a hit with `x` of time in `J_i` | "meeting in this slot"; equivalent to `b[i]` meeting `x` |
| l.5003-5005 | greedy breaks | scan `i = 1..K`; if `sum + m_x(i) ≥ ρ`, `i` is a break and the sum is reset to `0` (the weight of a break slot is not carried over) | literal |
| l.5011 | "maximal non-empty runs of slots that contain no break" | pairs `(lo,hi)`, `1 ≤ lo ≤ hi ≤ K`, no break in `[lo,hi]`, `lo=1` or `lo-1` a break, `hi=K` or `hi+1` a break | literal |
| l.5013 | "the part of `x` with time in `⋃_{i∈Λ}J_i`" | `x.filter` by that condition | literal |
| l.5026-5030 | covering process; order of the crossers not given | one pass over the crossers in an arbitrary order (`greedyCover`, all orders quantified) | one pass is a complete run, and every complete run is one pass (a crosser not recorded when examined stays below the threshold) |
| l.5025-5040 | cover a slot "in the window `i`" | window index `order fwd i` of the web of lines or of pieces | the windows of the web are numbered in the chosen order (l.4979-4981) |
| l.5069 | "We choose `h₁` ranges of largest score" | any set of `h₁` ranges whose scores dominate those of the other ranges (`IsChosen`) | ties are irrelevant |
| l.5095-5099 | "If `∑f_i ≥ 5L` … forward covering … Otherwise … second covering" | `IsCovering` (either covering), the steps hold for both; the case split is in the main proof | literal |
| l.5100-5101 | "replace every line … by its piece whose range contains `i`, and … delete the line if `i` is a break" | `replaceSet`: pieces of ranges `(x,Λ)` with `x` recorded and `i ∈ Λ`; the chain keeps its crosser | literal |
| l.4984 (O1) | "form a subpath of it, possibly empty" | `IsEmptyOrSubpath` (Prelim) | obs:prefix wording |
| l.5147 | "a `𝓠`-minimal linkage of order `c`" | `IsMinimalPair D R Q ∧ |R| = c` | def:minimal, l.4070 |
| l.5148 | "consist of subpaths of distinct members of `𝓡`" | `SubpathsOfDistinct T R`: an injective map `f : T → R` with each `P` a subpath (`IsSubpath (f P) P`) of `f P` | literal |
| l.5256-5258 | extended chain, "the first index `i` with `v^+ ∈ Ω_i`" | `extCut`; `time = sInf {i : ℕ | v^+ ∈ Ω_i}` (no negative index qualifies), cast to `ℤ` | literal; defined on `V(Γ)` |
| l.5264 | "an arc of a row" | an arc of a path of `𝓣` | the rows of the corollary are the paths of `𝓣` |
| l.5278 | "`νh ≥ 1` by the same display" | from `r ≥ n_*` and `8(w₀r + c(K+1))/ν ≤ h` | the display's left side; no need for `c ≥ 1` |
| fig:residual-clock | vertices, times, chain `Ω₀…Ω₉` | numbering 1..16; times from the TikZ x-coordinates; `Ω_i` (`i ≤ 8`) = closure in `𝓝` of `{v^+ : t(v) ≤ i}`, `Ω₉ = V(𝓝)` | the caption gives the times, `Bef(Ω₃)`, `X(Ω₃)`, and which copies `Ω₃` contains; this chain realizes all of them (computed) |
| fig:residual-clock | "By the same argument, an arc `(x,y)` of a column … raises the time only if …"; "In this case, `y` is a hit" | general statements for every minimal pair and chain of cuts as in lem:chain-of-cuts | "By the same argument" refers to the general argument |
| l.5288 | "the `n` rows of `𝓣` that meet the most columns" | `IsTopRows T C T' n` (ties arbitrary) | literal |
| l.5305 | "injective topological numbering" | `IsTopologicalOrder (linkGraph (T' ∪ C)) t` with `t : V → ℕ`, cast to `ℤ` | Prelim's topological order (l.3443) |
| proof steps | generic steps | `breaks_block`, `ranges` (any non-negative weights), `cover_chains`, `uncovered` (any windowed web), `second_uncovered` (any `h₁` ranges of the second orientation, not only the chosen ones) | true generalizations; the paper's instances are special cases |
| l.5006 | "Each break completes a block of slots" | the block of the break `i` is `(i', i]`, `i'` the previous break or `0` (`thm_density.breakBlock`) | the scan resets the sum to zero at each break, so the weight accumulated at a break is that of the slots since the previous break |
| l.5120-5121 | "by lem:levels, lem:seqpath, we obtain a path of well-linked sets ... in the chosen orientation" | `IsWLPath` in the union of the web of pieces of the orientation (`(S.pieceWeb fwd).unionGraph`), clusters `1 … L-1` (step `thm_density.path`) | after the replacement the lines of the web are the pieces (l.5100-5105); lem:seqpath gives the path in "the union of the lines and the crossers" |
| l.4868-4869 (D2), use | `IsEnteredMissed` | faithful only together with `IsWLPath … w a b` and `IsLinkage … X`; every statement using it carries these hypotheses | rem:dense-D(a), l.4882-4884 (see the (D2) row) |
| 4991 (`thm_density.nested_diff_order`) | "the difference of two nested prefixes comes after the smaller prefix" | every vertex of `X` precedes (strictly, `Precedes` of l.3233) every vertex of `X' ∖ X` | the two vertices compared are distinct (one lies in `X`, the other not), so "comes after" is the strict order on a path |

## Sections 14-15 (`sec:main`, `sec:algorithms`)

| location | paper's wording | meaning formalized | why the text settles it |
|---|---|---|---|
| 9902-9910 | "the polynomials `w'`, `ℓ'`", "`p(k) = …`" | functions `ℕ → ℕ` given by the formulas; "polynomial of degree `d`" = `IsPolynomialOfDegree f 2 d` | `w₃`, `ℓ₃` are defined "for every integer `k ≥ 2`" (thm:stage3); a polynomial agreeing on infinitely many integers is unique; coefficient ring irrelevant for the degree |
| 9917 | "positive integers" | `0 < wPrime k` etc. (natural numbers) | values are natural by the formulas |
| 9921 | "the degree of a product is the sum of the degrees" | for non-zero factors (natDegree) | degree of `0` undefined in the usual convention |
| 9936 (+321) | degree → `f = O(k^d)` (tacit at 9936/321) | `thm_grid_main.step_deg`: `∃ C ∈ ℕ, ∀ k ≥ 2, p(k) ≤ C k^d` (the stated sentence itself is the third conjunct of `lem_pk_degree`) | same form as `thm_grid_main` (intro); polynomial bound by the sum of absolute coefficients |
| 9950-9951 | "thm:grid-main holds with `f(k) = p(k)`" | separate claim `sec_main.grid_main_p` | "we use thm:grid-main in this form" |
| 9966 | "`τ(D)` is well defined" | the infimum is attained and is a lower bound | definition as a minimum |
| 9979 | `τ ≤ (dtw+1)ν` | in `ℤ` | `dtw = -1` for the vertexless digraph |
| 9996-9997 | "vertex `y` at maximum distance … children acyclic" | one step: ∃ `y` with a cycle in `D[S ∩ V_y]` and acyclic `D[S ∩ V_z]` for all out-neighbours | the distance is only the means of the choice |
| 10022 | "new vertex `x`" | represented by `u` in `contract` | core definition; minors up to isomorphism |
| 10035-10038 | `(k-1)p(k)`, `n ↦ n p(n+1)` | in `ℤ`; polynomial on all `n ≥ 0` | `ν(D) ∈ ℕ`; `p(1)` multiplied by `0` |
| 10059 | "`H`-model" | subgraph `F` of `D` with `H` a butterfly minor of `F` | definition |
| 10061, 10070, 10083 | "`k` pairwise disjoint `H`-models" | `Fin k`-indexed, pairwise vertex-disjoint | Section 3.1 disjointness; indexed to count `k` members |
| 10061 | "a function `f`" | `f : ℕ → ℕ`; `X ⊆ V(D)`; `HasErdosPosaPropertyWith H f`, `HasErdosPosaProperty H = ∃ f, …` | AKKW16 Def 1.1 |
| 10064 | "we obtain a polynomial bound on `f` (see cor:strong-pattern)" | `sec_main_patterns.ep_polynomial`: for strongly connected `H ≼ G_s`, `s ≥ 2`, `HasErdosPosaProperty H`, `HasErdosPosaPropertyWith H (k ↦ k p(sk))` and `k ↦ k p(sk)` polynomial of degree 20 031 569 on `k ≥ 1` | the pointer to cor:strong-pattern gives `f`; "meets every `H`-model" vs "`D - X` has no `H`-model" bridged by `hits_iff` (10060) |
| 10070 | `w ≥ 0` integer, "set of at most `k(w+1)` vertices" | `w ∈ ℕ`, `X ⊆ V(D)` | statement |
| 10075 | "Here, we use butterfly minors as in \zcref{def:butterfly}, which agrees with~\cite[Definition~3.1]{AKKW16}" | `H`-models of prop:akkw and of `Cited.AKKW16_lem_4_2`, `Cited.AKKW16_lem_4_2_bound` use `IsButterflyMinor` (def:butterfly) | explicit convention; the agreement was checked against AKKW16 Def. 3.1 (p. 4): the same condition on the contracted arc, a fresh vertex with the neighbours of `u` and `v` (read with directions), parallel edges eliminated, a subgraph followed by contractions; AKKW16 does not exclude parallel edges in its input digraphs, which the paper's digraphs do not have |
| 10076-10078 | AKKW16 decompositions; "also a decomposition in both senses" | AKKW16's = JRST's (`IsJRSTDecomp`, JRST's walk-arborescences); `decomp_compat` (1) def:dtw ⇒ JRST, (2) JRST decomposition of width ≤ dtw, (3) def:dtw ⇒ HKMM26b, (4) HKMM26b decomposition of width ≤ dtw; `Cited.AKKW16_lem_4_2*` stated with `IsJRSTDecomp` | the paper says AKKW16 uses JRST's decompositions (AKKW16 p. 6: "We briefly recall ... from [4]"); AKKW16's literal Def 3.5 (unique *path*, partition without "nonempty") allows more decompositions, so restricting to JRST's is the weaker-statement reading |
| 10093-10096 | "we butterfly contract the arc of `C_i` that leaves it" (`j > 2s`); "each block becomes a copy of `G_s`" | the paper's arcs, as the list `blockContractionArcs s k` (for each `i`: `v_{i,2sk}v_{i,1}`, then `v_{i,j}v_{i,j+1}`, `j = 2sk-1 … 2s+1`), contracted one after the other (`ContractsAlong`, contractible in the digraph at hand), result isomorphic to `disjCopies k (cylGrid s)` by the explicit map `blockIsoMap s` | the order is not stated; every order is possible and gives the same digraph up to the names of the vertices (the merged class of the tail `v_{i,j}` of an arc not yet contracted is an interval `v_{i,a..j}`, `2s < a`, whose only out-arc is that arc; the result is the quotient by the contracted arcs); this order is chosen because it keeps the names of the arcs with the core `contract` (keeps the tail); the identified vertex `{v_{i,1}, v_{i,2s+1..2sk}}` is named `v_{i,2s+1}` |
| 10160-10165 (fig:strong-pattern-blocks) | caption (a), (b) | `s = k = 2`: kept arcs listed, degrees, contracted arcs listed, result has vertices `[4] × [2,5]`, `blockIsoMap 2` iso onto two copies of `G_2` preserving path index and direction | caption; "identified with `v_{i,1}`" = the class `{v_{i,1}, v_{i,5..8}}`, named `v_{i,5}` by `contract` |
| 10171 | "polynomial in `k`" | `IsPolynomialOfDegree (k ↦ k p(sk)) 1 d` | `k ≥ 1` in the statement |
| 10185 | haven `β` | function on all finite sets, constrained on `Z ⊆ V(D)`, `|Z| < q` | definition |
| 10193-10195 | "there is an algorithm … either correctly reports … or produces" | output: haven or decomposition of width `≤ 3q-2` (ℤ); the algorithms of §15 use any width test given by a pair (`reportsHaven`, `decomp`) satisfying `IsWidthTestOutcome` (the decomposition returned when no haven is reported) | PROMPT §7: an algorithm enters through what it outputs |
| 10198 | "as Prop 2.12 requires" | with empty components allowed, prop:haven-dtw fails on a one-vertex digraph | meaning of "requires" |
| 10214-10218 | "decides whether …" | an answer function `ans` with the output specification `IsLinkageAnswer` (correct on inputs with a decomposition of width ≤ w); `LongCycleDecision` runs `ans` on the decomposition `decomp D' (b+1)` of the width test | PROMPT §7; JRST (4.8)'s question |
| 10220 | "a problem that includes this one" | σ = (x₁,y₁,…), M = [1,n]; σ-linkage ↔ disjoint paths | JRST p.149 definitions |
| 10234 | `r = max{2,k,⌈ℓ/2⌉}` | `max 2 (max k ((ℓ+1)/2))` | `⌈ℓ/2⌉ = ⌊(ℓ+1)/2⌋` |
| 10247 | "families of `k` paths `P_1,…,P_k`" | ordered (`Fin k → List V`) | indexed in the text; the bound holds either way |
| 10268-10277 | absolute constants `c₀`, `c₁`, `c₂`, `c` | real numbers, `c₁ ≥ max{0,c₀}`, `c ≥ 0` | exponents of `n^{O(1)}` |
| 10242 | "bounded by a polynomial in `k+ℓ`" | ∀ `c ≥ 0` ∃ `Q ∈ ℝ[X]` with `c(kℓ+p(r)) ≤ Q(k+ℓ)` on `k ≥ 1, ℓ ≥ 2` | statement |
| 10275 | "the components … that are not isolated vertices" | arcs of `F` = arcs of the cycles; each cycle a strong component with no arc to the rest; other vertices isolated | both strong and weak readings hold |
| 10276 | "at most `n²` calls in total" | `|E(D)| + 1 ≤ n²` for `n ≥ 1` | initial call + one per arc; used after a yes answer (`n ≥ 2`) |
| 10306 | "too large" | threshold parameter `m`: refine only if `|Ω_y ∪ ⋃Θ_e| ≥ m` | unspecified in the paper (CLMS22: `3k`) |
| 10307 | "the arc `e` entering `y`, or `T = ∅` if `y` is the root" | `T = Θ_{(x,y)}` for an arc `(x,y)`, or `∅` if no arc enters `y` | arborescence |
| 10315, 10376, 10382 | "the required property" | every `S_i` is the vertex set of a strong component of `D - Θ^y` (`HasComponentProperty`) | 10381-10382 prove exactly this |
| 10321 | "arboreal predecomposition" | `IsArborealDecomp` without non-empty bags | paper's description (JRSTadd's root condition omitted, immaterial) |
| 10376, 10382 | "the decompositions built by the width test", "the final decomposition" | triples reachable by refinements from the trivial decomposition at which the test stops | text |
| CLMS22 Thm 2.19 | "Let `D` be a digraph"; strong components (CLMS22 p. 7) | strong components non-empty (as the paper, 10198); `V(D) ≠ ∅` added | under the non-empty reading the source is false for the vertexless digraph; under CLMS22's literal definitions (the empty digraph is strongly connected) it is true there; for `V(D) ≠ ∅` the Lean statement follows from the source under both readings (k ≤ n: havens coincide; k > n: one-bag decomposition of width n-1 ≤ 3k-2); paper's `n ≥ 1` |
| JRST (3.1) | "its tree-width is at least `w-1`" | every JRST decomposition has width `≥ w-1` | tree-width = least width; vertexless digraph has none |
| 9996-9997 (`prop_cycle_packing.step_choose_y`, `.step_farther`) | "a vertex `y` of `Y` at maximum distance from `r`"; "`z` is farther from `r` than `y`" | `arcDist Y r y`: the least number of arcs of a path of the arborescence `Y` from `r` to `y` | the paper defines no distance in digraphs (the distances of `def:geo` are for a vertex length); the usual graph distance is meant, and counting vertices instead of arcs adds 1 to every distance and changes no comparison; every vertex of an arborescence is reachable from its root, so the junk value of `sInf ∅` does not occur |
| CLMS22 Def. 2.2, 2.3 (cited `CLMS22_thm_2_19`) | "Let D be a digraph, Z ⊆ V(D), and S ⊆ V(D) \ Z"; "𝒲 is a partition of V(D) into non-empty sets" | a guarded set is disjoint from its guard; bags of distinct nodes are disjoint (indexed family) | (1) is settled by Definition 2.2 as written (CLMS22's worked example after Def. 2.3 uses a looser notion, an inconsistency of the source); for (2), the indexed reading of 𝒲 = {W_r : r ∈ V(R)} is the conventional one (Johnson2001 uses the family notation) and is what the source's proof provides; the strict form is also what the source's proof of Theorem 2.19 gives (it returns the nice decomposition of Theorem 2.17, whose unions below arcs are strong components of D − X_e), so the cited statement is not stronger than the source |

## Section 13 first part, lines 8062-8818


| location | paper's wording | meaning formalized | why the text settles it |
|---|---|---|---|
| 8073-8078 | "`w₃` and `ℓ₃` are polynomials in `k` of degrees 20 and 58" | ∃ P ∈ ℤ[X] with natDegree 20 (58) and P(k) = w₃(k) (ℓ₃(k)) for all integers k ≥ 2 | w₃, ℓ₃ are defined by eq:s3-thresholds "for every integer k ≥ 2"; W, C have integer coefficients; a polynomial is determined by its values at infinitely many points |
| 8073-8077, 8640, 9304-9307, 9463-9475 | w_K, q_K, N, T, L, M, Q, ℓ_A, ℓ_B, W, C, w₃, ℓ₃ | ℕ-valued definitions; every ℕ subtraction is exact on the paper's range (K ≥ 2 resp. p ≥ 2, w ≥ 1) | the paper defines them only for these ranges ("Let K ≥ 2"); checked: K²-1 ≥ 3, 4K-7 ≥ 1, w_K-1 ≥ 9, N-1 ≥ 35, 2Q(...) ≥ 1, 4p-3 ≥ 5 |
| 8078 | "are positive integers" | `0 < w₃ k`, `0 < ℓ₃ k` (ℕ) | values are ℕ by construction; content is positivity |
| 8079 | "width at least w₃(k) and length at least ℓ₃(k)" | a cycle of width w ≥ w₃(k) and length ℓ ≥ ℓ₃(k) (`IsWLCycle D p w ℓ`) | def:wl-cycle (length = number of clusters); literal |
| 8079 | "the union of this cycle" | clusters S_0..S_{ℓ-1} and paths of 𝓟_0..𝓟_{ℓ-1} (`stage3CycleUnion`) | "We write D(𝓢,𝓟) for its union" (line 3564) |
| 8098-8099 | "Q meets X before X'" (defined when X∩Q, X'∩Q are disjoint paths) | precondition is part of `MeetsBefore` | the definition is only made in that situation |
| 8102 | "meets X_1,…,X_r in this order" | for all 1 ≤ c < c' ≤ r, MeetsBefore; vacuous for r ≤ 1 | literal |
| 8106, 8620, 8740 | "the last vertex u of X_c ∩ Q", "first vertex v" | last/first along Q among the vertices of X_c on Q (`IsLastAlong`, `IsFirstAlong`) | X_c ∩ Q is a path whose vertex order is that of Q (obs:subpath(i), cited at 8100) |
| 8106 | "the segment of Q from u to v" | `subpath Q u v` (Q[u,v]); tacit u precedes v added to the conclusion | Section 3.1 notation; c < d and meets-before give the order |
| 8106 | "meets X_c only at u" | V(Q[u,v]) ∩ V(X_c) = {u} | "meet" = share a vertex (Section 3.1) |
| 8110-8116 | "U_x ∩ Z is a path, and in particular it has a vertex" | subgraph intersection (vertices and arcs) equals `listGraph Y` for a non-empty nodup Y (`IsPathDigraph`) | Section 3.1: F₁ ∩ F₂ has the common vertices and arcs; a path has a vertex |
| 8110 | "pairwise disjoint paths U_1..U_h in F, h ≥ 1" for a clean column | the setting is part of `IsCleanColumn` (Us a linkage of F, non-empty) | the definition is made in this setting; lem:s3-assembly applies it to the paths of a linkage |
| 8112-8117 | "acyclic grid" | W1-W3 with rows/columns pairwise disjoint paths; no acyclicity condition in the definition | the definition lists exactly these conditions; that the union is acyclic is the separate claim of line 8123 (`def_s3_grid.union_acyclic`, proved) |
| 8123 (`def_s3_grid.union_acyclic`) | "In [ReedRST96], the union of the grid is also required to be acyclic, which follows from conditions (W1)-(W3)" | every acyclic grid of def:s3-grid has an acyclic union: the hypothesis is the whole definition, `IsAcyclicGrid F K U Z` (`K ≥ 1`, rows and columns pairwise disjoint paths of `F`, (W1)-(W3)); the conclusion is `IsAcyclic (gridUnion K U Z)`, the union of the rows and the columns (l.8118); the attribution to [ReedRST96] is not formalized (checked against its preprint, Section 4: a grid is a web, and web condition (iii) says that the union has no directed circuits) | "the grid" is the acyclic grid just defined (l.8112-8117), and "the union of the grid" is its union as defined at l.8118; conditions (W1)-(W3) are stated in the setting of the definition, with pairwise disjoint rows and columns, so this setting is part of the hypothesis. It is needed: the rows (r11, a, r12) and (r21, r22, a), which share the vertex a, and the columns (r11, r21) and (r12, r22) satisfy (W1)-(W3), and their union has the cycle a, r12, r22 (`tools/s3_grid_union_acyclic.py`, control C3). |
| 8114 | W1 stated twice ("every column is a clean column for the rows, that is, …") | the "that is" form | the two forms agree given the base conditions |
| 8119 | "rooted in a path … with clusters S_0..S_ℓ" | union ⊆ D(𝓢,𝓟) and every row is an A(S_0)-B(S_ℓ)-path; clusters may be numbered a..b | literal; renumbering allowed after def:wl-path (line 3510) |
| 8178 | "ordered vertex sets A = {a_1 < ⋯ < a_N}" | lists without repetition; positions `List.idxOf` (from 0) | only comparisons of positions are used (identity pair, forward shift, increasing) |
| 8179 | "partial matching … set of pairs (a_c, b_d) with distinct first entries and distinct second entries" | Finset of vertex pairs, entries in the lists, injective in both entries; rank = card | literal |
| 8181 | "increasing if c < c' implies d < d'" | strict | literal |
| 8182 | "realized in F … pairwise disjoint paths in F, one from a_c to b_d for each pair" | a path function on the pairs, vertex-disjoint for distinct pairs | disjoint = vertex-disjoint (Section 3.1) |
| 8185-8186 | "every increasing partial matching of rank at most p" / "identity pairs and at most one forward shift" | the empty matching included; only identity pairs and forward shifts allowed, at most one forward shift | literal |
| 8178, 8185-8186 | setting "disjoint ordered vertex sets of a digraph F" | part of `HasIncrLinkageThrough`/`HasOneShiftRouting` (`IsOrderedPair`), with N = N' for one-shift routing | the notions are defined only in this setting |
| 8188, 8645 | "for some choice of their orders" | existential over orders of A(S), B(S) (`ClusterHasOneShiftRouting`, `ClusterHasIncrLinkage`) | literal |
| 8192 | "the full identity matching" | {(a_c, b_c) : c ∈ [N]} = `(a.zip b).toFinset` | N = N' in one-shift routing |
| 8217 | "Reversing the orders of both A and B" | reversing both lists | literal |
| 8222 | increasing/decreasing subsequence of length r | strictly increasing indices c : Fin r → Fin n with x ∘ c strictly monotone | literal |
| 8225 | "more than (r-1)(r'-1) distinct real numbers" | injective x : Fin n → ℝ with (r-1)(r'-1) < n | literal |
| ES35 p. 468 (cited) | "minimum number of points out of which it is impossible to select" | read as "possible" | misprint of the source: the definition of f(n,n) on p. 467 and the exactness sentence (Cited docstring) |
| ES35 p. 467 (cited) | "If two ordinates are equal, the case may equally be regarded as increasing or decreasing"; "first quarter of the plane" | Monotone/Antitone; upper bound for positive ordinates, exactness for non-negative ordinates | never stronger than the source under either reading of the quadrant |
| 8236 | "clusters S_1,…,S_m, where m ≥ 1, and with linkages 𝓟_1,…,𝓟_{m-1}" | `IsWLPath D p w 1 m` | shifted numbering allowed (line 3510) |
| 8238-8239 | "we concatenate these linkages with the joining linkages and obtain … 𝓡" | `references p L 1 m`: each path of 𝓛_1 continued alternately by the path of 𝓟_g starting at its end and the path of 𝓛_{g+1} starting at the end of that one | this is the alternating concatenation of lem:s3-parts(iii)/obs:concat (consecutive pieces share their end vertices) |
| 8240 | "the segment of a reference R in S_i is R_i = R ∩ S_i ∈ 𝓛_i" | `refSegment R (p.S i)` = vertices of R in S_i in R-order; claim: it is in 𝓛_i and its digraph is R ∩ S_i | R ∩ S_i is a subpath of R (lem:s3-parts(iii)), so it is the list of R's vertices in S_i |
| 8241 | "starts on R … internally disjoint from all references" | st(J) ∈ V(R); no inner vertex of J on any reference | Section 3.1 "internally disjoint" |
| 8241 | "a distinct reference R'" | R ≠ R' is part of `IsHop`; Γ_i is loopless | literal |
| 8243 | temporal walk "(X_i,…,X_{j+1})", step g in S_g | `X i, …, X (j+1)`; wait X_{g+1} = X_g or arc (X_g, X_{g+1}) of Γ_g, g ∈ [i,j] | literal |
| 8244 | "visits a reference R if X_g = R for some g" | g ∈ [i, j+1] | the walk's terms |
| 8246-8247 | "follows X_g from its first vertex in S_g to st(J_g)", "then follows X_{g+1} to its last vertex in S_g" | prefix of the segment (X_g)_g up to st(J_g), suffix of (X_{g+1})_g from en(J_g) | J_g ⊆ S_g, so its ends lie on the segments |
| 8248 | "the path of 𝓟_g on X_{g+1}" | the path of 𝓟_g all of whose vertices lie on X_{g+1} (`refPathOn`) | each reference uses exactly one path of each 𝓟_g (lem:s3-parts(iii)) |
| 8245-8249 | "a lift" | depends on the hops chosen (`IsLift`: some valid choice) | "we choose, for each move …, a hop" |
| 8342 | "in the part from S_i to S_j" | path of `p.part i j` | def:part |
| 8343 | "the union of the references and of T" | `(linkGraph 𝓡).union (listGraph T)` | Section 3.1 union of a family of paths |
| 8368 | κ(v) | `kappa`: least g with v ∈ S_g (value 2g), else least g with v inner vertex of a 𝓟_g path (2g+1), else 0 | well-defined by disjointness (claim acyclic_step_2) |
| 8390 | "j - i + 1 ≥ w - 1" | in ℤ | avoids ℕ truncation (w ≥ 1 anyway) |
| 8396 | 𝓠_{i-1} = {R}, 𝓠_g | `walkReach p 𝓡 i R n = 𝓠_{i+n-1}` | index shift only |
| 8412-8414 | p = r(r+1)/2; "disjoint paths"; "meets all"; "for at least r indices" | exact ℕ division; vertex-disjoint; common vertex; I ⊆ [p], r ≤ |I| | r(r+1) is even; Section 3.1 conventions |
| RRST96 (cited) | digraphs "may have loops or multiple edges"; "directed circuit" | `RRSTDigraph` with edge type, tail/head; circuit = closed directed path of length ≥ 1 (loops included) | source p. 1-2; standard meaning |
| 8417-8419 | "a digraph of ours is acyclic exactly when it has no directed circuit in their sense"; "Hence prop:rrst-column applies"; "their paths have at least one vertex" | `rrst_acyclic`, `rrst_paths` (path correspondence for D.toRRST), `rrst_meets` | the remark's content made explicit |
| 8423-8425 | "path of well-linked sets of width P with clusters S_1..S_m, m ≥ b", "a set of reference paths of it as in def:s3-temporal" | `IsWLPath D p P 1 m`, 𝓡 = references p L 1 m for a choice L (`IsRefChoice`) | literal |
| 8425 | "distinct references Y_1..Y_h ∈ 𝓡 and a path Z in D(𝓢,𝓟)" | Y injective on [h], Z path of p.part 1 m | literal |
| 8429 | "We fix an order R^1,…,R^P" | a bijection from [P] onto 𝓡 | literal |
| 8450-8455 | obs:s3-blocks setting; width not named | arbitrary width w; path in some D | "Let (𝓢,𝓟) be a path of well-linked sets with clusters S_0..S_ℓ" |
| 8453 | "whose paths meet D^ν only in their starts and D^{ν+1} only in their ends" | every vertex of the path in D^ν is its first vertex (resp. last) | the proof writes V(Q) ∩ V(D^ν) = {st(Q)} (line 8537) |
| 8456 | "the clusters D^1,…,D^τ with the interfaces A'_ν, B'_ν and the linkages 𝓒^1,…,𝓒^{τ-1}" | `blockData`, clusters numbered 1..τ, path in D | literal |
| 8547 | "its paths meet the blocks only in their end vertices" | in def:wl-path form: internally disjoint from D^ν, D^{ν+1}, disjoint from the other blocks | the paragraph proves both (disjointness from other blocks explicitly) |
| 8600-8601 | "ℓ + 1 ≥ m(b+1) - 1"; "m clusters S'_1..S'_m" | ℕ, exact since m ≥ 1; new path with clusters 1..m in D | literal |
| 8605 | β_ν = α_ν + b - 1 | `cleanBeta`, exact since b = (h-1)⁴ ≥ 1 | h ≥ 4 |
| 8613 | "order its interfaces so that a_x = st(Y_x) and b_x = en(Y_x)" | `pathStartsList Y h`, `pathEndsList Y h` | literal |
| 8641-8643 | clusters "R_0, C_1, R_1, …, C_q, R_q" | S_0..S_{2q}, R_i = S_{2i}, C_i = S_{2i-1} | "in this order" |
| 8645 | "contains an A(C_i)-B(C_i)-linkage of order w_K and a clean column for its paths" | a linkage of C_i and a path of C_i that is a clean column for the linkage's paths | literal |
| 8645 | "every buffer R_i" | all i ∈ [0,q] | literal (R_0, R_q included) |
| 8649 | "w_K and q_K are polynomials in K of degrees 4 and 2" | as for thm_stage3.degrees, on K ≥ 2 | the lemma's range |
| 8656-8657 | "incoming linkage", "outgoing linkage" of C_i | 𝓟_{2i-2} and 𝓟_{2i-1} | the linkages joining R_{i-1} to C_i and C_i to R_i |
| 8730 | "e⁻ and e⁺ induce the same order" | for tracks ρ, ρ' of F_i: pos of e⁻(ρ) < pos of e⁻(ρ') in B(R_{i-1}) iff pos of e⁺(ρ) < pos of e⁺(ρ') in A(R_i) | literal |
| 8736 | "T_i meets K of them in increasing or decreasing order with respect to <_i" | marks μ_1 <_i ⋯ <_i μ_K with T meeting μ_1..μ_K (increasing) or μ_K..μ_1 (decreasing) in this order | literal; if both hold either may be chosen |
| 8747 | "denote their indices by i(y,x), in the order of the path, first by y ∈ [K] and then by x ∈ [K-1]" | strictly increasing in the lexicographic order of (y, x) | literal |
| 8751 | "internal buffer R_i" | 1 ≤ i ≤ q-1 | R_0 and R_q are called "outer buffers" (line 8757) |
| 8803 | "the part from C_{i(y,1)} to C_{i(y,K-1)}" | p.part (2 i(y,1) - 1) (2 i(y,K-1) - 1) | C_i = S_{2i-1} |
| 8806 | "intersection of Z_y with U_1 is its first vertex" | subgraph intersection = trivial path [st(Z_y)] | subgraph intersection, a vertex as a trivial path |
| 8169-8173 (fig:s3-web) | drawn configuration | vertices 0..8 for the dots; crossings without dots are not vertices | caption: "these crossings are not common vertices" |
| 8295-8304 (fig:s3-hops) | "S_i has no other hops"; "four hops"; "the corresponding hops do not combine with R² into a path" | existence of an instance: exactly 3 references, Γ_i has exactly the 4 drawn arcs, one hop per arc, strongly connected, v precedes u on R², and no path from st(J) to en(J') in J ∪ R² ∪ J' | the claim of line 8253 is existential ("need not lift together"); the drawing is a partial picture of a cluster |
| 8327-8330 (fig:s3-temporal) | the walk (R, R', R', R'') through S_1, S_2, S_3 | every such walk (move, wait, move) on a path with 3 clusters, every lift | the caption's claims hold for every instance of this shape |
| 8713-8722 (fig:s3-marks) | sample data | data read from the drawing commands (lines 8683-8709; the LaTeX comment is not used): e⁻ (3,4,1,6,7,2,5,8), e⁺ (5,1,2,8,3,4,7,6), tracks in T_i order, kept {1,3,4,6,7}, marks {3,6,7} | track t at height 0.45(8-t), interface position k at height 0.45(8-k); T_i descends through the tracks 1..8 |
| 8783-8787 (fig:s3-column) | "J_{y,1} in C_i passes from U_1 to U_2"; "follows the segment U^y_2 of U_2 through the clusters in between" | in the setting of the proof at K = 3: Z_y = J_{y,1}·U^y_2·J_{y,2}; J_{y,1} a path of C_{i(y,1)} from a vertex of U_1 to a vertex of U_2 (J_{y,2}: C_{i(y,2)}, U_2 to U_3); U^y_2 = U_2[en J_{y,1}, st J_{y,2}], en before st on U_2, a path of D_{2i(y,1)-1, 2i(y,2)-1} | "passes from" = starts on / ends on; "through the clusters in between" = inside the part between the two active clusters |


## Sections 7-8 (sec:anchor, sec:prep)

| location | paper's wording | meaning formalized | why the text settles it |
|---|---|---|---|
| 5325 | "let `A` be a fixed linked set of `D`" | every Section 7 statement assumes `A ⊆ V(D)` and `IsLinkedSet D A` | standing assumption; `def:linked` has `X ⊆ V(D)` |
| 5330-5331 | heads/tails "one ... to each start", "the path ... that ends at `v`" | a function `head : V → List V` on `st(𝓡)`, paths of `D`, pairwise vertex-disjoint; trivial paths allowed | the wording gives one head per start; (H2) uses trivial paths |
| 5329 | "a linkage `𝓡` is anchored" | `IsAnchored` includes `IsLinkage D R` | the notion is defined for linkages |
| 5335 | "whose paths can serve as the heads and the tails" | plain equivalence (anchored iff `D` has an `A`-`st(𝓡)`- and an `en(𝓡)`-`A`-linkage of order `|𝓡|`) and, in addition, the paths of every such linkage can be taken as the heads (tails) | the text admits the restrictive reading (anchored iff there are such linkages whose paths can serve) and the plain equivalence; the formalized statement implies both, and all are true (the `|𝓡|` distinct ends of such a linkage are exactly `st(𝓡)`); labelled "Reading" in the docstring |
| 5344 | "the starts of `𝓡` lie on pairwise distinct paths of `𝓠₁`" | every start lies on a path of `Q₁` and no path of `Q₁` contains two distinct starts | standard meaning; `Q₁ = Q₂` allowed (used in 5742, 5854) |
| 5344-5345 | `Q[st(Q),v]`, `Q[v,en(Q)]` | `densPrefixTo Q v = Q.take (idx v + 1)`, `densSuffixFrom Q v = Q.drop (idx v)` | Section 3.1 subpath notation |
| 5353-5355 | clusters `S₁,…,S_m`, "at least `W` paths of `𝓨` meet `A(S₁)`" | `IsWLPath D p (4w) 1 m`; `4w ≤ #{Q ∈ Y : Q ∩ A(S₁) ≠ ∅}` | index shift (3510); meet = common vertex |
| 5358 | "every consistent restriction of `S₂,…,S_{m-1}` with `𝓟₂,…,𝓟_{m-2}` to width `w` is a good path of ... length `m-3`" | `IsConsistentRestriction p q (4w) w 2 (m-1) → IsGoodWLPath D q w 2 (m-1)`; "In particular": `HasGoodWLPath D w (m-3)` | rem:restrict applied to the subpath; length `(m-1)-2` |
| 5365 | "`U ⊆ B(S_{m-1})`, `V ⊆ A(S₂)` with `|U| = |V| = s ≤ w`" | all such subsets of the full interfaces; Lean's `X` for the paper's `V` | wording |
| 5369 | "unreachable from `U` in `D-Z`" | no path of `D - Z` from a vertex of `U`; vertices of `Z` are unreachable | reachability (3286) in `D - Z` |
| 5382 | "`A₁` ... has size at least `W-3z > z`" | `4w ≤ |A₁| + 3|Z|` and `|Z| < |A₁|` (no ℕ subtraction) | junk-value avoidance |
| 5409-5410 | "`δ > 0` such that `1/δ` is an integer", values at `(4w, ℓ+4, δ)` | `IsDensDelta δ`, `densNStar (4w) (ℓ+4) δ`, `densGamma (4w) (ℓ+4) δ` (reals) | Density's formalization of eq:dense-params |
| 5412 | "at least `γc` paths of `𝓠*` each meet at least `δc` paths of `𝓡`" | `γ c ≤ #{Q ∈ Qs : δ c ≤ meetCount Q R}` (reals) | wording |
| 5411 | "`𝓠*`-minimal" | `IsLinkMinimal Qs R` (def:minimal: `D(𝓠*)`-minimal) | def:minimal |
| 5420 | "path ... in `D(𝓡 ∪ 𝓗)` with clusters `S₁,…,S_{ℓ+3}`" | `IsWLPath (linkGraph (R ∪ H)) p (4w) 1 (ℓ+3)` | `D(𝓕)` = union of the paths (3306) |
| 5447-5451 | nodes `1,…,n` | `Fin n`; carriers subgraphs of `D` | index shift; "subgraphs of `D`" |
| 5453 | "each `D_i` may be a path ... or a cycle" | disjointness of the carriers still required; each carrier independently path-type or cycle-type | the example illustrates def:node-system, which requires disjointness |
| 5456 | "meet `𝕏` only at their ends" | every vertex of the path in `𝕏` is its first or last vertex | wording |
| 5466 | "each index occurs in at most three pairs of `𝒥`" | `#{(i,j) ∈ J : h = i ∨ h = j} ≤ 3` for every `h` | 5838 ("hence `2|𝒥| ≤ 3n`") |
| 5472-5473 | "in our proof, the carriers are either all paths, with every arrival preceding every departure, or all cycles ..." | the theorem with the extra disjunction (`sec_prep.carriers_remark`); the sentence on later sections is not formalized | it is a statement about other sections |
| tab:prep-params | `γ₀ := γ(4w,δ₀)`, `γ₁ := γ(4w,δ₁)` | `⌊densGamma (4w) (ℓ+4) δ⌋₊` (ℕ); that the real value is this integer is `lem_prep_size.step_1` | lem:prep-size states that these are positive integers |
| tab:prep-params | `δ₀, ρ₀, δ₁` | real numbers `1/(2n)`, `1/(4N_I)`, `1/(2r)` | rationals of the paper; Density uses real `δ` |
| tab:prep-params | the other rows | natural numbers by the table's formulas | products/maxima of naturals |
| 5528-5540 | "all rows ... are defined" | `IsDensDelta δ₀`, `IsDensDelta δ₁`, `1/δ₀ = 2n`, `1/δ₁ = 2r` | γ is defined only when `1/δ` is an integer (4830) |
| 5540 | "`N_p` is bounded by a polynomial in `n,g,w,ℓ`" | `∃ p : MvPolynomial (Fin 4) ℕ, ∀ n ≥ 2, g,w,ℓ ≥ 1, N_p ≤ p(n,g,w,ℓ)` | no degree stated; every reasonable reading is implied by this one |
| 5554-5556 | "the first `N` vertices of `A` along `P`", groups, segments, blocks | `aAlong P A = P.filter (∈ A)`; group `i` = positions `iΣ..(i+1)Σ-1`; `W_i = P[x,y]`; blocks `X_{i,j}` positions `iΣ+2Fj .. iΣ+2F(j+1)-1`; segments 0-based | wording |
| 5570 | back-linkage "with the same sets of starts and ends" | `st(𝓛_i) = A ∩ V(X_{i,K₁+1})`, `en(𝓛_i) = A ∩ V(X_{i,0})`, order `2F`, `𝓠*_i`-minimal; the containment in `D(𝓡 ∪ 𝓠*_i)` is not recorded | obs:full-linkage; no later step uses the containment |
| 5574-5576, 5590 | "meets at least / fewer than `F/r` paths" | `F ≤ r·k` / `r·k < F` | `r > 0` |
| 5579 | `Θ` on `[n_g]` | `SimpleGraph.fromRel` on `Fin n_g` | wording ("distinct `i,i'` adjacent if ...") |
| 5580 | "Every subgraph of `Θ`" | every Mathlib `Subgraph` (not necessarily induced) | wording |
| 5581 | "independent set of size at least `n_g/(2K₁-1)`" | pairwise non-adjacent finset `S` with `n_g/(2K₁-1) ≤ |S|` (real division) | wording |
| 5582 | renumbering by `[r]` | explicit injection `σ` (`PrepData.chosen`), with `σ t ∉ Bad_{σ s}` for `s ≠ t` | "none of which is bad for another" |
| 5586-5587 | `W_i^-`, `W_i^+`, "partition `V(W_i)` in this order" | `W = W⁻ ++ X ++ W⁺` as lists (W has no repeated vertex) | wording |
| 5594 | "we fix a set `Ear_i` of `F` of them" | `PrepData.ears t`, a set of `F` trims of remaining paths; any choice admitted | wording |
| 5595 | "The ears ... are pairwise disjoint" | `IsLinkage D (Ear t)` (paths of `D`, pairwise disjoint) | ears are subpaths of paths of `D` |
| 5604 | "at least `ρ₀F²` pairs of ears in `Ear_i × Ear_j` meet" | `F² ≤ 4N_I · #meetPairs(Ear_i, Ear_j)` (ordered pairs, common vertex) | `ρ₀ = 1/(4N_I)` |
| 5613 | `q`-connected "remains connected after the deletion of any set of fewer than `q` vertices" | `q < |V(H)|` and `H - X` connected (Mathlib: non-empty, walks) for `X ⊆ V(H)`, `|X| < q` | Diestel's definition; deleting `X` = deleting `X ∩ V(H)` |
| 5617-5618 | "Every graph of average degree at least `4q`" | finite simple graph with `≥ 1` vertex and `4q|V| ≤ 2|E|` | average degree defined only for non-empty graphs |
| 5624 | "an independent set of size `2N_I`" | exactly `2N_I` pairwise non-adjacent vertices | wording (a subset of a larger one) |
| 5629 | "average degree less than `4q₀` ... a vertex of degree at most `4q₀-1`" | `2|E(H)| < 4q₀|V(H)|` and a vertex with `≤ 4q₀ - 1` neighbours in `H` (`neighborSet` `ncard`) | wording |
| 5648 | "an `n`-element set `U = {u_1,…,u_n}`" | injective `u : Fin n → Fin r` into `V(Ξ')` | enumeration |
| 5650 | `z_h = en(W_{u_h}^-)` | `EndsAt (wminus (u h)) (root h)` | wording |
| 5656 | `D_U = D-(𝕎(U)∖(S∪T))` | `D.deleteVerts (WW U \ (S ∪ T))` | wording |
| 5664 | "a path `i = x₀,…,x_p = j`" in the remaining graph | list without repetitions, consecutive entries adjacent in `Ξ'`, inner entries relays (in `V(Ξ')`, outside `U`) with segments disjoint from `Y` | wording |
| 5663 | "we delete at most `n-2+|Y| < q₀` vertices" | `lem_prep_open_system.step_4_param`: `n - 2 + y < q₀` in `ℕ` for `n ≥ 2`, `g ≥ 1`, `y < g` | `n ≥ 2` makes `n - 2` exact; `|Y| < g` (line 5661) |
| 5701 | "the union `C_b` of `P[en(e_b),st(e_b)]` and `e_b` is a cycle of `D` that contains `X_b`" | `earCycleGraph P e_b` (Digraph union) equals `cycleGraph C` for a cycle `C` of `D`; `listGraph X_b` is a subgraph of it | cycle = subgraph (3227) |
| 5705-5710 | random choice of ears, "probability", "expected number" | uniform distribution on the finite set `PrepData.earChoices` (proportions and averages) | finite uniform choices |
| 5707 | "pairs of indices whose chosen ears meet" | unordered pairs `b < c` in `S` | "pairs of indices" |
| 5739 | `s_b^-` "its predecessor on `P`", `X'_b = C_b[s_b, s_b^-]` | `cutCycle P e = e ++ (P[en e, st e] without first and last vertex)`; predecessor `y` characterized by `[y, s_b] <:+: P` | traversal of `C_b` from `s_b` |
| 5743 | "we may take the paths `P[st(W_b),s_b]` as its heads and the paths `P[s_b^-,en(W_b)]` as its tails" | `lem_prep_closed.step_4` also asserts a head family with head `densPrefixTo W_b s_b` at `s_b` and a tail family with tail `densSuffixFrom W_b s_b^-` at `s_b^-` | `W_b` is a subpath of `P` that contains `s_b` and `s_b^-` (line 5742), so these subpaths of `P` are subpaths of `W_b` |
| 5823 | "`X'_d` meets at least `δ₀m` paths of `𝓡_{bc}`" | `m ≤ 2n · meetCount X'_d R_bc` | `δ₀ = 1/(2n)` |
| 5831 | "choose `π(i) ∈ I'` independently and uniformly at random" | `Measure.pi` of `uniformOn univ` on `Fin n → I'` | literal |
| 5832-5835 | collisions (`i < j`), heavy events (`(i,j) ∈ 𝒥`, `k ∉ {i,j}`) | labels `(i,j,none)` with `i < j` and `(i,j,some k)`; sets `prepEventSet` | wording; `Fin n` keeps the order |
| 5836 | "conditioned on the values of `π(i)` and `π(j)`, a heavy event has probability at most `γ₀m/|I'|`" | `cond μ {π(i)=b ∧ π(j)=c}` of the heavy event `≤ γ₀m/|I'|` for all `b, c ∈ I'` | Mathlib `ProbabilityTheory.cond` |
| 5836 | "the same bound holds for collisions" | `μ(π(i)=π(j)) ≤ 1/(128n)` (unconditional) | conditioned on both values a collision has probability 0 or 1, so the bound is meant for its probability |
| 5837-5839 | "variable", "occurs in", "determined by", "shares a variable" | variable = node `i` (value `π(i)`); `prepEventVars`; determined-by = membership depends only on those coordinates | wording |
| 5840 | "mutually independent of the family of all other events with which it shares no variable" | `ProbabilityTheory.Indep (generateFrom {E}) (generateFrom {E' ≠ E with disjoint variables}) μ` | AS08's mutual independence (independent of every Boolean combination), as in the prelim formalization of `prop_lll` |
| 5841 | `e` | `Real.exp 1` | Euler's number |
| 5848 | "at most `(n-2)δ₀m < m/2` paths are deleted, so more than `m/2 ≥ g` remain" | reals: `|Del| ≤ (n-2)δ₀m`, `m/2 < |R ∖ Del|`, `g ≤ |R ∖ Del|`; the inequalities as a parameter fact | wording |
| 5849 | trims from `V_i` to `V_j` | `linkTrim Ret V_i V_j` (Prelim) with `V_i = V(C_{π(i)})` | def:trim |
| 5810-5817 | figure caption | only the mathematical assertions (subpaths, starts/ends in `A`, overlap, `2F` vertices of `A` on `X_b`); colours/layout ignored | schematic figure |



## Sections 3.3-3.7

| location | paper's wording | meaning formalized | why the text settles it |
|---|---|---|---|
| 3510-3512 (all results on WL paths) | "number the clusters ... as S_a, ..., S_b ... All definitions and results ... apply ... after shifting the indices" | every result on paths of WL sets is stated for clusters S_a..S_b; `sec_prelim_wl.index_shift` states the shift | the text says so explicitly |
| 3474 obs:linked | "Let F ⊆ F' be digraphs and let X, Y ⊆ V(F)" | F ⊆ F' as `IsSubgraph`; F' omitted in (i),(iii) | F' occurs only in (ii) |
| 3518 obs:wl-basic(i) | "For pairwise disjoint clusters with interfaces as in def:wl-path" | `IsWLClusters` (first two items of def:wl-path), R a path of D | the item explicitly drops the linkages |
| 3523 obs:wl-basic(iii) | "whose union lies in F" | `(p.part a b).IsSubgraph F` | union = D(S,P) (line 3506) |
| 3530-3535 rem:restrict | consistent restriction | `IsConsistentRestriction p q w w' a b`; for a = b only outer interfaces | the remark defines the notion by these choices |
| 3544 lem:reverse | "reverse the order of its clusters, and exchange the two interfaces" | S'_h = (S_{a+b-h})^rev, A' = B, B' = A, P'_h = (P_{a+b-1-h})^rev | the only indexing compatible with "reverse the order"; then P'_h runs from B(S'_h) to A(S'_{h+1}) |
| 3569 rem:cycle | "indices ... read modulo l" | `(i+1) % ℓ`; "other clusters" = h < l, h ≠ i, (i+1)%l | stated |
| 3576-3578 | "the conditions of our def:wl-path are required for all l clusters and all l linkages, with indices read modulo l" | `IsWLCycleMod` | as the paper describes the source (source check: HKMM26b Def 3.15 typos read as intended) |
| HKMM26b Def 3.15 (p. 17) | "internally disjoint from S_i and S_{i+1} and ... disjoint from every S ∈ 𝒮 ∖ {S_i, S_{i+1}}" (mod ℓ written only in A(S_{(i+1 mod ℓ)})) | all indices i+1 read modulo ℓ in `IsWLCycleMod` | the paper: "with indices read modulo ℓ" (line 3577); S_ℓ is not a cluster, so for i = ℓ-1 this is the only meaning |
| 3592 def:part | "D_{0,l} = D(S,P)" | definitional: D(S,P) is `p.part a b` | line 3506 defines D(S,P) as the union of clusters and joining paths |
| 3681-3686 lem:s3-parts(iii) | "non-empty consecutive intervals in [0,l]" | `a ≤ α 1`, `β m ≤ b`, `α μ ≤ β μ`, `α (μ+1) = β μ + 1` | these imply all intervals lie in [a,b] |
| 3682 | "linkages L_mu of order s in D_{alpha_mu,beta_mu}" | `IsLinkage (p.part (α μ) (β μ)) (L μ)`, card s | "in" a digraph = linkage of that digraph |
| 3687 | "the alternating concatenation ..., in the sense of obs:concat" | the finite set R whose elements are exactly the walks L_1·M_1⋯L_m of matching pieces (`altConcatSet`); existence of R asserted | under obs:concat's hypotheses each path of L_1 starts exactly one matching sequence, so this set is obs:concat's concatenation |
| 3688-3692 | "For a path Q ... with pieces L_mu, M_mu ... Q ∩ D = Q_{mu,nu} as subgraphs" | quantified over all matching piece sequences (`IsAltPieces`); Q = `concatRange piece 1 (2m-1)`; equality of `Digraph.inter` with `listGraph` | "as subgraphs" = vertices and arcs (proof line 3717) |
| 3695 | "occur on Q in this order" | `Precedes Q u v` | the two parts are disjoint, so u ≠ v |
| 3734 footnote | "has the vertex set A ∪ B and all arcs from A to B"; "single arc" | V(S_h) = A ∪ B, E(S_h) = A × B; paths of length 2 | "all arcs" in a cluster defined by its vertex set and arcs |
| 3735 | "reaches only one vertex of A(S_{i+1}) in D_{i,i+1}" | exactly one: x reaches some vertex of A(S_{i+1}) (the end of its path of 𝓟_i), and two reachable vertices of A(S_{i+1}) are equal | "only one" asserts that there is one (the end of the path of 𝓟_i starting at x, which lies in D_{i,i+1}) and no other |
| 3756 def:Hwl | "All statements below hold for every choice of these bijections" | statements quantify over σ : ℕ → Perm (Fin w) | stated |
| 3753-3755 def:Hwl | "pairwise disjoint sets I_j and O_j ... each of size w" | fixed vertex sets `HwlI w j`, `HwlO w j` (triples (j,false,i), (j,true,i)); χ_j via σ_j | every choice of the sets and bijections gives a digraph isomorphic to `Hwl w ℓ σ` for some σ; expansions and k_H are invariant under isomorphism (docstrings of `HwlI`, `lem_read_path`) |
| 3775 lem:read-path | "contains a path of well-linked sets ... that is good in D" | ∃ p, IsWLPath U p w 0 l ∧ IsGoodWLPath D p w 0 l, U = union of the expansion | proof line 3800: "a path ... in U that is good in U, and hence a good path in D" |
| 3787 | "A(S_0) has one vertex in each subgraph Z_v with v in I_0" | `HasOneIn`: A_0 ⊆ ⋃ Z_v and card (A_0 ∩ Z_v) = 1 | needed for card A(S_0) = w and the pairing argument |
| 3815 def:dtw | "minimum width" | `def_dtw.wd`: attained for D ≠ ∅ | the definition presupposes the minimum |
| 3883-3884 fig:normal | "every walk that leaves V_z and returns to it meets Θ_e" | walk of D starting and ending in Ω with a vertex outside Ω has a vertex in Θ | "In other words" of the normality condition |
| 3898 prop:linked-path | ⌊N/2⌋, threshold | `N / 2` in ℕ, threshold in ℤ | ⌊N/2⌋ is the floor of a natural number, which is ℕ division; the threshold compares with dtw, an integer that is −1 for the empty digraph (l.3816), so no subtraction is truncated |
| 3902-3908 rem:clms | CLMS22 definitions | literal CLMS22 definitions in `Defs.CLMS22`; Def 2.3 partition read as an indexed family; nice = arboreal + (iii) + (iv) | source check (cited-4 §1.3); Def 2.4 says "an arboreal decomposition ... is nice if" |
| 3908 | "By [CLMS22, Thm 2.17] with k = g(N), D has either ..." | for D with a vertex | the context (prop:linked-path, dtw ≥ 14) gives a vertex; CLMS22's theorem presupposes one |
| CLMS22 Thm 2.17 | "T = 2k − 1" | card T = 2k − 1 | misprint for |T| = 2k − 1 (the theorem reads "T = 2k − 1" in the PDF and in the LaTeX source); settled by the source's proof (p. 23: "we have |T| = 2k−1 and we terminate the algorithm outputting T") and its introduction ("a (k−1)-linked set T with |T| = 2k−1") |
| 3918-3921 def:butterfly | "one new vertex" | core `contract` keeps the name u | butterfly minors are up to isomorphism |
| 3975 par:butterfly-compose | "Allowing deletions of vertices and arcs between butterfly contractions" | `ButterflyOps`: any finite sequence of subgraph steps and contractions | deletions = passing to a subgraph |
| 3994 | "P_j meets the cycles in the order C_1..C_k" | the vertices v_{i,j} occur along a list q with P_j = listGraph q in increasing i (odd j) | the common vertex with C_i is v_{i,j} |
| 3996 | "its arcs are determined by the indices of their ends" | (v_{ij}, v_{i'j'}) ∈ E(F) ↔ ((i,j),(i',j')) ∈ cylGridArcs k | def:cyl-grid lists the arcs by the indices of their ends (the cycle arcs v_{i,j}v_{i,j+1}, v_{i,2k}v_{i,1} and the path arcs), and the sentence says exactly that these index pairs determine the arcs |
| 3998 | "We therefore write G_k for the cylindrical grid of order k" | cylGrid k is one, and every one is isomorphic to it | "therefore" refers to l.3995-3997 (any two cylindrical grids of order k are isomorphic), so G_k denotes any one of them up to isomorphism; butterfly minors are taken up to isomorphism (def:butterfly) |
| 4004, 4009 | undirected graph, treewidth, minors | finite SimpleGraph, Diestel's tw, IsMinor | line 4003 cites Diestel |
| 4009 | log | natural logarithm | base only changes the constant (statements quantify c existentially) |
| RST94 | "graphs ... tree-width at least proportional to g² log g" | ∃ c > 0, ∃ g₀, ∀ g ≥ g₀, g ≥ 1 → RST94.HasRSTMultigraph c g (the source's graphs: finite, loops and multiple edges allowed; the source's tree-width and minors) | the eventual reading ("for all g ≥ g₀"), weaker than "for every g ≥ 2": the source's sentence contrasts this lower bound with the upper bound (1.6), stated "for g ≥ 1", and continues "We suspect that O(g² log g) is closer to the right answer than the bound of (1.6)", so "at least proportional to g² log g" is the asymptotic order of the extremal function of g, a bound for all large g; the still weaker "for infinitely many g" is not a plausible reading of an order of growth (and would not give prop:rst-lower for every k ≥ 2); the source has no explicit range (paper line 4012); g ≥ 1 weakens; g = 1 fails trivially (log 1 = 0; every graph with a vertex has a 1 × 1 grid minor), so every witness has g₀ ≥ 2 (second review S1, recorded in the docstrings); revised after the statement review (simple witnesses would strengthen an existential); the paper's simple-graph form follows by the tacit claims `prop_rst_lower.simplify_tw`, `.simplify_minor` |
| RST94 p. 323 | "obtained from a subgraph of G by contracting edges"; "no g × g grid minor" | `RST94.HasGridMinor`: subgraph (V', E'), contracted set F ⊆ E'; the classes of V' under F are the fibres of π onto the grid vertices; e ↦ π(ends e) is a bijection of E' \ F onto the grid edges | contracting edges one at a time in any order gives the quotient by the F-components with edges E' \ F; a minor isomorphic to the simple grid has no loops or parallel edges; (1.6) says "minor isomorphic to the g × g grid" |
| 4020 prop:dtw-bidirected | U undirected graph | finite simple graph, empty graph included | Diestel's graphs; both sides −1 for the empty graph by the paper's conventions |
| 4029 prop:grid-lower-bound | f(k) = Ω(k² log k) | ∃ c > 0, ∀ k ≥ 2, c k² log k ≤ f(k); f : ℕ → ℝ | proof line 4039 "As this holds for every integer k ≥ 2"; the eventual reading follows; both readings true |
| 4036 | "every butterfly contraction becomes an edge contraction" | IsMinor (underlying (contract F u v h)) (underlying F) ∧ ∀ a b, (underlying (contract F u v h)).Adj a b ↔ a ≠ b ∧ ∃ a' b' : F.verts, mergeInto u v a' = a ∧ mergeInto u v b' = b ∧ (underlying F).Adj a' b' | second conjunct: the edge contraction itself (Diestel 1.7, G/e; vertex set V(F) ∖ {v}, u for the merged vertex, edges the images of the other edges, the edge uv becomes a loop and is dropped, coinciding images merge); first conjunct: the consequence drawn in the same sentence and used by step_underlying_minor |
| 4037 | "contains a k×k grid formed by the vertices v_{i,j}, i,j ∈ [k]" | map (i,j) ↦ (i+1,j+1) sends grid edges to edges of underlying(G_k) | gridGraph indices from 0 |
| 3562 (`sec_prelim_wl.cluster_count`) | "a path of length ℓ has ℓ+1 clusters, whereas a cycle of length ℓ has ℓ clusters" | the set of clusters `{S_i}` (image of the index range) has `b − a + 1` resp. `ℓ` elements | the clusters are pairwise disjoint with non-empty interfaces (`def:wl-path`, `w ≥ 1`), so distinct indices give distinct clusters; counting them as a set is the literal sense |

## Section 12, second half (lines 7377-8061)


| location | paper's wording | meaning formalized | why the text settles it |
|---|---|---|---|
| 7385 | "`I` lies below `I'` if `max I < min I'`" | for `I = [lo,hi]`, `I' = [lo',hi']`: `hi < lo'` (`IvBelow`); above: `hi' < lo` | all intervals of the layout are non-empty, so `max = hi`, `min = lo` |
| 7386 | "`v` of `D₀` lies in `I` if `f(v) ∈ I`" | `v ∈ V(D₀) ∧ f v ∈ I` (`LiesIn`) | the sentence restricts to vertices of `D₀`; `f` is defined only there (line 7136) |
| 7386 | "a subgraph meets `I` if it has a vertex that lies in `I`" | a path (list) has a vertex of `D₀` with index in `I` (`MeetsIv`) | rows may leave `D₀`; only vertices of `D₀` can lie in an interval |
| 7393-7399 | "Starting at index `1`, we place consecutively ... partition each stretch consecutively into `b` windows" | `T_t = [t(bg+s)+1, t(bg+s)+bg]`, `J_t = [t(bg+s)+bg+1,(t+1)(bg+s)]`, `k`-th window `[t(bg+s)+kg+1, t(bg+s)+(k+1)g]`, `k = 0..b-1` | "consecutively" from index 1 fixes the positions; windows are not numbered in the paper, any numbering is a relabelling |
| 7391, 7509 | "the `p`-th band", "`p ∈ [h₀]`" | bands numbered `1..h₀`; band `p` = first `ℓ` indices of block `p` | line 7509 numbers bands by `[h₀]` |
| 7470-7478 | "we fix the slices that it provides, so that ..." | `Stage2Slices`: any slices with the properties of `eq:stage2-nested` | later proofs use only these properties; the statements hold for every such choice |
| 7475 | "`m_t ≤ max J_t - 2`" | `m_t + 2 ≤ max J_t` | no truncated subtraction (`max J_t ≥ 2r ≥ 2`) |
| 7484 | "each slice adjacent to its stretch" | `Ω^{(j-1)}` (if `j ≥ 1`) and `Ω^{(j)}` (if `j ≤ P`) | the displayed conditions with "if `j ≥ 1`", "if `j ≤ P`" |
| 7493 | "lies inside `Bef(Ω^{(t)})`", "outside that set" | `V(D₀[W]) ⊆ Bef`, `V(D₀[W]) ∩ Bef = ∅` | the same two notions as in `def:good-window` |
| 7502 | "each adjacent slice" | `Ω^{(t)}` with `t + 1 = j` or `t = j`, `t ≤ P` | as in `def:good-window` |
| 7508 | "we can fix good windows `W₀ ⊆ T₀` and `W^∘ ⊆ T_{P+1}`" | `Stage2Slab`: any choice; statements hold for every choice | the windows are arbitrary good ones |
| 7519 | "`t ∈ [0,P]`" | `0 ≤ t ≤ P` inclusive | `[i,j]` notation of Section 3.1 |
| 7526, 7530 | "the subgraph `a^-` of `a` induced by `V(a) ∩ Slab`" | list `slabSub a` (vertices of `a` in `Slab`, in order); (iv)/(v) assert that it is a non-empty subpath forming exactly the induced subgraph `(listGraph a).induce Slab` | the paper calls `a^-` a subpath only after `lem:ordered-middle` (iv), (v) prove it (line 7538) |
| 7570, 7911 | "There is a cycle" | `HasCycle` (cycle of well-linked sets of width `w`, length `ℓ` in `D̄`) | line 6588 |
| 7572 | "precedes on `a`" | strict (`Precedes`) | Section 3.1, line 3233 |
| 7576 | "`a^-` is a non-empty subpath of `a`" | `slabSub a ≠ []`, `IsSubpath a (slabSub a)`, `listGraph (slabSub a) = (listGraph a).induce Slab` | subpath = `Q[u,v]` (Section 3.1); the subgraph is the induced one of def:slab |
| 7582 | "`𝓒^-` is a linkage of order `|𝓒|`, and the map `a ↦ a^-` is a bijection" | linkage of `D`, `|𝓒^-| = |𝓒|`, `slabSub` injective on `𝓒` (onto by definition of `𝓒^-` as the image) | "linkage" = disjoint paths of `D` (Section 3.1) |
| 7530 | "Let `𝓕_ret` be the linkage of retained forward paths" | `def_slab.Fret_linkage`: a linkage of `D₀` (where `𝓕` lives), whereas `om_linkages` (7582-7583) states linkages of `D` | both readings hold (`D₀ ⊆ D`, so a linkage of `D₀` is one of `D`); no later statement depends on the choice |
| 7583 | "order at least `h-4r ≥ γr`" | real numbers `h = w₂'`, `r = |𝓡₀|` | thresholds are real-valued in Lean; `h > 4r` so nothing is truncated |
| 7613-7615 | "reading ... a retained forward path in the reverse direction ... two nested prefixes" | for `F`: suffix sets (`IsSuffixSet`) of `F` | a prefix of the reversed path is a suffix of the path |
| 7645 | "entered along one of the linkages `𝓛` and `𝓡₂^-` and missed by the other" | disjunction of the two orders of `IsEnteredMissed` | "one of ... the other" |
| 7646 | "with clusters `S''₁, …, S''_ℓ`" | `IsWLPath … 1 ℓ` (length `ℓ - 1`) | shifted numbering of line 3510 |
| 7660 | "the first vertex at which it has met `h₀` paths" | shortest initial segment `Q.take i` meeting `≥ h₀` paths of one family; "met" = common vertex with the segment so far | "initial subpath" ends at that vertex |
| 7663 | "forward type if the family that reaches `h₀` paths is `𝓛`" | `h₀ ≤ numMet 𝓛 C` (`IsForwardType`) | exactly one family reaches `h₀` (`step_sweep`) |
| 7702-7717 | kept sweeps, kept stretches, group `𝓩` | `IsKeptFamily`: the properties the construction gives (stretches ordered by the orientation, `|𝓠_k| = m₁`, sweeps are paths of `D₀[W]` for good windows `W` of their stretch, meet `h₀` lines and `< h₀` paths of `𝓩^*`, avoid `𝓩`; `𝓩 ⊆ 𝓩^*`, `|𝓩| = w₀`) | the later steps use exactly these properties; the assembly of `thm_hole` produces such a family |
| 7702-7713 | pigeonhole and double counting | abstract statements with the section's parameters (`step_types`, `step_groups`, `step_few_groups_met`, `step_many_avoided`, `step_group_Z`) | the steps are counting facts about the kept objects |
| 7720 | "the subpath of `x` from its first to its last vertex in `V(𝓠_k)`, or the empty subgraph" | `holePiece x V(𝓠_k)` (drop leading and trailing non-members) | the definition |
| 7726 | "form a windowed web" | `IsWindowedWeb D (holeWeb 𝓛' K₂ 𝓠)` | `def:windowed`, with `K = K₂` windows |
| 7831 | "a chain `c^{(k)}` with more than `h₀/2` lines" | `h₀ < 2|Y|` | no division |
| 7916, 7921 | claim stated after "We may assume that no earlier lemma has provided a cycle" | hypothesis: fewer than `3w(P+2)+36w²` rows are not good | this is the only consequence of the assumption that the claim's proof uses ("the bound on the number of rows that are not good") |
| 7921-7937 | `|𝓒| > r - (3w(P+2)+36w²) ≥ n_*+n₁`, "fewer than `δ|𝓥|`", `|𝓣| = n_*` | real arithmetic | the thresholds are real-valued; subtraction may not truncate |
| 7952 | "We label ... `B(S''_ℓ) = {b₁, …, b_{w₀}}`" | `j ↦ b_j` a bijection `[1,w₀] → B(S''_ℓ)` (`IsReturnChoice`) | interfaces have exactly `w₀` elements |
| 7958 | "all vertices in `U` of a path" | vertices of the path that lie in `U` (`LiesIn`) | line 7386 |
| 7961-7967 | "`x_j ∈ V(X_j)` in `B_j`" | `x_j ∈ X_j` and `x_j` lies in `B_j` | line 7386 |
| 7973-7980 | five families, "the resulting walk that starts at `b_j`" | `returnWalks`: iterated `famConcat` (each path followed by the path of the next family that starts at its last vertex) | "each family after the first starts at the set of ends of the previous one" |
| 7987 | "visits `D''` only at its first and its last position" | `VisitsOnlyAtEnds Λ V(D'')` (positions, not vertices) | `lem:close-congestion` wording |
| 7991 | "every vertex lies on at most three walks" | `CongestionAtMost W 3` (walks counted) | line 6545 |
| 8015-8016 | "polynomials in `w` and `ℓ` whose values ... are positive integers" | `IsPosIntPoly`: ∃ polynomial with ℕ coefficients equal to the value for all `w ≥ 1`, `ℓ ≥ 2`, value ≥ 1 | "obtained from `w`, `ℓ` and positive integer constants by sums and products" |
| 8023, 8037 | "`r₂ = Θ(w^{20}ℓ^{20})`" etc. | `∃ c C > 0, ∀ w ≥ 1, ℓ ≥ 2, c w^a ℓ^b ≤ value ≤ C w^a ℓ^b` | `thm:closing`: "with absolute constants, for all integers `w ≥ 1` and `ℓ ≥ 2`" |
| 8049-8056 | ratios `(w₀-1)n₁²/(m₁h₀) < 27/64` etc. | real division with positive denominators | denominators are positive integers |
| 7693-7697 (fig) | the drawn sweep | `figSweep`: crossings of the black curve with the (uninterrupted) red lines are common vertices | the sweep caption contrasts with the hole-web caption, where interrupted lines have no common vertex |
| 7697 (fig) | "The drawn sweep meets all four paths `F_p^+` and at most three paths `a^-`" | `fig_stage2_sweep.forward_type` states the caption's bound `numMet 𝓡₂^- ≤ 3` (with the encoding of the drawing it is exactly `3`) | the caption's own words; `≤ 3` holds whether or not the drawn crossings are read as common vertices |
| 7811-7823 (fig) | the drawn web | `figHoleWeb`: vertices = drawn end points, corners and dots (coordinates ×100); no vertex where a path is interrupted | caption: "A path that is interrupted where it crosses a sweep has no common vertex with it"; "common vertices are dots" |
| 7705-7706 (`thm_hole.step_common_type`) | "every sweep of this common type meets `h₀` paths of `𝓛'`" | exactly `h₀` paths of `𝓛'`, fewer than `h₀` of `𝓩^*` | the sweep ends at the first vertex at which it has met `h₀` paths of one family (definition of the sweeps, l.7660-7663), so it meets exactly `h₀` of them |

## Section 13, second part (lines 8819-9889)

| location | paper's wording | meaning formalized | why the text settles it |
|---|---|---|---|
| 8839-8849 | "the setting of def:s3-oneshift-refs" | `S3Refs` + `IsSetting`, all choices (orders, 𝓛_i, labelling) universally quantified | "we fix orders", "we choose a linkage", "Let R¹..R^N be the resulting reference paths": arbitrary choices; claims hold for every choice |
| 8839 | clusters "S_1, …, S_m", linkages "𝓟_1, …, 𝓟_{m-1}" | `IsWLPath D P N 1 m` | numbering S_a..S_b allowed after def:wl-path |
| 8844 | "Let R¹..R^N be the resulting reference paths" | labelling = any bijection [N] → `references P L 1 m` | no order of the references is specified |
| 8845 | "a_i(λ) = st(R^λ_i)" | first entry of `refSegment (ref λ) (S i)`; `[Inhabited V]` default only for empty segments | segments are paths (non-empty) in a setting |
| 8847 | "λ <_i λ' iff a_i(λ) precedes a_i(λ') in the order of A(S_i)" | `Precedes (ordA i) (a i λ) (a i λ')` | literal |
| 8852 | "position of λ in <_i" | 1 + #{μ ∈ [N] : μ <_i λ} | [N] = [1,N]; positions 1..N |
| 8859-8861 | "D_{g,h} contains a linkage {Q_x | x ∈ X} in which Q_x is an a_g(x)-b_h(φ(x))-path" | family `Q : X → List V` of paths of `part g h`, pairwise disjoint | a linkage is a set of pairwise disjoint paths; indexing by X as written |
| 8862 | "fiber Φ_{g,h}(X,Y)" | `Finset (↥X ≃ ↥Y)` of realized bijections | bijections X → Y = equivalences of the subtypes |
| 8883 | "the restriction φ|_{X'} : X' → φ(X')" | the bijection X' → `equivImage φ X'` agreeing with φ | unique |
| 8900-8903 | 𝔖_n, "(στ)(c) = σ(τ(c))", pattern | `Equiv.Perm (Fin r)` (Mathlib product = right-to-left composition), `pat ex ey f = ey⁻¹ ∘ f ∘ ex`; [r] ↔ Fin r shifted by one | the paper's own convention at l.8901 (composition (στ)(c) = σ(τ(c))), which is Mathlib's product of permutations; listing x_1<…<x_r = `Fin r ≃ X` |
| 8904 | "pat_≺(f)" | `IsPatBy key f σ`: σ = pat for the listings increasing in `key` (for <_j: `pos j`) | listings exist and are unique for injective keys |
| 8910-8913 | (P1) "ordered sets of size r" | types with listings `Fin r ≃ α`; r ≥ 1 | def:s3-patterns requires r ≥ 1 |
| 8913 | "every increasing bijection" | `IsIncrList`: c < c' ⇒ index of f(x_c) < index of f(x_{c'}) | literal |
| 8918-8922 | word of length l | inductive `IsWord` (identity of a p-set has length 0; append a realized letter or an inverse of one) | literal; length not unique |
| 9143 etc. | "a word of length at most L" | `IsWordLE`: ∃ l ≤ L, IsWord … l | GR6 |
| 8924 | "Two words can be composed" | composite is a word of length l + l' | length = number of letters |
| 8925 | "need not be realized" | ∃ setting and a realized φ with φ⁻¹ not realized | "need not" = "is not always" |
| 8931 | "the bijection X → Y that is increasing for <_j" | every f with `IsIncrBy (pos j) f`; existence and uniqueness are the tacit claim `lem_s3_normalization.increasing_unique` (∃! for p-sets, j ∈ [m]) | definite description |
| 8973 | "forward move ... across an interval that contains no other token" | pos_j(x₀) ≤ pos_j(ψx₀), other tokens outside [pos_j x₀, pos_j ψx₀] | (OS)'s hypothesis, cited as the justification |
| 8977 | "the last p positions" | labels with N < pos_j + p | literal |
| 8992 | "consecutive in the local order of some cluster of F" | positions differ by one, either order (`Consec`) | GR7: the proof of lem:s3-short-words treats u <_{j'} v and v <_{j'} u |
| 8994 | "p-1 ≤ pos_j(λ) ≤ pos_j(λ')-2 ≤ N-p" | written without ℕ subtraction; the pair is ordered by <_j; "has a long pair" quantifies both labels | literal |
| 8999 | "That is, ..." | equivalence (for distinct labels consecutive in a cluster of F) | restatement of the definition |
| 9014 | "the path of ≺" | edge set {λ, λ'} with key λ' = key λ + 1 | literal |
| 9115 | "touches Λ" | has an end in Λ | standard |
| 9119-9122 | "segment ... is a subpath of the path of <_{j'}" | all its 2w-2 edges are edges of that path | a connected subgraph of a path with these edges; the proof (9121) counts missing edges |
| 9108 | "interval of at least 4p-3 clusters" | h + 1 - g ≥ 4p - 3 | literal |
| 9109 | "for all 0 ≤ r ≤ p and indices 1 ≤ i_1 < … < i_r ≤ w ≤ o_1 < … < o_r ≤ 2w-1" | 1-based index functions on [1,r] (`IsWindowIndices`); r = 0 included; i_r = o_1 = w allowed | literal |
| 9126-9131 | "the e'-th move takes place in the cluster j_{e'}" | k-th move moves token r+1-k (right to left) in cluster j_k | "from right to left, one token per selected cluster" |
| 9153 | h_s | bijection {u,m} ∪ Lo ∪ Hi → {v,m} ∪ Lo ∪ Hi, u ↦ v | literal |
| 9162-9164 | "τ_e = (s_e s_e+1)", l ≤ p(p-1)/2 | list of indices s_e ∈ [p-1], 2l ≤ p(p-1) | p(p-1) even |
| 9184 | "b the maximum size of a rank-p fiber of [g,h']" | `maxFiber g h' p` (sup over pairs of p-sets) | N ≥ p so the set is non-empty |
| 9183-9189 | a real, p!/2, a(1+1/(2L)) | real arithmetic | "Let a ≥ 1 be a real number" |
| 9290-9292 | 𝔼_γ | average over the p! permutations of Y | uniform distribution on a finite set |
| 9300 | "its bounds are polynomial" | N and 2Q given by polynomials with integer coefficients in (p, w) (`MvPolynomial (Fin 2) ℤ`) on w ≥ p ≥ 2 | the closed forms are built from p, w and integer constants by sums, products and exact subtractions; integer coefficients = convention of all of Section 13 (as thm_stage3.degrees, param_degrees); the rational reading follows |
| 9308 | "path ... of width N in D with 2Q clusters S_1..S_{2Q}" | `IsWLPath D P (bufferN p w) 1 (2·bufferQ p)` | literal |
| 9309 | "sets A*, B* of size w, and linear orders" | `HasBufferSets`: Finsets + lists (`IsOrderOf`) + `HasIncrLinkageThrough` in `part 1 (2Q)` + `WellLinkedTo` | orders are lists in def:s3-ordered (Stage3) |
| 9390-9394 | J_0, J'_i, F_i, J_i, j_i | J_i = [g+1, g+1+i(T+1)], J'_i = [g+1, end(J_{i-1})+1], F_i = [end(J_{i-1})+2, end(J_i)], j_i = start(F_i) (`extJEnd`) | "append one cluster", "append a block F_i of T consecutive clusters" |
| 9411 | "m_i the maximum size of a rank-p fiber of J_i" | `maxFiber (g+1) (extJEnd g T i) p` | literal |
| 9410 | "the proof uses L only through this inequality" | step_binomial, step_contradiction stated for every integer L ≥ 1 | meta-remark, made checkable |
| 9477, 9482-9489 | "W and C are polynomials in K of degrees 10 and 29"; degree table, "all leading coefficients are positive" | ∃ polynomial with integer coefficients (`Polynomial ℤ`) of that degree agreeing at all integers K ≥ 2 (`IsPolyOfDegree`; `IsPolyOfDegreePos` adds a positive leading coefficient) | "their values at integers K ≥ 2"; a polynomial is determined by infinitely many values; all parameters have integer coefficients; same convention as thm_stage3.degrees and lem_s3_assembly.param_degrees (8072-8077, 8649), so that line 9875 composes them (ℤ ⊂ ℚ: the rational reading follows) |
| 9477-9478 | "values ... are positive integers" | 0 < anchorW K, 0 < anchorC K (ℕ-valued; agreement with the polynomials shows no truncation) | the sentence asserts positivity and integrality of the parameter values defined just before (l.9470-9476); the ℕ-valued definitions are checked against the polynomial expressions, so no truncated subtraction occurs |
| 9478 | "every path of well-linked sets of width at least W(K) with at least C(K) clusters" | clusters S_a..S_b, width w ≥ W(K), b+1-a ≥ C(K) | numbering convention after def:wl-path |
| 9479 | "contains an acyclic grid of size K rooted in it" | `HasRootedGrid P a b K` (grid in `part a b`, rooted) | def:s3-grid |
| 9496-9498 | blocks B_0, A_1, …, B_q with joints | block ν ∈ [2q+1]: [agStart ν, agEnd ν], B_q takes the excess | literal |
| 9609-9614 | buffer prepared "inside the block" | `HasBufferSets P α β w K` for the block S_α..S_β | literal |
| 9616-9620, 9624 | active cluster C_i | sets of size w in A(S_α), B(S_β), an A'-B'-linkage of order w with a clean column in D_{α,β}, A' well-linked to B' | lines 9619-9620 and 9624 |
| 9775-9778 | lem:close-grid hypotheses | `IsCloseGridInput`; "no inner vertex in Δ₀" = `InternallyDisjoint`; "union" = subgraph union `retUnion` | literal |
| 9782-9799 | normalization | three states: crossing form, row-crossing form, ordinary grid (`ordGrid K q π`) as butterfly minors with the same pairing π; the single contraction of 9784-9788 is `lem_close_grid.step_arc_contractible` | the three paragraphs; "the resulting digraph is" = up to isomorphism (vertices = crossings): `step_suppress` states that the union contracts (butterfly contractions only) to a digraph isomorphic to `ordGrid K q π`; the first two steps state the new rows, columns and return paths as butterfly minors with the same pairing |
| 9797 | "with the same pairing as 𝓡" | `IsRetPairing`; π bijection from the last q rows onto [q] (step_pairing) | R is a linkage of order q between q-sets |
| 9805-9808 | increasing / decreasing case | `IsMonotoneReturns … incr` | literal |
| 9811 | staircase | explicit list `stair K r c rows jumps` | determined by its rows and jump columns |
| 9818-9826 | Q_s | `cgQ` with `stairRows`, `stairJumps` | literal |
| 9837-9840 | P_j | `cgP` | literal |
| 9854-9856 | C_s | cyclic list Q_s (incr.) or Q_s ++ Q_{2k+1-s} (decr.), closing arcs = return arcs | the return arcs close the staircases |
| 9859-9862 | "meets C_1..C_k in this order", "cyclic order" | `Precedes` along the lists; on cycles: order along the list starting at v_{x_s,1} (implies the cyclic order) | literal |
| 9865 | "the union ... is a subdivision of G_k" | `IsSubdivisionOf (cylGrid k) cgUnion` (the union itself is a subdivision: its vertices and arcs are exactly the branch vertices and the subdivision paths) + in/out-degree one at the other vertices | "is a subdivision" (l.3290: a subdivision of F arises from F by replacing every arc by a path), not "contains"; the next sentence suppresses the vertices of this union |
| 9877-9881 | "S_1..S_{ℓ-1} form a path ... with at least C(K) clusters" | `IsWLPath D P w 1 (ℓ-1)` and C(K) ≤ ℓ-1 | ℓ ≥ ℓ₃(k) = C(K)+1 |
| 9886 | "avoid D' ⊇ Δ₀" | inner vertices disjoint from `(P.part 1 (ℓ-1)).verts` | D' is the union of the path S_1..S_{ℓ-1} |
| figures | fig:s3-tokens, s3-window, s3-extraction, s3-scales, s3-staircase, s3-cycles | concrete decidable facts on the drawn data (labels = positions in <_j) | captions |


## Sections 10-11 (`sec:embed`, `sec:stage1`, lines 6204-6499)

| location | paper's wording | meaning formalized | why the text settles it |
|---|---|---|---|
| 6225 lem:subcubic | "the number of arcs of H with end v" | arcs with tail v or head v (`totalDeg`) | an arc has two ends, its tail and its head (Section 3.1); no loops, so each arc counted once |
| 6227 lem:subcubic | "a cycle Z_v of length s_v on new vertices ... assign distinct vertices of Z_v ... in any way"; "for every choice of the assignment" | fixed cycle (v,0)→…→(v,s_v-1)→(v,0) on `W × ℕ`, arbitrary injective assignment (`SubcubicAssignment`) | every cycle on s_v new vertices with an assignment is isomorphic to the fixed cycle with some assignment; all claims are isomorphism-invariant |
| 6229 lem:subcubic | "H_3 is a digraph" | no loops (built into `H3`, proved there) and no parallel arcs = the constructed arcs are pairwise distinct | Section 3.1: digraphs have no loops and no parallel arcs |
| 6229, 6258 | "distinct added arcs have no common end"; "non-incident arcs" | end sets {tail, head} disjoint (`NonIncident`) | "incident" = sharing an end (Section 3.1 terminology) |
| 6246 prop:indep-transversal | "V_1,…,V_r the color classes of a proper coloring with r colors", "[r]" | `c : Γ.Coloring (Fin r)`, V_i = c⁻¹(i), colours relabelled 0..r-1 | standard; [r] is only an index set |
| 6243 | "e denotes Euler's number" | `Real.exp 1` | stated |
| 6247 | "m_i ... edges with an end in V_i" | edges with at least one endpoint in V_i | "an end" = one of its ends |
| RW12 L4.2 (Cited) | "edges with one endpoint in V_i" | edges with exactly one endpoint in V_i | literal reading; equal to the paper's count for proper colourings (`sec_embed.rw12_conventions`), so the two readings give the same statement |
| 6257 cor:weight | "a set of d paths" | exactly d paths (`card = d`) | "a set of d" |
| 6257 | "avoid D_h" | no common vertex with V(D_h) | "avoid" = disjoint = vertex-disjoint (Section 3.1) |
| 6258 | "at most d²/(128k_H) pairs in R_a × R_b meet" | number of ordered pairs with a common vertex (`meetPairs`) ≤ the real d²/(128 k_H) | "pairs in R_a × R_b" are ordered pairs of the product; k_H ≥ 1 |
| 6256 | "an injection from V(H_3) to [n]" | `x : W × ℕ → Fin n` injective on V(H_3) | nodes [n] are `Fin n` in Paper.Defs.Prep |
| 6270 | "these sets are the color classes of a proper coloring of Γ with |E(H_3)| colors" | colouring with `Fin |E(H_3)|` and a bijection β onto E(H_3) matching classes | needed to apply prop:indep-transversal in its `Fin r` form |
| 6273 | "an independent set {(a,R_a)} of Γ" | for non-incident a,b the chosen routes do not meet | unfolding the adjacency of Γ |
| 6285 | "Υ_v the union of the paths Q_a of the arcs a of the cycle Z_v" | `Digraph.biUnion` of `listGraph (Q a)` over the arcs of Z_v | D(F) union of Section 3.1 |
| 6295 | "P_uv the trim of Q_a from V(Υ_u) to V(Υ_v)" | `trim` of Paper.Defs.Prelim | def:trim |
| 6363 (P2) | "θ := 1/(4096k_H)" | real number | densities are real (Paper.Defs.Density) |
| 6365 (P4) | "d' := h_A" | natural number ⌊h_A⌋₊; `sec_stage1_params.positivity` states (d':ℝ) = h_A | line 6375: h_A, d' positive integers; d' is a linkage order |
| 6368 (P7) | "3(N+1)(⌊N/2⌋+1) − 4" | integer (ℤ); ⌊N/2⌋ = N / 2 in ℕ | avoids truncated subtraction; dtw is an integer |
| 6321 | "t_P(w,ℓ) = t_P(k_{H(w,ℓ)},w,ℓ)" | `tPwl` with identity bijections; `thm_stage1.tP_wd` for every choice | def:Hwl: "All statements below hold for every choice of these bijections" |
| 6315 | "t_P is bounded by a polynomial in k_H, w, ℓ" | ∃ C e ∈ ℕ, ∀ k,w,ℓ ≥ 1, t_P ≤ C (kwℓ)^e | equivalent to a polynomial bound for arguments ≥ 1 (coefficients' absolute values) |
| 6384 thm:core | "a path P and a linked set A ⊆ V(P)" | P a path of D, A ⊆ V(P), `IsLinkedSet D A` | def:linked |
| 6403-6406 | routing digraph | vertex type `RVert V` (orig/plus/minus), arcs as stated, f = `RVert.base` | as written |
| 6407 | "f(F) the subgraph of D formed by the images" | `mapGraph` (loops dropped; none occur for F ⊆ D', and f(F) ⊆ D: `thm_core.part_core_2.image_subgraph`) | as written |
| 6411-6412 | "isomorphism onto its image, and hence it preserves intersections, linkages, and paths of well-linked sets" | items (2)-(5) of `fact_a` | the consequences the proof uses (parts 3, 4) |
| 6425 | "⌈g/|J|⌉ ≥ g/n = d'" | real division, `Nat.ceil` | as in lem_geosystem's formalization |
| 6426 | "G'_xy consist of d' paths of the linkage" | geosystem step yields an S⁺-S⁻-linkage of exactly d' shortest paths | a sublinkage of shortest paths |
| 6433 | dense pair "at least θd'² pairs ... meet", "x,y,x',y' distinct" | non-strict real inequality on ordered meeting pairs; `[x,y,x',y'].Nodup` | as written |
| 6442-6444 | "length L−2 = ℓ+2", "clusters S_1,…,S_{ℓ+3}" | `HasEnteredEither … (stage1L ℓ - 2)` (no truncation, L ≥ 3) and indices 1..ℓ+3 | def:entered numbers clusters from 1; `HasEnteredEither` uses 1..ℓ+1 for length ℓ |
| 6440 | hypotheses of thm:gdl | θ ∈ (0,1] (tacit θ ≤ 1) checked in the gdl step | thm:gdl requires θ ∈ (0,1] |
| 6477-6497 | the bound chain for k_H = k_{H(w,ℓ)} | steps stated for every k with w(ℓ+4) ≤ k (≤ 8w²ℓ for N_bound) | the paper's derivation only uses these properties of k_H |
| 6375 | "d' = h_A ≥ n_A by (eq:gdl-params)" | uses the facts stated right after eq:gdl-params (`sec_gdl.nA_hA_pos`) | line 6125 "These are positive integers with h_A ≥ n_A" |
| 6227 lem:subcubic | "assign distinct vertices of Z_v ... in any way" | an assignment exists (`lem_subcubic.assignment_exists`) | the construction presupposes it; s_v = max(3,d_v) ≥ d_v is chosen for this |
| 6296 cor:weight | "as a subpath of Q_a" | P_uv is a path of D whose vertices are vertices of Q_a (`cor_weight.trim_props`) | the trim is the subpath Q[x,y] (def:trim) |
| 6449 | "a consistent restriction ..., which exists by rem:restrict, is a good path ... of length ℓ" | ∃ consistent restriction to width w of the clusters 2..ℓ+2 that is a good path with clusters 2..ℓ+2, and `HasGoodWLPath D w ℓ` | clusters S_2..S_{ℓ+2} are ℓ+1 clusters, i.e. length ℓ |

## Section 12, first half (lines 6504-7376)

| location | paper's wording | meaning formalized | why the text settles it |
|---|---|---|---|
| 6558-6572 def:closing-params | `r_2 = 2n_*`, `w_2' = 2γr_2`, `ℓ_2' = (P+2)(bg+s)`, `s`, `b` | real-valued literal definitions through `densNStar`, `densGamma` (real in Paper.Defs.Density) at `(3w, ℓ+1, 1/(4n_1))`; integrality is a claim | the definition gives these formulas; Density's parameters are real; 6576 states integrality as a claim |
| 6571 | `h_0 = n_1/(4w_0) = 2^{10}w^2L^2` | `closingH0 := 2^{10}w^2L^2` (ℕ); `n_1/(4w_0) = h_0` is `def_closing_params.h0_eq` | both expressions are in the definition; avoids ℕ division; 8050 "Its first identity is the definition of h_0" |
| 6584 setting | `r = r_2`, `R_0 ⊆ K`, `|R_0| = r` | `Stage2Setting` with `(R0.card : ℝ) = r_2`; `σ.r := R0.card` (ℕ); `σ.s := (2r+1)ℓ+4`, `σ.b := 4r+4m_1` | `|R_0| = r` is in the text; `setting_values` states agreement with the real parameters |
| 6584 | `D̄ = D((S,P) ∪ R_0)` | `linkUnion R0 (base.part 0 ℓ')` (base path as given) | 6586 "D̄ is defined from the base path as given" |
| 6588 | "a cycle" | `HasWLCycle D̄ w ℓ` (`σ.HasCycle`) | local definition at 6588 |
| 6525 | "`D((S,P) ∪ K)` contains a cycle of well-linked sets" | `HasWLCycle (linkUnion K (p.part 0 ℓ')) w ℓ` | well-linkedness in a cluster depends only on the cluster; "contains" = a cycle of wl sets in that digraph |
| 6523 | `Θ(...)` "with absolute constants, for all integers w ≥ 1, ℓ ≥ 2" | ∃ c, C > 0, ∀ w ≥ 1, ℓ ≥ 2, c·w^a ℓ^b ≤ value ≤ C·w^a ℓ^b | text |
| 6576 | "positive integer-valued polynomials in w and ℓ" | polynomials in `MvPolynomial (Fin 2) ℤ` (integer coefficients) agreeing with the thresholds on w ≥ 1, ℓ ≥ 2; values are positive naturals (`thresholds_pos_int`) | 8015-8016: "obtained from w, ℓ (with L = ℓ+1), and positive integer constants by sums and products. Hence, all of them are polynomials in w and ℓ whose values ... are positive integers"; integer coefficients imply the weaker reading (rational coefficients, integer values), so both readings hold; stated in the docstring |
| 6619 | "every joining path is a single arc" | `Q.length = 2` | a single arc is a path of one arc |
| 6621, 7136 | index `f` on `V(D_0)` | `nfIndex` (least cluster index), junk `0` off `V(D_0)` | 7136 "f is defined only on V(D_0)"; every statement uses f only on V(D_0) |
| 6623 | spaced | `X ⊆ V(D_0)` and `2 ≤ |f(x) - f(x')|` in ℤ | text |
| 6706 | "the union of all A'_i-B(S_i)-paths in G_i" | `unionXYPaths`: vertices and arcs of these paths (not the induced subgraph) | "union" of paths; either reading gives the proof |
| 6681 lem:normalize | own letters `ŵ`, `p` | stated for every digraph and every path of wl sets | the lemma does not mention the setting |
| 6870-6874, 6891-6900 | facts (a), (b), the X-construction | stated for every path in normal form of width ŵ (length len) | 6905-6906: "use only that the base path is in normal form and has width w'"; needed for the reversed path |
| 6724 | `f(x) ≤ f(y) - 2` | `f x + 2 ≤ f y` | avoids ℕ truncation; equivalent over ℤ |
| 6725 | `min f(X)`, `max f(Y)` | `nfMinIdx`, `nfMaxIdx` (junk 0 for ∅, never used) | |X| = |Y| = q ≥ 1 |
| 6871 | "linkage of order t+1 to B(S_e) whose starts are v and t vertices of A(S_e)∖{v}" | `IsXYLinkage S_e (insert v T) B_e L`, `T ⊆ A_e.erase v`, `|T| = t`, `starts L = insert v T`, `|L| = t+1` | text |
| 6874 | "meets D_0[j,j_0] only in V(L_2)" | every vertex of the new linkage in `V(D_0[j,j_0])` is in `V(L_2)` | text |
| 6891-6894 | induction on k | result for every spaced set (prefixes of a spaced set are spaced, with max f = e_k) | the induction statement is about prefixes |
| 6903-6904 | reversed path, index `ℓ'-f`, part `D_0[i,j]^rev` | `WLData.revPath p len`; `nfIndex (revPath) = len - f`; part equality as digraphs | lem:reverse |
| 6919 | "passes through u_1..u_t in this order" | each `u_i ∈ Q` and `u_i` precedes `u_{i+1}` | text ("precedes", 3233) |
| 6925 | "the unique joining arc leaving en(Q_i)" | uniqueness within 𝓟_{j_i} | the joining arcs leaving B(S_j) are those of 𝓟_j |
| 6938-6943 lem:close-congestion | w, ℓ, w_0 of the setting | stated for every digraph, with w ≥ 1, ℓ ≥ 2, w_0 = 3w | the lemma refers to no other object of the setting |
| 6939 | "family of w_0 walks ... start at distinct vertices ... end at distinct vertices" | finite set of w_0 lists, `head?`/`getLast?` injective on it | distinct starts make the walks distinct |
| 6941 | "traversed by at most three walks" | `CongestionAtMost W 3` (walks counted) | 6545 "every vertex belongs to at most three of these walks" |
| 6941 | "at a position other than its first and its last" | `VisitsOnlyAtEnds` (positions 0 and n) | walk = sequence v_0..v_n (3220) |
| 6942 | "D(S'',P'') together with the walks of W contains a cycle" | `HasWLCycle (linkUnion W (p.part 1 ℓ)) w ℓ` | as for thm:closing |
| 6939 | clusters `S''_1..S''_ℓ` | `IsWLPath D p ŵ 1 ℓ` | shifted numbering (3510) |
| 6967 | F of order h | `(F.card : ℝ) = w_2'` | h = w_2' |
| 6976 | "reroute R_0 to a linkage R that is both D_0-minimal and F-minimal" | `IsRerouting R0 D0 R ∧ IsLinkMinimal F R` | lem:reroute-exists and Time's `IsRerouting` |
| 6992 | "interval of ℓ integers" `[y_1,y_2] ⊆ [1,ℓ'-1]` | `y1 + ℓ = y2 + 1`, `1 ≤ y1`, `y2 + 1 ≤ ℓ'` | text |
| 6992 | "a set of w_0 rows" | `R' ⊆ R`, `|R'| = w_0` | text |
| 6996 | `R[z_R, en(R)]` | `densSuffixFrom R z_R` (= R.drop (idxOf z_R)) | subpath notation (3234) |
| 7007-7010 | X_1 "meets D_0[I] only at its ends", X_2 "only at its starts" | every vertex of a path of X_1 in D_0[I] is its last vertex (resp. first vertex for X_2) | text |
| 7139-7142 def:slice | (S1), (S2) | m ∈ ℤ; count cluster indices i ∈ [0, ℓ']; S1: i ≤ m and V(S_i) ∩ Bef ≠ ∅; S2: i ≥ m+3 and V(S_i) ⊄ Bef | 7138 "let m be an integer"; caption 7177 "counted by clusters" |
| 7149 | "S_{m+1}, S_{m+2} subject to no condition" | invariance of (S1), (S2) under changes of Bef on these two clusters | text |
| 7175 | "would put the w' > 2r vertices of an interface into X(Ω)" | closed Ω, V(S_j) ⊆ Bef, V(S_{j+1}) ∩ Bef = ∅ ⇒ A(S_{j+1}) ⊆ X(Ω); and w' > 2r | text |
| 7184 | "a cut" | any cut of the residual digraph N of R and D_0 | 7132-7134 |
| 7200 | "intervals of s integers", `J_t ⊆ [2r, ℓ'-1]`, `max J_t < min J_{t+1}` | `J_t = [q t, q t + s - 1]`; `2r ≤ q t`, `q t + s ≤ ℓ'`; `q t + s ≤ q (t+1)` | text |
| 7201 | `m_t ∈ J_t`, `m_t ≤ max J_t - 2` | `q t ≤ m t`, `m t + 3 ≤ q t + s` | text |
| 7201 | "all but fewer than w_0 rows are simple" | `|{R ∈ R : R not simple}| < w_0` | text |
| 7317-7318 | high vertex, `H_m` | `v ∈ V(D_0) ∧ f v > m`; `H_m` = both copies of high vertices | text (V(D_0) ⊆ V(Γ)) |
| 7205-7351 | "the slice constructed for J_t" | `SingleSlice q m Ω`: Ω_i (case 1) or the splice (case 2), slice at m ∈ [q, q+s-3], fewer than w_0 non-simple rows | 7356 "By construction, Ω^(t) is Ω_{i_t} or a splice" |
| 7365-7366 | "If Ω^(t) = Ω_i ... Otherwise" | case split on the two construction cases | the "Otherwise" sentence uses that Ω_i fails (S1) at min J_t, i.e. case 2 |
| 6858 | "as close as the hypotheses allow" | the hypotheses force `max f(Y) ≥ min f(X) + 10` for q = 3 | the six indices e_1, e_1+2, …, e_1+10 differ by the minimum 2 |
| 6672-6675 fig:stage2-normal | "x, y, z form a spaced set" | for every length-4 normal-form path, x ∈ S_0, y ∈ S_2, z ∈ S_4 form a spaced set | positions in the TikZ code (clusters 0, 2, 4) |
| 6552 | "A window ... consists of `h₀` bands of `ℓ` cluster indices, each followed by an unused index, so it has `g = h₀L` indices" | for every `a`, the `h₀` blocks `[a+(p-1)L+1, a+(p-1)L+ℓ] ∪ {a+pL}` (`p = 1..h₀`) form `[a+1, a+g]`, of `g` indices; `h₀`, `g` of def:closing-params, `w ≥ 1`, `ℓ ≥ 2` | sketch of def:layout (7389-7391), whose objects are defined in Stage2b; the sentence's content is the count |
