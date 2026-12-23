import Paper.Defs.Stage1
import Paper.Defs.DTW

/-!
# Statements of Section 11 (`sec:stage1`, Stage 1: an expansion or a good path, main.tex lines
6304-6499)

Notation used in the docstrings: `n = stage1N k`, `θ = stage1Theta k`, `w₀ = 4w`, `L = ℓ + 4`,
`n_A = stage1NA k w ℓ`, `h_A = stage1HA k w ℓ`, `d' = stage1DPrime k w ℓ`, `g = stage1G k w ℓ`,
`N = stage1NN k w ℓ`, `t_P(k,w,ℓ) = tP k w ℓ` (rows (P1)-(P7) of `tab:params`, `Paper.Defs.Stage1`),
with `k = k_H`. In the proof of `thm:core`, the routing digraph `D'` is `coreRouting D N J C`, the map
`f` is `RVert.base`, `S⁺_{xy} = startCopies (C (x,y))`, `S⁻_{xy} = endCopies (C (x,y))`, and the image
`f(𝓡)` of a family of paths is `mapPaths RVert.base 𝓡`.
-/

namespace Paper.Statements

open Paper.Defs

/-! ### `thm:main`, `thm:stage1` -/

/-- `thm:main` (main.tex lines 6311-6316), "Expansion or good path": "Let `H` be a digraph with at least
one vertex, let `k_H = |V(H)| + |E(H)|` as in `sec:prelim-expansions`, and let `w, ℓ ≥ 1` be integers.
Let `t_P(k_H,w,ℓ)` be the number defined in row (P7) of `tab:params`, whose rows depend on `H` only
through `k_H`. Every digraph `D` with `dtw(D) ≥ t_P(k_H,w,ℓ)` contains an `H`-expansion or a good path
of well-linked sets of width `w` and length `ℓ` (see `def:expansion`, `def:wl-path`). Moreover, the
threshold `t_P` is bounded by a polynomial in `k_H, w, ℓ`."

Formalization: the first part for every digraph `H` (on any vertex type `W`) with a vertex, and every
digraph `D`; `dtw` is `Paper.Defs.dtw` (an integer) and `t_P` is `tP` (an integer). Reading of the
second part: "bounded by a polynomial in `k_H, w, ℓ`" means that there are natural numbers `C` and `e`
with `t_P(k,w,ℓ) ≤ C (k w ℓ)^e` for all integers `k, w, ℓ ≥ 1`. For arguments `≥ 1` this is equivalent
to a bound by some polynomial (every polynomial in `k, w, ℓ` is at most the sum of the absolute values
of its coefficients times `(kwℓ)^{deg}` there, and `C(kwℓ)^e` is a polynomial); the values `k ≥ 1`
are exactly the values `k_H` of digraphs `H` with a vertex. -/
def thm_main : Prop :=
  (∀ (W : Type) [DecidableEq W] (H : Digraph W), H.verts.Nonempty →
    ∀ w ℓ : ℕ, 1 ≤ w → 1 ≤ ℓ →
    ∀ (V : Type) [DecidableEq V] (D : Digraph V), tP (kH H) w ℓ ≤ dtw D →
      HasExpansion H D ∨ HasGoodWLPath D w ℓ) ∧
  ∃ C e : ℕ, ∀ k w ℓ : ℕ, 1 ≤ k → 1 ≤ w → 1 ≤ ℓ →
    tP k w ℓ ≤ (C : ℤ) * ((k : ℤ) * w * ℓ) ^ e

/-- `thm:stage1` (main.tex lines 6320-6327), "Stage 1, full version": "Let `w, ℓ ≥ 1` be integers, and let
`t_P(w,ℓ) = t_P(k_{H(w,ℓ)},w,ℓ)`, where `H(w,ℓ)` is the digraph of `def:Hwl`. Every digraph `D` with
`dtw(D) ≥ t_P(w,ℓ)` contains a good path of well-linked sets of width `w` and length `ℓ`. Moreover,
`t_P(w,ℓ) ≤ 6·2^{54126} w^{4512} ℓ^{2100} (ℓ+4)^{3064}`."

Formalization: `t_P(w,ℓ) = tPwl w ℓ` (with `H(w,ℓ)` for the identity bijections; it does not depend on
the choice, `thm_stage1.tP_wd`); the bound is an inequality of integers, with the exponents kept as
written. -/
def thm_stage1 : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 1 ≤ ℓ →
    (∀ (V : Type) [DecidableEq V] (D : Digraph V), tPwl w ℓ ≤ dtw D → HasGoodWLPath D w ℓ) ∧
    tPwl w ℓ ≤ 6 * 2 ^ 54126 * (w : ℤ) ^ 4512 * (ℓ : ℤ) ^ 2100 * ((ℓ : ℤ) + 4) ^ 3064

/-! ### Parameters (`sec:stage1-params`) -/

/-- `sec:stage1-params` (main.tex lines 6375-6376): "Note that `n`, `w₀`, `L`, `n_A`, `h_A`, `d'`, `g`,
and `N` are positive integers, that `d' = h_A ≥ n_A` by (`eq:gdl-params`), and that `N ≥ 4` by
`lem:prep-size`."

Formalization: for all integers `k = k_H, w, ℓ ≥ 1`: `n, w₀, L > 0`; the real numbers `n_A` and `h_A`
are positive natural numbers; the natural number `d' = ⌊h_A⌋₊` equals `h_A` (so `d' = h_A`) and is
positive; `n_A ≤ d'`; `g > 0`; `N ≥ 4` (hence positive). Reading: "by (`eq:gdl-params`)" refers to the
facts stated right after that display ("These are positive integers with `h_A ≥ n_A`", line 6125). -/
def sec_stage1_params.positivity : Prop :=
  ∀ k w ℓ : ℕ, 1 ≤ k → 1 ≤ w → 1 ≤ ℓ →
    0 < stage1N k ∧ 0 < stage1W0 w ∧ 0 < stage1L ℓ ∧
    (∃ m : ℕ, 0 < m ∧ stage1NA k w ℓ = m) ∧ (∃ m : ℕ, 0 < m ∧ stage1HA k w ℓ = m) ∧
    (stage1DPrime k w ℓ : ℝ) = stage1HA k w ℓ ∧ 0 < stage1DPrime k w ℓ ∧
    stage1NA k w ℓ ≤ stage1DPrime k w ℓ ∧ 0 < stage1G k w ℓ ∧ 4 ≤ stage1NN k w ℓ

/-! ### `thm:core` (the linked-set form) and the steps of its proof -/

/-- `thm:core` (main.tex lines 6382-6385), "Linked-set form": "Let `H` be a digraph with at least one
vertex, let `w, ℓ ≥ 1` be integers, and let `N` and the other parameters be those of `tab:params`. If a
digraph `D` has a path `P` and a linked set `A ⊆ V(P)` with `|A| ≥ N`, then `D` contains an
`H`-expansion or a good path of well-linked sets of width `w` and length `ℓ`."

Formalization: `N = stage1NN (kH H) w ℓ`; `P` is a path of `D`, `A ⊆ V(P)`, and `A` is a linked set of
`D` (`IsLinkedSet`, `def:linked`). -/
def thm_core : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W), H.verts.Nonempty →
  ∀ w ℓ : ℕ, 1 ≤ w → 1 ≤ ℓ →
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (P : List V) (A : Finset V),
    IsPath D P → A ⊆ P.toFinset → IsLinkedSet D A → stage1NN (kH H) w ℓ ≤ A.card →
    HasExpansion H D ∨ HasGoodWLPath D w ℓ

/-- Proof of `thm:core`, part 1 (main.tex lines 6390-6395): "Let `H₃` be a digraph obtained from `H` as
in `lem:subcubic`. Since `H₃` has at most `3k_H ≤ n` vertices, we can fix an injection `p ↦ x_p` from
`V(H₃)` to `[n]`, and we let `𝒥 = {(x_p,x_q) | pq ∈ E(H₃)}`, `1 ≤ |𝒥| ≤ 3k_H ≤ n`."

Formalization: for every digraph `H` with a vertex and every assignment `α` (`H₃ = H3 H α`):
`|V(H₃)| ≤ 3k_H ≤ n`; there is a map `x : V(H₃) → Fin n` injective on `V(H₃)`; and for every such
injection, `𝒥 = coreJ H α x` satisfies `1 ≤ |𝒥| ≤ 3k_H` (with `n = stage1N k_H`). -/
def thm_core.part_core_1.injection : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W), H.verts.Nonempty → ∀ α : SubcubicAssignment H,
    (H3 H α).verts.card ≤ 3 * kH H ∧ 3 * kH H ≤ stage1N (kH H) ∧
    (∃ x : W × ℕ → Fin (stage1N (kH H)), Set.InjOn x (H3 H α).verts) ∧
    ∀ x : W × ℕ → Fin (stage1N (kH H)), Set.InjOn x (H3 H α).verts →
      1 ≤ (coreJ H α x).card ∧ (coreJ H α x).card ≤ 3 * kH H

/-- Proof of `thm:core`, part 1 (main.tex line 6396): "Since every vertex of `H₃` has total degree at
most `3`, each index occurs in at most three pairs of `𝒥`, and since `H₃` has no loops, no pair has the
form `(i,i)`."

Formalization: for every assignment and every map `x` injective on `V(H₃)`, `𝒥 = coreJ H α x` satisfies
the hypothesis of `thm:pair-preparation` on `𝒥` (`IsPrepPairSet`: no pair `(i,i)`, and every index lies
in at most three pairs). -/
def thm_core.part_core_1.J_props : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W) (α : SubcubicAssignment H) (n : ℕ)
    (x : W × ℕ → Fin n), Set.InjOn x (H3 H α).verts → IsPrepPairSet n (coreJ H α x)

/-- Proof of `thm:core`, part 1 (main.tex line 6397): "Hence, since also `n ≥ 2`, we can apply
`thm:pair-preparation` ...". The inequality between parameters formalized: for every `k = k_H ≥ 1`, the
number of nodes `n = 16384 k_H` (`stage1N`, row (P1) of `tab:params`) is at least `2`. -/
def thm_core.part_core_1.n_ge_two : Prop :=
  ∀ k : ℕ, 1 ≤ k → 2 ≤ stage1N k

/-- Proof of `thm:core`, part 1 (main.tex lines 6397-6400): "Hence, since also `n ≥ 2`, we can apply
`thm:pair-preparation` to `𝒥,n,g,w,ℓ` and to the given `D,P,A`. If we obtain a good path of width `w`
and length `ℓ`, then we are done. Otherwise, we obtain a node system (see `def:node-system`) on `n`
nodes with pair linkages `𝓒_{xy}` of order `g` for `𝒥`."

Formalization: in the setting of `thm:core`, for every assignment `α` and every map `x` injective on
`V(H₃)`, `D` contains a good path of width `w` and length `ℓ`, or a node system `N` on `n` nodes with
pair linkages `C` of order `g` for `𝒥 = coreJ H α x` (anchored with respect to `A`). The inequality
"`n ≥ 2`" is the step `thm_core.part_core_1.n_ge_two`. -/
def thm_core.part_core_1.prep : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W), H.verts.Nonempty →
  ∀ w ℓ : ℕ, 1 ≤ w → 1 ≤ ℓ →
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (P : List V) (A : Finset V),
    IsPath D P → A ⊆ P.toFinset → IsLinkedSet D A → stage1NN (kH H) w ℓ ≤ A.card →
  ∀ (α : SubcubicAssignment H) (x : W × ℕ → Fin (stage1N (kH H))), Set.InjOn x (H3 H α).verts →
    HasGoodWLPath D w ℓ ∨
    ∃ (N : NodeSystem V (stage1N (kH H)))
      (C : Fin (stage1N (kH H)) × Fin (stage1N (kH H)) → Finset (List V)),
      IsNodeSystem D N ∧ IsPairLinkages D A N (coreJ H α x) (stage1G (kH H) w ℓ) C

/-- Proof of `thm:core`, part 2 (main.tex line 6407), well-definedness of `f(F)`: "For a subgraph `F` of
`D'`, let `f(F)` be the subgraph of `D` formed by the images of the vertices and arcs of `F`."

Formalization: for a node system `N` of `D` and pair linkages `C` of order `g` for `J` (anchored with
respect to any set `A`), for every subgraph `F` of the routing digraph `D' = coreRouting D N J C`, the
image `f(F) = mapGraph RVert.base F` is a subgraph of `D`, and its arcs are exactly the images
`f(u)f(u')` of the arcs `uu'` of `F` (no image of an arc is a loop, so `mapGraph` drops nothing). -/
def thm_core.part_core_2.image_subgraph : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (n g : ℕ) (N : NodeSystem V n)
    (J : Finset (Fin n × Fin n)) (C : Fin n × Fin n → Finset (List V)),
    IsNodeSystem D N → IsPairLinkages D A N J g C →
  ∀ F : Digraph (RVert V), F.IsSubgraph (coreRouting D N J C) →
    (mapGraph RVert.base F).IsSubgraph D ∧
    (mapGraph RVert.base F).arcs = F.arcs.image (fun e => (e.1.base, e.2.base))

/-- Proof of `thm:core`, part 2, fact (a) (main.tex lines 6410-6413, proof 6416-6418): "If `I₁, I₂` are
disjoint sets of nodes, then `f` is injective on the union of any family of `S⁺_{xy}`-`S⁻_{xy}`-paths
with `(x,y) ∈ 𝒥 ∩ (I₁ × I₂)`. Moreover, the restriction of `f` to this union is an isomorphism onto its
image, and hence it preserves intersections, linkages, and paths of well-linked sets. The image of each
of these paths meets `𝕏` exactly in its two ends."

Formalization: for a node system `N` of `D`, pair linkages `C` of order `g` for `J` (anchored with
respect to any set `A`), disjoint sets of nodes `I₁, I₂`, and a finite family `𝓕` of paths of `D'`,
each an `S⁺_{xy}`-`S⁻_{xy}`-path for some `(x,y) ∈ J` with `x ∈ I₁` and `y ∈ I₂`:
(1) `f` is injective on `V(𝓕)`;
(2) "isomorphism onto its image": the image `f(D'(𝓕))` (`mapGraph`) is a subgraph of `D`, and for
`u, u' ∈ V(𝓕)`, `uu'` is an arc of `D'(𝓕)` if and only if `f(u)f(u')` is an arc of `f(D'(𝓕))`;
(3) "preserves intersections": two lists of vertices of `V(𝓕)` have a common vertex if and only if their
images have one;
(4) "preserves linkages": the image of a linkage of `D'(𝓕)` is a linkage of `D` of the same order;
(5) "preserves paths of well-linked sets": the image (`WLData.map`) of a path of well-linked sets in
`D'(𝓕)` is a path of well-linked sets in `D`, with the same width and cluster indices;
(6) the image of each path of `𝓕` meets `𝕏` exactly in its two ends: a vertex of the image lies in `𝕏`
if and only if it is its first or its last vertex.
The first two sentences of the proof (lines 6416-6417) are the steps
`thm_core.part_core_2.fact_a.inner_outside` and `thm_core.part_core_2.fact_a.copies`. -/
def thm_core.part_core_2.fact_a : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (n g : ℕ) (N : NodeSystem V n)
    (J : Finset (Fin n × Fin n)) (C : Fin n × Fin n → Finset (List V)),
    IsNodeSystem D N → IsPairLinkages D A N J g C →
  ∀ I₁ I₂ : Finset (Fin n), Disjoint I₁ I₂ →
  ∀ 𝓕 : Finset (List (RVert V)),
    (∀ Q ∈ 𝓕, IsPath (coreRouting D N J C) Q ∧
      ∃ p ∈ J, p.1 ∈ I₁ ∧ p.2 ∈ I₂ ∧ IsXYPath (startCopies (C p)) (endCopies (C p)) Q) →
    Set.InjOn RVert.base (linkVerts 𝓕 : Set (RVert V)) ∧
    (mapGraph RVert.base (linkGraph 𝓕)).IsSubgraph D ∧
    (∀ u ∈ linkVerts 𝓕, ∀ u' ∈ linkVerts 𝓕,
      ((u, u') ∈ (linkGraph 𝓕).arcs ↔
        (u.base, u'.base) ∈ (mapGraph RVert.base (linkGraph 𝓕)).arcs)) ∧
    (∀ Q Q' : List (RVert V), (∀ u ∈ Q, u ∈ linkVerts 𝓕) → (∀ u ∈ Q', u ∈ linkVerts 𝓕) →
      ((∃ v ∈ Q.map RVert.base, v ∈ Q'.map RVert.base) ↔ ∃ u ∈ Q, u ∈ Q')) ∧
    (∀ 𝓡 : Finset (List (RVert V)), IsLinkage (linkGraph 𝓕) 𝓡 →
      IsLinkage D (mapPaths RVert.base 𝓡) ∧ (mapPaths RVert.base 𝓡).card = 𝓡.card) ∧
    (∀ (p : WLData (RVert V)) (w a b : ℕ), IsWLPath (linkGraph 𝓕) p w a b →
      IsWLPath D (p.map RVert.base) w a b) ∧
    ∀ Q ∈ 𝓕, ∀ v ∈ Q.map RVert.base,
      (v ∈ N.XX ↔ StartsAt (Q.map RVert.base) v ∨ EndsAt (Q.map RVert.base) v)

/-- Proof of `thm:core`, part 2, first sentence of the proof of fact (a) (main.tex line 6416): "To prove
(a), note that no arc of `D'` enters a start copy or leaves an end copy, so the internal vertices of these
paths lie outside `𝕏`."

Formalization: for a node system and pair linkages as in fact (a): no arc of `D'` leaves an end copy or
enters a start copy; and for every `(x,y) ∈ 𝒥` and every `S⁺_{xy}`-`S⁻_{xy}`-path `Q` of `D'` ("these
paths", the paths of the families of fact (a)), a start copy on `Q` can only be its first vertex, an end
copy only its last vertex, and every inner vertex of `Q` is a vertex `v` of `D` outside `𝕏`
(`RVert.orig v` with `v ∉ 𝕏`: "the internal vertices of these paths lie outside `𝕏`"; the vertices of
`D'` that are not copies are the vertices of `D - 𝕏`). The sets of nodes `I₁, I₂` of fact (a) play no
role in this step, so they are not part of its setting. -/
def thm_core.part_core_2.fact_a.inner_outside : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (n g : ℕ) (N : NodeSystem V n)
    (J : Finset (Fin n × Fin n)) (C : Fin n × Fin n → Finset (List V)),
    IsNodeSystem D N → IsPairLinkages D A N J g C →
    (∀ e ∈ (coreRouting D N J C).arcs, ¬ e.1.IsMinus ∧ ¬ e.2.IsPlus) ∧
    ∀ p ∈ J, ∀ Q : List (RVert V), IsPath (coreRouting D N J C) Q →
      IsXYPath (startCopies (C p)) (endCopies (C p)) Q →
      (∀ u ∈ Q, u.IsPlus → StartsAt Q u) ∧ (∀ u ∈ Q, u.IsMinus → EndsAt Q u) ∧
      ∀ u ∈ innerVerts Q, ∃ v, u = RVert.orig v ∧ v ∉ N.XX

/-- Proof of `thm:core`, part 2, second sentence of the proof of fact (a) (main.tex line 6417): "Hence,
`f` can identify only the two copies of one vertex, and this is excluded because the carriers of the
nodes in `I₁` and in `I₂` are disjoint."

Formalization: the first half of the sentence. For a node system and pair linkages as in fact (a) and a
finite family `𝓕` of paths of `D'`, each an `S⁺_{xy}`-`S⁻_{xy}`-path for some `(x,y) ∈ 𝒥`: two distinct
vertices `u, u'` of `V(𝓕)` with `f(u) = f(u')` are the two copies `v⁺`, `v⁻` of one vertex `v` (in either
order). The sets of nodes `I₁, I₂` enter only in the second half ("this is excluded because the carriers
of the nodes in `I₁` and in `I₂` are disjoint"), which concludes item (1) of fact (a), the injectivity of
`f` on `V(𝓕)`, in the proof of `thm_core.part_core_2.fact_a`; so they are not part of the setting of this
step (with them, the two copies cannot both occur and the step would hold vacuously). -/
def thm_core.part_core_2.fact_a.copies : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (n g : ℕ) (N : NodeSystem V n)
    (J : Finset (Fin n × Fin n)) (C : Fin n × Fin n → Finset (List V)),
    IsNodeSystem D N → IsPairLinkages D A N J g C →
  ∀ 𝓕 : Finset (List (RVert V)),
    (∀ Q ∈ 𝓕, IsPath (coreRouting D N J C) Q ∧
      ∃ p ∈ J, IsXYPath (startCopies (C p)) (endCopies (C p)) Q) →
    ∀ u ∈ linkVerts 𝓕, ∀ u' ∈ linkVerts 𝓕, u.base = u'.base → u ≠ u' →
      ∃ v, (u = RVert.plus v ∧ u' = RVert.minus v) ∨ (u = RVert.minus v ∧ u' = RVert.plus v)

/-- Proof of `thm:core`, part 2, first sentence of the proof of fact (b) (main.tex line 6419): "To prove
(b), note that the start and the end of `R` lie in `S⁺` and `S⁻`, respectively, by `part:core-1`, and
that its internal vertices avoid `𝕏` by `thm:pair-preparation`."

Formalization: for a node system and pair linkages as in fact (b), for every `(x,y) ∈ 𝒥` and
`R ∈ 𝓒_{xy}`: `R` starts at a vertex of `S⁺ = pairStarts J C` and ends at a vertex of `S⁻ = pairEnds J C`
(the definition of `S⁺`, `S⁻` in part 1), and no inner vertex of `R` lies in `𝕏` (the paths of pair
linkages "meet `𝕏` only at their ends", the output of `thm:pair-preparation` recorded in
`IsPairLinkages`). -/
def thm_core.part_core_2.fact_b.ends : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (n g : ℕ) (N : NodeSystem V n)
    (J : Finset (Fin n × Fin n)) (C : Fin n × Fin n → Finset (List V)),
    IsNodeSystem D N → IsPairLinkages D A N J g C →
  ∀ p ∈ J, ∀ R ∈ C p,
    (∃ s ∈ pairStarts J C, StartsAt R s) ∧ (∃ t ∈ pairEnds J C, EndsAt R t) ∧
    ∀ v ∈ innerVerts R, v ∉ N.XX

/-- Proof of `thm:core`, part 2, fact (b) (main.tex line 6414, proof 6419-6420): "For `(x,y) ∈ 𝒥`, each
`R ∈ 𝓒_{xy}` lifts to an `S⁺_{xy}`-`S⁻_{xy}`-path `R'` with `f(R') = R`, obtained by replacing the start
and the end of `R` by their copies."

Formalization: for a node system and pair linkages as in fact (a), for every `(x,y) ∈ J` and
`R ∈ 𝓒_{xy}`, the lift `R' = liftPath R` is a path of `D'` from `S⁺_{xy}` to `S⁻_{xy}` with
`f(R') = R` (`List.map RVert.base`). The first sentence of the proof (line 6419) is the step
`thm_core.part_core_2.fact_b.ends`. -/
def thm_core.part_core_2.fact_b : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (n g : ℕ) (N : NodeSystem V n)
    (J : Finset (Fin n × Fin n)) (C : Fin n × Fin n → Finset (List V)),
    IsNodeSystem D N → IsPairLinkages D A N J g C →
  ∀ p ∈ J, ∀ R ∈ C p,
    IsPath (coreRouting D N J C) (liftPath R) ∧
    IsXYPath (startCopies (C p)) (endCopies (C p)) (liftPath R) ∧
    (liftPath R).map RVert.base = R

/-- Proof of `thm:core`, part 3 (main.tex line 6424): "By (b), the `g` paths of each linkage `𝓒_{xy}` lift
to a linkage in `D'`."

Formalization: for every `(x,y) ∈ J`, the lifts of the paths of `𝓒_{xy}` form an
`S⁺_{xy}`-`S⁻_{xy}`-linkage of `D'` of order `g`. -/
def thm_core.part_core_3.lift_linkage : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (n g : ℕ) (N : NodeSystem V n)
    (J : Finset (Fin n × Fin n)) (C : Fin n × Fin n → Finset (List V)),
    IsNodeSystem D N → IsPairLinkages D A N J g C →
  ∀ p ∈ J,
    IsXYLinkage (coreRouting D N J C) (startCopies (C p)) (endCopies (C p)) ((C p).image liftPath) ∧
    ((C p).image liftPath).card = g

/-- Proof of `thm:core`, part 3 (main.tex line 6425), the arithmetic: "`⌈g/|𝒥|⌉ ≥ g/n = d'`".

Formalization: with `g = n d'` (row (P5)), for every number `q` of commodities with `1 ≤ q ≤ n`:
`g/n = d'` and `g/n ≤ ⌈g/q⌉` (real division; `⌈·⌉₊` as in `lem_geosystem`). Stated for all `n ≥ 1` and
`d'`. -/
def thm_core.part_core_3.ceil_bound : Prop :=
  ∀ n d' q : ℕ, 1 ≤ n → 1 ≤ q → q ≤ n →
    ((n * d' : ℕ) : ℝ) / n = d' ∧ ((n * d' : ℕ) : ℝ) / n ≤ ⌈((n * d' : ℕ) : ℝ) / q⌉₊

/-- Proof of `thm:core`, part 3 (main.tex lines 6423-6426): "We use `𝒥` as the set of commodities in
`D'`, where the commodity `(x,y)` has the terminal sets `S⁺_{xy}` and `S⁻_{xy}`. ... Hence, by
`lem:geosystem`, there is a single positive vertex length `ω` for which every commodity has a linkage of
at least `⌈g/|𝒥|⌉ ≥ g/n = d'` shortest paths. For each `(x,y) ∈ 𝒥`, we let `𝒢'_{xy}` consist of `d'`
paths of the linkage of the commodity `(x,y)`."

Formalization: for pair linkages of order `g = n d'` for a set `J` with `1 ≤ |J| ≤ n`, there is a vertex
length `ω` of `D'` such that every `(x,y) ∈ J` has an `S⁺_{xy}`-`S⁻_{xy}`-linkage `𝒢'` of `D'` of order
exactly `d'` consisting of shortest `S⁺_{xy}`-`S⁻_{xy}`-paths for `ω` (distances in `D'`). -/
def thm_core.part_core_3.geosystem : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (n d' : ℕ) (N : NodeSystem V n)
    (J : Finset (Fin n × Fin n)) (C : Fin n × Fin n → Finset (List V)),
    IsNodeSystem D N → IsPairLinkages D A N J (n * d') C → 1 ≤ J.card → J.card ≤ n →
    ∃ ω : RVert V → ℝ, IsVertexLength (coreRouting D N J C) ω ∧
      ∀ p ∈ J, ∃ G' : Finset (List (RVert V)),
        IsXYLinkage (coreRouting D N J C) (startCopies (C p)) (endCopies (C p)) G' ∧
        G'.card = d' ∧
        ∀ Q ∈ G', IsShortestST (coreRouting D N J C) ω (startCopies (C p)) (endCopies (C p)) Q

/-- Proof of `thm:core`, part 3 (main.tex lines 6428-6430): "By (a) with `I₁ = {x}` and `I₂ = {y}`, the
image `𝒢_{xy}` of `𝒢'_{xy}` under `f` is a linkage of order `d'` in `D`. Its paths start in
`st(𝓒_{xy}) ⊆ Dep_x`, end in `en(𝓒_{xy}) ⊆ Arr_y`, and meet `𝕏` only at their ends. Thus, since `𝓒_{xy}`
is anchored, so is `𝒢_{xy}`, by property (H1) after `def:anchored`."

Formalization: for the linked set `A ⊆ V(D)` to which anchoring refers (standing hypothesis of
`thm:core`, "anchoring refers to the linked set `A` of the statement", and of `item_H1`), pair linkages
`C` (anchored with respect to `A`) and linkages `𝒢'_p` of `D'` from `S⁺_p` to `S⁻_p` of order `d'`
(`p ∈ J`), the image `𝒢_p = f(𝒢'_p)` is a `Dep_x`-`Arr_y`-linkage of `D`
of order `d'`, with `st(𝒢_p) ⊆ st(𝓒_p)` and `en(𝒢_p) ⊆ en(𝓒_p)`, whose paths meet `𝕏` only at their
ends (every vertex in `𝕏` is the first or the last vertex), and which is anchored. -/
def thm_core.part_core_3.image : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (n g : ℕ) (N : NodeSystem V n)
    (J : Finset (Fin n × Fin n)) (C : Fin n × Fin n → Finset (List V)),
    A ⊆ D.verts → IsLinkedSet D A → IsNodeSystem D N → IsPairLinkages D A N J g C →
  ∀ (d' : ℕ) (G' : Fin n × Fin n → Finset (List (RVert V))),
    (∀ p ∈ J, IsXYLinkage (coreRouting D N J C) (startCopies (C p)) (endCopies (C p)) (G' p) ∧
      (G' p).card = d') →
    ∀ p ∈ J,
      IsXYLinkage D (N.dep p.1) (N.arr p.2) (mapPaths RVert.base (G' p)) ∧
      (mapPaths RVert.base (G' p)).card = d' ∧
      starts (mapPaths RVert.base (G' p)) ⊆ starts (C p) ∧
      ends (mapPaths RVert.base (G' p)) ⊆ ends (C p) ∧
      (∀ R ∈ mapPaths RVert.base (G' p), ∀ v ∈ R, v ∈ N.XX → StartsAt R v ∨ EndsAt R v) ∧
      IsAnchored D A (mapPaths RVert.base (G' p))

/-- Proof of `thm:core`, part 4 (main.tex lines 6435-6438): "Suppose first that `(x,y)` and `(x',y')` form
a dense pair, and let `𝒯 = 𝒢'_{xy}` and `𝒱 = 𝒢'_{x'y'}`. By (a) with `I₁ = {x,x'}` and `I₂ = {y,y'}`, the
map `f` is an isomorphism from `D'(𝒯 ∪ 𝒱)` onto `D(𝒢_{xy} ∪ 𝒢_{x'y'})`, so at least
`θd'^2 = θ|𝒯||𝒱|` pairs in `𝒯 × 𝒱` meet. By part 3, the paths of `𝒯` and of `𝒱` are shortest
`S⁺_{xy}`-`S⁻_{xy}`-paths and shortest `S⁺_{x'y'}`-`S⁻_{x'y'}`-paths, respectively, for the same length
`ω`. Therefore, by `lem:shortest` (i), the paths of `𝒯`, which start in `S⁺_{xy}`, are
`d_ω(S⁺_{xy},·)`-tight, and the paths of `𝒱`, which end in `S⁻_{x'y'}`, are `d_ω(·,S⁻_{x'y'})`-tight."

Formalization: in the setting after part 3 (a vertex length `ω` of `D'` and, for `p ∈ J`, linkages
`𝒢'_p` of order `d'` of shortest `S⁺_p`-`S⁻_p`-paths), for a dense pair `p = (x,y)`, `p' = (x',y')` of
the images `𝒢_q = f(𝒢'_q)` (any `θ`): at least `θ|𝒯||𝒱|` pairs of `𝒯 × 𝒱` meet; every path of `𝒯` is
`d_ω(S⁺_{xy},·)`-tight (`IsPhiTightPath`) and starts in `S⁺_{xy}`; every path of `𝒱` is
`d_ω(·,S⁻_{x'y'})`-tight (`IsPsiTightPath`) and ends in `S⁻_{x'y'}`. -/
def thm_core.part_core_4.transfer : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (n g : ℕ) (N : NodeSystem V n)
    (J : Finset (Fin n × Fin n)) (C : Fin n × Fin n → Finset (List V)),
    IsNodeSystem D N → IsPairLinkages D A N J g C →
  ∀ (ω : RVert V → ℝ) (d' : ℕ) (G' : Fin n × Fin n → Finset (List (RVert V))),
    IsVertexLength (coreRouting D N J C) ω →
    (∀ p ∈ J, IsXYLinkage (coreRouting D N J C) (startCopies (C p)) (endCopies (C p)) (G' p) ∧
      (G' p).card = d' ∧
      ∀ Q ∈ G' p, IsShortestST (coreRouting D N J C) ω (startCopies (C p)) (endCopies (C p)) Q) →
  ∀ (θ : ℝ) (p p' : Fin n × Fin n),
    IsDensePair J (fun q => mapPaths RVert.base (G' q)) θ d' p p' →
    θ * ((G' p).card : ℝ) * ((G' p').card : ℝ) ≤ ((meetPairs (G' p) (G' p')).card : ℝ) ∧
    (∀ R ∈ G' p, IsPhiTightPath (coreRouting D N J C) ω (startCopies (C p)) R ∧
      ∃ s ∈ startCopies (C p), StartsAt R s) ∧
    (∀ R ∈ G' p', IsPsiTightPath (coreRouting D N J C) ω (endCopies (C p')) R ∧
      ∃ t ∈ endCopies (C p'), EndsAt R t)

/-- Proof of `thm:core`, part 4 (main.tex lines 6439-6444): "We now apply `thm:gdl` in `G = D'` with the
length `ω`, with `S⁺_{xy}` and `S⁻_{x'y'}` in the roles of `S` and `T`, with the linkages `𝒯` and `𝒱`,
and with the parameters `w₀`, `L`, and `θ` of `tab:params`. The remaining hypotheses hold, since
`w₀ ≥ 1`, `L ≥ 3`, `1/θ` is an integer, and `|𝒯| = |𝒱| = d' = h_A ≥ n_A`. ... This lemma gives us a path
of well-linked sets of width `w₀` and length `L-2 = ℓ+2` in `D'(𝒯 ∪ 𝒱)` that is entered along some
`𝒴' ∈ {𝒯,𝒱}` and missed by the other. In particular, (D1) of `def:entered` holds for `𝒴'`. We denote
the clusters of this path by `S₁,…,S_{ℓ+3}` and its linkages by `𝒫₁,…,𝒫_{ℓ+2}`."

Formalization: stated for any digraph `G` in the role of `D'`, with `S, T ⊆ V(G)`, a vertex length `ω`,
a linkage `𝒯` of `d_ω(S,·)`-tight paths starting in `S` and a linkage `𝒱` of `d_ω(·,T)`-tight paths
ending in `T`, both of order `d'`, with at least `θ|𝒯||𝒱|` meeting pairs, for the parameters `θ`, `d'` of
`tab:params` (`k, w, ℓ ≥ 1`): the conclusion of `thm:gdl` at `(w₀, L, θ) = (4w, ℓ+4, θ)`, and, in
particular, a path of well-linked sets `q` of width `4w` in `D'(𝒯 ∪ 𝒱)` with clusters
`q.S 1, …, q.S (ℓ+3)` and a linkage `𝒴' ∈ {𝒯, 𝒱}` for which (D1) holds. The tacit fact `θ ≤ 1`
(needed by `thm:gdl`) is part of what this step checks. -/
def thm_core.part_core_4.gdl : Prop :=
  ∀ k w ℓ : ℕ, 1 ≤ k → 1 ≤ w → 1 ≤ ℓ →
  ∀ (U : Type) [DecidableEq U] (G : Digraph U) (ω : U → ℝ) (S T : Finset U)
    (𝒯 𝒱 : Finset (List U)),
    IsVertexLength G ω → S ⊆ G.verts → T ⊆ G.verts →
    IsLinkage G 𝒯 → (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) →
    IsLinkage G 𝒱 → (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) →
    𝒯.card = stage1DPrime k w ℓ → 𝒱.card = stage1DPrime k w ℓ →
    stage1Theta k * 𝒯.card * 𝒱.card ≤ (meetPairs 𝒯 𝒱).card →
    HasEnteredEither (linkGraph (𝒯 ∪ 𝒱)) (stage1W0 w) (stage1L ℓ - 2) 𝒯 𝒱 ∧
    ∃ (q : WLData U) (𝒴 : Finset (List U)), (𝒴 = 𝒯 ∨ 𝒴 = 𝒱) ∧
      IsWLPath (linkGraph (𝒯 ∪ 𝒱)) q (4 * w) 1 (ℓ + 3) ∧ EnteredD1 q (4 * w) 1 (ℓ + 3) 𝒴

/-- Proof of `thm:core`, part 4 (main.tex lines 6445-6447): "By (a), the image of this path of
well-linked sets under `f` is a path of well-linked sets in `D` of width `w₀ = 4w` and length `ℓ+2`, whose
clusters and linkages we still denote by `S_i` and `𝒫_i`. Let `f(𝒴') = {f(R') | R' ∈ 𝒴'}`. Then (D1)
holds for this path and `f(𝒴')`, and, since `f(𝒴') ∈ {𝒢_{xy}, 𝒢_{x'y'}}`, this linkage is anchored by
part 3."

Formalization: in the setting after part 3 (the linked set `A ⊆ V(D)` of `thm:core`, linkages `𝒢'_q` of
`D'` from `S⁺_q` to `S⁻_q` of order `d'` for `q ∈ J`), for `p = (x,y), p' = (x',y') ∈ J` on four distinct
nodes, a path of well-linked sets `q`
of width `4w` in `D'(𝒯 ∪ 𝒱)` (`𝒯 = 𝒢'_p`, `𝒱 = 𝒢'_{p'}`) with clusters `1, …, ℓ+3`, and
`𝒴' ∈ {𝒯, 𝒱}` with (D1): the image `f(q)` is a path of well-linked sets of width `4w` in `D` with the
same cluster indices, (D1) holds for `f(q)` and `f(𝒴')`, `f(𝒴')` is `𝒢_p` or `𝒢_{p'}`, and `f(𝒴')` is
anchored (with respect to `A`). -/
def thm_core.part_core_4.image_path : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (n g : ℕ) (N : NodeSystem V n)
    (J : Finset (Fin n × Fin n)) (C : Fin n × Fin n → Finset (List V)),
    A ⊆ D.verts → IsLinkedSet D A → IsNodeSystem D N → IsPairLinkages D A N J g C →
  ∀ (d' : ℕ) (G' : Fin n × Fin n → Finset (List (RVert V))),
    (∀ p ∈ J, IsXYLinkage (coreRouting D N J C) (startCopies (C p)) (endCopies (C p)) (G' p) ∧
      (G' p).card = d') →
  ∀ p p' : Fin n × Fin n, p ∈ J → p' ∈ J → [p.1, p.2, p'.1, p'.2].Nodup →
  ∀ (w ℓ : ℕ) (q : WLData (RVert V)) (𝒴 : Finset (List (RVert V))), (𝒴 = G' p ∨ 𝒴 = G' p') →
    IsWLPath (linkGraph (G' p ∪ G' p')) q (4 * w) 1 (ℓ + 3) →
    EnteredD1 q (4 * w) 1 (ℓ + 3) 𝒴 →
    IsWLPath D (q.map RVert.base) (4 * w) 1 (ℓ + 3) ∧
    EnteredD1 (q.map RVert.base) (4 * w) 1 (ℓ + 3) (mapPaths RVert.base 𝒴) ∧
    (mapPaths RVert.base 𝒴 = mapPaths RVert.base (G' p) ∨
      mapPaths RVert.base 𝒴 = mapPaths RVert.base (G' p')) ∧
    IsAnchored D A (mapPaths RVert.base 𝒴)

/-- Proof of `thm:core`, part 4 (main.tex lines 6448-6449): "Hence, we may apply `lem:return` with
`m = ℓ+3 ≥ 3` to this path and to `f(𝒴')`, since `W = 4w = w₀` and, as noted in that lemma, its
hypothesis on `A(S₁)` and `B(S_{ℓ+3})` follows from (D1). By this lemma, a consistent restriction of
`S₂,…,S_{ℓ+2}` with `𝒫₂,…,𝒫_{ℓ+1}` to width `w`, which exists by `rem:restrict`, is a good path of
well-linked sets of width `w` and length `ℓ` in `D`."

Formalization: for a linked set `A ⊆ V(D)`, a path `q` of well-linked sets of width `4w` in `D` with
clusters `q.S 1, …, q.S (ℓ+3)`, and an anchored linkage `𝒴` for which (D1) holds: there is a consistent
restriction `q'` of the clusters `S₂, …, S_{ℓ+2}` of `q` with the linkages `𝓟₂, …, 𝓟_{ℓ+1}` to width `w`
(`IsConsistentRestriction q q' (4w) w 2 (ℓ+2)`, "which exists by `rem:restrict`"), and it is a good path
of well-linked sets of width `w` in `D` with the clusters `S₂, …, S_{ℓ+2}`, that is, of length `ℓ`
(`IsGoodWLPath D q' w 2 (ℓ+2)`); and hence `D` contains a good path of well-linked sets of width `w` and
length `ℓ` (`HasGoodWLPath D w ℓ`, clusters renumbered from `0`). Here `m = ℓ + 3` and `m - 1 = ℓ + 2`.
The Lean name departs from the inventory identifier `thm_core.part_core_4.return`, because `return` is a
Lean keyword. -/
def thm_core.part_core_4.return_lemma : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V), A ⊆ D.verts → IsLinkedSet D A →
  ∀ w ℓ : ℕ, 1 ≤ w → 1 ≤ ℓ →
  ∀ (q : WLData V) (𝒴 : Finset (List V)),
    IsWLPath D q (4 * w) 1 (ℓ + 3) → IsAnchored D A 𝒴 → EnteredD1 q (4 * w) 1 (ℓ + 3) 𝒴 →
    (∃ q' : WLData V, IsConsistentRestriction q q' (4 * w) w 2 (ℓ + 2) ∧
      IsGoodWLPath D q' w 2 (ℓ + 2)) ∧
    HasGoodWLPath D w ℓ

/-- Proof of `thm:core`, part 5 (main.tex lines 6451-6453): "Suppose now that there is no dense pair. By
part 3, for each `(x,y) ∈ 𝒥`, the paths of `𝒢_{xy}` run from `Dep_x` to `Arr_y` and avoid all other
carriers of the node system of part 1."

Formalization: in the setting after part 3 (the linked set `A ⊆ V(D)` of `thm:core`, linkages `𝒢'_q` as
in `thm_core.part_core_3.image`), for every `p = (x,y) ∈ J` and every path `R` of
`𝒢_p = f(𝒢'_p)`: `R` starts in `Dep_x`, ends in `Arr_y`, and has no vertex in the carrier `D_h` of any
node `h ∉ {x, y}`. (The case hypothesis "no dense pair" is not needed for this conclusion.) -/
def thm_core.part_core_5.avoid : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (n g : ℕ) (N : NodeSystem V n)
    (J : Finset (Fin n × Fin n)) (C : Fin n × Fin n → Finset (List V)),
    A ⊆ D.verts → IsLinkedSet D A → IsNodeSystem D N → IsPairLinkages D A N J g C →
  ∀ (d' : ℕ) (G' : Fin n × Fin n → Finset (List (RVert V))),
    (∀ p ∈ J, IsXYLinkage (coreRouting D N J C) (startCopies (C p)) (endCopies (C p)) (G' p) ∧
      (G' p).card = d') →
    ∀ p ∈ J, ∀ R ∈ mapPaths RVert.base (G' p),
      IsXYPath (N.dep p.1) (N.arr p.2) R ∧
      ∀ h : Fin n, h ≠ p.1 → h ≠ p.2 → Disjoint R.toFinset (N.carrier h).verts

/-- Proof of `thm:core`, part 5 (main.tex lines 6454-6455): "For any two non-incident arcs of `H₃`, the
corresponding pairs in `𝒥` lie on four distinct nodes and do not form a dense pair. Hence, since
`θ = 1/(4096k_H)`, fewer than `θd'^2 ≤ d'^2/(128k_H)` pairs of their paths meet."

Formalization: for an assignment `α`, a map `x` injective on `V(H₃)`, and any family `𝒢_p` (`p ∈ 𝒥`)
without a dense pair (for the parameters `θ`, `d'` of `tab:params` at `k = k_H`): for non-incident
arcs `a = pq`, `b = p'q'` of `H₃`, the nodes `x_p, x_q, x_{p'}, x_{q'}` are distinct, fewer than `θd'^2`
pairs of `𝒢_{x_p x_q} × 𝒢_{x_{p'} x_{q'}}` meet, and `θd'^2 ≤ d'^2/(128 k_H)` (real numbers). The
parameter inequality is grouped with this step. -/
def thm_core.part_core_5.sparse : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W), H.verts.Nonempty →
  ∀ (α : SubcubicAssignment H) (w ℓ : ℕ), 1 ≤ w → 1 ≤ ℓ →
  ∀ (V : Type) [DecidableEq V] (x : W × ℕ → Fin (stage1N (kH H))), Set.InjOn x (H3 H α).verts →
  ∀ G : Fin (stage1N (kH H)) × Fin (stage1N (kH H)) → Finset (List V),
    (¬ ∃ p p', IsDensePair (coreJ H α x) G (stage1Theta (kH H)) (stage1DPrime (kH H) w ℓ) p p') →
    ∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b →
      [x a.1, x a.2, x b.1, x b.2].Nodup ∧
      ((meetPairs (G (x a.1, x a.2)) (G (x b.1, x b.2))).card : ℝ) <
        stage1Theta (kH H) * (stage1DPrime (kH H) w ℓ : ℝ) ^ 2 ∧
      stage1Theta (kH H) * (stage1DPrime (kH H) w ℓ : ℝ) ^ 2 ≤
        (stage1DPrime (kH H) w ℓ : ℝ) ^ 2 / (128 * (kH H : ℝ))

/-- Proof of `thm:core`, part 5 (main.tex line 6456): "Therefore, we may apply `cor:weight` with `d = d'`
to the digraph `H₃`, the injection of part 1, and the sets `𝓡_{pq} = 𝒢_{x_p x_q}` for `pq ∈ E(H₃)`, and
we obtain an `H`-expansion."

Formalization: for a node system `N` of `D` on `n` nodes, an injection `x` of `V(H₃)` into the nodes, and
linkages `𝒢_p` (`p ∈ 𝒥`) such that the routes `𝓡_a = 𝒢_{x_p x_q}` satisfy the hypotheses of
`cor:weight` with `d = d'` (as provided by `thm_core.part_core_5.avoid`, part 3 and
`thm_core.part_core_5.sparse`): `D` contains an `H`-expansion. -/
def thm_core.part_core_5.weight : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W), H.verts.Nonempty →
  ∀ (α : SubcubicAssignment H) (w ℓ : ℕ), 1 ≤ w → 1 ≤ ℓ →
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (N : NodeSystem V (stage1N (kH H))),
    IsNodeSystem D N →
  ∀ x : W × ℕ → Fin (stage1N (kH H)), Set.InjOn x (H3 H α).verts →
  ∀ G : Fin (stage1N (kH H)) × Fin (stage1N (kH H)) → Finset (List V),
    IsEmbedRoutes D N (H3 H α).arcs x (fun a => G (x a.1, x a.2)) (stage1DPrime (kH H) w ℓ) →
    (∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b →
      ((meetPairs (G (x a.1, x a.2)) (G (x b.1, x b.2))).card : ℝ) <
        stage1Theta (kH H) * (stage1DPrime (kH H) w ℓ : ℝ) ^ 2 ∧
      stage1Theta (kH H) * (stage1DPrime (kH H) w ℓ : ℝ) ^ 2 ≤
        (stage1DPrime (kH H) w ℓ : ℝ) ^ 2 / (128 * (kH H : ℝ))) →
    HasExpansion H D

/-! ### The proof of `thm:main` -/

/-- Proof of `thm:main` (main.tex lines 6461-6463): "Let `D` be a digraph of directed treewidth at least
`t_P(k_H,w,ℓ)`, as defined in row (P7) of `tab:params`. Since `N ≥ 4` by `lem:prep-size`,
`prop:linked-path` shows that `D` contains a path `P` and a linked set `A ⊆ V(P)` with `|A| = N`."

Formalization: for all integers `k, w, ℓ ≥ 1` and every digraph `D` with `dtw(D) ≥ t_P(k,w,ℓ)`, there
are a path `P` of `D` and a linked set `A` of `D` with `A ⊆ V(P)` and `|A| = N`. -/
def thm_main.linked : Prop :=
  ∀ k w ℓ : ℕ, 1 ≤ k → 1 ≤ w → 1 ≤ ℓ →
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), tP k w ℓ ≤ dtw D →
    ∃ (P : List V) (A : Finset V), IsPath D P ∧ A ⊆ P.toFinset ∧ IsLinkedSet D A ∧
      A.card = stage1NN k w ℓ

/-- (`eq:stage1-bound`), proof of `thm:main` (main.tex lines 6465-6468): "Moreover, we have
`t_P(k_H,w,ℓ) = 3(N+1)(⌊N/2⌋+1) - 4 ≤ 6N²`."

Formalization: integer arithmetic, for `k, w, ℓ ≥ 1` (the equality is row (P7)). -/
def eq_stage1_bound : Prop :=
  ∀ k w ℓ : ℕ, 1 ≤ k → 1 ≤ w → 1 ≤ ℓ →
    tP k w ℓ = 3 * ((stage1NN k w ℓ : ℤ) + 1) * (((stage1NN k w ℓ / 2 : ℕ) : ℤ) + 1) - 4 ∧
    tP k w ℓ ≤ 6 * (stage1NN k w ℓ : ℤ) ^ 2

/-- Proof of `thm:main` (main.tex line 6469): "Using `lem:prep-size`, we see that the entries of
`tab:params` are polynomially bounded in `k_H, w, ℓ`, and hence so is `t_P`."

Formalization: there are natural numbers `C` and `e` such that, for all integers `k, w, ℓ ≥ 1`, each
entry of `tab:params` (`n`, `θ`, `w₀`, `L`, `n_A`, `h_A`, `d'`, `g`, `N`) and `t_P` is at most
`C (kwℓ)^e` (as real numbers); see `thm_main` for this reading of "polynomially bounded". -/
def thm_main.poly : Prop :=
  ∃ C e : ℕ, ∀ k w ℓ : ℕ, 1 ≤ k → 1 ≤ w → 1 ≤ ℓ →
    (stage1N k : ℝ) ≤ C * ((k : ℝ) * w * ℓ) ^ e ∧
    stage1Theta k ≤ C * ((k : ℝ) * w * ℓ) ^ e ∧
    (stage1W0 w : ℝ) ≤ C * ((k : ℝ) * w * ℓ) ^ e ∧
    (stage1L ℓ : ℝ) ≤ C * ((k : ℝ) * w * ℓ) ^ e ∧
    stage1NA k w ℓ ≤ C * ((k : ℝ) * w * ℓ) ^ e ∧
    stage1HA k w ℓ ≤ C * ((k : ℝ) * w * ℓ) ^ e ∧
    (stage1DPrime k w ℓ : ℝ) ≤ C * ((k : ℝ) * w * ℓ) ^ e ∧
    (stage1G k w ℓ : ℝ) ≤ C * ((k : ℝ) * w * ℓ) ^ e ∧
    (stage1NN k w ℓ : ℝ) ≤ C * ((k : ℝ) * w * ℓ) ^ e ∧
    (tP k w ℓ : ℝ) ≤ C * ((k : ℝ) * w * ℓ) ^ e

/-! ### The proof of `thm:stage1` -/

/-- Well-definedness of `t_P(w,ℓ)` (main.tex line 6321, with `def:Hwl`, line 3755: "We fix bijections
`χ_j` ... All statements below hold for every choice of these bijections"): the number
`t_P(k_{H(w,ℓ)},w,ℓ)` does not depend on the choice of the bijections, because `k_{H(w,ℓ)}` does not
(`thm_stage1.kH_count`). -/
def thm_stage1.tP_wd : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 1 ≤ ℓ → ∀ σ : ℕ → Equiv.Perm (Fin w), tP (kH (Hwl w ℓ σ)) w ℓ = tPwl w ℓ

/-- Proof of `thm:stage1` (main.tex lines 6473-6474): "We apply `thm:main` with `H = H(w,ℓ)`. By
`lem:read-path`, an `H`-expansion contains a good path of width `w` and length `ℓ`, so in both outcomes
`D` contains a good path of well-linked sets of width `w` and length `ℓ`." -/
def thm_stage1.good_path : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 1 ≤ ℓ →
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), tPwl w ℓ ≤ dtw D → HasGoodWLPath D w ℓ

/-- Proof of `thm:stage1` (main.tex lines 6476-6477): "For the bound, we evaluate the parameters of
`tab:params` and `tab:prep-params` with `L = ℓ+4`. By `def:Hwl`, we have
`k_H = 2(ℓ+1)w + (ℓ+2)w² + ℓw ≥ (3ℓ+2)w ≥ wL`, and `k_H ≤ 8w²ℓ` by (`eq:Hwl-count`)."

Formalization: for `w, ℓ ≥ 1` and every choice `σ` of the bijections, `k_H = kH (Hwl w ℓ σ)`
satisfies the displayed equality and the three inequalities (natural numbers, `L = ℓ + 4`). The Lean
name departs from the inventory identifier `thm_stage1.kH`, which would clash with the definition
`Paper.Defs.kH` inside the namespace `thm_stage1`. -/
def thm_stage1.kH_count : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 1 ≤ ℓ → ∀ σ : ℕ → Equiv.Perm (Fin w),
    kH (Hwl w ℓ σ) = 2 * (ℓ + 1) * w + (ℓ + 2) * w ^ 2 + ℓ * w ∧
    (3 * ℓ + 2) * w ≤ kH (Hwl w ℓ σ) ∧ w * (ℓ + 4) ≤ (3 * ℓ + 2) * w ∧
    kH (Hwl w ℓ σ) ≤ 8 * w ^ 2 * ℓ

/-- Proof of `thm:stage1` (main.tex lines 6478-6482): "Since `n = 2^{14}k_H`, `w₀ = 4w`, and `k_H ≥ wL`,
we obtain, by evaluating the maximum that defines `a` in (`eq:dense-params`) and then using
(`eq:gamma`), `γ₀ = 2^{74}k_H³L⁴`, `a(θ) = 2^{14}k_H`."

Formalization: for integers `k, w, ℓ ≥ 1` with `k ≥ w(ℓ+4)` (the step uses only these properties of
`k = k_H`): at `δ₀ = 1/(2n)` (row (R1) of `tab:prep-params`) the maximum is `a(4w,δ₀) = 2^{17}k`
(evaluation of the maximum), `γ(4w,δ₀) = 2^{74}k³L⁴` and hence `γ₀ = 2^{74}k³L⁴` (`prepGamma0`, a natural
number); and `a(θ) = a(w₀,θ) = 2^{14}k`, with `L = ℓ + 4`. -/
def thm_stage1.gamma0_a : Prop :=
  ∀ k w ℓ : ℕ, 1 ≤ k → 1 ≤ w → 1 ≤ ℓ → w * (ℓ + 4) ≤ k →
    densA (4 * w) (ℓ + 4) (prepDelta0 (stage1N k)) = 2 ^ 17 * (k : ℝ) ∧
    densGamma (4 * w) (ℓ + 4) (prepDelta0 (stage1N k)) = 2 ^ 74 * (k : ℝ) ^ 3 * ((ℓ : ℝ) + 4) ^ 4 ∧
    prepGamma0 (stage1N k) w ℓ = 2 ^ 74 * k ^ 3 * (ℓ + 4) ^ 4 ∧
    densA (stage1W0 w) (stage1L ℓ) (stage1Theta k) = 2 ^ 14 * (k : ℝ)

/-- Proof of `thm:stage1` (main.tex lines 6483-6487): "Hence, by (`eq:gdl-params`), we have
`d' = 2^{409}k_H^{18}w³L^{28}`, `g = 2^{423}k_H^{19}w³L^{28}`."

Formalization: under the hypotheses of `thm_stage1.gamma0_a`: `h_A = 2^{409}k^{18}w³L^{28}` (real), and
the natural numbers `d'` and `g` have the displayed values, with `L = ℓ + 4`. -/
def thm_stage1.dprime_g : Prop :=
  ∀ k w ℓ : ℕ, 1 ≤ k → 1 ≤ w → 1 ≤ ℓ → w * (ℓ + 4) ≤ k →
    stage1HA k w ℓ = 2 ^ 409 * (k : ℝ) ^ 18 * (w : ℝ) ^ 3 * ((ℓ : ℝ) + 4) ^ 28 ∧
    stage1DPrime k w ℓ = 2 ^ 409 * k ^ 18 * w ^ 3 * (ℓ + 4) ^ 28 ∧
    stage1G k w ℓ = 2 ^ 423 * k ^ 19 * w ^ 3 * (ℓ + 4) ^ 28

/-- Proof of `thm:stage1` (main.tex lines 6488-6492): "Since `w²γ₀² ≤ d' ≤ g` and `g ≥ n`, we have
`m = 2g` and `r = 8(n+g)N_I ≤ 2^{12}nγ₀g² ≤ 2^{946}k_H^{42}w⁶L^{60}`."

Formalization: under the hypotheses of `thm_stage1.gamma0_a`, with `n = stage1N k`, `g = stage1G k w ℓ`,
`γ₀ = prepGamma0 n w ℓ`, `m = prepM n g w ℓ`, `N_I = prepNI n g w ℓ`, `r = prepR n g w ℓ` (rows (R1)-(R3)
of `tab:prep-params`) and `L = ℓ + 4`: the displayed inequalities and equalities, in natural numbers. -/
def thm_stage1.m_r : Prop :=
  ∀ k w ℓ : ℕ, 1 ≤ k → 1 ≤ w → 1 ≤ ℓ → w * (ℓ + 4) ≤ k →
    w ^ 2 * prepGamma0 (stage1N k) w ℓ ^ 2 ≤ stage1DPrime k w ℓ ∧
    stage1DPrime k w ℓ ≤ stage1G k w ℓ ∧ stage1N k ≤ stage1G k w ℓ ∧
    prepM (stage1N k) (stage1G k w ℓ) w ℓ = 2 * stage1G k w ℓ ∧
    prepR (stage1N k) (stage1G k w ℓ) w ℓ =
      8 * (stage1N k + stage1G k w ℓ) * prepNI (stage1N k) (stage1G k w ℓ) w ℓ ∧
    prepR (stage1N k) (stage1G k w ℓ) w ℓ ≤
      2 ^ 12 * stage1N k * prepGamma0 (stage1N k) w ℓ * stage1G k w ℓ ^ 2 ∧
    2 ^ 12 * stage1N k * prepGamma0 (stage1N k) w ℓ * stage1G k w ℓ ^ 2 ≤
      2 ^ 946 * k ^ 42 * w ^ 6 * (ℓ + 4) ^ 60

/-- Proof of `thm:stage1` (main.tex lines 6493-6497): "Substituting this bound into (`eq:prep-size`), and
then using `k_H ≤ 8w²ℓ`, we obtain `N ≤ 2^{23913}k_H^{1050}w^{156}L^{1532} ≤
2^{27063}w^{2256}ℓ^{1050}L^{1532}`."

Formalization: for integers `k, w, ℓ ≥ 1` with `w(ℓ+4) ≤ k ≤ 8w²ℓ` (the properties of `k = k_H` that the
step uses), in natural numbers with `L = ℓ + 4`. The Lean name departs from the inventory identifier
`thm_stage1.N`: a declaration `thm_stage1.N` would be in scope as `N` in the bodies of the other
declarations `thm_stage1.*`, where `N` names the parameter of row (P6). -/
def thm_stage1.N_bound : Prop :=
  ∀ k w ℓ : ℕ, 1 ≤ k → 1 ≤ w → 1 ≤ ℓ → w * (ℓ + 4) ≤ k → k ≤ 8 * w ^ 2 * ℓ →
    stage1NN k w ℓ ≤ 2 ^ 23913 * k ^ 1050 * w ^ 156 * (ℓ + 4) ^ 1532 ∧
    2 ^ 23913 * k ^ 1050 * w ^ 156 * (ℓ + 4) ^ 1532 ≤
      2 ^ 27063 * w ^ 2256 * ℓ ^ 1050 * (ℓ + 4) ^ 1532

/-- Proof of `thm:stage1` (main.tex line 6498): "Squaring this bound and using (`eq:stage1-bound`), we
conclude that `t_P(w,ℓ) ≤ 6N² ≤ 6·2^{54126}w^{4512}ℓ^{2100}(ℓ+4)^{3064}`, as stated."

Formalization: for `w, ℓ ≥ 1`, with `N = stage1NN k_{H(w,ℓ)} w ℓ` (for the `H(w,ℓ)` of `tPwl`), the two
inequalities in `ℤ`. -/
def thm_stage1.final : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 1 ≤ ℓ →
    tPwl w ℓ ≤ 6 * (stage1NN (kH (Hwl w ℓ (fun _ => 1))) w ℓ : ℤ) ^ 2 ∧
    6 * (stage1NN (kH (Hwl w ℓ (fun _ => 1))) w ℓ : ℤ) ^ 2 ≤
      6 * 2 ^ 54126 * (w : ℤ) ^ 4512 * (ℓ : ℤ) ^ 2100 * ((ℓ : ℤ) + 4) ^ 3064

end Paper.Statements
