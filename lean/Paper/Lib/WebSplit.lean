import Paper.Defs.Intro
import Paper.Lib.Walks
import Paper.Lib.Linkages

/-!
# Split webs and arc-cut certificates

Helpers for the claims about Question 6.4 of [HKMM26b] (lines 328-330). None of these statements is
a claim of the paper.

Use in the proofs. The proof of `Paper.Statements.sec_intro.webs_questions.q64_remark` follows the
argument of line 330 and uses the split webs of this file (`IsSplitWeb`, `IsSplitWeb.isTwoHorizontalWeb`,
`outArcs`, `card_image_of_pairwise_disjoint`, `isLinkage_image`), through `Paper.Lib.WebGrid61` (the web
of [HKMM26b, Observation 6.1]) and `Paper.Lib.WebMinimal` (the lifting of the web together with the
minimality of its horizontal paths). The arc-cut certificates (`HasCutCert`, `HasSplitWebCert` and the
lemmas about them, with `Paper.Lib.WebContract.HasSplitWebCert.of_isButterflyMinor` and
`Paper.Lib.WebGrid.cylGrid_hasSplitWebCert`) form a second route to the weak minimality of a web in a
digraph that contains a cylindrical grid as a butterfly minor, without [HKMM26b, Observation 2.6] and
without the minimality of line 330. No proof uses this route; it is kept with its numerical check
(`tools/intro_q64_webs.py`).

A `2`-horizontal web of [HKMM26b] decomposes every path into two pieces that share a junction vertex,
and weak minimality asks for separators of vertices. Neither form is convenient to lift from a
butterfly minor to the digraph that contains it. We use a stronger form of both:

* a *split web* (`IsSplitWeb`) gives every horizontal path `H_i = H¹_i ++ H²_i` and every vertical path
  `V_j = V¹_j ++ V²_j` as the concatenation of two non-empty lists without common vertex, with the
  conditions `V¹_j ∩ H²_i ≠ ∅`, `V²_j ∩ H_i ⊆ H¹_i` and `V²_j ∩ H¹_i ≠ ∅`;
* an *arc-cut certificate* of size `c` (`HasCutCert`) gives, for every split `H_i = L₁ ++ L₂` at an arc
  `e` that is not an arc of a vertical path, a set `S` of vertices that contains `V(L₁)` and misses
  `V(L₂)`, such that at most `c` arcs of the union of all paths leave `S`.

`IsSplitWeb.toHKMM` (and `HasSplitWebCert.toHKMM`) converts them into a `2`-horizontal web
(`IsTwoHorizontalWebHKMM26b`) with the same numbers of paths whose horizontal linkage is weakly
`c`-minimal with respect to its vertical paths (`IsWeaklyMinimalHKMM26b`): the junction vertex of
the decomposition of `H_i` is the last vertex of `H¹_i`, that of `V_j` the first vertex of `V²_j`;
the separator of weak minimality is the set of tails of the arcs other than `e` that leave `S`.

The two lemmas that complete the certificate route are stated, not proved, here (they are proved in
`Paper.Lib.WebContract` and `Paper.Lib.WebGrid`):

```
-- LIFT: split webs with arc-cut certificates lift from a butterfly minor.
theorem Paper.Lib.WebContract.HasSplitWebCert.of_isButterflyMinor {V W : Type} [DecidableEq V]
    [DecidableEq W] {M : Digraph W} {D : Digraph V} {a b c : ℕ} (hM : IsButterflyMinor M D)
    (h : Paper.Lib.WebSplit.HasSplitWebCert M a b c) : Paper.Lib.WebSplit.HasSplitWebCert D a b c

-- GRID: the cylindrical grid of order `k` has a split web with `h'` horizontal and `v'` vertical
-- paths and an arc-cut certificate of size `h'`.
theorem Paper.Lib.WebGrid.cylGrid_hasSplitWebCert (h' v' k : ℕ) (h1 : 1 ≤ h') (h2 : 1 ≤ v')
    (h3 : 2 * v' ≤ k) (h4 : h' + v' ≤ k) :
    Paper.Lib.WebSplit.HasSplitWebCert (cylGrid k) h' v' h'
```
-/

namespace Paper.Lib.WebSplit

open Paper.Defs Paper.Lib

variable {V : Type} [DecidableEq V]

/-! ### Definitions -/

/-- The arcs traversed by the lists of a family indexed by `Fin b`. -/
def famArcs {b : ℕ} (W : Fin b → List V) : Finset (V × V) :=
  Finset.univ.biUnion fun j => (listArcs (W j)).toFinset

/-- The arcs traversed by the lists of two families: the arc set of the union of the paths. -/
def unionArcs {a b : ℕ} (H : Fin a → List V) (W : Fin b → List V) : Finset (V × V) :=
  famArcs H ∪ famArcs W

/-- The arcs of `A` that leave the vertex set `S` (tail in `S`, head outside `S`). -/
def outArcs (A : Finset (V × V)) (S : Finset V) : Finset (V × V) :=
  A.filter fun f => f.1 ∈ S ∧ f.2 ∉ S

/-- A *split web* in `D` with `a` horizontal and `b` vertical paths: lists `H1 i`, `H2 i` (`i < a`)
and `V1 j`, `V2 j` (`j < b`) such that
* every `H1 i ++ H2 i` and every `V1 j ++ V2 j` is a path of `D`, and all pieces are non-empty;
* distinct horizontal paths are disjoint, and distinct vertical paths are disjoint;
* for all `i, j`: `V1 j` meets `H2 i`; every vertex of `V2 j` on `H1 i ++ H2 i` lies on `H1 i`;
  `V2 j` meets `H1 i`.
Since a path has no repeated vertex, the two pieces of a path have no common vertex. -/
def IsSplitWeb (D : Digraph V) {a b : ℕ} (H1 H2 : Fin a → List V) (V1 V2 : Fin b → List V) : Prop :=
  (∀ i, IsPath D (H1 i ++ H2 i) ∧ H1 i ≠ [] ∧ H2 i ≠ []) ∧
  (∀ j, IsPath D (V1 j ++ V2 j) ∧ V1 j ≠ [] ∧ V2 j ≠ []) ∧
  (∀ i i', i ≠ i' → Disjoint (H1 i ++ H2 i).toFinset (H1 i' ++ H2 i').toFinset) ∧
  (∀ j j', j ≠ j' → Disjoint (V1 j ++ V2 j).toFinset (V1 j' ++ V2 j').toFinset) ∧
  ∀ i j, (∃ x ∈ V1 j, x ∈ H2 i) ∧ (∀ x ∈ V2 j, x ∈ H1 i ++ H2 i → x ∈ H1 i) ∧
    (∃ x ∈ V2 j, x ∈ H1 i)

/-- An *arc-cut certificate* of size `c` for the horizontal lists `H` with respect to the vertical
lists `W`: for every `i` and every split `H i = L₁ ++ L₂` at the pair `(x, y)` (`x` the last entry of
`L₁`, `y` the first entry of `L₂`) that is not traversed by a list of `W`, there is a set `S` that
contains every entry of `L₁` and no entry of `L₂` such that at most `c` arcs of the union
(`unionArcs H W`) leave `S`. -/
def HasCutCert {a b : ℕ} (H : Fin a → List V) (W : Fin b → List V) (c : ℕ) : Prop :=
  ∀ i, ∀ L₁ L₂ : List V, H i = L₁ ++ L₂ → ∀ x y, L₁.getLast? = some x → L₂.head? = some y →
    (x, y) ∉ famArcs W → ∃ S : Finset V, (∀ z ∈ L₁, z ∈ S) ∧ (∀ z ∈ L₂, z ∉ S) ∧
      (outArcs (unionArcs H W) S).card ≤ c

/-- `D` has a split web with `a` horizontal and `b` vertical paths and an arc-cut certificate of
size `c` (for the paths `H1 i ++ H2 i` with respect to the paths `V1 j ++ V2 j`). -/
def HasSplitWebCert (D : Digraph V) (a b c : ℕ) : Prop :=
  ∃ (H1 H2 : Fin a → List V) (V1 V2 : Fin b → List V), IsSplitWeb D H1 H2 V1 V2 ∧
    HasCutCert (fun i => H1 i ++ H2 i) (fun j => V1 j ++ V2 j) c

/-! ### Basic facts -/

omit [DecidableEq V] in
/-- A walk from a vertex of `S` to a vertex outside `S` traverses an arc leaving `S`. -/
theorem exists_arc_leaving {D : Digraph V} {S : Finset V} :
    ∀ {P : List V} {u v : V}, IsWalk D P → P.head? = some u → P.getLast? = some v → u ∈ S →
      v ∉ S → ∃ a ∈ S, ∃ b, b ∉ S ∧ (a, b) ∈ D.arcs
  | [], _, _, _, hu, _, _, _ => by simp at hu
  | [x], u, v, _, hu, hv, huS, hvS => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    simp only [List.getLast?_singleton, Option.some.injEq] at hv
    subst hu; subst hv; exact absurd huS hvS
  | x :: y :: rest, u, v, hP, hu, hv, huS, hvS => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    have harc : (x, y) ∈ D.arcs := (isWalk_cons_cons.1 hP).1
    by_cases hy : y ∈ S
    · exact exists_arc_leaving (isWalk_cons_cons.1 hP).2 (by simp)
        (by rwa [List.getLast?_cons_cons] at hv) hy hvS
    · exact ⟨x, huS, y, hy, harc⟩

/-- Membership in `famArcs`: a pair traversed by one of the lists. -/
theorem mem_famArcs {b : ℕ} {W : Fin b → List V} {e : V × V} :
    e ∈ famArcs W ↔ ∃ j, e ∈ listArcs (W j) := by
  simp [famArcs]

/-- Membership in `outArcs`: an arc of `A` with tail in `S` and head outside `S`. -/
theorem mem_outArcs {A : Finset (V × V)} {S : Finset V} {e : V × V} :
    e ∈ outArcs A S ↔ e ∈ A ∧ e.1 ∈ S ∧ e.2 ∉ S := by
  simp [outArcs]

/-- A family of non-empty, pairwise disjoint lists is injective, so its image has one element per
index. -/
theorem card_image_of_pairwise_disjoint {n : ℕ} {F : Fin n → List V} (hne : ∀ i, F i ≠ [])
    (hdisj : ∀ i i', i ≠ i' → Disjoint (F i).toFinset (F i').toFinset) :
    (Finset.univ.image F).card = n := by
  rw [Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
  intro i i' h
  by_contra hii
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hne i)
  have h1 : x ∈ (F i).toFinset := List.mem_toFinset.2 hx
  have h2 : x ∈ (F i').toFinset := by rw [← h]; exact h1
  exact Finset.disjoint_left.1 (hdisj i i' hii) h1 h2

/-- The image of a family of paths of `D` that are pairwise disjoint is a linkage of `D`. -/
theorem isLinkage_image {n : ℕ} {D : Digraph V} {F : Fin n → List V} (hp : ∀ i, IsPath D (F i))
    (hdisj : ∀ i i', i ≠ i' → Disjoint (F i).toFinset (F i').toFinset) :
    IsLinkage D (Finset.univ.image F) := by
  refine ⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
    exact hp i
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    exact hdisj i i' (fun h => hne (by rw [h]))

/-- A pair traversed by a path `F j` of a family is an arc of the union of the image. -/
theorem mem_linkGraph_image_arcs {n : ℕ} {D : Digraph V} {F : Fin n → List V}
    (hp : ∀ j, IsPath D (F j)) {e : V × V} (he : e ∈ famArcs F) :
    e ∈ (linkGraph (Finset.univ.image F)).arcs := by
  obtain ⟨j, hj⟩ := mem_famArcs.1 he
  refine mem_linkGraph_arcs.2 ⟨F j, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  exact mem_listGraph_arcs.2 ⟨hj, IsWalk.fst_ne_snd (hp j).1 hj⟩

/-- An arc of the union of the image of a family is traversed by one of its lists. -/
theorem mem_famArcs_of_mem_linkGraph_image {n : ℕ} {F : Fin n → List V} {e : V × V}
    (he : e ∈ (linkGraph (Finset.univ.image F)).arcs) : e ∈ famArcs F := by
  obtain ⟨Q, hQ, he⟩ := mem_linkGraph_arcs.1 he
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hQ
  exact mem_famArcs.2 ⟨j, (mem_listGraph_arcs.1 he).1⟩

/-- The tail of a pair traversed by a list of the family is a vertex of the union of the image. -/
theorem fst_mem_linkVerts_image {n : ℕ} {F : Fin n → List V} {e : V × V} (he : e ∈ famArcs F) :
    e.1 ∈ linkVerts (Finset.univ.image F) := by
  obtain ⟨j, hj⟩ := mem_famArcs.1 he
  exact mem_linkVerts_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    (fst_mem_of_mem_listArcs hj)

/-! ### Monotonicity -/

/-- A split web of a subgraph `F` of `D` is a split web of `D`. -/
theorem IsSplitWeb.mono {F D : Digraph V} (hFD : F.IsSubgraph D) {a b : ℕ}
    {H1 H2 : Fin a → List V} {V1 V2 : Fin b → List V} (h : IsSplitWeb F H1 H2 V1 V2) :
    IsSplitWeb D H1 H2 V1 V2 :=
  ⟨fun i => ⟨IsPath.mono hFD (h.1 i).1, (h.1 i).2⟩, fun j => ⟨IsPath.mono hFD (h.2.1 j).1,
    (h.2.1 j).2⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- A certificate of size `c` is a certificate of every size `c' ≥ c`. -/
theorem HasCutCert.mono {a b c c' : ℕ} {H : Fin a → List V} {W : Fin b → List V}
    (h : HasCutCert H W c) (hc : c ≤ c') : HasCutCert H W c' := by
  intro i L₁ L₂ hL x y hx hy he
  obtain ⟨S, h1, h2, h3⟩ := h i L₁ L₂ hL x y hx hy he
  exact ⟨S, h1, h2, h3.trans hc⟩

/-- `HasSplitWebCert` passes from a subgraph to the digraph. -/
theorem HasSplitWebCert.mono {F D : Digraph V} (hFD : F.IsSubgraph D) {a b c : ℕ}
    (h : HasSplitWebCert F a b c) : HasSplitWebCert D a b c := by
  obtain ⟨H1, H2, V1, V2, hw, hc⟩ := h
  exact ⟨H1, H2, V1, V2, hw.mono hFD, hc⟩

/-- `HasSplitWebCert` is monotone in the size of the certificate. -/
theorem HasSplitWebCert.mono_size {D : Digraph V} {a b c c' : ℕ} (h : HasSplitWebCert D a b c)
    (hc : c ≤ c') : HasSplitWebCert D a b c' := by
  obtain ⟨H1, H2, V1, V2, hw, hcert⟩ := h
  exact ⟨H1, H2, V1, V2, hw, hcert.mono hc⟩

/-! ### Lemma A: conversion to the notions of [HKMM26b] -/

/-- A split web is a `2`-horizontal web of [HKMM26b] (Definition 4.7 with `c = 2`), with the
decompositions `H_i = H¹_i · (x :: H²_i)`, `x` the last vertex of `H¹_i`, and
`V_j = (V¹_j ++ [y]) · V²_j`, `y` the first vertex of `V²_j`. -/
theorem IsSplitWeb.isTwoHorizontalWeb {D : Digraph V} {a b : ℕ} {H1 H2 : Fin a → List V}
    {V1 V2 : Fin b → List V} (hw : IsSplitWeb D H1 H2 V1 V2) :
    IsTwoHorizontalWebHKMM26b D (Finset.univ.image fun i => H1 i ++ H2 i)
      (Finset.univ.image fun j => V1 j ++ V2 j) := by
  classical
  obtain ⟨hH, hV, hHd, hVd, hS⟩ := hw
  refine ⟨⟨isLinkage_image (fun i => (hH i).1) hHd, isLinkage_image (fun j => (hV j).1) hVd, ?_⟩,
    fun P => if h : ∃ i, H1 i ++ H2 i = P then H1 h.choose else [],
    fun P => if h : ∃ i, H1 i ++ H2 i = P then (H1 h.choose).getLast?.toList ++ H2 h.choose
      else [],
    fun Q => if h : ∃ j, V1 j ++ V2 j = Q then V1 h.choose ++ (V2 h.choose).head?.toList else [],
    fun Q => if h : ∃ j, V1 j ++ V2 j = Q then V2 h.choose else [], ?_, ?_, ?_⟩
  · intro Q hQ P hP
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨x, hx1, hx2⟩ := (hS i j).1
    exact ⟨x, List.mem_append_left _ hx1, List.mem_append_right _ hx2⟩
  · intro P hP
    have hP' : ∃ i, H1 i ++ H2 i = P := by simpa using hP
    beta_reduce
    rw [dite_eq_left hP', dite_eq_left hP']
    set i := hP'.choose
    have hi : H1 i ++ H2 i = P := hP'.choose_spec
    obtain ⟨-, hne1, hne2⟩ := hH i
    have hT := List.getLast?_eq_some_getLast hne1
    refine ⟨hne1, by simp [hne2], ?_, ?_⟩
    · rw [hT]; simp
    · rw [← hi, hT]; simp [concat]
  · intro Q hQ
    have hQ' : ∃ j, V1 j ++ V2 j = Q := by simpa using hQ
    beta_reduce
    rw [dite_eq_left hQ', dite_eq_left hQ']
    set j := hQ'.choose
    have hj : V1 j ++ V2 j = Q := hQ'.choose_spec
    obtain ⟨-, hne1, hne2⟩ := hV j
    obtain ⟨y, T, hT⟩ := List.exists_cons_of_ne_nil hne2
    refine ⟨by simp [hne1], hne2, ?_, ?_⟩
    · rw [hT]; simp
    · rw [← hj, hT]; simp [concat]
  · intro P hP Q hQ
    have hP' : ∃ i, H1 i ++ H2 i = P := by simpa using hP
    have hQ' : ∃ j, V1 j ++ V2 j = Q := by simpa using hQ
    beta_reduce
    rw [dite_eq_left hP', dite_eq_left hP', dite_eq_left hQ', dite_eq_left hQ']
    set i := hP'.choose
    have hi : H1 i ++ H2 i = P := hP'.choose_spec
    set j := hQ'.choose
    obtain ⟨⟨x, hx1, hx2⟩, hincl, ⟨z, hz1, hz2⟩⟩ := hS i j
    refine ⟨⟨fun w _ hwP => ?_, ⟨x, List.mem_append_left _ hx1, List.mem_append_right _ hx2⟩⟩,
      ⟨fun w hw hwP => hincl w hw (by rw [hi]; exact hwP), ⟨z, hz1, hz2⟩⟩⟩
    rw [← hi] at hwP
    rcases List.mem_append.1 hwP with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_append_right _ h)

/-- An arc-cut certificate of size `c` gives weak `c`-minimality ([HKMM26b, Definition 2.5]) of the
horizontal paths with respect to the vertical paths: for a split `H_i = L₁ ++ L₂` at the arc `e`, the
tails of the arcs other than `e` that leave the set `S` of the certificate form a separator of size at
most `c - 1` in the union of all paths minus `e`. -/
theorem IsSplitWeb.isWeaklyMinimal {D : Digraph V} {a b c : ℕ} {H1 H2 : Fin a → List V}
    {V1 V2 : Fin b → List V} (hw : IsSplitWeb D H1 H2 V1 V2)
    (hc : HasCutCert (fun i => H1 i ++ H2 i) (fun j => V1 j ++ V2 j) c) :
    IsWeaklyMinimalHKMM26b (Finset.univ.image fun i => H1 i ++ H2 i)
      (linkGraph (Finset.univ.image fun j => V1 j ++ V2 j)) c := by
  classical
  set Hf : Fin a → List V := fun i => H1 i ++ H2 i with hHf
  set Wf : Fin b → List V := fun j => V1 j ++ V2 j with hWf
  intro P hP L₁ L₂ hPL u v hu hv huv
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hP
  have hnot : (u, v) ∉ famArcs Wf := fun h =>
    huv (mem_linkGraph_image_arcs (fun j => (hw.2.1 j).1) h)
  obtain ⟨S, hS1, hS2, hScard⟩ := hc i L₁ L₂ hPL u v hu hv hnot
  set O := outArcs (unionArcs Hf Wf) S with hO
  have heO : (u, v) ∈ O := by
    refine mem_outArcs.2 ⟨Finset.mem_union_left _ (mem_famArcs.2 ⟨i, ?_⟩),
      hS1 _ (List.mem_of_getLast? hu), hS2 _ (List.mem_of_mem_head? hv)⟩
    show (u, v) ∈ listArcs (Hf i)
    rw [show Hf i = L₁ ++ L₂ from hPL]
    exact mem_listArcs_append.2 (Or.inr (Or.inr ⟨hu, hv⟩))
  refine ⟨(O.erase (u, v)).image Prod.fst, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hx
    have hfU := (mem_outArcs.1 (Finset.mem_of_mem_erase hf)).1
    simp only [Digraph.union_verts, linkGraph_verts]
    rcases Finset.mem_union.1 hfU with h | h
    · exact Finset.mem_union_left _ (fst_mem_linkVerts_image h)
    · exact Finset.mem_union_right _ (fst_mem_linkVerts_image h)
  · have h1 := Finset.card_image_le (s := O.erase (u, v)) (f := Prod.fst)
    have h2 := Finset.card_erase_add_one heO
    omega
  · rintro Q hQ ⟨⟨s, hs, hQs⟩, ⟨t, ht, hQt⟩⟩
    obtain ⟨p, hpS, q, hqS, hpq⟩ := exists_arc_leaving (S := S) hQ.1 hQs hQt
      (hS1 _ (List.mem_toFinset.1 hs)) (hS2 _ (List.mem_toFinset.1 ht))
    obtain ⟨hpq', hpX, -⟩ := Paper.Lib.Digraph.mem_deleteVerts_arcs.1 hpq
    simp only [Digraph.deleteArc_arcs, Digraph.union_arcs] at hpq'
    obtain ⟨hne, hpq''⟩ := Finset.mem_erase.1 hpq'
    have hU : (p, q) ∈ unionArcs Hf Wf := by
      rcases Finset.mem_union.1 hpq'' with h | h
      · exact Finset.mem_union_left _ (mem_famArcs_of_mem_linkGraph_image h)
      · exact Finset.mem_union_right _ (mem_famArcs_of_mem_linkGraph_image h)
    exact hpX (Finset.mem_image.2 ⟨(p, q), Finset.mem_erase.2 ⟨hne, mem_outArcs.2 ⟨hU, hpS, hqS⟩⟩,
      rfl⟩)

/-- **Lemma A.** A split web with an arc-cut certificate of size `c` gives a `2`-horizontal web of
[HKMM26b] with `a` horizontal and `b` vertical paths whose horizontal paths are weakly `c`-minimal
with respect to the vertical paths. -/
theorem IsSplitWeb.toHKMM {D : Digraph V} {a b c : ℕ} {H1 H2 : Fin a → List V}
    {V1 V2 : Fin b → List V} (hw : IsSplitWeb D H1 H2 V1 V2)
    (hc : HasCutCert (fun i => H1 i ++ H2 i) (fun j => V1 j ++ V2 j) c) :
    IsTwoHorizontalWebHKMM26b D (Finset.univ.image fun i => H1 i ++ H2 i)
        (Finset.univ.image fun j => V1 j ++ V2 j) ∧
      IsWeaklyMinimalHKMM26b (Finset.univ.image fun i => H1 i ++ H2 i)
        (linkGraph (Finset.univ.image fun j => V1 j ++ V2 j)) c ∧
      (Finset.univ.image fun i => H1 i ++ H2 i).card = a ∧
      (Finset.univ.image fun j => V1 j ++ V2 j).card = b :=
  ⟨hw.isTwoHorizontalWeb, hw.isWeaklyMinimal hc,
    card_image_of_pairwise_disjoint (fun i => by simp [(hw.1 i).2.1]) hw.2.2.1,
    card_image_of_pairwise_disjoint (fun j => by simp [(hw.2.1 j).2.1]) hw.2.2.2.1⟩

/-- **Lemma A**, existential form. -/
theorem HasSplitWebCert.toHKMM {D : Digraph V} {a b c : ℕ} (h : HasSplitWebCert D a b c) :
    ∃ 𝓗 𝓥 : Finset (List V), IsTwoHorizontalWebHKMM26b D 𝓗 𝓥 ∧
      IsWeaklyMinimalHKMM26b 𝓗 (linkGraph 𝓥) c ∧ 𝓗.card = a ∧ 𝓥.card = b := by
  obtain ⟨H1, H2, V1, V2, hw, hc⟩ := h
  exact ⟨_, _, hw.toHKMM hc⟩

end Paper.Lib.WebSplit
