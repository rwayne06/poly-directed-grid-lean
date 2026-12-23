import Paper.Lib.Linkages
import Paper.Defs.Stage2
import Paper.Defs.PrelimWL

/-!
# Helpers for the proofs of Section 12, first half

General facts used by `Paper.Proofs.Stage2a1` to `Paper.Proofs.Stage2a1_4`: the union of a path of
well-linked sets as a subgraph, monotonicity of cycles of well-linked sets given the monotonicity of
their underlying paths, vertices and arcs of parts, clusters and single-arc joining paths, the objects
of the construction in the proof of `lem:normalize` (unfolded definitions), tails of linkages, and the
least and largest index of a set. No claim of the paper is stated here: `part_isSubgraph` uses
`sec_prelim_digraphs.path_subgraph` and takes it as its first argument, so that every proof that uses
it has this claim among its hypotheses. Initial and final segments of a path (`Q.take n`, `Q.drop n`,
the tail `Q[α_Q, en(Q)]` of a joining path, its first arc `Q[st(Q), α_Q]`) are subpaths of the paper:
that they are paths, and subgraphs of the path, is the well-definedness of subpaths, so
`isPath_drop_subpath`, `isPath_take_subpath`, `tail_facts` (the last vertex of the tail),
`tails_isLinkage` and `tails_ne_nil_isLinkage` take `sec_prelim_digraphs.subpath_wd` as their first
argument and are derived from it.
-/

namespace Paper.Lib.Stage2a1

open Paper.Defs

variable {V : Type} [DecidableEq V]

/-! ### Paths of well-linked sets -/

/-- The union of a path of well-linked sets of `D` is a subgraph of `D`. The joining paths are
subgraphs of `D` by `sec_prelim_digraphs.path_subgraph`, which is therefore an argument (the union of
subgraphs is a subgraph by the definition of `Digraph.biUnion`). -/
theorem part_isSubgraph (hC : Paper.Statements.sec_prelim_digraphs.path_subgraph) {D : Digraph V}
    {p : WLData V} {w a b : ℕ} (h : IsWLPath D p w a b) :
    (p.part a b).IsSubgraph D := by
  refine Paper.Lib.union_isSubgraph (Paper.Lib.biUnion_isSubgraph fun i hi => ?_)
    (Paper.Lib.linkGraph_isSubgraph hC fun Q hQ => ?_)
  · obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    exact h.2.2.1 i hi1 hi2
  · obtain ⟨i, hi, hQ⟩ := Finset.mem_biUnion.1 hQ
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    exact (h.2.2.2.2.2.2 i hi1 hi2).1.1.1 Q hQ

/-- A cycle of well-linked sets of `F` is one of `D ⊇ F`, provided that its underlying path of
well-linked sets is one of `D`. -/
theorem isWLCycle_mono {F D : Digraph V} {p : WLData V} {w ℓ : ℕ} (hFD : F.IsSubgraph D)
    (hpath : IsWLPath F p w 0 (ℓ - 1) → IsWLPath D p w 0 (ℓ - 1)) (h : IsWLCycle F p w ℓ) :
    IsWLCycle D p w ℓ :=
  ⟨h.1, hpath h.2.1, Paper.Lib.IsXYLinkage.mono hFD h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ### Vertices and arcs of parts -/

/-- The vertices of a part: vertices of its clusters and of the paths of its linkages. -/
theorem mem_part_verts {p : WLData V} {i j : ℕ} {v : V} :
    v ∈ (p.part i j).verts ↔ (∃ k, i ≤ k ∧ k ≤ j ∧ v ∈ (p.S k).verts) ∨
      (∃ k, i ≤ k ∧ k < j ∧ ∃ Q ∈ p.P k, v ∈ Q) := by
  simp only [WLData.part, Digraph.union, Digraph.biUnion, linkGraph, listGraph, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ico, List.mem_toFinset]
  constructor
  · rintro (⟨k, ⟨h1, h2⟩, hv⟩ | ⟨Q, ⟨k, ⟨h1, h2⟩, hQ⟩, hv⟩)
    · exact Or.inl ⟨k, h1, h2, hv⟩
    · exact Or.inr ⟨k, h1, h2, Q, hQ, hv⟩
  · rintro (⟨k, h1, h2, hv⟩ | ⟨k, h1, h2, Q, hQ, hv⟩)
    · exact Or.inl ⟨k, ⟨h1, h2⟩, hv⟩
    · exact Or.inr ⟨Q, ⟨k, ⟨h1, h2⟩, hQ⟩, hv⟩

/-- The arcs of a part: arcs of its clusters and of the paths of its linkages. -/
theorem mem_part_arcs {p : WLData V} {i j : ℕ} {e : V × V} :
    e ∈ (p.part i j).arcs ↔ (∃ k, i ≤ k ∧ k ≤ j ∧ e ∈ (p.S k).arcs) ∨
      (∃ k, i ≤ k ∧ k < j ∧ ∃ Q ∈ p.P k, e ∈ (listGraph Q).arcs) := by
  simp only [WLData.part, Digraph.union, Digraph.biUnion, linkGraph, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro (⟨k, ⟨h1, h2⟩, hv⟩ | ⟨Q, ⟨k, ⟨h1, h2⟩, hQ⟩, hv⟩)
    · exact Or.inl ⟨k, h1, h2, hv⟩
    · exact Or.inr ⟨k, h1, h2, Q, hQ, hv⟩
  · rintro (⟨k, h1, h2, hv⟩ | ⟨k, h1, h2, Q, hQ, hv⟩)
    · exact Or.inl ⟨k, ⟨h1, h2⟩, hv⟩
    · exact Or.inr ⟨Q, ⟨k, ⟨h1, h2⟩, hQ⟩, hv⟩

/-- A cluster is a subgraph of a part containing its index. -/
theorem cluster_isSubgraph_part {p : WLData V} {i j k : ℕ} (h1 : i ≤ k) (h2 : k ≤ j) :
    (p.S k).IsSubgraph (p.part i j) :=
  Paper.Lib.IsSubgraph.trans (Paper.Lib.isSubgraph_biUnion (Finset.mem_Icc.2 ⟨h1, h2⟩))
    (Paper.Lib.isSubgraph_union_left _ _)

/-- A path of a linkage `𝓟_k` is a subgraph of a part containing `𝓟_k`. -/
theorem joining_isSubgraph_part {p : WLData V} {i j k : ℕ} (h1 : i ≤ k) (h2 : k < j) {Q : List V}
    (hQ : Q ∈ p.P k) : (listGraph Q).IsSubgraph (p.part i j) :=
  Paper.Lib.IsSubgraph.trans (Paper.Lib.listGraph_isSubgraph_linkGraph
      (Finset.mem_biUnion.2 ⟨k, Finset.mem_Ico.2 ⟨h1, h2⟩, hQ⟩))
    (Paper.Lib.isSubgraph_union_right _ _)

/-- Parts are monotone in the index interval. -/
theorem part_mono {p : WLData V} {i j i' j' : ℕ} (h1 : i' ≤ i) (h2 : j ≤ j') :
    (p.part i j).IsSubgraph (p.part i' j') := by
  refine Paper.Lib.union_isSubgraph (Paper.Lib.biUnion_isSubgraph fun k hk => ?_)
    (Paper.Lib.biUnion_isSubgraph fun Q hQ => ?_)
  · obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
    exact cluster_isSubgraph_part (by omega) (by omega)
  · obtain ⟨k, hk, hQ⟩ := Finset.mem_biUnion.1 hQ
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
    exact joining_isSubgraph_part (by omega) (by omega) hQ

/-! ### Clusters and joining paths of a path of well-linked sets -/

/-- Two clusters of a path of well-linked sets that share a vertex are equal. -/
theorem cluster_unique {D : Digraph V} {p : WLData V} {w a b : ℕ} (hp : IsWLPath D p w a b)
    {i j : ℕ} (hi1 : a ≤ i) (hi2 : i ≤ b) (hj1 : a ≤ j) (hj2 : j ≤ b) {v : V}
    (hvi : v ∈ (p.S i).verts) (hvj : v ∈ (p.S j).verts) : i = j := by
  by_contra hne
  exact Finset.disjoint_left.1 (hp.2.2.2.1 i j hi1 hi2 hj1 hj2 hne) hvi hvj

/-- A joining path that is a single arc: `Q = [x, y]` with `x ∈ B(S_i)`, `y ∈ A(S_{i+1})`. -/
theorem joining_pair {D : Digraph V} {p : WLData V} {w a b i : ℕ} (hp : IsWLPath D p w a b)
    (hi1 : a ≤ i) (hi2 : i < b) {Q : List V} (hQ : Q ∈ p.P i) (hlen : Q.length = 2) :
    ∃ x y, Q = [x, y] ∧ x ∈ p.B i ∧ y ∈ p.A (i + 1) ∧ (x, y) ∈ D.arcs := by
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hlen
  have hL := (hp.2.2.2.2.2.2 i hi1 hi2).1
  obtain ⟨⟨x', hx', hsx⟩, ⟨y', hy', hey⟩⟩ := hL.2 _ hQ
  simp only [StartsAt, List.head?_cons, Option.some.injEq] at hsx
  simp only [EndsAt, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hey
  subst hsx hey
  exact ⟨x, y, rfl, hx', hy', Paper.Lib.isPath_pair.1 (hL.1.1 _ hQ)⟩

/-- The index `nfIndex` of a vertex lying in exactly one cluster `S_i`, `i ≤ len`, is `i`. -/
theorem nfIndex_eq {p : WLData V} {len i : ℕ} {v : V} (hi : i ≤ len) (hv : v ∈ (p.S i).verts)
    (huniq : ∀ j, j ≤ len → v ∈ (p.S j).verts → j = i) : nfIndex p len v = i := by
  classical
  unfold nfIndex
  split_ifs with h
  · exact huniq _ (Nat.find_spec h).1 (Nat.find_spec h).2
  · exact absurd ⟨i, hi, hv⟩ h

/-! ### The objects of the proof of `lem:normalize` -/

/-- The vertices of `G_i`. -/
theorem mem_normG_verts {p : WLData V} {i : ℕ} {v : V} :
    v ∈ (normG p i).verts ↔ v ∈ (p.S i).verts ∨ (i ≠ 0 ∧ ∃ Q ∈ p.P (i - 1), v ∈ Q.tail) := by
  unfold normG
  split_ifs with hi
  · subst hi; simp
  · simp only [Digraph.union, linkGraph, Digraph.biUnion, listGraph, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro (h | ⟨T, ⟨Q, hQ, rfl⟩, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hi, Q, hQ, hv⟩
    · rintro (h | ⟨-, Q, hQ, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Q.tail, ⟨Q, hQ, rfl⟩, hv⟩

/-- The cluster `S_i` is a subgraph of `G_i`. -/
theorem cluster_isSubgraph_normG (p : WLData V) (i : ℕ) : (p.S i).IsSubgraph (normG p i) := by
  unfold normG
  split_ifs with hi
  · subst hi; exact Paper.Lib.isSubgraph_refl _
  · exact Paper.Lib.isSubgraph_union_left _ _

/-- For `i ≥ 1`, the union of the tails of the paths of `𝓟_{i-1}` is a subgraph of `G_i`. -/
theorem tails_isSubgraph_normG (p : WLData V) {i : ℕ} (hi : i ≠ 0) :
    (linkGraph ((p.P (i - 1)).image List.tail)).IsSubgraph (normG p i) := by
  unfold normG
  simp only [hi, ↓reduceIte]
  exact Paper.Lib.isSubgraph_union_right _ _

omit [DecidableEq V] in
/-- The vertices of `unionXYPaths G X Y`. -/
theorem mem_unionXYPaths_verts {G : Digraph V} {X Y : Finset V} {v : V} :
    v ∈ (unionXYPaths G X Y).verts ↔ v ∈ G.verts ∧ ∃ Q, IsPath G Q ∧ IsXYPath X Y Q ∧ v ∈ Q := by
  classical
  simp only [unionXYPaths, Finset.mem_filter]

omit [DecidableEq V] in
/-- The arcs of `unionXYPaths G X Y`. -/
theorem mem_unionXYPaths_arcs {G : Digraph V} {X Y : Finset V} {e : V × V} :
    e ∈ (unionXYPaths G X Y).arcs ↔ e ∈ G.arcs ∧ ∃ Q, IsPath G Q ∧ IsXYPath X Y Q ∧ e ∈ listArcs Q := by
  classical
  simp only [unionXYPaths, Finset.mem_filter]

omit [DecidableEq V] in
/-- `unionXYPaths G X Y` is a subgraph of `G`. -/
theorem unionXYPaths_isSubgraph (G : Digraph V) (X Y : Finset V) : (unionXYPaths G X Y).IsSubgraph G :=
  ⟨fun _ hv => (mem_unionXYPaths_verts.1 hv).1, fun _ he => (mem_unionXYPaths_arcs.1 he).1⟩

omit [DecidableEq V] in
/-- An `X`-`Y`-path of `G` is a path of `unionXYPaths G X Y`. -/
theorem isPath_unionXYPaths {G : Digraph V} {X Y : Finset V} {Q : List V} (hQ : IsPath G Q)
    (hXY : IsXYPath X Y Q) : IsPath (unionXYPaths G X Y) Q := by
  refine ⟨Paper.Lib.isWalk_iff_listArcs.2 ⟨Paper.Lib.IsPath.ne_nil hQ, fun v hv => ?_, fun e he => ?_⟩,
    hQ.2⟩
  · exact mem_unionXYPaths_verts.2 ⟨Paper.Lib.IsPath.mem_verts hQ hv, Q, hQ, hXY, hv⟩
  · exact mem_unionXYPaths_arcs.2 ⟨Paper.Lib.IsPath.mem_arcs hQ he, Q, hQ, hXY, he⟩

/-! ### Initial and final segments of paths -/

/-- A non-empty final segment `Q.drop n` of a path `Q` is the subpath `Q[Q_n, en(Q)]`, hence a path and
a subgraph of `Q`. This is the well-definedness of subpaths (line 3234), so it takes that claim
(`Paper.Statements.sec_prelim_digraphs.subpath_wd`) as its first argument and is derived from it. -/
theorem isPath_drop_subpath (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {D : Digraph V}
    {Q : List V} (hQ : IsPath D Q) {n : ℕ} (hn : n < Q.length) :
    IsPath D (Q.drop n) ∧ (listGraph (Q.drop n)).IsSubgraph (listGraph Q) := by
  obtain ⟨t, ht⟩ := Paper.Lib.exists_endsAt (Paper.Lib.IsPath.ne_nil hQ)
  have hu : Q[n] ∈ Q := List.getElem_mem hn
  have hidx : Q.idxOf Q[n] = n := List.Nodup.idxOf_getElem hQ.2 n hn
  have hor : Q[n] = t ∨ Precedes Q Q[n] t := by
    by_cases h : Q[n] = t
    · exact Or.inl h
    · exact Or.inr (Paper.Lib.EndsAt.precedes ht hu h)
  obtain ⟨h1, -, -, h4⟩ := hC V D Q Q[n] t hQ hu hor
  rw [Paper.Lib.subpath_eq_drop hQ.2 ht hu, hidx] at h1 h4
  exact ⟨h1, h4⟩

/-- A non-empty initial segment `Q.take n` of a path `Q` is the subpath `Q[st(Q), Q_{n-1}]` (or `Q`
itself), hence a path and a subgraph of `Q`. This is the well-definedness of subpaths (line 3234), so it
takes that claim (`Paper.Statements.sec_prelim_digraphs.subpath_wd`) as its first argument and is
derived from it. -/
theorem isPath_take_subpath (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {D : Digraph V}
    {Q : List V} (hQ : IsPath D Q) {n : ℕ} (hn : n ≠ 0) :
    IsPath D (Q.take n) ∧ (listGraph (Q.take n)).IsSubgraph (listGraph Q) := by
  by_cases hle : Q.length ≤ n
  · rw [List.take_of_length_le hle]
    exact ⟨hQ, Paper.Lib.isSubgraph_refl _⟩
  obtain ⟨s, hs⟩ := Paper.Lib.exists_startsAt (Paper.Lib.IsPath.ne_nil hQ)
  have hlt : n - 1 < Q.length := by omega
  have hv : Q[n - 1] ∈ Q := List.getElem_mem hlt
  have hidx : Q.idxOf Q[n - 1] = n - 1 := List.Nodup.idxOf_getElem hQ.2 (n - 1) hlt
  have hor : s = Q[n - 1] ∨ Precedes Q s Q[n - 1] := by
    by_cases h : s = Q[n - 1]
    · exact Or.inl h
    · exact Or.inr (Paper.Lib.StartsAt.precedes hs hv h)
  obtain ⟨h1, -, -, h4⟩ := hC V D Q s Q[n - 1] hQ (Paper.Lib.StartsAt.mem hs) hor
  rw [Paper.Lib.subpath_eq_take hs, hidx, Nat.sub_add_cancel (by omega)] at h1 h4
  exact ⟨h1, h4⟩

/-- A list with at least two entries, without repetition: its tail is non-empty and does not contain its
first entry, and both have the same last entry. The tail is the subpath `Q[α_Q, en(Q)]` from the second
entry `α_Q` (line 6695); that its last vertex is `en(Q)` is the well-definedness of subpaths, so the
lemma takes `sec_prelim_digraphs.subpath_wd` as its first argument (applied to `Q` as a path of the
digraph `listGraph Q` that it forms). -/
theorem tail_facts (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {Q : List V}
    (hlen : 2 ≤ Q.length) (hnd : Q.Nodup) :
    Q.tail ≠ [] ∧ (∀ x, StartsAt Q x → x ∉ Q.tail) ∧ (∀ y, EndsAt Q.tail y ↔ EndsAt Q y) := by
  obtain ⟨a, b, R, rfl⟩ : ∃ a b R, Q = a :: b :: R := by
    match Q, hlen with
    | a :: b :: R, _ => exact ⟨a, b, R, rfl⟩
  obtain ⟨t, ht⟩ := Paper.Lib.exists_endsAt (List.cons_ne_nil a (b :: R))
  have hb : b ∈ a :: b :: R := by simp
  have hbt : b = t ∨ Precedes (a :: b :: R) b t := by
    by_cases h : b = t
    · exact Or.inl h
    · exact Or.inr (Paper.Lib.EndsAt.precedes ht hb h)
  have hidx : (a :: b :: R).idxOf b = 1 :=
    List.Nodup.idxOf_getElem hnd 1 (by simp)
  have htail : (a :: b :: R).tail = subpath (a :: b :: R) b t := by
    rw [Paper.Lib.subpath_eq_drop hnd ht hb, hidx]; rfl
  have hend : EndsAt (a :: b :: R).tail t := by
    rw [htail]; exact Paper.Lib.endsAt_subpath' hC hnd hb hbt
  refine ⟨by simp, fun x hx => ?_, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · simp only [StartsAt, List.head?_cons, Option.some.injEq] at hx
    subst hx
    exact (List.nodup_cons.1 hnd).1
  · rw [Paper.Lib.EndsAt.unique hy hend]; exact ht
  · rw [Paper.Lib.EndsAt.unique hy ht]; exact hend

/-- A vertex of the tail of a joining path `Q ∈ 𝓟_k` that lies in a cluster `S_h` is the last vertex of
`Q`, and `h = k+1`, provided that `Q` meets the clusters only in its ends. -/
theorem tail_meet_cluster {D : Digraph V} {p : WLData V} {w len k : ℕ} (hp : IsWLPath D p w 0 len)
    (hk : k < len) {Q : List V} (hQ : Q ∈ p.P k) (hmeet : MeetsOnlyInEnds Q (clusterVerts p 0 len))
    {v : V} (hv : v ∈ Q.tail) {h : ℕ} (hh : h ≤ len) (hvS : v ∈ (p.S h).verts) :
    EndsAt Q v ∧ h = k + 1 := by
  have hL := (hp.2.2.2.2.2.2 k (Nat.zero_le _) hk).1
  have hQp := hL.1.1 Q hQ
  have hvQ : v ∈ Q := List.mem_of_mem_tail hv
  have hvC : v ∈ clusterVerts p 0 len :=
    Finset.mem_biUnion.2 ⟨h, Finset.mem_Icc.2 ⟨Nat.zero_le _, hh⟩, hvS⟩
  rcases hmeet v hvQ hvC with hs | he
  · obtain ⟨a, R, rfl⟩ := List.exists_cons_of_ne_nil (Paper.Lib.IsPath.ne_nil hQp)
    simp only [StartsAt, List.head?_cons, Option.some.injEq] at hs
    subst hs
    exact absurd hv (List.nodup_cons.1 hQp.2).1
  · refine ⟨he, ?_⟩
    have hvA : v ∈ p.A (k + 1) := Paper.Lib.IsXYPath.endsAt_mem (hL.2 Q hQ) he
    exact cluster_unique hp (Nat.zero_le _) hh (Nat.zero_le _) hk
      hvS ((hp.2.2.2.2.1 (k + 1) (Nat.zero_le _) hk).1 hvA)

/-- The tails of the paths of a linkage whose paths have at least two vertices form a linkage, and
the tail map is injective on it. The tails `Q[α_Q, en(Q)]` are paths by the well-definedness of subpaths
(`sec_prelim_digraphs.subpath_wd`, the argument `hC`). -/
theorem tails_isLinkage (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {D : Digraph V}
    {R : Finset (List V)} (hR : IsLinkage D R) (hlen : ∀ Q ∈ R, 2 ≤ Q.length) :
    IsLinkage D (R.image List.tail) ∧ Set.InjOn List.tail (R : Set (List V)) := by
  have hinj : Set.InjOn List.tail (R : Set (List V)) := by
    intro Q hQ Q' hQ' he
    obtain ⟨hne, -, -⟩ := tail_facts hC (hlen Q hQ) (hR.1 Q hQ).2
    obtain ⟨x, hx⟩ := Paper.Lib.exists_startsAt hne
    have hxQ : x ∈ Q := List.mem_of_mem_tail (Paper.Lib.StartsAt.mem hx)
    have hxQ' : x ∈ Q' := List.mem_of_mem_tail (he ▸ Paper.Lib.StartsAt.mem hx)
    exact Paper.Lib.IsLinkage.eq_of_mem hR hQ hQ' hxQ hxQ'
  refine ⟨⟨fun T hT => ?_, fun T hT T' hT' hne => ?_⟩, hinj⟩
  · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hT
    have := (isPath_drop_subpath hC (hR.1 Q hQ) (n := 1) (by have := hlen Q hQ; omega)).1
    simpa using this
  · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hT)
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hT')
    have hQQ : Q ≠ Q' := fun h => hne (h ▸ rfl)
    have hd := Paper.Lib.IsLinkage.disjoint hR hQ hQ' hQQ
    exact Finset.disjoint_of_subset_left (fun x hx => List.mem_toFinset.2
      (List.mem_of_mem_tail (List.mem_toFinset.1 hx)))
      (Finset.disjoint_of_subset_right (fun x hx => List.mem_toFinset.2
        (List.mem_of_mem_tail (List.mem_toFinset.1 hx))) hd)

/-- The non-empty tails of the paths of a linkage form a linkage. The tails `Q[α_Q, en(Q)]` are paths
by the well-definedness of subpaths (`sec_prelim_digraphs.subpath_wd`, the argument `hC`). -/
theorem tails_ne_nil_isLinkage (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {D : Digraph V}
    {R : Finset (List V)} (hR : IsLinkage D R) :
    IsLinkage D ((R.image List.tail).filter (fun T => T ≠ [])) := by
  refine ⟨fun T hT => ?_, fun T hT T' hT' hne => ?_⟩
  · obtain ⟨hT, hTne⟩ := Finset.mem_filter.1 hT
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hT
    have h1 : 1 < Q.length := by
      rcases Q with _ | ⟨a, _ | ⟨b, R'⟩⟩
      · exact absurd rfl hTne
      · exact absurd rfl hTne
      · simp
    have := (isPath_drop_subpath hC (hR.1 Q hQ) h1).1
    simpa using this
  · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hT)).1
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hT')).1
    have hQQ : Q ≠ Q' := fun h => hne (h ▸ rfl)
    have hd := Paper.Lib.IsLinkage.disjoint hR hQ hQ' hQQ
    exact Finset.disjoint_of_subset_left (fun x hx => List.mem_toFinset.2
      (List.mem_of_mem_tail (List.mem_toFinset.1 hx)))
      (Finset.disjoint_of_subset_right (fun x hx => List.mem_toFinset.2
        (List.mem_of_mem_tail (List.mem_toFinset.1 hx))) hd)

/-! ### Least and largest index of a set -/

/-- The largest index is attained. -/
theorem nfMaxIdx_mem {p : WLData V} {len : ℕ} {X : Finset V} (hX : X.Nonempty) :
    ∃ x ∈ X, nfIndex p len x = nfMaxIdx p len X := by
  unfold nfMaxIdx
  simp only [hX, ↓reduceDIte]
  obtain ⟨x, hx, h⟩ := Finset.mem_image.1 (Finset.max'_mem _ (hX.image (nfIndex p len)))
  exact ⟨x, hx, h⟩

/-- The least index is attained. -/
theorem nfMinIdx_mem {p : WLData V} {len : ℕ} {X : Finset V} (hX : X.Nonempty) :
    ∃ x ∈ X, nfIndex p len x = nfMinIdx p len X := by
  unfold nfMinIdx
  simp only [hX, ↓reduceDIte]
  obtain ⟨x, hx, h⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hX.image (nfIndex p len)))
  exact ⟨x, hx, h⟩

/-- Every index of a vertex of `X` is at most the largest one. -/
theorem le_nfMaxIdx {p : WLData V} {len : ℕ} {X : Finset V} {x : V} (hx : x ∈ X) :
    nfIndex p len x ≤ nfMaxIdx p len X := by
  unfold nfMaxIdx
  simp only [show X.Nonempty from ⟨x, hx⟩, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx)

/-- Every index of a vertex of `X` is at least the least one. -/
theorem nfMinIdx_le {p : WLData V} {len : ℕ} {X : Finset V} {x : V} (hx : x ∈ X) :
    nfMinIdx p len X ≤ nfIndex p len x := by
  unfold nfMinIdx
  simp only [show X.Nonempty from ⟨x, hx⟩, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)

/-- The least index is at most the largest one. -/
theorem nfMinIdx_le_nfMaxIdx {p : WLData V} {len : ℕ} {X : Finset V} (hX : X.Nonempty) :
    nfMinIdx p len X ≤ nfMaxIdx p len X := by
  obtain ⟨x, hx⟩ := hX
  exact (nfMinIdx_le hx).trans (le_nfMaxIdx hx)

/-- Indices of a singleton. -/
theorem nfMinIdx_singleton (p : WLData V) (len : ℕ) (x : V) :
    nfMinIdx p len {x} = nfIndex p len x ∧ nfMaxIdx p len {x} = nfIndex p len x := by
  obtain ⟨y, hy, h⟩ := nfMinIdx_mem (p := p) (len := len) (Finset.singleton_nonempty x)
  obtain ⟨z, hz, h'⟩ := nfMaxIdx_mem (p := p) (len := len) (Finset.singleton_nonempty x)
  rw [Finset.mem_singleton] at hy hz
  subst hy hz
  exact ⟨h.symm, h'.symm⟩

/-- Adding a vertex of larger index than all the others: the largest index becomes its index and the
least index does not change. -/
theorem nfIdx_insert {p : WLData V} {len : ℕ} {X : Finset V} {x : V} (hX : X.Nonempty)
    (hlt : ∀ y ∈ X, nfIndex p len y < nfIndex p len x) :
    nfMaxIdx p len (insert x X) = nfIndex p len x ∧ nfMinIdx p len (insert x X) = nfMinIdx p len X := by
  constructor
  · obtain ⟨z, hz, h⟩ := nfMaxIdx_mem (p := p) (len := len) (Finset.insert_nonempty x X)
    rw [← h]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · rfl
    · exact absurd (h ▸ le_nfMaxIdx (Finset.mem_insert_self x X)) (not_le.2 (h ▸ hlt z hz))
  · obtain ⟨z, hz, h⟩ := nfMinIdx_mem (p := p) (len := len) (Finset.insert_nonempty x X)
    obtain ⟨y, hy, h'⟩ := nfMinIdx_mem (p := p) (len := len) hX
    apply le_antisymm
    · rw [← h']; exact nfMinIdx_le (Finset.mem_insert_of_mem hy)
    · rw [← h]
      rcases Finset.mem_insert.1 hz with hzx | hz
      · subst hzx
        have h1 := nfMinIdx_le (p := p) (len := len) (Finset.mem_insert_of_mem hy : y ∈ insert z X)
        rw [← h] at h1
        exact absurd (lt_of_le_of_lt h1 (hlt y hy)) (lt_irrefl _)
      · exact nfMinIdx_le hz

end Paper.Lib.Stage2a1
