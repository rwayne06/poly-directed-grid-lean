import Paper.Defs.PrelimWL
import Paper.Defs.Prelim
import Paper.Lib.Linkages

/-!
# Helpers for the proofs of Sections 3.3-3.4 (paths of well-linked sets, parts)

Membership lemmas for the vertex sets and arc sets of the unions used in the definitions
(`clusterVerts`, `WLData.part`); vertices of walks under a closed property; well-linkedness in a
complete bipartite situation; iterated concatenations of matching pieces (`concatFrom`, `concatPieces`,
`linkConcat`) and the correspondence between the alternating concatenation of `lem:s3-parts` (iii) and
the concatenation of `obs:concat` (facts about the definitions); monotonicity of consecutive intervals;
small facts about lists; and an explicit path of well-linked sets of width `w` and length `1` whose
clusters are complete bipartite and whose joining paths are single arcs (the configuration of the
footnote to `lem:consecutive`).

No helper states a claim of the paper. The first and last vertices of iterated concatenations of
walks (`isWalk_endsAt_concatFrom`, `startsAt_concatFrom`, `endsAt_concatFrom`, and the lemmas that use
them: `listGraph_concatFrom_isSubgraph`, `concatFrom_infix`, `endsAt_concatPieces`, `mem_linkConcat`)
are derived from the well-definedness claim `sec_prelim_digraphs.concat_wd`, which these lemmas take as
their first argument `hC`, together with a digraph in which the pieces are walks. Where no other such
digraph is at hand, the pieces are walks of the digraph `piecesGraph` that they form
(`isWalk_piecesGraph`). The vertex sets of iterated concatenations (`mem_concatFrom`) and their
non-emptiness (`concatFrom_ne_nil`) are facts about lists (`Q₁ · Q₂ = Q₁ ++ tail(Q₂)`) that use no
endpoint of a concatenation.

The defining equations of the unions of families (`Paper.Lib.Digraph.biUnion_verts`,
`Paper.Lib.Digraph.biUnion_arcs`, used for the parts `D_{i,j}`) are unfoldings of the definition
`Digraph.biUnion`, not uses of the claim `sec_prelim_digraphs.union_arcs`, which states exactly these
equations and is proved by `rfl`.
-/

namespace Paper.Lib.PrelimTextbookWL2

open Paper.Defs

variable {V : Type} [DecidableEq V]

theorem mem_clusterVerts {p : WLData V} {a b : ℕ} {v : V} :
    v ∈ clusterVerts p a b ↔ ∃ h, a ≤ h ∧ h ≤ b ∧ v ∈ (p.S h).verts := by
  simp [clusterVerts, Finset.mem_biUnion, Finset.mem_Icc, and_assoc]

theorem mem_part_verts {p : WLData V} {i j : ℕ} {v : V} :
    v ∈ (p.part i j).verts ↔
      (∃ h, i ≤ h ∧ h ≤ j ∧ v ∈ (p.S h).verts) ∨ (∃ g, i ≤ g ∧ g < j ∧ ∃ Q ∈ p.P g, v ∈ Q) := by
  simp only [WLData.part, Paper.Lib.Digraph.union_verts, Paper.Lib.Digraph.biUnion_verts,
    Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, linkGraph, Paper.Lib.mem_listGraph_verts,
    Finset.mem_Ico, and_assoc]
  constructor
  · rintro (⟨h, h1, h2, h3⟩ | ⟨Q, ⟨g, h1, h2, h3⟩, h4⟩)
    · exact Or.inl ⟨h, h1, h2, h3⟩
    · exact Or.inr ⟨g, h1, h2, Q, h3, h4⟩
  · rintro (⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, h3, h4⟩)
    · exact Or.inl ⟨h, h1, h2, h3⟩
    · exact Or.inr ⟨Q, ⟨g, h1, h2, h3⟩, h4⟩

theorem mem_part_arcs {p : WLData V} {i j : ℕ} {e : V × V} :
    e ∈ (p.part i j).arcs ↔
      (∃ h, i ≤ h ∧ h ≤ j ∧ e ∈ (p.S h).arcs) ∨
        (∃ g, i ≤ g ∧ g < j ∧ ∃ Q ∈ p.P g, e ∈ (listGraph Q).arcs) := by
  simp only [WLData.part, Paper.Lib.Digraph.union_arcs, Paper.Lib.Digraph.biUnion_arcs,
    Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, linkGraph, Finset.mem_Ico, and_assoc]
  constructor
  · rintro (⟨h, h1, h2, h3⟩ | ⟨Q, ⟨g, h1, h2, h3⟩, h4⟩)
    · exact Or.inl ⟨h, h1, h2, h3⟩
    · exact Or.inr ⟨g, h1, h2, Q, h3, h4⟩
  · rintro (⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, h3, h4⟩)
    · exact Or.inl ⟨h, h1, h2, h3⟩
    · exact Or.inr ⟨Q, ⟨g, h1, h2, h3⟩, h4⟩

theorem cluster_isSubgraph_part (p : WLData V) {i j h : ℕ} (h1 : i ≤ h) (h2 : h ≤ j) :
    (p.S h).IsSubgraph (p.part i j) :=
  ⟨fun _ hv => mem_part_verts.2 (Or.inl ⟨h, h1, h2, hv⟩),
    fun _ he => mem_part_arcs.2 (Or.inl ⟨h, h1, h2, he⟩)⟩

theorem listGraph_isSubgraph_part (p : WLData V) {i j g : ℕ} (h1 : i ≤ g) (h2 : g < j)
    {Q : List V} (hQ : Q ∈ p.P g) : (listGraph Q).IsSubgraph (p.part i j) :=
  ⟨fun _ hv => mem_part_verts.2 (Or.inr ⟨g, h1, h2, Q, hQ, Paper.Lib.mem_listGraph_verts.1 hv⟩),
    fun _ he => mem_part_arcs.2 (Or.inr ⟨g, h1, h2, Q, hQ, he⟩)⟩

theorem part_mono (p : WLData V) {i j i' j' : ℕ} (hi : i' ≤ i) (hj : j ≤ j') :
    (p.part i j).IsSubgraph (p.part i' j') := by
  constructor
  · intro v hv
    rcases mem_part_verts.1 hv with ⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, hQ, hv⟩
    · exact mem_part_verts.2 (Or.inl ⟨h, by omega, by omega, h3⟩)
    · exact mem_part_verts.2 (Or.inr ⟨g, by omega, by omega, Q, hQ, hv⟩)
  · intro e he
    rcases mem_part_arcs.1 he with ⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, hQ, he⟩
    · exact mem_part_arcs.2 (Or.inl ⟨h, by omega, by omega, h3⟩)
    · exact mem_part_arcs.2 (Or.inr ⟨g, by omega, by omega, Q, hQ, he⟩)

/-- A vertex of a list without repetitions that is not an inner vertex is its first or last vertex. -/
theorem startsAt_or_endsAt_of_not_inner {Q : List V} (hQ : Q.Nodup) {x : V} (hx : x ∈ Q)
    (hxi : x ∉ innerVerts Q) : StartsAt Q x ∨ EndsAt Q x := by
  by_contra h
  rw [not_or] at h
  exact hxi ((Paper.Lib.mem_innerVerts_iff hQ).2 ⟨hx, h.1, h.2⟩)

omit [DecidableEq V] in
/-- The vertices of a walk starting at `x` all satisfy every property of `x` that is closed under
the arcs of the digraph. -/
theorem walk_closed {D : Digraph V} {W : List V} (hW : IsWalk D W) {x : V}
    (hx : StartsAt W x) {P : V → Prop} (h0 : P x) (hstep : ∀ u v, (u, v) ∈ D.arcs → P u → P v) :
    ∀ v ∈ W, P v := by
  have key : ∀ (W : List V) (x : V), StartsAt W x → P x →
      W.IsChain (fun u v => (u, v) ∈ D.arcs) → ∀ v ∈ W, P v := by
    intro W
    induction W with
    | nil => intro x _ _ _ v hv; simp at hv
    | cons a t ih =>
      intro x hx h0 hch v hv
      have hax : a = x := by simpa [StartsAt] using hx
      subst hax
      rcases List.mem_cons.1 hv with rfl | hv
      · exact h0
      · cases t with
        | nil => simp at hv
        | cons b t' =>
          rw [List.isChain_cons_cons] at hch
          exact ih b (by simp [StartsAt]) (hstep a b hch.1 h0) hch.2 v hv
  exact key W x hx h0 hW.2.2

/-- Well-linkedness in a complete bipartite situation: if `A` and `B` are disjoint and `D` has all
arcs from `A` to `B`, then `A` is well-linked to `B` in `D` (pair two subsets of the same size by a
bijection and use the arcs between them). -/
theorem wellLinkedTo_of_complete {D : Digraph V} {A B : Finset V} (hAB : Disjoint A B)
    (harc : ∀ a ∈ A, ∀ b ∈ B, (a, b) ∈ D.arcs) : WellLinkedTo D A B := by
  intro X' hX' Y' hY' hc
  let e := Finset.equivOfCardEq hc
  have hinj : Function.Injective (fun x : X' => [x.1, (e x).1]) := by
    intro x y h
    exact Subtype.ext (List.cons.inj h).1
  refine ⟨X'.attach.image (fun x => [x.1, (e x).1]), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro Q hQ
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hQ
    have h := harc _ (hX' x.2) _ (hY' (e x).2)
    exact Paper.Lib.isPath_pair.2 h
  · intro Q hQ Q' hQ' hne
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 hQ'
    have hxx : x ≠ x' := fun h => hne (h ▸ rfl)
    have hxx1 : x.1 ≠ x'.1 := fun h => hxx (Subtype.ext h)
    have hee : (e x).1 ≠ (e x').1 := fun h => hxx (e.injective (Subtype.ext h))
    have hab : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h =>
      Finset.disjoint_left.1 hAB ha (h ▸ hb)
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.mem_singleton] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with h | h
    · exact hxx1 h
    · exact hab _ (hX' x.2) _ (hY' (e x').2) h
    · exact hab _ (hX' x'.2) _ (hY' (e x).2) h.symm
    · exact hee h
  · intro Q hQ
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨⟨x.1, x.2, rfl⟩, ⟨(e x).1, (e x).2, rfl⟩⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]

/-- A path that belongs to two linkages `𝓟_g`, `𝓟_h` of a path of well-linked sets has `g = h`. -/
theorem wl_mem_P_unique {D : Digraph V} {p : WLData V} {w a b : ℕ}
    (hp : IsWLPath D p w a b) {g h : ℕ} (hg1 : a ≤ g) (hg2 : g < b) (hh1 : a ≤ h) (hh2 : h < b)
    {R : List V} (hRg : R ∈ p.P g) (hRh : R ∈ p.P h) : g = h := by
  by_contra hne
  obtain ⟨x, hx⟩ := Paper.Lib.exists_startsAt ((hp.2.2.2.2.2.2 g hg1 hg2).1.1.1 R hRg).1.1
  exact Finset.disjoint_left.1 (hp.2.2.2.2.2.1 g h hg1 hg2 hh1 hh2 hne)
    (Paper.Lib.mem_linkVerts_of_mem hRg (Paper.Lib.StartsAt.mem hx))
    (Paper.Lib.mem_linkVerts_of_mem hRh (Paper.Lib.StartsAt.mem hx))


/-- A path of `D` whose subgraph lies in `F` is a path of `F`. -/
theorem isPath_of_listGraph_isSubgraph {D F : Digraph V} {Q : List V} (hQ : IsPath D Q)
    (hF : (listGraph Q).IsSubgraph F) : IsPath F Q := by
  refine ⟨⟨hQ.1.1, fun v hv => hF.1 (Paper.Lib.mem_listGraph_verts.2 hv), ?_⟩, hQ.2⟩
  rw [Paper.Lib.isChain_iff_listArcs]
  intro e he
  exact hF.2 (Paper.Lib.mem_listGraph_arcs.2 ⟨he, Paper.Lib.IsWalk.fst_ne_snd hQ.1 he⟩)

/-! ## Iterated concatenations `concatFrom` -/

section ConcatFrom

variable {piece : ℕ → List V} {c : ℕ}

/-- Matching consecutive pieces: the last vertex of `piece k` is the first vertex of `piece (k+1)`,
for `c ≤ k < c + n`. -/
def Matches (piece : ℕ → List V) (c n : ℕ) : Prop :=
  ∀ k, c ≤ k → k < c + n → ∃ x, EndsAt (piece k) x ∧ StartsAt (piece (k + 1)) x

omit [DecidableEq V] in
theorem Matches.mono {n n' : ℕ} (h : Matches piece c n) (hn : n' ≤ n) : Matches piece c n' :=
  fun k h1 h2 => h k h1 (by omega)

omit [DecidableEq V] in
theorem concatFrom_zero (piece : ℕ → List V) (c : ℕ) : concatFrom piece c 0 = piece c := rfl

omit [DecidableEq V] in
theorem concatFrom_succ (piece : ℕ → List V) (c n : ℕ) :
    concatFrom piece c (n + 1) = concat (concatFrom piece c n) (piece (c + n + 1)) := rfl

/-- The digraph formed by the pieces `piece c, …, piece (c+n)`: the union of the digraphs
`listGraph (piece k)` that they form. Pieces without repeated vertices are walks of it
(`isWalk_piecesGraph`), so the claim `sec_prelim_digraphs.concat_wd` applies to their
concatenations. -/
def piecesGraph (piece : ℕ → List V) (c n : ℕ) : Digraph V :=
  Digraph.biUnion (Finset.Icc c (c + n)) (fun k => listGraph (piece k))

/-- Non-empty pieces without repeated vertices are walks of the digraph `piecesGraph` that they form. -/
theorem isWalk_piecesGraph {n : ℕ} (hnd : ∀ k, c ≤ k → k ≤ c + n → piece k ≠ [] ∧ (piece k).Nodup)
    {k : ℕ} (h1 : c ≤ k) (h2 : k ≤ c + n) : IsWalk (piecesGraph piece c n) (piece k) :=
  Paper.Lib.IsWalk.mono (Paper.Lib.isSubgraph_biUnion (f := fun k => listGraph (piece k))
    (Finset.mem_Icc.2 ⟨h1, h2⟩))
    (Paper.Lib.isPath_listGraph_of_nodup (hnd k h1 h2).1 (hnd k h1 h2).2).1

omit [DecidableEq V] in
/-- An iterated concatenation of matching walks of `F` is a walk of `F`, and it ends at the last
vertex of its last piece (derived from the claim `sec_prelim_digraphs.concat_wd`, which this lemma
takes as its argument). -/
theorem isWalk_endsAt_concatFrom (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {F : Digraph V} {n : ℕ} (hw : ∀ k, c ≤ k → k ≤ c + n → IsWalk F (piece k))
    (hm : Matches piece c n) :
    IsWalk F (concatFrom piece c n) ∧
      ∀ y, EndsAt (piece (c + n)) y → EndsAt (concatFrom piece c n) y := by
  induction n with
  | zero => exact ⟨hw c le_rfl (by omega), fun y h => h⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun k h1 h2 => hw k h1 (by omega)) (hm.mono (by omega))
    obtain ⟨x, hx1, hx2⟩ := hm (c + n) (by omega) (by omega)
    have hw' := hw (c + n + 1) (by omega) (by omega)
    rw [concatFrom_succ]
    exact ⟨Paper.Lib.IsWalk.concat hC ih1 hw' (ih2 x hx1) hx2,
      fun y hy => Paper.Lib.EndsAt.concat hC ih1 hw' (ih2 x hx1) hx2 hy⟩

omit [DecidableEq V] in
/-- The first vertex of an iterated concatenation of matching walks is the first vertex of its first
piece (derived from the claim `sec_prelim_digraphs.concat_wd`, which this lemma takes as its
argument). -/
theorem startsAt_concatFrom (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {F : Digraph V} {n : ℕ} (hw : ∀ k, c ≤ k → k ≤ c + n → IsWalk F (piece k))
    (hm : Matches piece c n) {x : V} (h : StartsAt (piece c) x) :
    StartsAt (concatFrom piece c n) x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have hw0 : ∀ k, c ≤ k → k ≤ c + n → IsWalk F (piece k) := fun k h1 h2 => hw k h1 (by omega)
    obtain ⟨ih1, ih2⟩ := isWalk_endsAt_concatFrom hC hw0 (hm.mono (by omega))
    obtain ⟨y, hy1, hy2⟩ := hm (c + n) (by omega) (by omega)
    rw [concatFrom_succ]
    exact Paper.Lib.StartsAt.concat hC ih1 (hw (c + n + 1) (by omega) (by omega)) (ih2 y hy1) hy2
      (ih hw0 (hm.mono (by omega)))

omit [DecidableEq V] in
/-- The last vertex of an iterated concatenation of matching walks is the last vertex of its last
piece (derived from the claim `sec_prelim_digraphs.concat_wd`, which this lemma takes as its
argument). -/
theorem endsAt_concatFrom (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {F : Digraph V} {n : ℕ} (hw : ∀ k, c ≤ k → k ≤ c + n → IsWalk F (piece k))
    (hm : Matches piece c n) {y : V} (h : EndsAt (piece (c + n)) y) :
    EndsAt (concatFrom piece c n) y :=
  (isWalk_endsAt_concatFrom hC hw hm).2 y h

omit [DecidableEq V] in
/-- An iterated concatenation with a non-empty first piece is non-empty (a fact about lists:
`Q₁ · Q₂ = Q₁ ++ tail(Q₂)`). -/
theorem concatFrom_ne_nil (h : piece c ≠ []) (n : ℕ) : concatFrom piece c n ≠ [] := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [concatFrom_succ, Paper.Lib.concat_eq]
    exact fun h' => ih (List.append_eq_nil_iff.1 h').1

omit [DecidableEq V] in
/-- The vertices of an iterated concatenation of matching pieces are the vertices of its pieces (a
fact about lists: `Q₁ · Q₂ = Q₁ ++ tail(Q₂)`, and the first vertex of each later piece is the last
vertex of the previous piece; no endpoint of a concatenation is used). -/
theorem mem_concatFrom {n : ℕ} (hm : Matches piece c n) {v : V} :
    v ∈ concatFrom piece c n ↔ ∃ k, c ≤ k ∧ k ≤ c + n ∧ v ∈ piece k := by
  induction n with
  | zero =>
    simp only [concatFrom_zero, Nat.add_zero]
    exact ⟨fun h => ⟨c, le_rfl, le_rfl, h⟩, fun ⟨k, h1, h2, h3⟩ => by
      rwa [show k = c by omega] at h3⟩
  | succ n ih =>
    obtain ⟨x, hx1, hx2⟩ := hm (c + n) (by omega) (by omega)
    rw [concatFrom_succ, Paper.Lib.concat_eq, List.mem_append, ih (hm.mono (by omega))]
    constructor
    · rintro (⟨k, h1, h2, h3⟩ | h)
      · exact ⟨k, h1, by omega, h3⟩
      · exact ⟨c + n + 1, by omega, by omega, List.mem_of_mem_tail h⟩
    · rintro ⟨k, h1, h2, h3⟩
      rcases (by omega : k ≤ c + n ∨ k = c + n + 1) with hk | rfl
      · exact Or.inl ⟨k, h1, hk, h3⟩
      · rw [Paper.Lib.StartsAt.eq_cons hx2, List.mem_cons] at h3
        rcases h3 with h3 | h3
        · exact Or.inl ⟨c + n, by omega, le_rfl, h3 ▸ Paper.Lib.EndsAt.mem hx1⟩
        · exact Or.inr h3

omit [DecidableEq V] in
/-- Splitting an iterated concatenation (for non-empty pieces). -/
theorem concatFrom_add {n k : ℕ} (hne : ∀ j, c ≤ j → j ≤ c + n + 1 + k → piece j ≠ []) :
    concatFrom piece c (n + 1 + k) =
      concat (concatFrom piece c n) (concatFrom piece (c + n + 1) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, concatFrom_succ,
      ih (fun j h1 h2 => hne j h1 (by omega)), concatFrom_succ,
      Paper.Lib.concat_assoc _ _ (concatFrom_ne_nil (hne _ (by omega) (by omega)) k)]
    congr 3
    omega

/-- The subgraph formed by an iterated concatenation of matching walks (of some digraph `G`) lies in
`F` if the subgraph of each piece does (the arc that joins two consecutive pieces is an arc of the later
piece, since the earlier part ends at its first vertex; derived from the claim
`sec_prelim_digraphs.concat_wd`, which this lemma takes as its argument). -/
theorem listGraph_concatFrom_isSubgraph (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {G : Digraph V} {n : ℕ} (hw : ∀ k, c ≤ k → k ≤ c + n → IsWalk G (piece k))
    (hm : Matches piece c n) {F : Digraph V}
    (h : ∀ k, c ≤ k → k ≤ c + n → (listGraph (piece k)).IsSubgraph F) :
    (listGraph (concatFrom piece c n)).IsSubgraph F := by
  induction n with
  | zero => exact h c le_rfl (by omega)
  | succ n ih =>
    obtain ⟨x, hx1, hx2⟩ := hm (c + n) (by omega) (by omega)
    have hA := endsAt_concatFrom hC (fun k h1 h2 => hw k h1 (by omega)) (hm.mono (by omega)) hx1
    have ih' := ih (fun k h1 h2 => hw k h1 (by omega)) (hm.mono (by omega))
      (fun k h1 h2 => h k h1 (by omega))
    have hB := h (c + n + 1) (by omega) le_rfl
    rw [concatFrom_succ]
    constructor
    · intro v hv
      rw [Paper.Lib.mem_listGraph_verts, Paper.Lib.mem_concat hA hx2] at hv
      rcases hv with hv | hv
      · exact ih'.1 (Paper.Lib.mem_listGraph_verts.2 hv)
      · exact hB.1 (Paper.Lib.mem_listGraph_verts.2 hv)
    · intro e he
      rw [Paper.Lib.mem_listGraph_arcs, Paper.Lib.mem_listArcs_concat hA hx2] at he
      rcases he with ⟨he | he, hne⟩
      · exact ih'.2 (Paper.Lib.mem_listGraph_arcs.2 ⟨he, hne⟩)
      · exact hB.2 (Paper.Lib.mem_listGraph_arcs.2 ⟨he, hne⟩)

omit [DecidableEq V] in
/-- `concatFrom piece 1 n` is the iterated concatenation `concatPieces piece (n+1)` of
`obs:concat`. -/
theorem concatFrom_one_eq_concatPieces (piece : ℕ → List V) (n : ℕ) :
    concatFrom piece 1 n = concatPieces piece (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [concatFrom_succ, ih, concatPieces.eq_3]
    congr 2
    omega

omit [DecidableEq V] in
/-- A contiguous block of matching walks is a contiguous part of a longer block (the two blocks
around it end and start at the common vertices; derived from the claim `sec_prelim_digraphs.concat_wd`,
which this lemma takes as its argument). -/
theorem concatFrom_infix (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {F : Digraph V}
    {d n e : ℕ} (hw : ∀ j, c ≤ j → j ≤ c + (d + e + n) → IsWalk F (piece j))
    (hm : Matches piece c (d + e + n)) :
    concatFrom piece (c + d) e <:+: concatFrom piece c (d + e + n) := by
  have hne : ∀ j, c ≤ j → j ≤ c + (d + e + n) → piece j ≠ [] :=
    fun j h1 h2 => Paper.Lib.IsWalk.ne_nil (hw j h1 h2)
  -- first the case `d = 0`: a prefix
  have hpre : ∀ (c' : ℕ), (∀ j, c' ≤ j → j ≤ c' + (e + n) → piece j ≠ []) →
      concatFrom piece c' e <+: concatFrom piece c' (e + n) := by
    intro c' hne'
    cases n with
    | zero => exact List.prefix_refl _
    | succ n =>
      rw [show e + (n + 1) = e + 1 + n by omega,
        concatFrom_add (fun j h1 h2 => hne' j h1 (by omega)), Paper.Lib.concat_eq]
      exact List.prefix_append _ _
  rcases d with _ | d
  · simpa using (hpre c (fun j h1 h2 => hne j h1 (by omega))).isInfix
  · -- `concatFrom c (d+1+e+n) = concatFrom c d · concatFrom (c+d+1) (e+n)`
    rw [show d + 1 + e + n = d + 1 + (e + n) by omega,
      concatFrom_add (fun j h1 h2 => hne j h1 (by omega)), Paper.Lib.concat_eq]
    obtain ⟨x, hx1, hx2⟩ := hm (c + d) (by omega) (by omega)
    have hA := endsAt_concatFrom hC (n := d) (fun k h1 h2 => hw k h1 (by omega)) (hm.mono (by omega))
      hx1
    have hB := startsAt_concatFrom hC (c := c + d + 1) (n := e + n)
      (fun k h1 h2 => hw k (by omega) (by omega)) (fun k h1 h2 => hm k (by omega) (by omega)) hx2
    rw [Paper.Lib.EndsAt.eq_dropLast_append hA, List.append_assoc, List.singleton_append,
      ← Paper.Lib.StartsAt.eq_cons hB, show c + (d + 1) = c + d + 1 by omega]
    exact ((hpre (c + d + 1) (fun j h1 h2 => hne j (by omega) (by omega))).isInfix).trans
      (List.suffix_append _ _).isInfix

end ConcatFrom

/-! ## The concatenation of `obs:concat` and the alternating concatenation -/

section LinkConcat

omit [DecidableEq V] in
theorem concatPieces_congr {q q' : ℕ → List V} (n : ℕ)
    (h : ∀ c, 1 ≤ c → c ≤ n + 1 → q c = q' c) : concatPieces q (n + 1) = concatPieces q' (n + 1) := by
  induction n with
  | zero => exact h 1 le_rfl le_rfl
  | succ n ih =>
    rw [concatPieces.eq_3, concatPieces.eq_3, ih (fun c h1 h2 => h c h1 (by omega)), h (n + 2) (by omega) le_rfl]

omit [DecidableEq V] in
/-- The pieces `q 1, …, q r` of a sequence of pieces lie in `L 1, …, L r`. -/
theorem IsPieceSeq.mem_of_le {L : ℕ → Finset (List V)} {r : ℕ} {q : ℕ → List V}
    (hq : IsPieceSeq L r q) {c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ r) : q c ∈ L c := by
  rcases Nat.eq_or_lt_of_le h1 with rfl | h
  · exact hq.1
  · obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    exact (hq.2 d (by omega) (by omega)).1

omit [DecidableEq V] in
/-- The iterated concatenation of `obs:concat` of a sequence of pieces that are walks of `F` ends at the
last vertex of its last piece (derived from the claim `sec_prelim_digraphs.concat_wd`, which this lemma
takes as its argument). -/
theorem endsAt_concatPieces (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {F : Digraph V}
    {L : ℕ → Finset (List V)} {q : ℕ → List V} {n : ℕ}
    (hw : ∀ c, 1 ≤ c → c ≤ n + 1 → IsWalk F (q c))
    (hq : IsPieceSeq L (n + 1) q) {y : V} (hy : EndsAt (q (n + 1)) y) :
    EndsAt (concatPieces q (n + 1)) y := by
  rw [← concatFrom_one_eq_concatPieces]
  refine endsAt_concatFrom hC (fun k h1 h2 => hw k h1 (by omega))
    (fun k h1 h2 => (hq.2 k h1 (by omega)).2) ?_
  rwa [show 1 + n = n + 1 by omega]

/-- The elements of `linkConcat L r` are the concatenations `Q₁ ⋯ Q_r` of the sequences of pieces,
when `1 ≤ r` and the lists of `L 1, …, L r` are walks of a digraph `F` (the test `R.head? = P.getLast?`
of `linkConcat` compares with the last vertex of the concatenation so far, which is derived from the
claim `sec_prelim_digraphs.concat_wd`, taken as the argument `hC`). -/
theorem mem_linkConcat (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {F : Digraph V}
    {L : ℕ → Finset (List V)} {r : ℕ} (hr : 1 ≤ r)
    (hw : ∀ c, 1 ≤ c → c ≤ r → ∀ Q ∈ L c, IsWalk F Q) {P : List V} :
    P ∈ linkConcat L r ↔ ∃ q, IsPieceSeq L r q ∧ P = concatPieces q r := by
  obtain ⟨N, rfl⟩ : ∃ N, r = N + 1 := ⟨r - 1, by omega⟩
  have hne : ∀ c, 1 ≤ c → c ≤ N + 1 → ∀ Q ∈ L c, Q ≠ [] :=
    fun c h1 h2 Q hQ => Paper.Lib.IsWalk.ne_nil (hw c h1 h2 Q hQ)
  have hwq : ∀ n, n ≤ N → ∀ q, IsPieceSeq L (n + 1) q → ∀ c, 1 ≤ c → c ≤ n + 1 → IsWalk F (q c) :=
    fun n hn q hq c h1 h2 => hw c h1 (by omega) _ (IsPieceSeq.mem_of_le hq h1 h2)
  have key : ∀ n, n ≤ N → (∀ c, 1 ≤ c → c ≤ n + 1 → ∀ Q ∈ L c, Q ≠ []) → ∀ P,
      (P ∈ linkConcat L (n + 1) ↔ ∃ q, IsPieceSeq L (n + 1) q ∧ P = concatPieces q (n + 1)) := by
    intro n
    induction n with
    | zero =>
      intro _ _ P
      show P ∈ L 1 ↔ _
      constructor
      · intro hP
        exact ⟨fun _ => P, ⟨hP, fun c h1 h2 => by omega⟩, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact hq.1
    | succ n ih =>
      intro hn hne P
      have ih' := ih (by omega) (fun c h1 h2 => hne c h1 (by omega))
      rw [linkConcat.eq_3, Finset.mem_biUnion]
      constructor
      · rintro ⟨P₀, hP₀, hP⟩
        obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hP
        rw [Finset.mem_filter] at hR
        obtain ⟨q, hq, rfl⟩ := (ih' P₀).1 hP₀
        let q' : ℕ → List V := fun c => if c = n + 2 then R else q c
        have hq'q : ∀ c, 1 ≤ c → c ≤ n + 1 → q' c = q c := fun c _ h2 => by
          simp only [q', show c ≠ n + 2 by omega, ite_false]
        have hmem : q (n + 1) ∈ L (n + 1) := by
          rcases Nat.eq_zero_or_pos n with h0 | hpos
          · rw [h0]; exact hq.1
          · have := (hq.2 n (by omega) (by omega)).1
            exact this
        obtain ⟨v, hv⟩ := Paper.Lib.exists_endsAt (hne (n + 1) (by omega) (by omega) _ hmem)
        have hPv := endsAt_concatPieces hC (hwq n (by omega) q hq) hq hv
        refine ⟨q', ⟨?_, fun c h1 h2 => ?_⟩, ?_⟩
        · rw [hq'q 1 le_rfl (by omega)]; exact hq.1
        · rcases (by omega : c < n + 1 ∨ c = n + 1) with hc | hc
          · rw [hq'q c h1 (by omega), hq'q (c + 1) (by omega) (by omega)]
            exact hq.2 c h1 hc
          · subst hc
            simp only [q', ite_true, show n + 1 ≠ n + 2 by omega, ite_false]
            refine ⟨hR.1, v, hv, ?_⟩
            show R.head? = some v
            rw [hR.2]; exact hPv
        · rw [concatPieces.eq_3, concatPieces_congr n (fun c h1 h2 => (hq'q c h1 h2).symm)]
          simp only [q', ite_true]
      · rintro ⟨q, hq, rfl⟩
        have hq1 : IsPieceSeq L (n + 1) q := ⟨hq.1, fun c h1 h2 => hq.2 c h1 (by omega)⟩
        obtain ⟨hR, v, hv1, hv2⟩ := hq.2 (n + 1) (by omega) (by omega)
        refine ⟨concatPieces q (n + 1), (ih' _).2 ⟨q, hq1, rfl⟩,
          Finset.mem_image.2 ⟨q (n + 2), ?_, (concatPieces.eq_3 q n).symm⟩⟩
        rw [Finset.mem_filter]
        refine ⟨hR, ?_⟩
        show (q (n + 2)).head? = (concatPieces q (n + 1)).getLast?
        rw [show (q (n + 2)).head? = some v from hv2]
        exact (endsAt_concatPieces hC (hwq n (by omega) q hq1) hq1 hv1).symm
  exact key N le_rfl hne P

end LinkConcat

section AltSeq

variable {L M : ℕ → Finset (List V)}

omit [DecidableEq V] in
theorem altSeq_odd (L M : ℕ → Finset (List V)) {μ : ℕ} (h : 1 ≤ μ) : altSeq L M (2 * μ - 1) = L μ := by
  simp only [altSeq, show (2 * μ - 1) % 2 = 1 by omega, ite_true]
  congr 1
  omega

omit [DecidableEq V] in
theorem altSeq_even (L M : ℕ → Finset (List V)) (μ : ℕ) : altSeq L M (2 * μ) = M μ := by
  simp only [altSeq, show ¬ (2 * μ) % 2 = 1 by omega, ite_false]
  congr 1
  omega

theorem odd_or_even {c : ℕ} (hc : 1 ≤ c) : (∃ μ, 1 ≤ μ ∧ c = 2 * μ - 1) ∨ (∃ μ, 1 ≤ μ ∧ c = 2 * μ) := by
  rcases Nat.even_or_odd c with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact Or.inr ⟨k, by omega, by omega⟩
  · exact Or.inl ⟨k + 1, by omega, by omega⟩

omit [DecidableEq V] in
/-- For `m ≥ 1`, the sequences of pieces of `lem:s3-parts` (iii) are those of `obs:concat` for the
linkages `altSeq L M 1, …, altSeq L M (2m-1)`. -/
theorem isAltPieces_iff_isPieceSeq {m : ℕ} (hm : 1 ≤ m) (piece : ℕ → List V) :
    IsAltPieces L M m piece ↔ IsPieceSeq (altSeq L M) (2 * m - 1) piece := by
  constructor
  · rintro ⟨hL, hM, hmatch⟩
    refine ⟨?_, fun c h1 h2 => ⟨?_, hmatch c h1 h2⟩⟩
    · have := hL 1 le_rfl hm
      rwa [show 2 * 1 - 1 = 1 by rfl, ← altSeq_odd L M le_rfl] at this
    · rcases odd_or_even (by omega : 1 ≤ c + 1) with ⟨μ, hμ, hc⟩ | ⟨μ, hμ, hc⟩
      · rw [hc, altSeq_odd L M hμ]; exact hc ▸ hL μ hμ (by omega)
      · rw [hc, altSeq_even L M]; exact hc ▸ hM μ hμ (by omega)
  · rintro ⟨h1, h2⟩
    refine ⟨fun μ hμ hμm => ?_, fun μ hμ hμm => ?_, fun c hc1 hc2 => (h2 c hc1 hc2).2⟩
    · rcases (by omega : μ = 1 ∨ 2 ≤ μ) with rfl | hμ2
      · rw [← altSeq_odd L M (le_refl 1)]; exact h1
      · have := (h2 (2 * μ - 2) (by omega) (by omega)).1
        rwa [show 2 * μ - 2 + 1 = 2 * μ - 1 by omega, altSeq_odd L M hμ] at this
    · have := (h2 (2 * μ - 1) (by omega) (by omega)).1
      rwa [show 2 * μ - 1 + 1 = 2 * μ by omega, altSeq_even L M] at this

/-- Consecutive non-empty intervals `[α_μ, β_μ]` (`α_{μ+1} = β_μ + 1`) are increasing: `β_μ < α_{μ'}`
for `μ < μ'`. -/
theorem interval_lt {m : ℕ} {α β : ℕ → ℕ} (hne : ∀ μ, 1 ≤ μ → μ ≤ m → α μ ≤ β μ)
    (hcons : ∀ μ, 1 ≤ μ → μ < m → α (μ + 1) = β μ + 1) :
    ∀ μ μ', 1 ≤ μ → μ < μ' → μ' ≤ m → β μ < α μ' := by
  intro μ μ' h1 h2 h3
  induction μ' with
  | zero => omega
  | succ k ih =>
    rcases (by omega : k = μ ∨ μ < k) with hk | hk
    · rw [hk, hcons μ h1 (by omega)]; omega
    · have := ih hk (by omega)
      rw [hcons k (by omega) (by omega)]
      have := hne k (by omega) (by omega)
      omega

/-- Consecutive non-empty intervals are monotone: `α_μ ≤ α_{μ'}` and `β_μ ≤ β_{μ'}` for `μ ≤ μ'`. -/
theorem interval_le {m : ℕ} {α β : ℕ → ℕ} (hne : ∀ μ, 1 ≤ μ → μ ≤ m → α μ ≤ β μ)
    (hcons : ∀ μ, 1 ≤ μ → μ < m → α (μ + 1) = β μ + 1) :
    ∀ μ μ', 1 ≤ μ → μ ≤ μ' → μ' ≤ m → α μ ≤ α μ' ∧ β μ ≤ β μ' := by
  intro μ μ' h1 h2 h3
  rcases (by omega : μ = μ' ∨ μ < μ') with rfl | h
  · exact ⟨le_rfl, le_rfl⟩
  · have := interval_lt hne hcons μ μ' h1 h h3
    have := hne μ h1 (by omega)
    have := hne μ' (by omega) h3
    omega

end AltSeq

/-! ## Lists -/

section Lists

theorem subpath_eq_of_infix {Q Y : List V} (hQ : Q.Nodup) (hY : Y <:+: Q) {u v : V} (hu : u ∈ Y)
    (hv : v ∈ Y) : subpath Q u v = subpath Y u v := by
  obtain ⟨A, B, rfl⟩ := hY
  have hnd := hQ
  rw [List.append_assoc, List.nodup_append] at hnd
  have huA : u ∉ A := fun h => hnd.2.2 u h u (List.mem_append_left _ hu) rfl
  have hvA : v ∉ A := fun h => hnd.2.2 v h v (List.mem_append_left _ hv) rfl
  have hidx : ∀ x, x ∉ A → x ∈ Y → (A ++ Y ++ B).idxOf x = A.length + Y.idxOf x := by
    intro x hxA hxY
    rw [List.append_assoc, List.idxOf_append_of_notMem hxA, List.idxOf_append_of_mem hxY]
  have hiu : Y.idxOf u < Y.length := List.idxOf_lt_length_of_mem hu
  have hiv : Y.idxOf v < Y.length := List.idxOf_lt_length_of_mem hv
  simp only [subpath]
  rw [hidx u huA hu, hidx v hvA hv, List.append_assoc, List.drop_append,
    List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
    List.drop_append_of_le_length hiu.le,
    show A.length + Y.idxOf v + 1 - (A.length + Y.idxOf u) = Y.idxOf v + 1 - Y.idxOf u by omega,
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

omit [DecidableEq V] in
/-- In a list without repetitions `A ++ B`, every vertex of `A` precedes every vertex of `B`. -/
theorem precedes_of_append {A B : List V} (hnd : (A ++ B).Nodup) {x y : V} (hx : x ∈ A)
    (hy : y ∈ B) : Precedes (A ++ B) x y := by
  rw [List.nodup_append] at hnd
  refine ⟨fun h => hnd.2.2 x hx y hy h, ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  refine ⟨i, A.length + j, by omega, ?_, ?_⟩
  · rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj]

end Lists

end Paper.Lib.PrelimTextbookWL2

/-! ## A path of well-linked sets of width `w` and length `1` with complete bipartite clusters -/

namespace Paper.Lib.PrelimTextbookWL2

open Paper.Defs

/-- The vertex type of the example: `(h, false, j)` is `a_{h,j}`, `(h, true, j)` is `b_{h,j}`. -/
abbrev BV := ℕ × Bool × ℕ

/-- `A(S_h) = {a_{h,j} | j < w}`. -/
def bipA (w h : ℕ) : Finset BV := (Finset.range w).image (fun j => (h, false, j))

/-- `B(S_h) = {b_{h,j} | j < w}`. -/
def bipB (w h : ℕ) : Finset BV := (Finset.range w).image (fun j => (h, true, j))

theorem mem_bipA {w h : ℕ} {v : BV} : v ∈ bipA w h ↔ v.1 = h ∧ v.2.1 = false ∧ v.2.2 < w := by
  obtain ⟨x, y, z⟩ := v
  simp only [bipA, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, hj⟩
  · rintro ⟨rfl, rfl, hz⟩; exact ⟨z, hz, rfl, rfl, rfl⟩

theorem mem_bipB {w h : ℕ} {v : BV} : v ∈ bipB w h ↔ v.1 = h ∧ v.2.1 = true ∧ v.2.2 < w := by
  obtain ⟨x, y, z⟩ := v
  simp only [bipB, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, hj⟩
  · rintro ⟨rfl, rfl, hz⟩; exact ⟨z, hz, rfl, rfl, rfl⟩

theorem bipA_card (w h : ℕ) : (bipA w h).card = w := by
  rw [bipA, Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy), Finset.card_range]

theorem bipB_card (w h : ℕ) : (bipB w h).card = w := by
  rw [bipB, Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy), Finset.card_range]

theorem bipAB_disjoint (w h h' : ℕ) : Disjoint (bipA w h) (bipB w h') := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  rw [mem_bipA] at hv
  rw [mem_bipB] at hv'
  rw [hv.2.1] at hv'
  exact Bool.false_ne_true hv'.2.1

/-- The cluster `S_h`: vertex set `A(S_h) ∪ B(S_h)` and all arcs from `A(S_h)` to `B(S_h)`. -/
def bipS (w h : ℕ) : Digraph BV where
  verts := bipA w h ∪ bipB w h
  arcs := bipA w h ×ˢ bipB w h
  arcs_sub := fun e he => by
    rw [Finset.mem_product] at he
    exact ⟨Finset.mem_union_left _ he.1, Finset.mem_union_right _ he.2⟩
  loopless := fun e he heq => by
    rw [Finset.mem_product] at he
    exact Finset.disjoint_left.1 (bipAB_disjoint w h h) he.1 (heq ▸ he.2)

/-- The joining linkage `𝓟_0 = {b_{0,j} a_{1,j} | j < w}`. -/
def bipJoin (w : ℕ) : Finset (List BV) :=
  (Finset.range w).image (fun j => [(0, true, j), (1, false, j)])

/-- The host digraph: the union of the two clusters and of the joining paths. -/
def bipD (w : ℕ) : Digraph BV := (bipS w 0).union ((bipS w 1).union (linkGraph (bipJoin w)))

/-- The path of well-linked sets with the clusters `S_0, S_1` and the linkage `𝓟_0`. -/
def bipPath (w : ℕ) : WLData BV := ⟨bipS w, bipA w, bipB w, fun _ => bipJoin w⟩

theorem mem_bipS_verts {w h : ℕ} {v : BV} : v ∈ (bipS w h).verts ↔ v.1 = h ∧ v.2.2 < w := by
  obtain ⟨x, y, z⟩ := v
  simp only [bipS, Finset.mem_union, mem_bipA, mem_bipB]
  cases y <;> simp

theorem bipJoin_card (w : ℕ) : (bipJoin w).card = w := by
  rw [bipJoin, Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy),
    Finset.card_range]

/-- The example is a path of well-linked sets of width `w ≥ 1` and length `1` in `bipD w`. -/
theorem bipPath_isWLPath {w : ℕ} (hw : 1 ≤ w) : IsWLPath (bipD w) (bipPath w) w 0 1 := by
  have hS0 : (bipS w 0).IsSubgraph (bipD w) := Paper.Lib.isSubgraph_union_left _ _
  have hS1 : (bipS w 1).IsSubgraph (bipD w) :=
    Paper.Lib.IsSubgraph.trans (Paper.Lib.isSubgraph_union_left _ _)
      (Paper.Lib.isSubgraph_union_right _ _)
  have hJ : (linkGraph (bipJoin w)).IsSubgraph (bipD w) :=
    Paper.Lib.IsSubgraph.trans (Paper.Lib.isSubgraph_union_right _ _)
      (Paper.Lib.isSubgraph_union_right _ _)
  refine ⟨hw, zero_le_one, fun i _ hi => ?_, fun i j _ hi _ hj hij => ?_, fun i _ _ => ?_,
    fun i j _ hi _ hj hij => ?_, fun i _ hi => ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact hS0
    · exact hS1
  · show Disjoint (bipS w i).verts (bipS w j).verts
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [mem_bipS_verts] at hv hv'
    exact hij (hv.1.symm.trans hv'.1)
  · refine ⟨Finset.subset_union_left, Finset.subset_union_right, bipAB_disjoint w i i, bipA_card w i,
      bipB_card w i, wellLinkedTo_of_complete (bipAB_disjoint w i i) ?_⟩
    intro a ha b hb
    exact Finset.mem_product.2 ⟨ha, hb⟩
  · omega
  · have hi0 : i = 0 := by omega
    subst hi0
    have hpaths : ∀ Q ∈ bipJoin w, ∃ j, j < w ∧ Q = [(0, true, j), (1, false, j)] := by
      intro Q hQ
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hQ
      exact ⟨j, Finset.mem_range.1 hj, rfl⟩
    refine ⟨⟨⟨fun Q hQ => ?_, ?_⟩, fun Q hQ => ?_⟩, bipJoin_card w, fun Q hQ => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := hpaths Q hQ
      refine Paper.Lib.isPath_pair.2 (hJ.2 ?_)
      rw [Paper.Lib.mem_linkGraph_arcs]
      exact ⟨_, hQ, Paper.Lib.mem_listGraph_arcs.2 ⟨by simp [listArcs], by simp⟩⟩
    · intro Q hQ Q' hQ' hne
      obtain ⟨j, -, rfl⟩ := hpaths Q hQ
      obtain ⟨j', -, rfl⟩ := hpaths Q' hQ'
      have hjj : j ≠ j' := fun h => hne (h ▸ rfl)
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton] at hv hv'
      rcases hv with rfl | rfl <;> rcases hv' with h | h <;> simp_all
    · obtain ⟨j, hj, rfl⟩ := hpaths Q hQ
      exact ⟨⟨_, mem_bipB.2 ⟨rfl, rfl, hj⟩, rfl⟩, ⟨_, mem_bipA.2 ⟨rfl, rfl, hj⟩, rfl⟩⟩
    · obtain ⟨j, hj, rfl⟩ := hpaths Q hQ
      refine ⟨?_, ?_, fun h _ hh hh0 hh1 => by omega⟩
      · rw [InternallyDisjoint, Paper.Lib.innerVerts_pair]; exact Finset.disjoint_empty_left _
      · rw [InternallyDisjoint, Paper.Lib.innerVerts_pair]; exact Finset.disjoint_empty_left _

/-- The shape of the example: the clusters have the vertex sets `A(S_h) ∪ B(S_h)` and all arcs from
`A(S_h)` to `B(S_h)`, and the joining paths are single arcs. -/
theorem bipPath_shape (w : ℕ) :
    (∀ h, ((bipPath w).S h).verts = (bipPath w).A h ∪ (bipPath w).B h ∧
      ((bipPath w).S h).arcs = (bipPath w).A h ×ˢ (bipPath w).B h) ∧
    ∀ Q ∈ (bipPath w).P 0, Q.length = 2 := by
  refine ⟨fun h => ⟨rfl, rfl⟩, fun Q hQ => ?_⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hQ
  rfl

end Paper.Lib.PrelimTextbookWL2
