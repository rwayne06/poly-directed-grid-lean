import Paper.Lib.Paths
import Paper.Defs.WellLinked
import Paper.Statements.PrelimWL

/-!
# Helpers: linkages, well-linked sets and linked sets

General lemmas about linkages (`IsLinkage`, `IsXYLinkage`, `starts`, `ends`, `linkVerts`,
`linkGraph`, `linkRev`) and about `WellLinkedTo` and `IsLinkedSet` (helpers for the proofs). A helper
never states a claim of the paper: the lemmas whose content is a claim of Sections 3.1 or 3.3 (or a
conjunct or strengthening of one) take that claim as their first argument `hC` and are derived from
it, and the lemmas proved with them take the same claims as arguments, so that every proof using
them has these claims among its hypotheses:
* `IsLinkage.eq_of_startsAt`, `IsLinkage.eq_of_endsAt`: `sec_prelim_digraphs.linkage_distinct_ends`;
* `IsLinkage.card_starts`, `IsLinkage.card_ends` (and `IsLinkage.card_le`,
  `IsXYLinkage.card_le_left`, `IsXYLinkage.card_le_right`): `sec_prelim_digraphs.linkage_card`;
* `IsXYLinkage.rev`, `isXYLinkage_linkRev_iff`, `IsLinkage.rev`, `isLinkage_linkRev_iff` (and
  `IsLinkedSet.rev`, `isLinkedSet_rev_iff`): `sec_prelim_digraphs.linkage_rev`;
* `IsXYLinkage.starts_eq`, `IsXYLinkage.ends_eq`: `obs_full_linkage`;
  `IsXYLinkage.existsUnique_startsAt`, `IsXYLinkage.existsUnique_endsAt`: `obs_full_linkage.unique`;
* `linkGraph_isSubgraph`, `IsLinkage.linkGraph_isSubgraph`: `sec_prelim_digraphs.path_subgraph`;
* `isXYLinkage_trivial`: `sec_prelim_digraphs.trivial_path`;
* `WellLinkedTo.subset`, `IsLinkedSet.subset`: `obs_linked.i`; `WellLinkedTo.mono`,
  `IsLinkedSet.mono`: `obs_linked.ii`; `WellLinkedTo.rev`, `wellLinkedTo_rev_iff`: `obs_linked.iii`.
The other lemmas are facts about the definitions (membership in `st(𝓡)`, `en(𝓡)`, `V(𝓡)`, the
reversal `linkRev` as an operation on families of lists, unions and subsets of linkages).
-/

namespace Paper.Lib

open Paper.Defs

variable {V : Type} [DecidableEq V]

/-! ### Starts, ends and vertices of a family of lists -/

section Sets

variable {R R₁ R₂ : Finset (List V)} {Q : List V} {x : V}

/-- `x ∈ st(𝓡)` iff some list of `𝓡` starts at `x`. -/
theorem mem_starts : x ∈ starts R ↔ ∃ Q ∈ R, StartsAt Q x := by
  simp only [starts, Finset.mem_biUnion, Option.mem_toFinset, Option.mem_def, StartsAt]

/-- `x ∈ en(𝓡)` iff some list of `𝓡` ends at `x`. -/
theorem mem_ends : x ∈ ends R ↔ ∃ Q ∈ R, EndsAt Q x := by
  simp only [ends, Finset.mem_biUnion, Option.mem_toFinset, Option.mem_def, EndsAt]

/-- `x ∈ V(𝓡)` iff `x` is a vertex of some list of `𝓡`. -/
theorem mem_linkVerts : x ∈ linkVerts R ↔ ∃ Q ∈ R, x ∈ Q := by
  simp only [linkVerts, Finset.mem_biUnion, List.mem_toFinset]

/-- The start of a member is in `st(𝓡)`. -/
theorem mem_starts_of_startsAt (hQ : Q ∈ R) (h : StartsAt Q x) : x ∈ starts R :=
  mem_starts.2 ⟨Q, hQ, h⟩

/-- The end of a member is in `en(𝓡)`. -/
theorem mem_ends_of_endsAt (hQ : Q ∈ R) (h : EndsAt Q x) : x ∈ ends R :=
  mem_ends.2 ⟨Q, hQ, h⟩

/-- A vertex of a member is in `V(𝓡)`. -/
theorem mem_linkVerts_of_mem (hQ : Q ∈ R) (hx : x ∈ Q) : x ∈ linkVerts R :=
  mem_linkVerts.2 ⟨Q, hQ, hx⟩

/-- The vertices of a member are vertices of the family. -/
theorem toFinset_subset_linkVerts (hQ : Q ∈ R) : Q.toFinset ⊆ linkVerts R :=
  fun _ hx => mem_linkVerts_of_mem hQ (List.mem_toFinset.1 hx)

/-- `st(𝓡) ⊆ V(𝓡)`. -/
theorem starts_subset_linkVerts : starts R ⊆ linkVerts R := fun _ hx => by
  obtain ⟨Q, hQ, h⟩ := mem_starts.1 hx; exact mem_linkVerts_of_mem hQ (StartsAt.mem h)

/-- `en(𝓡) ⊆ V(𝓡)`. -/
theorem ends_subset_linkVerts : ends R ⊆ linkVerts R := fun _ hx => by
  obtain ⟨Q, hQ, h⟩ := mem_ends.1 hx; exact mem_linkVerts_of_mem hQ (EndsAt.mem h)

/-- `st(∅) = ∅`. -/
@[simp] theorem starts_empty : starts (∅ : Finset (List V)) = ∅ := rfl

/-- `en(∅) = ∅`. -/
@[simp] theorem ends_empty : ends (∅ : Finset (List V)) = ∅ := rfl

/-- `V(∅) = ∅`. -/
@[simp] theorem linkVerts_empty : linkVerts (∅ : Finset (List V)) = ∅ := rfl

/-- `st(𝓡₁ ∪ 𝓡₂) = st(𝓡₁) ∪ st(𝓡₂)`. -/
theorem starts_union : starts (R₁ ∪ R₂) = starts R₁ ∪ starts R₂ := Finset.union_biUnion

/-- `en(𝓡₁ ∪ 𝓡₂) = en(𝓡₁) ∪ en(𝓡₂)`. -/
theorem ends_union : ends (R₁ ∪ R₂) = ends R₁ ∪ ends R₂ := Finset.union_biUnion

/-- `V(𝓡₁ ∪ 𝓡₂) = V(𝓡₁) ∪ V(𝓡₂)`. -/
theorem linkVerts_union : linkVerts (R₁ ∪ R₂) = linkVerts R₁ ∪ linkVerts R₂ := Finset.union_biUnion

/-- `V(𝓡 ∪ {Q}) = V(Q) ∪ V(𝓡)`. -/
theorem linkVerts_insert : linkVerts (insert Q R) = Q.toFinset ∪ linkVerts R :=
  Finset.biUnion_insert

/-- `V({Q}) = V(Q)`. -/
theorem linkVerts_singleton : linkVerts ({Q} : Finset (List V)) = Q.toFinset :=
  Finset.singleton_biUnion

/-- `st` is monotone. -/
theorem starts_mono (h : R₁ ⊆ R₂) : starts R₁ ⊆ starts R₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- `en` is monotone. -/
theorem ends_mono (h : R₁ ⊆ R₂) : ends R₁ ⊆ ends R₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- `V(𝓡)` is monotone in `𝓡`. -/
theorem linkVerts_mono (h : R₁ ⊆ R₂) : linkVerts R₁ ⊆ linkVerts R₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- `st({Q}) = {x}` if `Q` starts at `x`. -/
theorem starts_singleton (h : StartsAt Q x) : starts ({Q} : Finset (List V)) = {x} := by
  ext y; rw [mem_starts, Finset.mem_singleton]
  constructor
  · rintro ⟨Q', hQ', hy⟩; rw [Finset.mem_singleton] at hQ'; subst hQ'; exact StartsAt.unique hy h
  · rintro rfl; exact ⟨Q, Finset.mem_singleton_self Q, h⟩

/-- `en({Q}) = {y}` if `Q` ends at `y`. -/
theorem ends_singleton (h : EndsAt Q x) : ends ({Q} : Finset (List V)) = {x} := by
  ext y; rw [mem_ends, Finset.mem_singleton]
  constructor
  · rintro ⟨Q', hQ', hy⟩; rw [Finset.mem_singleton] at hQ'; subst hQ'; exact EndsAt.unique hy h
  · rintro rfl; exact ⟨Q, Finset.mem_singleton_self Q, h⟩

/-! #### Reversal of a family -/

/-- Membership in `𝓡^rev`. -/
theorem mem_linkRev : Q ∈ linkRev R ↔ Q.reverse ∈ R := by
  simp only [linkRev, Finset.mem_image]
  constructor
  · rintro ⟨Q', hQ', rfl⟩; simpa using hQ'
  · intro h; exact ⟨Q.reverse, h, List.reverse_reverse Q⟩

/-- The reverse of a member of `𝓡` is a member of `𝓡^rev`. -/
theorem reverse_mem_linkRev (h : Q ∈ R) : Q.reverse ∈ linkRev R := by
  rw [mem_linkRev, List.reverse_reverse]; exact h

/-- `(𝓡^rev)^rev = 𝓡`. -/
@[simp] theorem linkRev_linkRev (R : Finset (List V)) : linkRev (linkRev R) = R := by
  ext Q; rw [mem_linkRev, mem_linkRev, List.reverse_reverse]

/-- `|𝓡^rev| = |𝓡|`. -/
@[simp] theorem card_linkRev (R : Finset (List V)) : (linkRev R).card = R.card :=
  Finset.card_image_of_injective _ List.reverse_injective

/-- `st(𝓡^rev) = en(𝓡)`. -/
@[simp] theorem starts_linkRev (R : Finset (List V)) : starts (linkRev R) = ends R := by
  ext x; rw [mem_starts, mem_ends]
  constructor
  · rintro ⟨Q, hQ, h⟩; exact ⟨Q.reverse, mem_linkRev.1 hQ, endsAt_reverse.2 h⟩
  · rintro ⟨Q, hQ, h⟩; exact ⟨Q.reverse, reverse_mem_linkRev hQ, startsAt_reverse.2 h⟩

/-- `en(𝓡^rev) = st(𝓡)`. -/
@[simp] theorem ends_linkRev (R : Finset (List V)) : ends (linkRev R) = starts R := by
  rw [← starts_linkRev (linkRev R), linkRev_linkRev]

/-- `V(𝓡^rev) = V(𝓡)`. -/
@[simp] theorem linkVerts_linkRev (R : Finset (List V)) : linkVerts (linkRev R) = linkVerts R := by
  ext x; rw [mem_linkVerts, mem_linkVerts]
  constructor
  · rintro ⟨Q, hQ, h⟩; exact ⟨Q.reverse, mem_linkRev.1 hQ, List.mem_reverse.2 h⟩
  · rintro ⟨Q, hQ, h⟩; exact ⟨Q.reverse, reverse_mem_linkRev hQ, List.mem_reverse.2 h⟩

/-- `∅^rev = ∅`. -/
@[simp] theorem linkRev_empty : linkRev (∅ : Finset (List V)) = ∅ := rfl

/-- `(𝓡₁ ∪ 𝓡₂)^rev = 𝓡₁^rev ∪ 𝓡₂^rev`. -/
theorem linkRev_union : linkRev (R₁ ∪ R₂) = linkRev R₁ ∪ linkRev R₂ := Finset.image_union _ _

/-! #### The digraph formed by a family -/

/-- `V(D(𝓡)) = V(𝓡)`. -/
@[simp] theorem linkGraph_verts (R : Finset (List V)) : (linkGraph R).verts = linkVerts R := rfl

/-- The arcs of `D(𝓡)`: the arcs of the subgraphs formed by its members. -/
theorem mem_linkGraph_arcs {e : V × V} : e ∈ (linkGraph R).arcs ↔ ∃ Q ∈ R, e ∈ (listGraph Q).arcs :=
  Finset.mem_biUnion

/-- Each member forms a subgraph of `D(𝓡)`. -/
theorem listGraph_isSubgraph_linkGraph (h : Q ∈ R) : (listGraph Q).IsSubgraph (linkGraph R) :=
  isSubgraph_biUnion h

/-- `D(𝓡) ⊆ D` if all members of `𝓡` are paths of `D` (each path is a subgraph of `D` by the claim
`sec_prelim_digraphs.path_subgraph`, taken as the argument `hC`). -/
theorem linkGraph_isSubgraph (hC : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    {D : Digraph V} (h : ∀ Q ∈ R, IsPath D Q) : (linkGraph R).IsSubgraph D :=
  biUnion_isSubgraph fun Q hQ => IsPath.listGraph_isSubgraph hC (h Q hQ)

/-- `D(𝓡)` is monotone in `𝓡`. -/
theorem linkGraph_mono (h : R₁ ⊆ R₂) : (linkGraph R₁).IsSubgraph (linkGraph R₂) := biUnion_mono _ h

/-- `D(𝓡^rev) = D(𝓡)^rev`. -/
theorem linkGraph_linkRev (R : Finset (List V)) : linkGraph (linkRev R) = (linkGraph R).rev := by
  refine Digraph.ext' (by simp) ?_
  ext e
  rw [mem_linkGraph_arcs, Digraph.mem_rev_arcs, mem_linkGraph_arcs]
  constructor
  · rintro ⟨Q, hQ, he⟩
    refine ⟨Q.reverse, mem_linkRev.1 hQ, ?_⟩
    rw [listGraph_reverse, Digraph.mem_rev_arcs] at ⊢
    simpa using he
  · rintro ⟨Q, hQ, he⟩
    refine ⟨Q.reverse, reverse_mem_linkRev hQ, ?_⟩
    rw [listGraph_reverse, Digraph.mem_rev_arcs]; exact he

/-- A member that is a walk of some digraph is a walk of `D(𝓡)`. -/
theorem isWalk_linkGraph {D : Digraph V} (h : Q ∈ R) (hQ : IsWalk D Q) : IsWalk (linkGraph R) Q :=
  IsWalk.mono (listGraph_isSubgraph_linkGraph h) (IsWalk.isWalk_listGraph hQ)

/-- A member that is a path of some digraph is a path of `D(𝓡)`. -/
theorem isPath_linkGraph {D : Digraph V} (h : Q ∈ R) (hQ : IsPath D Q) : IsPath (linkGraph R) Q :=
  ⟨isWalk_linkGraph h hQ.1, hQ.2⟩

end Sets

/-! ### Linkages -/

section Linkage

variable {D D' : Digraph V} {R R' R₁ R₂ : Finset (List V)} {Q Q' : List V} {X Y X' Y' : Finset V}
  {x y : V}

/-- The members of a linkage are paths. -/
theorem IsLinkage.isPath (h : IsLinkage D R) (hQ : Q ∈ R) : IsPath D Q := h.1 Q hQ

/-- The members of a linkage are non-empty. -/
theorem IsLinkage.ne_nil (h : IsLinkage D R) (hQ : Q ∈ R) : Q ≠ [] :=
  IsPath.ne_nil (IsLinkage.isPath h hQ)

/-- Distinct members of a linkage are disjoint. -/
theorem IsLinkage.disjoint (h : IsLinkage D R) (hQ : Q ∈ R) (hQ' : Q' ∈ R) (hne : Q ≠ Q') :
    Disjoint Q.toFinset Q'.toFinset := h.2 hQ hQ' hne

/-- Two members of a linkage with a common vertex are equal. -/
theorem IsLinkage.eq_of_mem (h : IsLinkage D R) (hQ : Q ∈ R) (hQ' : Q' ∈ R) (hx : x ∈ Q)
    (hx' : x ∈ Q') : Q = Q' := by
  by_contra hne
  exact Finset.disjoint_left.1 (IsLinkage.disjoint h hQ hQ' hne) (List.mem_toFinset.2 hx)
    (List.mem_toFinset.2 hx')

/-- Distinct members of a linkage have distinct starts (derived from the claim
`sec_prelim_digraphs.linkage_distinct_ends`). -/
theorem IsLinkage.eq_of_startsAt (hC : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends)
    (h : IsLinkage D R) (hQ : Q ∈ R) (hQ' : Q' ∈ R) (hx : StartsAt Q x) (hx' : StartsAt Q' x) :
    Q = Q' := by
  by_contra hne
  exact (hC V D R h Q hQ Q' hQ' hne).1 x hx hx'

/-- Distinct members of a linkage have distinct ends (derived from the claim
`sec_prelim_digraphs.linkage_distinct_ends`). -/
theorem IsLinkage.eq_of_endsAt (hC : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends)
    (h : IsLinkage D R) (hQ : Q ∈ R) (hQ' : Q' ∈ R) (hx : EndsAt Q x) (hx' : EndsAt Q' x) :
    Q = Q' := by
  by_contra hne
  exact (hC V D R h Q hQ Q' hQ' hne).2 x hx hx'

/-- The vertices of a linkage are vertices of the digraph. -/
theorem IsLinkage.linkVerts_subset (h : IsLinkage D R) : linkVerts R ⊆ D.verts := fun _ hx => by
  obtain ⟨Q, hQ, hx⟩ := mem_linkVerts.1 hx; exact IsPath.mem_verts (IsLinkage.isPath h hQ) hx

/-- The union of the paths of a linkage of `D` is a subgraph of `D` (each path is a subgraph of `D`
by the claim `sec_prelim_digraphs.path_subgraph`, taken as the argument `hC`). -/
theorem IsLinkage.linkGraph_isSubgraph (hC : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (h : IsLinkage D R) : (linkGraph R).IsSubgraph D :=
  Paper.Lib.linkGraph_isSubgraph hC fun _ hQ => IsLinkage.isPath h hQ

/-- The empty linkage. -/
theorem isLinkage_empty : IsLinkage D ∅ := ⟨by simp, by simp⟩

/-- A single path is a linkage. -/
theorem isLinkage_singleton (h : IsPath D Q) : IsLinkage D {Q} :=
  ⟨fun Q' hQ' => by rw [Finset.mem_singleton] at hQ'; exact hQ' ▸ h, by simp⟩

/-- A subset of a linkage is a linkage. -/
theorem IsLinkage.subset (h : IsLinkage D R) (h' : R' ⊆ R) : IsLinkage D R' :=
  ⟨fun Q hQ => h.1 Q (h' hQ), h.2.mono (by exact_mod_cast h')⟩

/-- A linkage of a subgraph is a linkage of the digraph. -/
theorem IsLinkage.mono (hD : D.IsSubgraph D') (h : IsLinkage D R) : IsLinkage D' R :=
  ⟨fun Q hQ => IsPath.mono hD (h.1 Q hQ), h.2⟩

/-- The union of two linkages with disjoint vertex sets is a linkage. -/
theorem IsLinkage.union (h₁ : IsLinkage D R₁) (h₂ : IsLinkage D R₂)
    (hd : Disjoint (linkVerts R₁) (linkVerts R₂)) : IsLinkage D (R₁ ∪ R₂) := by
  refine ⟨fun Q hQ => ?_, ?_⟩
  · rcases Finset.mem_union.1 hQ with hQ | hQ
    · exact h₁.1 Q hQ
    · exact h₂.1 Q hQ
  · have key : ∀ Q ∈ R₁, ∀ Q' ∈ R₂, Disjoint Q.toFinset Q'.toFinset := fun Q hQ Q' hQ' =>
      hd.mono (toFinset_subset_linkVerts hQ) (toFinset_subset_linkVerts hQ')
    intro Q hQ Q' hQ' hne
    rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe] at hQ hQ'
    rcases hQ with hQ | hQ <;> rcases hQ' with hQ' | hQ'
    · exact h₁.2 hQ hQ' hne
    · exact key Q hQ Q' hQ'
    · exact (key Q' hQ' Q hQ).symm
    · exact h₂.2 hQ hQ' hne

/-- Adding a path disjoint from a linkage gives a linkage. -/
theorem IsLinkage.insert (h : IsLinkage D R) (hQ : IsPath D Q)
    (hd : Disjoint Q.toFinset (linkVerts R)) : IsLinkage D (insert Q R) := by
  rw [Finset.insert_eq]
  exact IsLinkage.union (isLinkage_singleton hQ) h (by rwa [linkVerts_singleton])

/-- The starts of a linkage are distinct: `|st(𝓡)| = |𝓡|` (derived from the claim
`sec_prelim_digraphs.linkage_card`). -/
theorem IsLinkage.card_starts (hC : Paper.Statements.sec_prelim_digraphs.linkage_card)
    (h : IsLinkage D R) : (starts R).card = R.card :=
  (hC V D R h).1

/-- The ends of a linkage are distinct: `|en(𝓡)| = |𝓡|` (derived from the claim
`sec_prelim_digraphs.linkage_card`). -/
theorem IsLinkage.card_ends (hC : Paper.Statements.sec_prelim_digraphs.linkage_card)
    (h : IsLinkage D R) : (ends R).card = R.card :=
  (hC V D R h).2

/-- A linkage of `D` has at most `|V(D)|` paths (`|𝓡| = |st(𝓡)|` by the claim
`sec_prelim_digraphs.linkage_card`, taken as the argument `hC`). -/
theorem IsLinkage.card_le (hC : Paper.Statements.sec_prelim_digraphs.linkage_card)
    (h : IsLinkage D R) : R.card ≤ D.verts.card := by
  rw [← IsLinkage.card_starts hC h]
  exact Finset.card_le_card (starts_subset_linkVerts.trans (IsLinkage.linkVerts_subset h))

/-! #### `X`-`Y`-paths and `X`-`Y`-linkages -/

omit [DecidableEq V] in
/-- The start of an `X`-`Y`-path lies in `X`. -/
theorem IsXYPath.startsAt_mem (h : IsXYPath X Y Q) (hx : StartsAt Q x) : x ∈ X := by
  obtain ⟨⟨x', hx', h'⟩, -⟩ := h; rwa [StartsAt.unique hx h']

omit [DecidableEq V] in
/-- The end of an `X`-`Y`-path lies in `Y`. -/
theorem IsXYPath.endsAt_mem (h : IsXYPath X Y Q) (hy : EndsAt Q y) : y ∈ Y := by
  obtain ⟨-, ⟨y', hy', h'⟩⟩ := h; rwa [EndsAt.unique hy h']

omit [DecidableEq V] in
/-- Enlarging the end sets keeps an `X`-`Y`-path. -/
theorem IsXYPath.mono (hX : X ⊆ X') (hY : Y ⊆ Y') (h : IsXYPath X Y Q) : IsXYPath X' Y' Q :=
  ⟨let ⟨x, hx, h'⟩ := h.1; ⟨x, hX hx, h'⟩, let ⟨y, hy, h'⟩ := h.2; ⟨y, hY hy, h'⟩⟩

omit [DecidableEq V] in
/-- The reverse of an `X`-`Y`-path is a `Y`-`X`-path. -/
theorem IsXYPath.reverse (h : IsXYPath X Y Q) : IsXYPath Y X Q.reverse :=
  ⟨let ⟨y, hy, h'⟩ := h.2; ⟨y, hy, startsAt_reverse.2 h'⟩,
    let ⟨x, hx, h'⟩ := h.1; ⟨x, hx, endsAt_reverse.2 h'⟩⟩

omit [DecidableEq V] in
/-- `Q^rev` is a `Y`-`X`-path iff `Q` is an `X`-`Y`-path. -/
@[simp] theorem isXYPath_reverse_iff : IsXYPath Y X Q.reverse ↔ IsXYPath X Y Q :=
  ⟨fun h => by simpa using IsXYPath.reverse h, IsXYPath.reverse⟩

omit [DecidableEq V] in
/-- A trivial path `[x]` is an `X`-`Y`-path iff `x ∈ X ∩ Y`. -/
@[simp] theorem isXYPath_singleton_iff : IsXYPath X Y [x] ↔ x ∈ X ∧ x ∈ Y := by
  simp [IsXYPath]

/-- An `X`-`Y`-linkage is a linkage. -/
theorem IsXYLinkage.isLinkage (h : IsXYLinkage D X Y R) : IsLinkage D R := h.1

/-- The members of an `X`-`Y`-linkage are paths. -/
theorem IsXYLinkage.isPath (h : IsXYLinkage D X Y R) (hQ : Q ∈ R) : IsPath D Q := h.1.1 Q hQ

/-- The members of an `X`-`Y`-linkage are `X`-`Y`-paths. -/
theorem IsXYLinkage.isXYPath (h : IsXYLinkage D X Y R) (hQ : Q ∈ R) : IsXYPath X Y Q := h.2 Q hQ

/-- `st(𝓡) ⊆ X` for an `X`-`Y`-linkage. -/
theorem IsXYLinkage.starts_subset (h : IsXYLinkage D X Y R) : starts R ⊆ X := fun _ hx => by
  obtain ⟨Q, hQ, hx⟩ := mem_starts.1 hx; exact IsXYPath.startsAt_mem (h.2 Q hQ) hx

/-- `en(𝓡) ⊆ Y` for an `X`-`Y`-linkage. -/
theorem IsXYLinkage.ends_subset (h : IsXYLinkage D X Y R) : ends R ⊆ Y := fun _ hx => by
  obtain ⟨Q, hQ, hx⟩ := mem_ends.1 hx; exact IsXYPath.endsAt_mem (h.2 Q hQ) hx

/-- An `X`-`Y`-linkage is a linkage with starts in `X` and ends in `Y`. -/
theorem isXYLinkage_iff_starts_ends :
    IsXYLinkage D X Y R ↔ IsLinkage D R ∧ starts R ⊆ X ∧ ends R ⊆ Y := by
  refine ⟨fun h => ⟨h.1, IsXYLinkage.starts_subset h, IsXYLinkage.ends_subset h⟩,
    fun ⟨h, hX, hY⟩ => ⟨h, fun Q hQ => ?_⟩⟩
  obtain ⟨x, hx⟩ := exists_startsAt (IsLinkage.ne_nil h hQ)
  obtain ⟨y, hy⟩ := exists_endsAt (IsLinkage.ne_nil h hQ)
  exact ⟨⟨x, hX (mem_starts_of_startsAt hQ hx), hx⟩, ⟨y, hY (mem_ends_of_endsAt hQ hy), hy⟩⟩

/-- The empty `X`-`Y`-linkage. -/
theorem isXYLinkage_empty : IsXYLinkage D X Y ∅ := ⟨isLinkage_empty, by simp⟩

/-- A subset of an `X`-`Y`-linkage is an `X`-`Y`-linkage. -/
theorem IsXYLinkage.subset (h : IsXYLinkage D X Y R) (h' : R' ⊆ R) : IsXYLinkage D X Y R' :=
  ⟨IsLinkage.subset h.1 h', fun Q hQ => h.2 Q (h' hQ)⟩

/-- An `X`-`Y`-linkage of a subgraph is an `X`-`Y`-linkage of the digraph. -/
theorem IsXYLinkage.mono (hD : D.IsSubgraph D') (h : IsXYLinkage D X Y R) : IsXYLinkage D' X Y R :=
  ⟨IsLinkage.mono hD h.1, h.2⟩

/-- An `X`-`Y`-linkage is an `X'`-`Y'`-linkage for `X ⊆ X'`, `Y ⊆ Y'`. -/
theorem IsXYLinkage.mono_sets (hX : X ⊆ X') (hY : Y ⊆ Y') (h : IsXYLinkage D X Y R) :
    IsXYLinkage D X' Y' R :=
  ⟨h.1, fun Q hQ => IsXYPath.mono hX hY (h.2 Q hQ)⟩

/-- A linkage `𝓡` is an `st(𝓡)`-`en(𝓡)`-linkage. -/
theorem IsLinkage.isXYLinkage_starts_ends (h : IsLinkage D R) :
    IsXYLinkage D (starts R) (ends R) R :=
  isXYLinkage_iff_starts_ends.2 ⟨h, subset_rfl, subset_rfl⟩

/-- The reversed paths of a linkage of `D` form a linkage of `D^rev` (derived from the claim
`sec_prelim_digraphs.linkage_rev`, for `𝓡` as an `st(𝓡)`-`en(𝓡)`-linkage). -/
theorem IsLinkage.rev (hC : Paper.Statements.sec_prelim_digraphs.linkage_rev) (h : IsLinkage D R) :
    IsLinkage D.rev (linkRev R) :=
  (hC V D (starts R) (ends R) R (IsLinkage.isXYLinkage_starts_ends h)).1.1

/-- `𝓡^rev` is a linkage of `D^rev` iff `𝓡` is a linkage of `D` (derived from the claim
`sec_prelim_digraphs.linkage_rev`). -/
theorem isLinkage_linkRev_iff (hC : Paper.Statements.sec_prelim_digraphs.linkage_rev) :
    IsLinkage D.rev (linkRev R) ↔ IsLinkage D R :=
  ⟨fun h => by simpa using IsLinkage.rev hC h, IsLinkage.rev hC⟩

/-- The union of two `X`-`Y`-linkages with disjoint vertex sets is an `X`-`Y`-linkage. -/
theorem IsXYLinkage.union (h₁ : IsXYLinkage D X Y R₁) (h₂ : IsXYLinkage D X Y R₂)
    (hd : Disjoint (linkVerts R₁) (linkVerts R₂)) : IsXYLinkage D X Y (R₁ ∪ R₂) :=
  ⟨IsLinkage.union h₁.1 h₂.1 hd, fun Q hQ => by
    rcases Finset.mem_union.1 hQ with hQ | hQ
    · exact h₁.2 Q hQ
    · exact h₂.2 Q hQ⟩

/-- The reverse of an `X`-`Y`-linkage of `D` is a `Y`-`X`-linkage of `D^rev` (derived from the claim
`sec_prelim_digraphs.linkage_rev`). -/
theorem IsXYLinkage.rev (hC : Paper.Statements.sec_prelim_digraphs.linkage_rev)
    (h : IsXYLinkage D X Y R) : IsXYLinkage D.rev Y X (linkRev R) :=
  (hC V D X Y R h).1

/-- `𝓡^rev` is a `Y`-`X`-linkage of `D^rev` iff `𝓡` is an `X`-`Y`-linkage of `D` (derived from the
claim `sec_prelim_digraphs.linkage_rev`). -/
theorem isXYLinkage_linkRev_iff (hC : Paper.Statements.sec_prelim_digraphs.linkage_rev) :
    IsXYLinkage D.rev Y X (linkRev R) ↔ IsXYLinkage D X Y R :=
  ⟨fun h => by simpa using IsXYLinkage.rev hC h, IsXYLinkage.rev hC⟩

/-- An `X`-`Y`-linkage has at most `|X|` paths (`|𝓡| = |st(𝓡)|` by the claim
`sec_prelim_digraphs.linkage_card`, taken as the argument `hC`). -/
theorem IsXYLinkage.card_le_left (hC : Paper.Statements.sec_prelim_digraphs.linkage_card)
    (h : IsXYLinkage D X Y R) : R.card ≤ X.card := by
  rw [← IsLinkage.card_starts hC h.1]; exact Finset.card_le_card (IsXYLinkage.starts_subset h)

/-- An `X`-`Y`-linkage has at most `|Y|` paths (`|𝓡| = |en(𝓡)|` by the claim
`sec_prelim_digraphs.linkage_card`, taken as the argument `hC`). -/
theorem IsXYLinkage.card_le_right (hC : Paper.Statements.sec_prelim_digraphs.linkage_card)
    (h : IsXYLinkage D X Y R) : R.card ≤ Y.card := by
  rw [← IsLinkage.card_ends hC h.1]; exact Finset.card_le_card (IsXYLinkage.ends_subset h)

/-- `st(𝓡) = X` for an `X`-`Y`-linkage whose starts are as many as `X` (`st(𝓡) ⊆ X`; the count of the
starts is an argument, for instance from the claim `sec_prelim_digraphs.linkage_card`). -/
theorem IsXYLinkage.starts_eq_of_card (h : IsXYLinkage D X Y R) (hc : X.card ≤ (starts R).card) :
    starts R = X :=
  Finset.eq_of_subset_of_card_le (IsXYLinkage.starts_subset h) hc

/-- `en(𝓡) = Y` for an `X`-`Y`-linkage whose ends are as many as `Y` (`en(𝓡) ⊆ Y`; the count of the
ends is an argument, for instance from the claim `sec_prelim_digraphs.linkage_card`). -/
theorem IsXYLinkage.ends_eq_of_card (h : IsXYLinkage D X Y R) (hc : Y.card ≤ (ends R).card) :
    ends R = Y :=
  Finset.eq_of_subset_of_card_le (IsXYLinkage.ends_subset h) hc

/-- An `X`-`Y`-linkage of order `|X| = |Y|` has `st(𝓡) = X` (derived from the claim
`obs_full_linkage`). -/
theorem IsXYLinkage.starts_eq (hC : Paper.Statements.obs_full_linkage) (h : IsXYLinkage D X Y R)
    (hX : R.card = X.card) (hY : R.card = Y.card) : starts R = X :=
  (hC V D X Y R.card R hX.symm hY.symm h rfl).1

/-- An `X`-`Y`-linkage of order `|X| = |Y|` has `en(𝓡) = Y` (derived from the claim
`obs_full_linkage`). -/
theorem IsXYLinkage.ends_eq (hC : Paper.Statements.obs_full_linkage) (h : IsXYLinkage D X Y R)
    (hX : R.card = X.card) (hY : R.card = Y.card) : ends R = Y :=
  (hC V D X Y R.card R hX.symm hY.symm h rfl).2

/-- In an `X`-`Y`-linkage of order `|X| = |Y|`, every vertex of `X` is the start of exactly one path
(derived from the claim `obs_full_linkage.unique`). -/
theorem IsXYLinkage.existsUnique_startsAt (hC : Paper.Statements.obs_full_linkage.unique)
    (h : IsXYLinkage D X Y R) (hX : R.card = X.card) (hY : R.card = Y.card) (hx : x ∈ X) :
    ∃! Q, Q ∈ R ∧ StartsAt Q x :=
  (hC V D X Y R.card R hX.symm hY.symm h rfl).1 x hx

/-- In an `X`-`Y`-linkage of order `|X| = |Y|`, every vertex of `Y` is the end of exactly one path
(derived from the claim `obs_full_linkage.unique`). -/
theorem IsXYLinkage.existsUnique_endsAt (hC : Paper.Statements.obs_full_linkage.unique)
    (h : IsXYLinkage D X Y R) (hX : R.card = X.card) (hY : R.card = Y.card) (hy : y ∈ Y) :
    ∃! Q, Q ∈ R ∧ EndsAt Q y :=
  (hC V D X Y R.card R hX.symm hY.symm h rfl).2 y hy

/-- The trivial linkage `{[x] | x ∈ X}` is an `X`-`X`-linkage for `X ⊆ V(D)` (each `[x]` is a path by
the claim `sec_prelim_digraphs.trivial_path`, taken as the argument `hC`). -/
theorem isXYLinkage_trivial (hC : Paper.Statements.sec_prelim_digraphs.trivial_path)
    (hX : X ⊆ D.verts) : IsXYLinkage D X X (X.image (fun x => [x])) := by
  refine ⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, fun Q hQ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ; exact isPath_singleton hC (hX hx)
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    have : x ≠ x' := fun h' => hne (by rw [h'])
    simpa using this
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ; exact isXYPath_singleton_iff.2 ⟨hx, hx⟩

/-- The trivial linkage `{[x] | x ∈ X}` has order `|X|`. -/
theorem card_trivial_linkage (X : Finset V) : (X.image (fun x => [x])).card = X.card :=
  Finset.card_image_of_injective _ (fun _ _ h => List.singleton_injective h)

/-- The trivial linkage `{[x] | x ∈ X}` has vertex set `X`. -/
theorem linkVerts_trivial_linkage (X : Finset V) : linkVerts (X.image (fun x => [x])) = X := by
  ext v; rw [mem_linkVerts]
  constructor
  · rintro ⟨Q, hQ, hv⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ
    rw [List.mem_singleton] at hv; rwa [hv]
  · intro hv; exact ⟨[v], Finset.mem_image_of_mem _ hv, List.mem_singleton_self v⟩

end Linkage

/-! ### Well-linked sets and linked sets -/

section WellLinked

variable {D D' : Digraph V} {X Y X' Y' X₁ X₂ : Finset V}

/-- If `X` is well-linked to a non-empty set `Y` in `D`, then `X ⊆ V(D)`: each vertex of `X` is the
start of a path of `D`. -/
theorem WellLinkedTo.subset_verts_left (h : WellLinkedTo D X Y) (hY : Y.Nonempty) :
    X ⊆ D.verts := by
  intro x hx
  obtain ⟨y, hy⟩ := hY
  obtain ⟨R, hR, hRc⟩ := h {x} (Finset.singleton_subset_iff.2 hx) {y}
    (Finset.singleton_subset_iff.2 hy) (by simp)
  obtain ⟨Q, hQ⟩ : R.Nonempty := Finset.card_pos.1 (by rw [hRc]; simp)
  obtain ⟨x', hx', hQx⟩ := (hR.2 Q hQ).1
  rw [Finset.mem_singleton] at hx'
  subst hx'
  exact IsPath.mem_verts (hR.1.1 Q hQ) (StartsAt.mem hQx)

/-- If a non-empty set `X` is well-linked to `Y` in `D`, then `Y ⊆ V(D)`: each vertex of `Y` is the
end of a path of `D`. -/
theorem WellLinkedTo.subset_verts_right (h : WellLinkedTo D X Y) (hX : X.Nonempty) :
    Y ⊆ D.verts := by
  intro y hy
  obtain ⟨x, hx⟩ := hX
  obtain ⟨R, hR, hRc⟩ := h {x} (Finset.singleton_subset_iff.2 hx) {y}
    (Finset.singleton_subset_iff.2 hy) (by simp)
  obtain ⟨Q, hQ⟩ : R.Nonempty := Finset.card_pos.1 (by rw [hRc]; simp)
  obtain ⟨y', hy', hQy⟩ := (hR.2 Q hQ).2
  rw [Finset.mem_singleton] at hy'
  subst hy'
  exact IsPath.mem_verts (hR.1.1 Q hQ) (EndsAt.mem hQy)

/-- The empty set is well-linked to every set. -/
theorem wellLinkedTo_empty_left : WellLinkedTo D ∅ Y := by
  intro X₀ hX₀ Y₀ _ _
  rw [Finset.subset_empty] at hX₀; subst hX₀
  exact ⟨∅, isXYLinkage_empty, rfl⟩

/-- Every set is well-linked to the empty set. -/
theorem wellLinkedTo_empty_right : WellLinkedTo D X ∅ := by
  intro X₀ _ Y₀ hY₀ hc
  rw [Finset.subset_empty] at hY₀; subst hY₀
  rw [Finset.card_empty, Finset.card_eq_zero] at hc; subst hc
  exact ⟨∅, isXYLinkage_empty, rfl⟩

/-- Well-linkedness is monotone under taking supergraphs (derived from the claim `obs_linked.ii`; if
`X` or `Y` is empty, well-linkedness holds in every digraph, and otherwise `X, Y ⊆ V(D)`). -/
theorem WellLinkedTo.mono (hC : Paper.Statements.obs_linked.ii) (hD : D.IsSubgraph D')
    (h : WellLinkedTo D X Y) : WellLinkedTo D' X Y := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · exact wellLinkedTo_empty_left
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · exact wellLinkedTo_empty_right
  exact (hC V D D' X Y hD (WellLinkedTo.subset_verts_left h hY)
    (WellLinkedTo.subset_verts_right h hX)).1 h

/-- Well-linkedness passes to subsets (derived from the claim `obs_linked.i`; if `X` or `Y` is empty,
`X'` or `Y'` is empty and well-linkedness holds, and otherwise `X, Y ⊆ V(D)`). -/
theorem WellLinkedTo.subset (hC : Paper.Statements.obs_linked.i) (hX : X' ⊆ X) (hY : Y' ⊆ Y)
    (h : WellLinkedTo D X Y) : WellLinkedTo D X' Y' := by
  rcases X.eq_empty_or_nonempty with rfl | hXn
  · rw [Finset.subset_empty.1 hX]; exact wellLinkedTo_empty_left
  rcases Y.eq_empty_or_nonempty with rfl | hYn
  · rw [Finset.subset_empty.1 hY]; exact wellLinkedTo_empty_right
  exact (hC V D X Y (WellLinkedTo.subset_verts_left h hYn)
    (WellLinkedTo.subset_verts_right h hXn)).1 h X' hX Y' hY

/-- If `X` is well-linked to `Y` in `D`, then `Y` is well-linked to `X` in `D^rev` (derived from the
claim `obs_linked.iii`; if `X` or `Y` is empty, both hold, and otherwise `X, Y ⊆ V(D)`). -/
theorem WellLinkedTo.rev (hC : Paper.Statements.obs_linked.iii) (h : WellLinkedTo D X Y) :
    WellLinkedTo D.rev Y X := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · exact wellLinkedTo_empty_right
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · exact wellLinkedTo_empty_left
  exact (hC V D X Y (WellLinkedTo.subset_verts_left h hY)
    (WellLinkedTo.subset_verts_right h hX)).1 h

/-- `Y` is well-linked to `X` in `D^rev` iff `X` is well-linked to `Y` in `D` (derived from the claim
`obs_linked.iii`). -/
theorem wellLinkedTo_rev_iff (hC : Paper.Statements.obs_linked.iii) :
    WellLinkedTo D.rev Y X ↔ WellLinkedTo D X Y :=
  ⟨fun h => by simpa using WellLinkedTo.rev hC h, WellLinkedTo.rev hC⟩

/-- If `X` is well-linked to `Y`, then for `X' ⊆ X`, `Y' ⊆ Y` and `k ≤ |X'|, |Y'|`, there is an
`X'`-`Y'`-linkage of order `k`. -/
theorem WellLinkedTo.exists_linkage (h : WellLinkedTo D X Y) (hX' : X' ⊆ X) (hY' : Y' ⊆ Y) {k : ℕ}
    (hkX : k ≤ X'.card) (hkY : k ≤ Y'.card) :
    ∃ R, IsXYLinkage D X' Y' R ∧ R.card = k := by
  obtain ⟨X₀, hX₀, hX₀c⟩ := Finset.exists_subset_card_eq hkX
  obtain ⟨Y₀, hY₀, hY₀c⟩ := Finset.exists_subset_card_eq hkY
  obtain ⟨R, hR, hRc⟩ := h X₀ (hX₀.trans hX') Y₀ (hY₀.trans hY') (hX₀c.trans hY₀c.symm)
  exact ⟨R, IsXYLinkage.mono_sets hX₀ hY₀ hR, hRc.trans hX₀c⟩

/-- A linked set with at least two vertices lies in `V(D)`: each of its vertices is the start of a
path of `D` to another of its vertices. -/
theorem IsLinkedSet.subset_verts (h : IsLinkedSet D X) (hX : 1 < X.card) : X ⊆ D.verts := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne hX x
  obtain ⟨R, hR, hRc⟩ := h {x} (Finset.singleton_subset_iff.2 hx) {y}
    (Finset.singleton_subset_iff.2 hy) (Finset.disjoint_singleton.2 (Ne.symm hyx)) (by simp)
  obtain ⟨Q, hQ⟩ : R.Nonempty := Finset.card_pos.1 (by rw [hRc]; simp)
  obtain ⟨x', hx', hQx⟩ := (hR.2 Q hQ).1
  rw [Finset.mem_singleton] at hx'
  subst hx'
  exact IsPath.mem_verts (hR.1.1 Q hQ) (StartsAt.mem hQx)

/-- A set with at most one vertex is a linked set in every digraph (two disjoint subsets of the same
size are empty). -/
theorem isLinkedSet_of_card_le_one (hX : X.card ≤ 1) : IsLinkedSet D X := by
  intro X₁ h₁ X₂ h₂ hd hc
  have h12 : X₁.card + X₂.card ≤ X.card := by
    rw [← Finset.card_union_of_disjoint hd]; exact Finset.card_le_card (Finset.union_subset h₁ h₂)
  have h0 : X₁.card = 0 := by omega
  rw [Finset.card_eq_zero] at h0
  subst h0
  exact ⟨∅, isXYLinkage_empty, rfl⟩

/-- Being a linked set is monotone under taking supergraphs (derived from the claim `obs_linked.ii`;
a set with at most one vertex is linked in every digraph, and a larger linked set lies in `V(D)`). -/
theorem IsLinkedSet.mono (hC : Paper.Statements.obs_linked.ii) (hD : D.IsSubgraph D')
    (h : IsLinkedSet D X) : IsLinkedSet D' X := by
  rcases le_or_gt X.card 1 with hX | hX
  · exact isLinkedSet_of_card_le_one hX
  have hXV := IsLinkedSet.subset_verts h hX
  exact (hC V D D' X X hD hXV hXV).2 h

/-- A subset of a linked set is a linked set (derived from the claim `obs_linked.i`; a set with at
most one vertex is linked in every digraph, and a larger linked set lies in `V(D)`). -/
theorem IsLinkedSet.subset (hC : Paper.Statements.obs_linked.i) (hX : X' ⊆ X)
    (h : IsLinkedSet D X) : IsLinkedSet D X' := by
  rcases le_or_gt X.card 1 with hc | hc
  · exact isLinkedSet_of_card_le_one ((Finset.card_le_card hX).trans hc)
  have hXV := IsLinkedSet.subset_verts h hc
  exact (hC V D X X hXV hXV).2 h X' hX

/-- A linked set of `D` is a linked set of `D^rev` (the reverse of an `X₂`-`X₁`-linkage is an
`X₁`-`X₂`-linkage of `D^rev`, by the claim `sec_prelim_digraphs.linkage_rev`, taken as the argument
`hC`). -/
theorem IsLinkedSet.rev (hC : Paper.Statements.sec_prelim_digraphs.linkage_rev)
    (h : IsLinkedSet D X) : IsLinkedSet D.rev X := by
  intro X₁ h₁ X₂ h₂ hd hc
  obtain ⟨R, hR, hRc⟩ := h X₂ h₂ X₁ h₁ hd.symm hc.symm
  exact ⟨linkRev R, IsXYLinkage.rev hC hR, by rw [card_linkRev, hRc, hc]⟩

/-- `X` is a linked set of `D^rev` iff it is a linked set of `D` (by the claim
`sec_prelim_digraphs.linkage_rev`, taken as the argument `hC`). -/
theorem isLinkedSet_rev_iff (hC : Paper.Statements.sec_prelim_digraphs.linkage_rev) :
    IsLinkedSet D.rev X ↔ IsLinkedSet D X :=
  ⟨fun h => by simpa using IsLinkedSet.rev hC h, IsLinkedSet.rev hC⟩

/-- In a linked set, every subset is well-linked to every disjoint subset. -/
theorem IsLinkedSet.wellLinkedTo (h : IsLinkedSet D X) (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X)
    (hd : Disjoint X₁ X₂) : WellLinkedTo D X₁ X₂ :=
  fun X₀ hX₀ Y₀ hY₀ hc => h X₀ (hX₀.trans h₁) Y₀ (hY₀.trans h₂) (hd.mono hX₀ hY₀) hc

/-- `X` is a linked set iff every subset of `X` is well-linked to every disjoint subset. -/
theorem isLinkedSet_iff_wellLinkedTo :
    IsLinkedSet D X ↔ ∀ X₁ ⊆ X, ∀ X₂ ⊆ X, Disjoint X₁ X₂ → WellLinkedTo D X₁ X₂ :=
  ⟨fun h _ h₁ _ h₂ hd => IsLinkedSet.wellLinkedTo h h₁ h₂ hd,
    fun h X₁ h₁ X₂ h₂ hd hc => h X₁ h₁ X₂ h₂ hd X₁ subset_rfl X₂ subset_rfl hc⟩

end WellLinked

end Paper.Lib
