import Paper.Checks.Stage2aGrid

/-!
# An explicit instance of the standing setting of Section 12 (first half)

Nothing here is a claim of the paper. This file builds an explicit instance `S2a.cuts0` of the
structure `Stage2Cuts` (and hence of `Stage2Setting`, `Stage2Normal`, `Stage2Forward`, `Stage2Rows`),
for `w = 1`, `ℓ = 2`, so that the statements made in the standing setting of `sec:stage2-params` do not
hold vacuously. The thresholds force a large instance (`w' = w₂'(1,2) = 2^211·3^41`,
`ℓ' = ℓ₂'(1,2)`, `r = r₂(1,2) = 2^139·3^28`); it is built parametrically and never evaluated.

* The base path is the grid `gp W` with clusters `S₀, …, S_n` (`W = w'`, `n = ℓ'`); it is already in
  normal form, and the normalized base path is the base path itself.
* The rows are the `r` paths `row n j = (n,+,j) → (2,-,j) → (2,+,j) → (3,-,j) → (3,+,j) → (0,-,j)`
  (`j < r`): a return arc into the cluster `S₂`, three arcs of `D₀` along lane `j`, and a return arc
  into `A(S₀)`. The digraph is `D = D̄ = D(𝓡₀ ∪ D₀)` with `𝓚 = 𝓡₀ = 𝓡` = the rows.
* The forward paths are the `W` lanes of the grid (`lanes`).
* The rows are `D₀`-minimal and `𝓕`-minimal (`isMinimalWrt_of_unique`): each arc of a row outside
  `D₀` is the only arc leaving its tail (a start of a row) or the only arc entering its head (an end).
* The chain of cuts is `∅ ⊆ T₄ ⊆ T₁ ⊆ V(𝓝)`, where `T_t` consists of both copies of the vertices of
  `D₀` of index at least `t` (`chainΩ`).
-/

namespace Paper.Checks.S2a

open Paper.Defs Paper.Lib

/- A proof step that made the kernel unfold the explicit (huge) parameters would run out of time
rather than memory. -/
set_option maxHeartbeats 100000

/-! ### Minimality from unique arcs at the ends -/

section general

variable {V : Type} [DecidableEq V]

/-- A linkage `𝓡` is `G`-minimal if each of its arcs `e` outside `G` is the only arc of `D(𝓡 ∪ G)`
leaving its tail, which is a start and not an end of `𝓡`, or the only arc of `D(𝓡 ∪ G)` entering its
head, which is an end and not a start of `𝓡`. -/
theorem isMinimalWrt_of_unique (G : Digraph V) (R : Finset (List V))
    (hR : IsLinkage (linkUnion R G) R)
    (h : ∀ e ∈ (linkGraph R).arcs, e ∉ G.arcs →
      (e.1 ∈ starts R ∧ e.1 ∉ ends R ∧ ∀ y, (e.1, y) ∈ (linkUnion R G).arcs → (e.1, y) = e) ∨
      (e.2 ∈ ends R ∧ e.2 ∉ starts R ∧ ∀ x, (x, e.2) ∈ (linkUnion R G).arcs → (x, e.2) = e)) :
    IsMinimalWrt G R := by
  intro e he heG ⟨L, hL, hcard⟩
  have hLl : IsLinkage ((linkUnion R G).deleteArc e) L := hL.1
  have hst : starts L = starts R := Finset.eq_of_subset_of_card_le (IsXYLinkage.starts_subset hL)
    (by rw [Paper.Checks.LibCopy.IsLinkage.card_starts hLl,
      Paper.Checks.LibCopy.IsLinkage.card_starts hR, hcard])
  have hen : ends L = ends R := Finset.eq_of_subset_of_card_le (IsXYLinkage.ends_subset hL)
    (by rw [Paper.Checks.LibCopy.IsLinkage.card_ends hLl,
      Paper.Checks.LibCopy.IsLinkage.card_ends hR, hcard])
  rcases h e he heG with ⟨hs, hne, hout⟩ | ⟨hs, hne, hin⟩
  · rw [← hst] at hs
    obtain ⟨Q, hQ, hQs⟩ := mem_starts.1 hs
    have hQp := hLl.1 Q hQ
    obtain ⟨y, hy, hQy⟩ := (hL.2 Q hQ).2
    match Q, hQs, hQp, hQy with
    | [a], hQs, _, hQy =>
      have ha : a = e.1 := by simpa [StartsAt] using hQs
      have hy' : a = y := by simpa [EndsAt] using hQy
      exact hne (by rw [← ha, hy']; exact hy)
    | a :: b :: rest, hQs, hQp, _ =>
      have ha : a = e.1 := by simpa [StartsAt] using hQs
      have harc := (isWalk_cons_cons.1 hQp.1).1
      rw [Digraph.deleteArc_arcs, Finset.mem_erase] at harc
      subst ha
      exact harc.1 (hout b harc.2)
  · rw [← hen] at hs
    obtain ⟨Q, hQ, hQe⟩ := mem_ends.1 hs
    have hQp := Paper.Checks.LibCopy.IsPath.reverse (hLl.1 Q hQ)
    obtain ⟨x, hx, hQx⟩ := (hL.2 Q hQ).1
    have hQe' : StartsAt Q.reverse e.2 := startsAt_reverse.2 hQe
    match hQr : Q.reverse, hQe', hQp with
    | [a], hQe', _ =>
      have ha : a = e.2 := by simpa [StartsAt] using hQe'
      have hQ1 : Q = [a] := by simpa using congrArg List.reverse hQr
      rw [hQ1] at hQx
      have hx' : a = x := by simpa [StartsAt] using hQx
      exact hne (by rw [← ha, hx']; exact hx)
    | a :: b :: rest, hQe', hQp =>
      have ha : a = e.2 := by simpa [StartsAt] using hQe'
      have harc := (isWalk_cons_cons.1 hQp.1).1
      rw [Digraph.mk_mem_rev_arcs, Digraph.deleteArc_arcs, Finset.mem_erase] at harc
      subst ha
      exact harc.1 (hin b harc.2)

omit [DecidableEq V] in
/-- A list without repetition visits a set only at its first and last positions if its vertices in
the set are its first or last vertex. -/
theorem visitsOnlyAtEnds_of_nodup {Q : List V} {X : Finset V} (hQ : Q.Nodup)
    (h : ∀ v ∈ Q, v ∈ X → StartsAt Q v ∨ EndsAt Q v) : VisitsOnlyAtEnds Q X := by
  intro k v hk hv
  have hvQ : v ∈ Q := List.mem_of_getElem? hk
  have hklt : k < Q.length := (List.getElem?_eq_some_iff.1 hk).1
  rcases h v hvQ hv with hs | he
  · left
    have h0 : Q[0]? = some v := by
      cases Q with
      | nil => simp at hs
      | cons a t => simpa [StartsAt] using hs
    have : Q[k]? = Q[0]? := by rw [hk, h0]
    exact (List.Nodup.getElem?_inj hklt hQ).1 this
  · right
    have : Q[k]? = Q[Q.length - 1]? := by rw [hk, ← List.getLast?_eq_getElem?]; exact he.symm
    have := (List.Nodup.getElem?_inj hklt hQ).1 this
    omega

end general

/-! ### Rows -/

/-- The row `j`: `(n,+,j) → (2,-,j) → (2,+,j) → (3,-,j) → (3,+,j) → (0,-,j)`. -/
def row (n j : ℕ) : List GV :=
  [(n, true, j), (2, false, j), (2, true, j), (3, false, j), (3, true, j), (0, false, j)]

/-- The `r` rows. -/
def rows (n r : ℕ) : Finset (List GV) := (Finset.range r).image (row n)

theorem mem_rows {n r : ℕ} {Q : List GV} : Q ∈ rows n r ↔ ∃ j < r, Q = row n j := by
  simp only [rows, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem row_injective (n : ℕ) : Function.Injective (row n) := fun a b h => by
  simp only [row, List.cons.injEq, Prod.mk.injEq] at h; exact h.1.2.2

theorem card_rows (n r : ℕ) : (rows n r).card = r := by
  rw [rows, Finset.card_image_of_injective _ (row_injective n), Finset.card_range]

theorem rows_mono {n r r' : ℕ} (h : r ≤ r') : rows n r ⊆ rows n r' := by
  intro Q hQ
  obtain ⟨j, hj, rfl⟩ := mem_rows.1 hQ
  exact mem_rows.2 ⟨j, by omega, rfl⟩

theorem mem_row {n j : ℕ} {v : GV} : v ∈ row n j ↔
    v = (n, true, j) ∨ v = (2, false, j) ∨ v = (2, true, j) ∨ v = (3, false, j) ∨
      v = (3, true, j) ∨ v = (0, false, j) := by
  simp [row]

theorem row_lane {n j : ℕ} {v : GV} (h : v ∈ row n j) : v.2.2 = j := by
  rw [mem_row] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem row_nodup {n : ℕ} (hn : 4 ≤ n) (j : ℕ) : (row n j).Nodup := by
  unfold row; simp; omega

theorem listArcs_row (n j : ℕ) : listArcs (row n j) =
    [((n, true, j), (2, false, j)), ((2, false, j), (2, true, j)), ((2, true, j), (3, false, j)),
      ((3, false, j), (3, true, j)), ((3, true, j), (0, false, j))] := rfl

theorem startsAt_row (n j : ℕ) : StartsAt (row n j) (n, true, j) := rfl
theorem endsAt_row (n j : ℕ) : EndsAt (row n j) (0, false, j) := rfl

theorem mem_rows_arcs {n r : ℕ} {e : GV × GV} :
    e ∈ (linkGraph (rows n r)).arcs ↔ ∃ j < r, e ∈ listArcs (row n j) := by
  rw [mem_linkGraph_arcs]
  constructor
  · rintro ⟨Q, hQ, he⟩
    obtain ⟨j, hj, rfl⟩ := mem_rows.1 hQ
    exact ⟨j, hj, (mem_listGraph_arcs.1 he).1⟩
  · rintro ⟨j, hj, he⟩
    refine ⟨_, mem_rows.2 ⟨j, hj, rfl⟩, mem_listGraph_arcs.2 ⟨he, ?_⟩⟩
    rw [listArcs_row] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp

theorem mem_linkVerts_rows {n r : ℕ} {v : GV} :
    v ∈ linkVerts (rows n r) ↔ ∃ j < r, v ∈ row n j := by
  rw [mem_linkVerts]
  constructor
  · rintro ⟨Q, hQ, hv⟩
    obtain ⟨j, hj, rfl⟩ := mem_rows.1 hQ
    exact ⟨j, hj, hv⟩
  · rintro ⟨j, hj, hv⟩; exact ⟨_, mem_rows.2 ⟨j, hj, rfl⟩, hv⟩

theorem starts_rows {n r : ℕ} {v : GV} : v ∈ starts (rows n r) ↔ ∃ j < r, v = (n, true, j) := by
  rw [mem_starts]
  constructor
  · rintro ⟨Q, hQ, hv⟩
    obtain ⟨j, hj, rfl⟩ := mem_rows.1 hQ
    exact ⟨j, hj, (StartsAt.unique hv (startsAt_row n j))⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨_, mem_rows.2 ⟨j, hj, rfl⟩, startsAt_row n j⟩

theorem ends_rows {n r : ℕ} {v : GV} : v ∈ ends (rows n r) ↔ ∃ j < r, v = (0, false, j) := by
  rw [mem_ends]
  constructor
  · rintro ⟨Q, hQ, hv⟩
    obtain ⟨j, hj, rfl⟩ := mem_rows.1 hQ
    exact ⟨j, hj, (EndsAt.unique hv (endsAt_row n j))⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨_, mem_rows.2 ⟨j, hj, rfl⟩, endsAt_row n j⟩

/-- The rows form a linkage of `D(𝓡 ∪ G)`, for every `G`. -/
theorem isLinkage_rows {n r : ℕ} (hn : 4 ≤ n) (G : Digraph GV) :
    IsLinkage (linkUnion (rows n r) G) (rows n r) := by
  refine ⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_rows.1 hQ
    refine IsPath.mono ?_ (isPath_listGraph_self (row_nodup hn j) (by simp [row]))
    exact IsSubgraph.trans (listGraph_isSubgraph_linkGraph hQ) (isSubgraph_union_left _ _)
  · obtain ⟨j, hj, rfl⟩ := mem_rows.1 (Finset.mem_coe.1 hQ)
    obtain ⟨j', hj', rfl⟩ := mem_rows.1 (Finset.mem_coe.1 hQ')
    have hjj : j ≠ j' := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [List.mem_toFinset] at hv hv'
    exact hjj ((row_lane hv).symm.trans (row_lane hv'))

/-! ### The digraphs -/

/-- `D₀`: the union of the base path (the grid with clusters `S₀, …, S_n`). -/
abbrev D0 (W n : ℕ) : Digraph GV := (gp W).part 0 n

/-- `D = D̄ = Γ = D(𝓡 ∪ D₀)`. -/
abbrev Dset (W n r : ℕ) : Digraph GV := linkUnion (rows n r) (D0 W n)

theorem row_verts_sub {W n r : ℕ} (hn : 4 ≤ n) (hr : r ≤ W) :
    linkVerts (rows n r) ⊆ (D0 W n).verts := by
  intro v hv
  obtain ⟨j, hj, hv⟩ := mem_linkVerts_rows.1 hv
  rw [mem_row] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [mem_part_verts] <;> omega

theorem Dset_verts {W n r : ℕ} (hn : 4 ≤ n) (hr : r ≤ W) :
    (Dset W n r).verts = (D0 W n).verts := by
  show linkVerts (rows n r) ∪ (D0 W n).verts = _
  exact Finset.union_eq_right.2 (row_verts_sub hn hr)

theorem mem_Dset_arcs {W n r : ℕ} {e : GV × GV} :
    e ∈ (Dset W n r).arcs ↔ (∃ j < r, e ∈ listArcs (row n j)) ∨ e ∈ (D0 W n).arcs := by
  show e ∈ (linkGraph (rows n r)).arcs ∪ (D0 W n).arcs ↔ _
  rw [Finset.mem_union, mem_rows_arcs]

theorem isXYLinkage_rows {W n r : ℕ} (hn : 4 ≤ n) (hr : r ≤ W) :
    IsXYLinkage (Dset W n r) ((gp W).B n) ((gp W).A 0) (rows n r) := by
  refine ⟨isLinkage_rows hn _, fun Q hQ => ?_⟩
  obtain ⟨j, hj, rfl⟩ := mem_rows.1 hQ
  exact ⟨⟨_, by simp; omega, startsAt_row n j⟩, _, by simp; omega, endsAt_row n j⟩

/-! ### Lanes (the forward paths) -/

/-- The `W` lanes of the grid, from `A(S₀)` to `B(S_n)`. -/
def lanes (W n : ℕ) : Finset (List GV) := (Finset.range W).image (fun j => seg j 0 (2 * n + 2))

theorem mem_lanes {W n : ℕ} {Q : List GV} : Q ∈ lanes W n ↔ ∃ j < W, Q = seg j 0 (2 * n + 2) := by
  simp only [lanes, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem seg_lane {j p₀ len : ℕ} {v : GV} (h : v ∈ seg j p₀ len) : v.2.2 = j := by
  obtain ⟨p, -, -, rfl⟩ := mem_seg.1 h; rfl

theorem card_lanes (W n : ℕ) : (lanes W n).card = W := by
  rw [lanes, Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  have := congrArg List.head? h
  simp only [seg, List.range'_succ, List.map_cons, List.head?_cons, Option.some.injEq] at this
  exact (pos_inj.1 this).2

theorem isXYLinkage_lanes {W n : ℕ} :
    IsXYLinkage (D0 W n) ((gp W).A 0) ((gp W).B n) (lanes W n) := by
  refine ⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, fun Q hQ => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_lanes.1 hQ
    exact isPath_seg hj (by omega) le_rfl (by omega)
  · obtain ⟨j, hj, rfl⟩ := mem_lanes.1 (Finset.mem_coe.1 hQ)
    obtain ⟨j', hj', rfl⟩ := mem_lanes.1 (Finset.mem_coe.1 hQ')
    have hjj : j ≠ j' := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [List.mem_toFinset] at hv hv'
    exact hjj ((seg_lane hv).symm.trans (seg_lane hv'))
  · obtain ⟨j, hj, rfl⟩ := mem_lanes.1 hQ
    refine ⟨⟨_, ?_, startsAt_seg (by omega)⟩, _, ?_, endsAt_seg (by omega)⟩
    · rw [pos_even (by omega)]; simp [hj]
    · rw [pos_odd (by omega)]; simp only [gp_B, mem_gB]; exact ⟨by omega, trivial, hj⟩

theorem linkGraph_lanes_sub {W n : ℕ} : (linkGraph (lanes W n)).IsSubgraph (D0 W n) :=
  Paper.Checks.LibCopy.linkGraph_isSubgraph fun Q hQ => (isXYLinkage_lanes.1.1 Q hQ).1

/-- The three arcs of a row inside `D₀` are arcs of its lane. -/
theorem row_mid_arcs_lanes {W n j : ℕ} (hn : 4 ≤ n) (hj : j < W) {e : GV × GV}
    (he : e = ((2, false, j), (2, true, j)) ∨ e = ((2, true, j), (3, false, j)) ∨
      e = ((3, false, j), (3, true, j))) : e ∈ (linkGraph (lanes W n)).arcs := by
  rw [mem_linkGraph_arcs]
  refine ⟨_, mem_lanes.2 ⟨j, hj, rfl⟩, mem_listGraph_arcs.2 ⟨?_, ?_⟩⟩
  · rcases he with rfl | rfl | rfl
    · exact pos_mem_listArcs_seg (p := 4) (by omega) (by omega)
    · exact pos_mem_listArcs_seg (p := 5) (by omega) (by omega)
    · exact pos_mem_listArcs_seg (p := 6) (by omega) (by omega)
  · rcases he with rfl | rfl | rfl <;> simp

/-! ### Minimality of the rows -/

/-- The arcs of a row are its two return arcs and three arcs of `D₀`. -/
theorem row_arc_cases {n j : ℕ} {e : GV × GV} (he : e ∈ listArcs (row n j)) :
    e = ((n, true, j), (2, false, j)) ∨ e = ((3, true, j), (0, false, j)) ∨
      e = ((2, false, j), (2, true, j)) ∨ e = ((2, true, j), (3, false, j)) ∨
      e = ((3, false, j), (3, true, j)) := by
  rw [listArcs_row] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | h | h | h | h <;> simp [h]

/-- The rows are `G`-minimal for every subgraph `G` of `D₀` that contains their arcs in `D₀`. -/
theorem rows_minimal {W n r : ℕ} (hn : 4 ≤ n) (G : Digraph GV)
    (hG : G.IsSubgraph (D0 W n))
    (hmid : ∀ j < r, ∀ e : GV × GV, (e = ((2, false, j), (2, true, j)) ∨
      e = ((2, true, j), (3, false, j)) ∨ e = ((3, false, j), (3, true, j))) → e ∈ G.arcs) :
    IsMinimalWrt G (rows n r) := by
  refine isMinimalWrt_of_unique G _ (isLinkage_rows hn G) fun e he heG => ?_
  obtain ⟨j, hj, he⟩ := mem_rows_arcs.1 he
  rcases row_arc_cases he with rfl | rfl | hmid'
  · left
    refine ⟨starts_rows.2 ⟨j, hj, rfl⟩, fun h => ?_, fun y hy => ?_⟩
    · obtain ⟨k, -, hk⟩ := ends_rows.1 h; simp at hk
    · rcases Finset.mem_union.1 hy with hy | hy
      · obtain ⟨k, hk, hy⟩ := mem_rows_arcs.1 hy
        rcases row_arc_cases hy with h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
          first | omega | (obtain ⟨⟨-, -, rfl⟩, rfl⟩ := h; rfl)
      · exact absurd (hG.2 hy) not_mem_part_arcs_from_last
  · right
    refine ⟨ends_rows.2 ⟨j, hj, rfl⟩, fun h => ?_, fun x hx => ?_⟩
    · obtain ⟨k, -, hk⟩ := starts_rows.1 h; simp at hk
    · rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨k, hk, hx⟩ := mem_rows_arcs.1 hx
        rcases row_arc_cases hx with h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
          first | omega | simp_all
      · exact absurd (hG.2 hx) not_mem_part_arcs_to_first
  · exact absurd (hmid j hj e hmid') heG

/-- The three arcs of a row inside `D₀`. -/
theorem row_mid_arcs_D0 {W n j : ℕ} (hn : 4 ≤ n) (hj : j < W) {e : GV × GV}
    (he : e = ((2, false, j), (2, true, j)) ∨ e = ((2, true, j), (3, false, j)) ∨
      e = ((3, false, j), (3, true, j))) : e ∈ (D0 W n).arcs := by
  rcases he with rfl | rfl | rfl <;> rw [mem_part_arcs'] <;> simp <;> omega

/-! ### The sets `T_t` and the chain of cuts -/

/-- `T_t`: both copies of the vertices of `D₀` of index at least `t`. -/
def T (W n t : ℕ) : Finset (GV × Bool) :=
  ((D0 W n).verts.filter (fun v => t ≤ v.1)) ×ˢ Finset.univ

theorem mem_T {W n t : ℕ} {v : GV} {b : Bool} :
    (v, b) ∈ T W n t ↔ v ∈ (D0 W n).verts ∧ t ≤ v.1 := by
  simp [T]

theorem mem_T' {W n t a j : ℕ} {s b : Bool} :
    ((a, s, j), b) ∈ T W n t ↔ a ≤ n ∧ j < W ∧ t ≤ a := by
  rw [mem_T, mem_part_verts]; simp only [Nat.zero_le, true_and]; tauto

theorem T_anti {W n t t' : ℕ} (h : t ≤ t') : T W n t' ⊆ T W n t := by
  rintro ⟨v, b⟩ hv
  rw [mem_T] at hv ⊢
  exact ⟨hv.1, le_trans h hv.2⟩

theorem residual_verts_eq {W n r : ℕ} (hn : 4 ≤ n) (hr : r ≤ W) :
    (residual (rows n r) (D0 W n)).verts = T W n 0 := by
  ext ⟨v, b⟩
  rw [mem_T]
  show (v, b) ∈ (Dset W n r).verts ×ˢ Finset.univ ↔ _
  rw [Dset_verts hn hr]
  simp

/-- Along an arc of a row, the index cannot jump over a threshold `t ≠ 3` from below. -/
theorem row_arc_index {n j t : ℕ} {e : GV × GV} (he : e ∈ listArcs (row n j)) (ht : t ≠ 3)
    (htn : t ≤ n) (hv : t ≤ e.2.1) : t ≤ e.1.1 := by
  rcases row_arc_cases he with rfl | rfl | rfl | rfl | rfl <;> simp only at hv ⊢ <;> omega

theorem isCut_empty {V : Type} [DecidableEq V] (R : Finset (List V)) (G : Digraph V) :
    IsCut R G ∅ :=
  ⟨Finset.empty_subset _, fun _ _ h => by simp [Leaves] at h⟩

theorem isCut_full {V : Type} [DecidableEq V] (R : Finset (List V)) (G : Digraph V) :
    IsCut R G (residual R G).verts :=
  ⟨subset_rfl, fun a ha h => h.2 ((residual R G).arcs_sub a ha).2⟩

theorem IsCut.isClosed {V : Type} [DecidableEq V] {R : Finset (List V)} {G : Digraph V}
    {Ω : Finset (V × Bool)} (h : IsCut R G Ω) : IsClosedSet R G Ω :=
  ⟨h.1, fun a ha => h.2 a (Finset.mem_union_right _ ha)⟩

/-- `T_t` is a cut of the residual digraph of the rows and `D₀`, for `t ≠ 3`. -/
theorem isCut_T {W n r t : ℕ} (hn : 4 ≤ n) (hr : r ≤ W) (ht : t ≠ 3) (htn : t ≤ n) :
    IsCut (rows n r) (D0 W n) (T W n t) := by
  refine ⟨?_, fun a ha hl => ?_⟩
  · rw [residual_verts_eq hn hr]; exact T_anti (Nat.zero_le t)
  · obtain ⟨h1, h2⟩ := hl
    simp only [Paper.Defs.residual, Finset.mem_union, resN1, resN2, resN3, resN4, Finset.mem_image] at ha
    rcases ha with ((⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩) | ⟨v, hv, rfl⟩) | ⟨e, he, rfl⟩
    · exact h2 (mem_T.2 (mem_T.1 h1))
    · have h1' := mem_T.1 h1
      obtain ⟨j, hj, he'⟩ := mem_rows_arcs.1 he
      apply h2
      rw [mem_T]
      exact ⟨row_verts_sub hn hr (mem_linkVerts_rows.2 ⟨j, hj, fst_mem_of_mem_listArcs he'⟩),
        row_arc_index he' ht htn h1'.2⟩
    · exact h2 (mem_T.2 (mem_T.1 h1))
    · have h1' := mem_T.1 h1
      apply h2
      rw [mem_T]
      exact ⟨((D0 W n).arcs_sub e he).2, le_trans h1'.2 (part_arc_index_le he)⟩

/-- The chain of cuts `∅ ⊆ T₄ ⊆ T₁ ⊆ V(𝓝)`. -/
def chainΩ (W n r : ℕ) : ℕ → Finset (GV × Bool)
  | 0 => ∅
  | 1 => T W n 4
  | 2 => T W n 1
  | _ => (residual (rows n r) (D0 W n)).verts

theorem isCutChain_chainΩ {W n r : ℕ} (hn : 4 ≤ n) (hr : r ≤ W) :
    IsCutChain (rows n r) (D0 W n) 3 (chainΩ W n r) := by
  refine ⟨rfl, rfl, fun i hi => ?_, fun i hi => ?_⟩
  · interval_cases i
    · exact Finset.empty_subset _
    · exact T_anti (by norm_num)
    · show T W n 1 ⊆ (residual (rows n r) (D0 W n)).verts
      rw [residual_verts_eq hn hr]; exact T_anti (Nat.zero_le 1)
  · interval_cases i
    · exact isCut_empty _ _
    · exact isCut_T hn hr (by norm_num) hn
    · exact isCut_T hn hr (by norm_num) (by omega)
    · exact isCut_full _ _

theorem separatesRowArcs_chainΩ {W n r : ℕ} (hn : 4 ≤ n) (hr : r ≤ W) :
    SeparatesRowArcs (rows n r) (D0 W n) 3 (chainΩ W n r) := by
  intro e he heD
  obtain ⟨j, hj, he'⟩ := mem_rows_arcs.1 he
  rcases row_arc_cases he' with rfl | rfl | hmid
  · refine ⟨1, by simp, ?_, ?_⟩
    · show ((n, true, j), true) ∈ T W n 4
      rw [mem_T']; omega
    · show ((2, false, j), false) ∉ T W n 4
      rw [mem_T']; omega
  · refine ⟨2, by simp, ?_, ?_⟩
    · show ((3, true, j), true) ∈ T W n 1
      rw [mem_T']; omega
    · show ((0, false, j), false) ∉ T W n 1
      rw [mem_T']; omega
  · exact absurd (row_mid_arcs_D0 hn (by omega) hmid) heD

/-! ### The explicit setting -/

theorem one_le_W0 : 1 ≤ W0 := le_trans (by norm_num) (le_trans three_le_r0 r0_le_W0)
theorem W0_pos : 0 < W0 := one_le_W0
theorem four_le_n0 : 4 ≤ n0 := le_trans (by omega) r0_room

/-- The explicit setting: `w = 1`, `ℓ = 2`, base path `gp W₀` with clusters `S₀, …, S_{n₀}`, and
`𝓚 = 𝓡₀` the `r₀` rows, in `D = D(𝓡₀ ∪ D₀)`. -/
def sigma0 : Stage2Setting GV where
  D := Dset W0 n0 r0
  w := 1
  ℓ := 2
  hw := le_rfl
  hℓ := le_rfl
  base := gp W0
  w' := W0
  ℓ' := n0
  hbase := isWLPath_mono (isWLPath_gp one_le_W0 (Nat.zero_le _)) (isSubgraph_union_right _ _)
  hw' := le_of_eq W0_eq.symm
  hℓ' := le_of_eq n0_eq.symm
  K := rows n0 r0
  hK := isXYLinkage_rows four_le_n0 r0_le_W0
  hKcard := by rw [card_rows, r0_eq]
  R0 := rows n0 r0
  hR0 := subset_rfl
  hR0card := by rw [card_rows, r0_eq]

/-- The explicit setting with its normalized base path (the base path itself). -/
def normal0 : Stage2Normal GV where
  toStage2Setting := sigma0
  nf := gp W0
  hnf := sigma0.hbase
  hnf_normal := isNormalForm_gp W0 0 n0
  hnf_A := rfl
  hnf_B := rfl
  hnf_sub := isSubgraph_refl _

/-- The explicit setting with the forward paths (the `W₀` lanes). -/
def forward0 : Stage2Forward GV where
  toStage2Normal := normal0
  F := lanes W0 n0
  hF := isXYLinkage_lanes
  hFcard := by rw [card_lanes, W0_eq]; rfl

/-- The explicit setting with the rows `𝓡 = 𝓡₀`. -/
def rows0 : Stage2Rows GV where
  toStage2Forward := forward0
  R := rows n0 r0
  hR := ⟨isLinkage_rows four_le_n0 _, ⟨rfl, rfl, rfl⟩,
    rows_minimal four_le_n0 _ (isSubgraph_refl _) fun _ hj _ he =>
      row_mid_arcs_D0 four_le_n0 (lt_of_lt_of_le hj r0_le_W0) he⟩
  hRF := rows_minimal four_le_n0 _ linkGraph_lanes_sub fun _ hj _ he =>
    row_mid_arcs_lanes four_le_n0 (lt_of_lt_of_le hj r0_le_W0) he

/-- The explicit setting with the chain of cuts `∅ ⊆ T₄ ⊆ T₁ ⊆ V(𝓝)`. -/
def cuts0 : Stage2Cuts GV where
  toStage2Rows := rows0
  M := 3
  Ω := chainΩ W0 n0 r0
  hchain := isCutChain_chainΩ four_le_n0 r0_le_W0
  hsep := separatesRowArcs_chainΩ four_le_n0 r0_le_W0

/-! ### Evaluations in the explicit setting -/

theorem rows0_r : rows0.r = r0 := card_rows n0 r0
theorem cuts0_r : cuts0.r = r0 := card_rows n0 r0
theorem normal0_r : normal0.r = r0 := card_rows n0 r0

theorem normal0_f {a j : ℕ} {s : Bool} (ha : a ≤ n0) (hj : j < W0) : normal0.f (a, s, j) = a :=
  nfIndex_gp ha hj

theorem rows0_f {a j : ℕ} {s : Bool} (ha : a ≤ n0) (hj : j < W0) : rows0.f (a, s, j) = a :=
  nfIndex_gp ha hj

theorem rows0_f_of_mem {v : GV} (hv : v ∈ (D0 W0 n0).verts) : rows0.f v = v.1 := by
  obtain ⟨a, s, j⟩ := v
  rw [mem_part_verts] at hv
  exact rows0_f hv.2.1 hv.2.2

theorem rows0_Gamma_verts : rows0.Gamma.verts = (D0 W0 n0).verts :=
  Dset_verts four_le_n0 r0_le_W0

theorem rows0_mem_bef {Ω : Finset (GV × Bool)} {v : GV} :
    v ∈ rows0.Bef Ω ↔ v ∈ (D0 W0 n0).verts ∧ (v, true) ∈ Ω := by
  show v ∈ (linkUnion (rows n0 r0) (D0 W0 n0)).verts.filter _ ↔ _
  rw [Finset.mem_filter, show (linkUnion (rows n0 r0) (D0 W0 n0)).verts = (D0 W0 n0).verts from
    Dset_verts four_le_n0 r0_le_W0]

theorem rows0_mem_bef_T {t : ℕ} {v : GV} :
    v ∈ rows0.Bef (T W0 n0 t) ↔ v ∈ (D0 W0 n0).verts ∧ t ≤ v.1 := by
  rw [rows0_mem_bef, mem_T]; tauto

theorem rows0_bef_empty : rows0.Bef ∅ = ∅ := by
  ext v; rw [rows0_mem_bef]; simp

theorem rows0_xs_T (t : ℕ) : rows0.Xs (T W0 n0 t) = ∅ := by
  ext v
  show v ∈ (linkUnion (rows n0 r0) (D0 W0 n0)).verts.filter _ ↔ _
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro _ h1 h2
  exact h2 (mem_T.2 (mem_T.1 h1))

theorem rows0_xs_empty : rows0.Xs ∅ = ∅ := by
  ext v
  show v ∈ (linkUnion (rows n0 r0) (D0 W0 n0)).verts.filter _ ↔ _
  simp

/-- A cluster of index `i ≤ n₀` meets `Bef(T_t)` iff `t ≤ i`. -/
theorem cluster_meets_bef_T {i t : ℕ} (hi : i ≤ n0) :
    (∃ v ∈ (rows0.nf.S i).verts, v ∈ rows0.Bef (T W0 n0 t)) ↔ t ≤ i := by
  constructor
  · rintro ⟨⟨a, s, j⟩, hv, hb⟩
    simp only [show rows0.nf = gp W0 from rfl, gp_S, mem_gS_verts] at hv
    rw [rows0_mem_bef_T] at hb
    rw [← hv.1]; exact hb.2
  · intro h
    refine ⟨(i, false, 0), by simp [show rows0.nf = gp W0 from rfl, show 0 < W0 from one_le_W0], ?_⟩
    rw [rows0_mem_bef_T, mem_part_verts]
    exact ⟨⟨Nat.zero_le _, hi, one_le_W0⟩, h⟩

/-- A cluster of index `i ≤ n₀` has a vertex outside `Bef(T_t)` iff `i < t`. -/
theorem cluster_not_sub_bef_T {i t : ℕ} (hi : i ≤ n0) :
    (∃ v ∈ (rows0.nf.S i).verts, v ∉ rows0.Bef (T W0 n0 t)) ↔ i < t := by
  constructor
  · rintro ⟨⟨a, s, j⟩, hv, hb⟩
    simp only [show rows0.nf = gp W0 from rfl, gp_S, mem_gS_verts] at hv
    rw [rows0_mem_bef_T, mem_part_verts] at hb
    obtain ⟨rfl, hj⟩ := hv
    by_contra h
    exact hb ⟨⟨Nat.zero_le _, hi, hj⟩, by omega⟩
  · intro h
    refine ⟨(i, false, 0), by simp [show rows0.nf = gp W0 from rfl, show 0 < W0 from one_le_W0], ?_⟩
    rw [rows0_mem_bef_T]
    exact fun h' => by simp at h'; omega

/-- (S1) for `T_t` at `M ≤ n₀`: the clusters counted are `S_t, …, S_M`. -/
theorem rows0_S1_T {t M : ℕ} (hM : M ≤ n0) :
    rows0.S1 (T W0 n0 t) (M : ℤ) ↔ M + 1 - t ≤ 2 * r0 := by
  unfold Stage2Rows.S1
  rw [rows0_r]
  have : (Finset.range (rows0.ℓ' + 1)).filter (fun i : ℕ => (i : ℤ) ≤ (M : ℤ) ∧
      ∃ v ∈ (rows0.nf.S i).verts, v ∈ rows0.Bef (T W0 n0 t)) = Finset.Icc t M := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.cast_le]
    constructor
    · rintro ⟨hi, hiM, hc⟩
      exact ⟨(cluster_meets_bef_T (show i ≤ n0 by change i < n0 + 1 at hi; omega)).1 hc, hiM⟩
    · rintro ⟨hti, hiM⟩
      refine ⟨show i < n0 + 1 by omega, hiM, (cluster_meets_bef_T (by omega)).2 hti⟩
  rw [this, Nat.card_Icc]

/-- (S2) for `T_t` at `m` holds when `t ≤ m + 3`: no cluster is counted. -/
theorem rows0_S2_T {t : ℕ} {m : ℤ} (h : (t : ℤ) ≤ m + 3) : rows0.S2 (T W0 n0 t) m := by
  unfold Stage2Rows.S2
  rw [Finset.card_eq_zero.2]
  · exact Nat.zero_le _
  · ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    intro hi hmi hc
    have := (cluster_not_sub_bef_T (show i ≤ n0 by change i < n0 + 1 at hi; omega)).1 hc
    omega

/-- (S1) for `∅` holds everywhere. -/
theorem rows0_S1_empty (m : ℤ) : rows0.S1 ∅ m := by
  unfold Stage2Rows.S1
  rw [rows0_bef_empty, Finset.card_eq_zero.2]
  · exact Nat.zero_le _
  · ext i; simp

/-- (S2) for `∅` fails at `0`: the clusters `S₃, …, S_{n₀}` are counted. -/
theorem rows0_not_S2_empty : ¬ rows0.S2 ∅ 0 := by
  unfold Stage2Rows.S2
  rw [rows0_bef_empty, rows0_r]
  have : (Finset.range (rows0.ℓ' + 1)).filter (fun i : ℕ => (0 : ℤ) + 3 ≤ (i : ℤ) ∧
      ∃ v ∈ (rows0.nf.S i).verts, v ∉ (∅ : Finset GV)) = Finset.Icc 3 n0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Finset.notMem_empty,
      not_false_eq_true, and_true, zero_add]
    constructor
    · rintro ⟨hi, h3, -⟩
      exact ⟨by omega, show i ≤ n0 by change i < n0 + 1 at hi; omega⟩
    · rintro ⟨h3, hi⟩
      exact ⟨show i < n0 + 1 by omega, by omega, (i, false, 0),
        by simp [show rows0.nf = gp W0 from rfl, show 0 < W0 from one_le_W0]⟩
  rw [this, Nat.card_Icc]
  have := r0_room
  omega

theorem cuts0_firstFailS1 {q' : ℤ} (h : ¬ cuts0.S1 (cuts0.Ω 1) q') : cuts0.firstFailS1 q' = 1 := by
  classical
  have hex : ∃ i, i ≤ cuts0.M ∧ ¬ cuts0.S1 (cuts0.Ω i) q' := ⟨1, by decide, h⟩
  unfold Stage2Cuts.firstFailS1
  split_ifs
  rw [Nat.find_eq_iff]
  refine ⟨⟨by decide, h⟩, fun k hk ⟨_, hk'⟩ => ?_⟩
  have : k = 0 := by omega
  subst this
  exact hk' (rows0_S1_empty q')

theorem auxSeq_row (n j : ℕ) : auxSeq (row n j) =
    [((n, true, j), false), ((n, true, j), true), ((2, false, j), false), ((2, false, j), true),
      ((2, true, j), false), ((2, true, j), true), ((3, false, j), false), ((3, false, j), true),
      ((3, true, j), false), ((3, true, j), true), ((0, false, j), false), ((0, false, j), true)] :=
  rfl

/-- Every row is simple at `T₄`: its entries in `T₄` are the two copies of its start. -/
theorem row_simple_T4 {j : ℕ} (hj : j < W0) : IsSimpleAt (row n0 j) (T W0 n0 4) := by
  have hn := four_le_n0
  refine ⟨2, by simp [auxSeq_row], fun i hi => ?_⟩
  simp only [auxSeq_row, List.length_cons, List.length_nil] at hi
  interval_cases i <;> simp [auxSeq_row, mem_T', hj, hn]

/-- No row is simple at `T₃`. -/
theorem row_not_simple_T3 {j : ℕ} (hj : j < W0) : ¬ IsSimpleAt (row n0 j) (T W0 n0 3) := by
  have hn := four_le_n0
  rintro ⟨L, -, h⟩
  have h1 := (h 1 (by simp [auxSeq_row])).1 (by simp [auxSeq_row, mem_T', hj]; omega)
  have h2 := (h 2 (by simp [auxSeq_row]))
  have h6 := (h 6 (by simp [auxSeq_row])).1 (by simp [auxSeq_row, mem_T', hj]; omega)
  simp [auxSeq_row, mem_T'] at h2
  omega

theorem rows0_highCopies (m : ℕ) : rows0.highCopies m = T W0 n0 (m + 1) := by
  ext ⟨v, b⟩
  rw [mem_T]
  show (v, b) ∈ ((D0 W0 n0).verts.filter (fun v => m < rows0.f v)) ×ˢ Finset.univ ↔ _
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨hv, hf⟩; rw [rows0_f_of_mem hv] at hf; exact ⟨hv, hf⟩
  · rintro ⟨hv, hf⟩; rw [rows0_f_of_mem hv]; exact ⟨hv, hf⟩

theorem rows0_splice_T : rows0.splice (T W0 n0 4) (T W0 n0 1) 2 = T W0 n0 3 := by
  unfold Stage2Rows.splice
  rw [rows0_highCopies]
  ext ⟨v, b⟩
  simp only [Finset.mem_union, Finset.mem_inter, mem_T]
  by_cases hv : v ∈ (D0 W0 n0).verts
  · simp only [hv, true_and]; omega
  · simp [hv]

theorem rows0_nonSimple_T4 : rows0.nonSimple (T W0 n0 4) = ∅ := by
  classical
  unfold Stage2Rows.nonSimple
  rw [Finset.filter_eq_empty_iff]
  intro Q hQ
  obtain ⟨j, hj, rfl⟩ := mem_rows.1 hQ
  exact not_not.2 (row_simple_T4 (lt_of_lt_of_le hj r0_le_W0))

theorem rows0_nonSimple_T3 : rows0.nonSimple (T W0 n0 3) = rows n0 r0 := by
  classical
  unfold Stage2Rows.nonSimple
  rw [show rows0.R = rows n0 r0 from rfl, Finset.filter_eq_self]
  intro Q hQ
  obtain ⟨j, hj, rfl⟩ := mem_rows.1 hQ
  exact row_not_simple_T3 (lt_of_lt_of_le hj r0_le_W0)

theorem rows0_cut_T {t : ℕ} (ht : t ≠ 3) (htn : t ≤ n0) : rows0.Cut (T W0 n0 t) :=
  isCut_T four_le_n0 r0_le_W0 ht htn

theorem rows0_closed_T {t : ℕ} (ht : t ≠ 3) (htn : t ≤ n0) : rows0.Closed (T W0 n0 t) :=
  IsCut.isClosed (rows0_cut_T ht htn)

/-- `T_t` is closed for every `t` (only arcs of `D₀` matter). -/
theorem rows0_closed_T' (t : ℕ) : rows0.Closed (T W0 n0 t) := by
  refine ⟨?_, fun a ha hl => ?_⟩
  · show T W0 n0 t ⊆ (residual (rows n0 r0) (D0 W0 n0)).verts
    rw [residual_verts_eq four_le_n0 r0_le_W0]; exact T_anti (Nat.zero_le t)
  · obtain ⟨h1, h2⟩ := hl
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
    have h1' := mem_T.1 h1
    exact h2 (mem_T.2 ⟨((D0 W0 n0).arcs_sub e he).2, le_trans h1'.2 (part_arc_index_le he)⟩)

/-! ### A cycle of well-linked sets in `D̄` -/

theorem pos_zero_zero : pos 0 0 = ((0, false, 0) : GV) := rfl

theorem mem_Dset_row_arc {j : ℕ} (hj : j < r0) :
    ((3, true, j), (0, false, j)) ∈ (Dset W0 n0 r0).arcs :=
  mem_Dset_arcs.2 (Or.inl ⟨j, hj, by rw [listArcs_row]; simp⟩)

theorem mem_Dset_row_arc' {j : ℕ} (hj : j < r0) :
    ((n0, true, j), (2, false, j)) ∈ (Dset W0 n0 r0).arcs :=
  mem_Dset_arcs.2 (Or.inl ⟨j, hj, by rw [listArcs_row]; simp⟩)

theorem D0_sub_Dset : (D0 W0 n0).IsSubgraph (Dset W0 n0 r0) := isSubgraph_union_right _ _

/-- `D̄` contains a cycle of well-linked sets of width `1` and length `2`: clusters `(2,-,0) → (2,+,0)`
and `(3,-,0) → (3,+,0)`, joining arc `(2,+,0) → (3,-,0)`, and the return path that follows the row `0`
from `(3,+,0)` to `(0,-,0)` and then lane `0` to `(2,-,0)`. -/
theorem hasWLCycle_Dset : HasWLCycle (Dset W0 n0 r0) 1 2 := by
  have hn := four_le_n0
  have hW := W0_pos
  have hr : 0 < r0 := lt_of_lt_of_le (by norm_num) three_le_r0
  have hseg : IsPath (Dset W0 n0 r0) (seg 0 0 5) :=
    IsPath.mono D0_sub_Dset (isPath_seg hW (by norm_num) le_rfl (by omega))
  have hQ : IsPath (Dset W0 n0 r0) ((3, true, 0) :: seg 0 0 5) := by
    refine IsPath.cons hseg (startsAt_seg (by norm_num)) (mem_Dset_row_arc hr) ?_
    intro h
    obtain ⟨p, -, hp, hpv⟩ := mem_seg.1 h
    simp only [pos, Prod.mk.injEq] at hpv
    omega
  have harc : ∀ {a j a' j' : ℕ} {s s' : Bool},
      ((a, s, j), (a', s', j')) ∈ (D0 W0 n0).arcs → ((a, s, j), (a', s', j')) ∈ (Dset W0 n0 r0).arcs :=
    fun h => D0_sub_Dset.2 h
  refine ⟨_, isWLCycle_cyc12 (Dset W0 n0 r0) (a0 := (2, false, 0)) (b0 := (2, true, 0))
    (a1 := (3, false, 0)) (b1 := (3, true, 0)) (harc ?_) (harc ?_) (harc ?_) (by decide) hQ rfl
    ?_ ?_⟩
  · rw [mem_part_arcs']; left; exact ⟨by omega, by omega, rfl, rfl, rfl, hW, hW⟩
  · rw [mem_part_arcs']; right; exact ⟨by omega, by omega, rfl, rfl, rfl, rfl, hW⟩
  · rw [mem_part_arcs']; left; exact ⟨by omega, by omega, rfl, rfl, rfl, hW, hW⟩
  · show EndsAt ((3, true, 0) :: seg 0 0 5) (2, false, 0)
    rw [endsAt_cons_of_ne_nil (by simp [seg])]
    exact endsAt_seg (by norm_num)
  · intro v hv hv'
    rcases List.mem_cons.1 hv with rfl | hv
    · exact Or.inl rfl
    · obtain ⟨p, -, hp, rfl⟩ := mem_seg.1 hv
      interval_cases p <;> simp_all [pos]

/-! ### A good path of well-linked sets -/

/-- All arcs from `B(S_n)` to `A(S₀)`. -/
def retAll (W n : ℕ) : Digraph GV where
  verts := gB W n ∪ gA W 0
  arcs := gB W n ×ˢ gA W 0
  arcs_sub := fun e he => by
    rw [Finset.mem_product] at he
    exact ⟨Finset.mem_union_left _ he.1, Finset.mem_union_right _ he.2⟩
  loopless := fun e he h => by
    rw [Finset.mem_product] at he
    exact Finset.disjoint_left.1 (disjoint_gA_gB W 0 n) he.2 (h ▸ he.1)

/-- The grid with all arcs from `B(S_n)` to `A(S₀)`: its base path is good. -/
def Dgood (W n : ℕ) : Digraph GV := ((gp W).part 0 n).union (retAll W n)

theorem isGoodWLPath_Dgood {W : ℕ} (hW : 1 ≤ W) (n : ℕ) : IsGoodWLPath (Dgood W n) (gp W) W 0 n :=
  ⟨isWLPath_mono (isWLPath_gp hW (Nat.zero_le n)) (isSubgraph_union_left _ _),
    wellLinkedTo_of_complete _ _ _ ((disjoint_gA_gB W 0 n).symm) fun _ hx _ hy =>
      Finset.mem_union_right _ (Finset.mem_product.2 ⟨hx, hy⟩)⟩

/-! ### Families of lane segments -/

/-- The segments of the lanes `j < k` from position `p₀`, of `len` vertices. -/
def segFam (k p₀ len : ℕ) : Finset (List GV) := (Finset.range k).image (fun j => seg j p₀ len)

theorem mem_segFam {k p₀ len : ℕ} {Q : List GV} :
    Q ∈ segFam k p₀ len ↔ ∃ j < k, Q = seg j p₀ len := by
  simp only [segFam, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem card_segFam {k p₀ len : ℕ} (hlen : 0 < len) : (segFam k p₀ len).card = k := by
  rw [segFam, Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  have h' : seg a p₀ len = seg b p₀ len := h
  have hb := startsAt_seg (j := b) (p₀ := p₀) hlen
  rw [← h'] at hb
  exact (pos_inj.1 (StartsAt.unique (startsAt_seg hlen) hb)).2

theorem isLinkage_segFam {W k i kk p₀ len : ℕ} (hk : k ≤ W) (hlen : 0 < len) (h1 : 2 * i ≤ p₀)
    (h2 : p₀ + len ≤ 2 * kk + 2) : IsLinkage ((gp W).part i kk) (segFam k p₀ len) := by
  refine ⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_segFam.1 hQ
    exact isPath_seg (by omega) hlen h1 h2
  · obtain ⟨j, hj, rfl⟩ := mem_segFam.1 (Finset.mem_coe.1 hQ)
    obtain ⟨j', hj', rfl⟩ := mem_segFam.1 (Finset.mem_coe.1 hQ')
    have hjj : j ≠ j' := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [List.mem_toFinset] at hv hv'
    exact hjj ((seg_lane hv).symm.trans (seg_lane hv'))

theorem starts_segFam {k p₀ len : ℕ} (hlen : 0 < len) {v : GV} :
    v ∈ starts (segFam k p₀ len) ↔ ∃ j < k, v = pos j p₀ := by
  rw [mem_starts]
  constructor
  · rintro ⟨Q, hQ, hv⟩
    obtain ⟨j, hj, rfl⟩ := mem_segFam.1 hQ
    exact ⟨j, hj, StartsAt.unique hv (startsAt_seg hlen)⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨_, mem_segFam.2 ⟨j, hj, rfl⟩, startsAt_seg hlen⟩

theorem ends_segFam {k p₀ len : ℕ} (hlen : 0 < len) {v : GV} :
    v ∈ ends (segFam k p₀ len) ↔ ∃ j < k, v = pos j (p₀ + len - 1) := by
  rw [mem_ends]
  constructor
  · rintro ⟨Q, hQ, hv⟩
    obtain ⟨j, hj, rfl⟩ := mem_segFam.1 hQ
    exact ⟨j, hj, EndsAt.unique hv (endsAt_seg hlen)⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨_, mem_segFam.2 ⟨j, hj, rfl⟩, endsAt_seg hlen⟩

/-! ### The auxiliary linkages of `lem:close-rows` for `I = [5, 6]` and the rows `j < 3` -/

/-- `𝓧₁`: lane `j` from `(0,-,j)` to `(5,-,j)`, for `j < 3`. -/
abbrev X1 : Finset (List GV) := segFam 3 0 11

/-- `𝓧₂`: lane `j` from `(6,+,j)` to `(n₀,+,j)`, for `j < 3`. -/
abbrev X2 : Finset (List GV) := segFam 3 13 (2 * n0 - 11)

theorem rows0_isAuxX1 : rows0.IsAuxX1 5 6 (rows n0 3) X1 := by
  have hW : 3 ≤ W0 := le_trans three_le_r0 r0_le_W0
  have hends : ends (rows n0 3) = starts X1 := by
    ext v; rw [ends_rows, starts_segFam (by norm_num)]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  refine ⟨⟨isLinkage_segFam (kk := 5) hW (by norm_num) le_rfl (by norm_num), fun Q hQ => ?_⟩,
    card_segFam (by norm_num), hends.symm, fun Q hQ v hv hv' => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_segFam.1 hQ
    refine ⟨⟨_, mem_ends.2 ⟨_, mem_rows.2 ⟨j, hj, rfl⟩, endsAt_row n0 j⟩, startsAt_seg (by norm_num)⟩,
      _, ?_, endsAt_seg (by norm_num)⟩
    show pos j 10 ∈ gA W0 5
    rw [pos_even (by norm_num)]; simp; omega
  · obtain ⟨j, hj, rfl⟩ := mem_segFam.1 hQ
    obtain ⟨p, -, hp, rfl⟩ := mem_seg.1 hv
    change pos j p ∈ ((gp W0).part 5 6).verts at hv'
    rw [pos_mem_part_verts] at hv'
    have : p = 10 := by omega
    subst this
    exact endsAt_seg (by norm_num)

theorem rows0_isAuxX2 : rows0.IsAuxX2 5 6 (rows n0 3) X2 := by
  have hW : 3 ≤ W0 := le_trans three_le_r0 r0_le_W0
  have hn : 20 ≤ n0 := le_trans (by omega) r0_room
  have hstarts : starts (rows n0 3) = ends X2 := by
    ext v; rw [starts_rows, ends_segFam (by omega)]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j, hj, ?_⟩
      rw [pos_odd (by omega)]; congr 1; omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j, hj, ?_⟩
      rw [pos_odd (by omega)]; congr 1; omega
  refine ⟨⟨isLinkage_segFam (kk := n0) hW (by omega) (by norm_num) (by omega), fun Q hQ => ?_⟩,
    card_segFam (by omega), hstarts.symm, fun Q hQ v hv hv' => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_segFam.1 hQ
    refine ⟨⟨_, ?_, startsAt_seg (by omega)⟩,
      _, mem_starts.2 ⟨_, mem_rows.2 ⟨j, hj, rfl⟩, startsAt_row n0 j⟩, ?_⟩
    · show pos j 13 ∈ gB W0 6
      rw [pos_odd (by norm_num)]; simp; omega
    · have := endsAt_seg (j := j) (p₀ := 13) (len := 2 * n0 - 11) (by omega)
      rwa [pos_odd (by omega), show (13 + (2 * n0 - 11) - 1) / 2 = n0 by omega] at this
  · obtain ⟨j, hj, rfl⟩ := mem_segFam.1 hQ
    obtain ⟨p, hp1, hp, rfl⟩ := mem_seg.1 hv
    change pos j p ∈ ((gp W0).part 5 6).verts at hv'
    rw [pos_mem_part_verts] at hv'
    have : p = 13 := by omega
    subst this
    exact startsAt_seg (by omega)

theorem rows0_caseA : rows0.CloseRowsCaseA 5 6 (rows n0 3) := by
  have hn : 20 ≤ n0 := le_trans (by omega) r0_room
  intro Q hQ v hv hv'
  change v ∈ ((gp W0).part 5 6).verts at hv'
  obtain ⟨j, hj, rfl⟩ := mem_rows.1 hQ
  rw [mem_row] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [mem_part_verts] at hv' <;> omega

/-! ### Return walks for `lem:close-rows` -/

/-- The walk `(6,+,j) → ⋯ → (n₀,+,j)` along lane `j`, the row `j` to `(0,-,j)`, the cluster arc
`(0,-,j) → (0,+,j+3)`, and lane `j+3` to `(5,-,j+3)`. -/
def retWalk (j : ℕ) : List GV :=
  seg j 13 (2 * n0 - 11) ++ (seg j 4 4 ++ ([pos j 0] ++ seg (j + 3) 1 10))

theorem mem_retWalk {j : ℕ} {v : GV} : v ∈ retWalk j ↔
    (∃ p, 13 ≤ p ∧ p < 2 * n0 + 2 ∧ v = pos j p) ∨ (∃ p, 4 ≤ p ∧ p < 8 ∧ v = pos j p) ∨
      v = pos j 0 ∨ (∃ p, 1 ≤ p ∧ p < 11 ∧ v = pos (j + 3) p) := by
  have hn : 20 ≤ n0 := le_trans (by omega) r0_room
  simp only [retWalk, List.mem_append, List.mem_singleton, mem_seg]
  rw [show 13 + (2 * n0 - 11) = 2 * n0 + 2 by omega]

theorem retWalk_isWalk {j : ℕ} (hj : j < 3) : IsWalk rows0.Gamma (retWalk j) := by
  have hn : 20 ≤ n0 := le_trans (by omega) r0_room
  have hW : 6 ≤ W0 := le_trans six_le_r0 r0_le_W0
  have hr : 3 ≤ r0 := three_le_r0
  have hsub : (D0 W0 n0).IsSubgraph rows0.Gamma := D0_sub_Dset
  have h4 : IsWalk rows0.Gamma (seg (j + 3) 1 10) :=
    (IsPath.mono hsub (isPath_seg (by omega) (by norm_num) (by norm_num) (by omega))).1
  have h34 : IsWalk rows0.Gamma ([pos j 0] ++ seg (j + 3) 1 10) := by
    refine IsWalk.append (x := pos j 0) (isWalk_singleton (hsub.1 ?_)) h4 rfl
      (startsAt_seg (by norm_num)) ?_
    · rw [pos_mem_part_verts]; omega
    · apply hsub.2
      rw [show pos (j + 3) 1 = ((0, true, j + 3) : GV) from rfl,
        show pos j 0 = ((0, false, j) : GV) from rfl, mem_part_arcs']
      left; exact ⟨le_rfl, by omega, rfl, rfl, rfl, by omega, by omega⟩
  have h234 : IsWalk rows0.Gamma (seg j 4 4 ++ ([pos j 0] ++ seg (j + 3) 1 10)) := by
    refine IsWalk.append (IsPath.mono hsub (isPath_seg (by omega) (by norm_num) (by norm_num)
      (by omega))).1 h34 (endsAt_seg (by norm_num))
      (StartsAt.append (show StartsAt [pos j 0] (pos j 0) from rfl) _) ?_
    exact mem_Dset_row_arc (by omega)
  refine IsWalk.append (IsPath.mono hsub (isPath_seg (by omega) (by omega) (by norm_num)
      (by omega))).1 h234 (endsAt_seg (by omega)) (StartsAt.append (startsAt_seg (by norm_num)) _) ?_
  rw [pos_odd (by omega), show (13 + (2 * n0 - 11) - 1) / 2 = n0 by omega]
  exact mem_Dset_row_arc' (by omega)

theorem retWalk_startsAt (j : ℕ) : StartsAt (retWalk j) (6, true, j) := by
  have hn : 20 ≤ n0 := le_trans (by omega) r0_room
  exact StartsAt.append (startsAt_seg (by omega)) _

theorem retWalk_endsAt (j : ℕ) : EndsAt (retWalk j) (5, false, j + 3) :=
  EndsAt.append (EndsAt.append (EndsAt.append (endsAt_seg (by norm_num)) _) _) _

theorem retWalk_lane {j : ℕ} {v : GV} (hv : v ∈ retWalk j) : v.2.2 = j ∨ v.2.2 = j + 3 := by
  rw [mem_retWalk] at hv
  rcases hv with ⟨p, -, -, rfl⟩ | ⟨p, -, -, rfl⟩ | rfl | ⟨p, -, -, rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem retWalk_nodup (j : ℕ) : (retWalk j).Nodup := by
  rw [retWalk, List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨seg_nodup _ _ _, ⟨seg_nodup _ _ _, ⟨List.nodup_singleton _, seg_nodup _ _ _, ?_⟩, ?_⟩, ?_⟩
  · intro a ha b hb hab
    rw [List.mem_singleton] at ha; subst ha
    obtain ⟨p, -, -, rfl⟩ := mem_seg.1 hb
    have := (pos_inj.1 hab).2; omega
  · intro a ha b hb hab
    obtain ⟨p, hp1, hp2, rfl⟩ := mem_seg.1 ha
    rcases List.mem_append.1 hb with hb | hb
    · rw [List.mem_singleton] at hb; subst hb
      have := (pos_inj.1 hab).1; omega
    · obtain ⟨q, -, -, rfl⟩ := mem_seg.1 hb
      have := (pos_inj.1 hab).2; omega
  · intro a ha b hb hab
    obtain ⟨p, hp1, hp2, rfl⟩ := mem_seg.1 ha
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨q, hq1, hq2, rfl⟩ := mem_seg.1 hb
      have := (pos_inj.1 hab).1; omega
    · rcases List.mem_append.1 hb with hb | hb
      · rw [List.mem_singleton] at hb; subst hb
        have := (pos_inj.1 hab).1; omega
      · obtain ⟨q, -, -, rfl⟩ := mem_seg.1 hb
        have := (pos_inj.1 hab).2; omega

/-- The return walk visits `D₀[5,6]` only at its first and last positions. -/
theorem retWalk_visits (j : ℕ) : VisitsOnlyAtEnds (retWalk j) (rows0.nf.part 5 6).verts := by
  have hn : 20 ≤ n0 := le_trans (by omega) r0_room
  refine visitsOnlyAtEnds_of_nodup (retWalk_nodup j) fun v hv hv' => ?_
  change v ∈ ((gp W0).part 5 6).verts at hv'
  rw [mem_retWalk] at hv
  rcases hv with ⟨p, hp1, hp2, rfl⟩ | ⟨p, hp1, hp2, rfl⟩ | rfl | ⟨p, hp1, hp2, rfl⟩ <;>
    rw [pos_mem_part_verts] at hv'
  · left
    have : p = 13 := by omega
    subst this
    exact retWalk_startsAt j
  · omega
  · omega
  · right
    have : p = 10 := by omega
    subst this
    exact retWalk_endsAt j

/-- The family of the three return walks. -/
def retWalks : Finset (List GV) := (Finset.range 3).image retWalk

theorem mem_retWalks {Q : List GV} : Q ∈ retWalks ↔ ∃ j < 3, Q = retWalk j := by
  simp only [retWalks, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem retWalk_injective : Function.Injective retWalk := by
  intro a b h
  have := StartsAt.unique (retWalk_startsAt a) (h ▸ retWalk_startsAt b)
  simp only [Prod.mk.injEq] at this
  exact this.2.2

theorem card_retWalks : retWalks.card = 3 := by
  rw [retWalks, Finset.card_image_of_injective _ retWalk_injective, Finset.card_range]

theorem retWalks_congestion : CongestionAtMost retWalks 2 := by
  intro v
  refine le_trans (Finset.card_le_one.2 fun Q hQ Q' hQ' => ?_) (by norm_num)
  rw [Finset.mem_filter] at hQ hQ'
  obtain ⟨⟨j, hj, rfl⟩, hv⟩ := And.imp_left mem_retWalks.1 hQ
  obtain ⟨⟨j', hj', rfl⟩, hv'⟩ := And.imp_left mem_retWalks.1 hQ'
  have h1 := retWalk_lane hv
  have h2 := retWalk_lane hv'
  have : j = j' := by omega
  rw [this]

/-! ### Further evaluations -/

theorem twenty_le_n0 : 20 ≤ n0 := le_trans (by omega) r0_room

theorem cuts0_ℓ : cuts0.ℓ = 2 := rfl
theorem rows0_ℓ : rows0.ℓ = 2 := rfl
theorem cuts0_ℓ' : cuts0.ℓ' = n0 := rfl
theorem rows0_ℓ' : rows0.ℓ' = n0 := rfl
theorem normal0_ℓ' : normal0.ℓ' = n0 := rfl
theorem cuts0_toRows : cuts0.toStage2Rows = rows0 := rfl

/- The parameter `s = (2r+1)ℓ+4` is rewritten through its defining equation: a proof by `rfl` would
make the kernel evaluate `r = |𝓡₀|` on the explicit (huge) linkage, and so would `unfold`. -/
theorem cuts0_s : cuts0.s = 4 * r0 + 6 := by
  rw [Stage2Setting.s.eq_1, stage2SOf, cuts0_r, cuts0_ℓ]; ring

theorem rows0_s : rows0.s = 4 * r0 + 6 := by
  rw [Stage2Setting.s.eq_1, stage2SOf, rows0_r, rows0_ℓ]; ring

theorem nfMinIdx_singleton {V : Type} [DecidableEq V] (p : WLData V) (len : ℕ) (x : V) :
    nfMinIdx p len {x} = nfIndex p len x := by
  simp [nfMinIdx]

theorem nfMaxIdx_singleton {V : Type} [DecidableEq V] (p : WLData V) (len : ℕ) (x : V) :
    nfMaxIdx p len {x} = nfIndex p len x := by
  simp [nfMaxIdx]

/-- The closed set `V(S₀) × {-,+} ∪ A(S₁) × {-}` of `fig:stage2-slice`. -/
def slOmega : Finset (GV × Bool) :=
  ((gS W0 0).verts ×ˢ Finset.univ) ∪ (gA W0 1).image auxNeg

theorem mem_slOmega {a j : ℕ} {s b : Bool} :
    ((a, s, j), b) ∈ slOmega ↔ (a = 0 ∧ j < W0) ∨ (a = 1 ∧ s = false ∧ j < W0 ∧ b = false) := by
  simp only [slOmega, Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true,
    Finset.mem_image]
  constructor
  · rintro (h | ⟨⟨a', s', j'⟩, h1, h4⟩)
    · rw [mem_gS_verts] at h; exact Or.inl h
    · rw [mem_gA] at h1
      simp only [auxNeg, Prod.mk.injEq] at h4
      obtain ⟨⟨h5, h6, h7⟩, h8⟩ := h4
      subst h5 h6 h7 h8
      exact Or.inr ⟨h1.1, h1.2.1, h1.2.2, rfl⟩
  · rintro (h | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl (mem_gS_verts.2 h)
    · subst h1 h2 h4
      exact Or.inr ⟨(1, false, j), mem_gA.2 ⟨rfl, rfl, h3⟩, rfl⟩

theorem slOmega_closed : rows0.Closed slOmega := by
  refine ⟨?_, fun a ha hl => ?_⟩
  · show slOmega ⊆ (residual (rows n0 r0) (D0 W0 n0)).verts
    rw [residual_verts_eq four_le_n0 r0_le_W0]
    rintro ⟨⟨a, s, j⟩, b⟩ h
    rw [mem_slOmega] at h
    rw [mem_T']
    have := four_le_n0
    rcases h with ⟨rfl, hj⟩ | ⟨rfl, -, hj, -⟩ <;> omega
  · obtain ⟨h1, h2⟩ := hl
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨⟨a, s, j⟩, ⟨a', s', j'⟩⟩ := e
    change ((a, s, j), true) ∈ slOmega at h1
    change ((a', s', j'), false) ∉ slOmega at h2
    rw [mem_slOmega] at h1 h2
    change ((a, s, j), (a', s', j')) ∈ ((gp W0).part 0 n0).arcs at he
    rw [mem_part_arcs'] at he
    rcases h1 with ⟨rfl, hj⟩ | ⟨-, -, -, h⟩
    · rcases he with ⟨-, -, -, rfl, -, -, hj'⟩ | ⟨-, -, -, rfl, rfl, rfl, -⟩
      · exact h2 (Or.inl ⟨rfl, hj'⟩)
      · exact h2 (Or.inr ⟨rfl, rfl, hj, rfl⟩)
    · exact absurd h (by simp)

theorem rows0_bef_slOmega {v : GV} : v ∈ rows0.Bef slOmega ↔ v ∈ (gS W0 0).verts := by
  obtain ⟨a, s, j⟩ := v
  rw [rows0_mem_bef, mem_slOmega, mem_part_verts, mem_gS_verts]
  have := four_le_n0
  constructor
  · rintro ⟨-, (h | ⟨-, -, -, h⟩)⟩
    · exact h
    · exact absurd h (by simp)
  · rintro ⟨rfl, hj⟩; exact ⟨⟨le_rfl, by omega, hj⟩, Or.inl ⟨rfl, hj⟩⟩

/-- The spaced set `{(0,-,0), (2,-,0), …, (2r₀,-,0)}` and its shift by `2r₀ + 2`. -/
def spacedU (c : ℕ) : Finset GV := (Finset.range (r0 + 1)).image (fun i => (c + 2 * i, false, 0))

theorem card_spacedU (c : ℕ) : (spacedU c).card = r0 + 1 := by
  rw [spacedU, Finset.card_image_of_injective, Finset.card_range]
  intro a b h; simp only [Prod.mk.injEq] at h; omega

theorem mem_spacedU {c : ℕ} {v : GV} : v ∈ spacedU c ↔ ∃ i ≤ r0, v = (c + 2 * i, false, 0) := by
  simp only [spacedU, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩

theorem spaced_spacedU {c : ℕ} (hc : c + 2 * r0 ≤ n0) : rows0.Spaced (spacedU c) := by
  refine ⟨fun v hv => ?_, fun x hx x' hx' hne => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_spacedU.1 hv
    change (c + 2 * i, false, 0) ∈ ((gp W0).part 0 n0).verts
    rw [mem_part_verts]; exact ⟨Nat.zero_le _, by omega, W0_pos⟩
  · obtain ⟨i, hi, rfl⟩ := mem_spacedU.1 hx
    obtain ⟨i', hi', rfl⟩ := mem_spacedU.1 hx'
    have hii : i ≠ i' := fun h => hne (by rw [h])
    change 2 ≤ |(nfIndex (gp W0) n0 (c + 2 * i, false, 0) : ℤ) -
      (nfIndex (gp W0) n0 (c + 2 * i', false, 0) : ℤ)|
    rw [nfIndex_gp (by omega) W0_pos, nfIndex_gp (by omega) W0_pos, le_abs]
    omega

theorem f_spacedU {c : ℕ} (hc : c + 2 * r0 ≤ n0) {v : GV} (hv : v ∈ spacedU c) :
    c ≤ rows0.f v ∧ rows0.f v ≤ c + 2 * r0 := by
  obtain ⟨i, hi, rfl⟩ := mem_spacedU.1 hv
  rw [rows0_f (by omega) W0_pos]; omega

theorem row_simple_T {t j : ℕ} (h4 : 4 ≤ t) (htn : t ≤ n0) (hj : j < W0) :
    IsSimpleAt (row n0 j) (T W0 n0 t) := by
  refine ⟨2, by simp [auxSeq_row], fun i hi => ?_⟩
  simp only [auxSeq_row, List.length_cons, List.length_nil] at hi
  interval_cases i <;> simp [auxSeq_row, mem_T', hj, htn] <;> omega

/-! ### Prefix sets (not cuts) -/

/-- Both copies of the vertices of `D₀` of index less than `c` (closed under no arc in general). -/
def Pre (c : ℕ) : Finset (GV × Bool) := ((D0 W0 n0).verts.filter (fun v => v.1 < c)) ×ˢ Finset.univ

theorem rows0_mem_bef_Pre {c : ℕ} {v : GV} :
    v ∈ rows0.Bef (Pre c) ↔ v ∈ (D0 W0 n0).verts ∧ v.1 < c := by
  rw [rows0_mem_bef]; simp [Pre]

theorem cluster_meets_bef_Pre {i c : ℕ} (hi : i ≤ n0) :
    (∃ v ∈ (rows0.nf.S i).verts, v ∈ rows0.Bef (Pre c)) ↔ i < c := by
  constructor
  · rintro ⟨⟨a, s, j⟩, hv, hb⟩
    simp only [show rows0.nf = gp W0 from rfl, gp_S, mem_gS_verts] at hv
    rw [rows0_mem_bef_Pre] at hb
    rw [← hv.1]; exact hb.2
  · intro h
    refine ⟨(i, false, 0), by simp [show rows0.nf = gp W0 from rfl, W0_pos], ?_⟩
    rw [rows0_mem_bef_Pre, mem_part_verts]
    exact ⟨⟨Nat.zero_le _, hi, W0_pos⟩, h⟩

theorem cluster_not_sub_bef_Pre {i c : ℕ} (hi : i ≤ n0) :
    (∃ v ∈ (rows0.nf.S i).verts, v ∉ rows0.Bef (Pre c)) ↔ c ≤ i := by
  constructor
  · rintro ⟨⟨a, s, j⟩, hv, hb⟩
    simp only [show rows0.nf = gp W0 from rfl, gp_S, mem_gS_verts] at hv
    rw [rows0_mem_bef_Pre, mem_part_verts] at hb
    obtain ⟨rfl, hj⟩ := hv
    by_contra h
    exact hb ⟨⟨Nat.zero_le _, hi, hj⟩, by simp only; omega⟩
  · intro h
    refine ⟨(i, false, 0), by simp [show rows0.nf = gp W0 from rfl, W0_pos], ?_⟩
    rw [rows0_mem_bef_Pre]
    exact fun h' => by simp only at h'; omega

/-- The prefix `Pre (2r+2)` fails (S1) at `2r+1`: it meets the `2r+2` clusters `S₀, …, S_{2r+1}`. -/
theorem rows0_not_S1_Pre : ¬ rows0.S1 (Pre (2 * r0 + 2)) ((2 * r0 : ℕ) + 1 : ℤ) := by
  have hroom := r0_room
  unfold Stage2Rows.S1
  rw [rows0_r]
  have : (Finset.range (rows0.ℓ' + 1)).filter (fun i : ℕ => (i : ℤ) ≤ ((2 * r0 : ℕ) + 1 : ℤ) ∧
      ∃ v ∈ (rows0.nf.S i).verts, v ∈ rows0.Bef (Pre (2 * r0 + 2))) = Finset.range (2 * r0 + 2) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hiM, -⟩; push_cast at hiM; omega
    · intro hi
      refine ⟨show i < n0 + 1 by omega, by push_cast; omega,
        (cluster_meets_bef_Pre (by omega)).2 hi⟩
  rw [this, Finset.card_range]; omega

/-- The prefix `Pre (2r+2)` fails (S2) at `2r`: the clusters `S_{2r+3}, …, S_ℓ'` are not inside it. -/
theorem rows0_not_S2_Pre : ¬ rows0.S2 (Pre (2 * r0 + 2)) ((2 * r0 : ℕ) : ℤ) := by
  have hroom := r0_room
  unfold Stage2Rows.S2
  rw [rows0_r]
  have : (Finset.range (rows0.ℓ' + 1)).filter (fun i : ℕ => ((2 * r0 : ℕ) : ℤ) + 3 ≤ (i : ℤ) ∧
      ∃ v ∈ (rows0.nf.S i).verts, v ∉ rows0.Bef (Pre (2 * r0 + 2))) = Finset.Icc (2 * r0 + 3) n0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hi, hiM, -⟩; push_cast at hiM
      exact ⟨by omega, show i ≤ n0 by change i < n0 + 1 at hi; omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨show i < n0 + 1 by omega, by push_cast; omega, (cluster_not_sub_bef_Pre h2).2 (by omega)⟩
  rw [this, Nat.card_Icc]; omega

end Paper.Checks.S2a
