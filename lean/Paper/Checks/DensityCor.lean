import Paper.Checks.DensityGrid

/-!
# Checks for Section 6 (`sec:density`): the corollaries on the grid

The `r × h` grid of `Paper.Checks.DensityGrid` (rows `(i,0), …, (i,h-1)`, columns
`(0,j), …, (r-1,j)`) satisfies:
* `D(𝓣 ∪ 𝓥)` is acyclic (the potential `i + j` increases along every arc), so with `r = n_*` and
  `h = h_M` it satisfies the hypotheses of `cor:acyclic`;
* the rows form a `𝓥`-minimal linkage (`isMinimalPair_grid`, for `h ≥ 2`): deleting the arc
  `((i₀,j₀),(i₀,j₀+1))` of a row leaves only `r - 1` arcs from the column `j₀` to the column
  `j₀ + 1`, while every path from the first column to the last one uses such an arc; so with
  `r = n_*` and `h = γ n_*` it satisfies the hypotheses of `cor:timed-dense` (with `𝓡 = 𝓣` the rows,
  `𝓠 = 𝓥` the columns, `c = r`).
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib Paper.Checks.DensityAux Paper.Checks.DensityGrid

namespace DensityCor

variable {r h : ℕ}

theorem getElem?_row' {h i k : ℕ} (hk : k < h) : (row h i)[k]? = some (i, k) := by
  simp [row, hk]

theorem getElem?_col' {r j k : ℕ} (hk : k < r) : (col r j)[k]? = some (k, j) := by
  simp [col, hk]

theorem length_row' (h i : ℕ) : (row h i).length = h := by simp [row]
theorem length_col' (r j : ℕ) : (col r j).length = r := by simp [col]

/-- The arcs of a row join `(i,k)` to `(i,k+1)`. -/
theorem arc_row {i : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)} (he : e ∈ listArcs (row h i)) :
    ∃ k, k + 1 < h ∧ e = ((i, k), (i, k + 1)) := by
  obtain ⟨k, hk, hget⟩ := List.infix_iff_getElem?.1 (mem_listArcs.1 he)
  simp only [List.length_cons, List.length_nil, length_row'] at hk
  have h0 := hget 0 (by simp)
  have h1 := hget 1 (by simp)
  rw [Nat.zero_add, getElem?_row' (by omega)] at h0
  rw [Nat.add_comm, getElem?_row' (by omega)] at h1
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Option.some.injEq] at h0 h1
  exact ⟨k, by omega, Prod.ext h0.symm h1.symm⟩

/-- The arcs of a column join `(k,j)` to `(k+1,j)`. -/
theorem arc_col {j : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)} (he : e ∈ listArcs (col r j)) :
    ∃ k, k + 1 < r ∧ e = ((k, j), (k + 1, j)) := by
  obtain ⟨k, hk, hget⟩ := List.infix_iff_getElem?.1 (mem_listArcs.1 he)
  simp only [List.length_cons, List.length_nil, length_col'] at hk
  have h0 := hget 0 (by simp)
  have h1 := hget 1 (by simp)
  rw [Nat.zero_add, getElem?_col' (by omega)] at h0
  rw [Nat.add_comm, getElem?_col' (by omega)] at h1
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Option.some.injEq] at h0 h1
  exact ⟨k, by omega, Prod.ext h0.symm h1.symm⟩

/-- An arc of the rows or the columns raises the row index by one or the column index by one. -/
theorem arc_rows_cols {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (he : e ∈ (linkGraph (rows r h)).arcs ∨ e ∈ (linkGraph (cols r h)).arcs) :
    (∃ i < r, ∃ k, k + 1 < h ∧ e = ((i, k), (i, k + 1))) ∨
    (∃ j < h, ∃ k, k + 1 < r ∧ e = ((k, j), (k + 1, j))) := by
  rcases he with he | he
  · obtain ⟨Q, hQ, heQ⟩ := mem_linkGraph_arcs.1 he
    obtain ⟨i, hi, rfl⟩ := mem_rows.1 hQ
    exact Or.inl ⟨i, hi, arc_row (mem_listGraph_arcs.1 heQ).1⟩
  · obtain ⟨Q, hQ, heQ⟩ := mem_linkGraph_arcs.1 he
    obtain ⟨j, hj, rfl⟩ := mem_cols.1 hQ
    exact Or.inr ⟨j, hj, arc_col (mem_listGraph_arcs.1 heQ).1⟩

theorem gridD_arcs {e : (ℕ × ℕ) × (ℕ × ℕ)} (he : e ∈ (gridD r h).arcs) :
    e ∈ (linkGraph (rows r h)).arcs ∨ e ∈ (linkGraph (cols r h)).arcs := by
  obtain ⟨Q, hQ, heQ⟩ := mem_linkGraph_arcs.1 he
  rcases Finset.mem_union.1 hQ with hQ | hQ
  · exact Or.inl (mem_linkGraph_arcs.2 ⟨Q, hQ, heQ⟩)
  · exact Or.inr (mem_linkGraph_arcs.2 ⟨Q, hQ, heQ⟩)

/-- The grid is acyclic. -/
theorem isAcyclic_grid : IsAcyclic (linkGraph (rows r h ∪ cols r h)) :=
  isAcyclic_of_potential _ (fun v => v.1 + v.2) (by
    intro e he
    rcases arc_rows_cols (gridD_arcs he) with ⟨i, -, k, -, rfl⟩ | ⟨j, -, k, -, rfl⟩
    · simp only; omega
    · simp only; omega)

/-- A list whose second coordinates go from at most `j₀` to more than `j₀` in steps of `0` or `1`
has two consecutive entries with second coordinates `j₀` and `j₀ + 1`. -/
theorem exists_step {α : Type} (f : α → ℕ) (j0 : ℕ) :
    ∀ (l : List α) (a : α), (a :: l).IsChain (fun u v => f v = f u ∨ f v = f u + 1) →
      f a ≤ j0 → (∀ z, (a :: l).getLast? = some z → j0 < f z) →
      ∃ u v, [u, v] <:+: a :: l ∧ f u = j0 ∧ f v = j0 + 1
  | [], a, _, ha, hz => by
    have := hz a (by simp); omega
  | b :: l, a, hc, ha, hz => by
    rw [List.isChain_cons_cons] at hc
    by_cases hab : f a = j0 ∧ f b = j0 + 1
    · exact ⟨a, b, (List.prefix_append [a, b] l).isInfix, hab.1, hab.2⟩
    · have hb : f b ≤ j0 := by
        rcases hc.1 with h1 | h1
        · omega
        · by_contra hcon
          exact hab ⟨by omega, by omega⟩
      obtain ⟨u, v, huv, hu, hv⟩ := exists_step f j0 l b hc.2 hb (fun z hz' => hz z (by
        rw [List.getLast?_cons_cons]; exact hz'))
      exact ⟨u, v, huv.trans (List.infix_cons (List.infix_refl _)), hu, hv⟩

theorem starts_rows (hh : 1 ≤ h) {x : ℕ × ℕ} (hx : x ∈ starts (rows r h)) : x.2 = 0 := by
  obtain ⟨Q, hQ, hxQ⟩ := mem_starts.1 hx
  obtain ⟨i, -, rfl⟩ := mem_rows.1 hQ
  have : (row h i).head? = some (i, 0) := by
    rw [List.head?_eq_getElem?]; exact getElem?_row' (by omega)
  rw [StartsAt, this] at hxQ
  simp only [Option.some.injEq] at hxQ
  rw [← hxQ]

theorem ends_rows (hh : 1 ≤ h) {y : ℕ × ℕ} (hy : y ∈ ends (rows r h)) : y.2 = h - 1 := by
  obtain ⟨Q, hQ, hyQ⟩ := mem_ends.1 hy
  obtain ⟨i, -, rfl⟩ := mem_rows.1 hQ
  have : (row h i).getLast? = some (i, h - 1) := by
    rw [List.getLast?_eq_getElem?, length_row']; exact getElem?_row' (by omega)
  rw [EndsAt, this] at hyQ
  simp only [Option.some.injEq] at hyQ
  rw [← hyQ]

/-- The rows of the grid are a `𝓥`-minimal linkage. -/
theorem isLinkMinimal_grid (hh : 2 ≤ h) : IsLinkMinimal (cols r h) (rows r h) := by
  intro e he _ ⟨L, hL, hc⟩
  obtain ⟨Q, hQ, heQ⟩ := mem_linkGraph_arcs.1 he
  obtain ⟨i0, hi0, rfl⟩ := mem_rows.1 hQ
  obtain ⟨j0, hj0, rfl⟩ := arc_row (mem_listGraph_arcs.1 heQ).1
  set G' := (linkUnion (rows r h) (linkGraph (cols r h))).deleteArc ((i0, j0), (i0, j0 + 1))
  have harc : ∀ u v, (u, v) ∈ G'.arcs →
      ((u, v) ∈ (linkGraph (rows r h)).arcs ∨ (u, v) ∈ (linkGraph (cols r h)).arcs) ∧
        (u, v) ≠ ((i0, j0), (i0, j0 + 1)) := by
    intro u v huv
    have := Finset.mem_erase.1 huv
    exact ⟨Finset.mem_union.1 this.2, this.1⟩
  -- every path of `L` has an arc from the column `j₀` to the column `j₀ + 1` on a row `≠ i₀`
  have key : ∀ P ∈ L, ∃ a, a < r ∧ a ≠ i0 ∧ (a, j0) ∈ P := by
    intro P hP
    have hpath := hL.1.1 P hP
    obtain ⟨⟨x, hx, hsx⟩, ⟨y, hy, hey⟩⟩ := hL.2 P hP
    obtain ⟨a0, l, rfl⟩ : ∃ a0 l, P = a0 :: l := by
      cases P with
      | nil => exact absurd rfl hpath.1.1
      | cons a0 l => exact ⟨a0, l, rfl⟩
    have ha0 : a0 = x := by simpa [StartsAt] using hsx
    subst ha0
    have hch : (a0 :: l).IsChain (fun u v => v.2 = u.2 ∨ v.2 = u.2 + 1) := by
      refine List.IsChain.imp (fun u v huv => ?_) hpath.1.2.2
      rcases arc_rows_cols (harc u v huv).1 with ⟨i, -, k, -, he'⟩ | ⟨j, -, k, -, he'⟩
      · simp only [Prod.mk.injEq] at he'; obtain ⟨rfl, rfl⟩ := he'; right; rfl
      · simp only [Prod.mk.injEq] at he'; obtain ⟨rfl, rfl⟩ := he'; left; rfl
    obtain ⟨u, v, huv, hu, hv⟩ := exists_step Prod.snd j0 l a0 hch
      (by rw [starts_rows (by omega) hx]; omega)
      (fun z hz => by
        have : z = y := by rw [EndsAt] at hey; rw [hey] at hz; exact (Option.some.inj hz).symm
        subst this; rw [ends_rows (by omega) hy]; omega)
    have huvG : (u, v) ∈ G'.arcs := IsWalk.mem_arcs hpath.1 (mem_listArcs.2 huv)
    obtain ⟨hrc, hne⟩ := harc u v huvG
    rcases arc_rows_cols hrc with ⟨a, ha, k, -, he'⟩ | ⟨j, -, k, -, he'⟩
    · simp only [Prod.mk.injEq] at he'
      obtain ⟨⟨rfl, rfl⟩, rfl, -⟩ := he'
      simp only at hu
      subst hu
      refine ⟨a, ha, fun hai => hne (by rw [hai]), huv.subset (by simp)⟩
    · simp only [Prod.mk.injEq] at he'
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he'
      simp only at hu hv; omega
  choose g hg using key
  have hmaps : Set.MapsTo (fun P => if hP : P ∈ L then g P hP else 0) (L : Set (List (ℕ × ℕ)))
      ((Finset.range r).erase i0 : Set ℕ) := by
    intro P hP
    have hP' : P ∈ L := hP
    simp only [dite_eq_left hP', Finset.coe_erase, Finset.coe_range, Set.mem_sdiff, Set.mem_Iio,
      Set.mem_singleton_iff]
    exact ⟨(hg P hP').1, (hg P hP').2.1⟩
  have hinj : Set.InjOn (fun P => if hP : P ∈ L then g P hP else 0) (L : Set (List (ℕ × ℕ))) := by
    intro P hP P' hP' hgg
    have hP1 : P ∈ L := hP
    have hP2 : P' ∈ L := hP'
    simp only [dite_eq_left hP1, dite_eq_left hP2] at hgg
    have h1 := (hg P hP1).2.2
    have h2 := (hg P' hP2).2.2
    rw [hgg] at h1
    exact IsLinkage.eq_of_mem hL.1 hP1 hP2 h1 h2
  have hle := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [hc, card_rows (by omega), Finset.card_erase_of_mem (Finset.mem_range.2 hi0),
    Finset.card_range] at hle
  omega

theorem isMinimalPair_grid (hr : 1 ≤ r) (hh : 2 ≤ h) :
    IsMinimalPair (gridD r h) (rows r h) (cols r h) :=
  ⟨isLinkage_rows (by omega), isLinkage_cols hr, isLinkMinimal_grid hh⟩

theorem isSubpath_row (hh : 2 ≤ h) (i : ℕ) : IsSubpath (row h i) (row h i) := by
  refine ⟨(i, 0), (i, h - 1), mem_row.2 ⟨rfl, by omega⟩, Or.inr ?_, ?_⟩
  · exact ⟨by simp; omega, 0, h - 1, by omega, getElem?_row' (by omega), getElem?_row' (by omega)⟩
  · rw [subpath_eq_self (row_nodup h i)]
    · show (row h i).head? = some (i, 0)
      rw [List.head?_eq_getElem?]; exact getElem?_row' (by omega)
    · show (row h i).getLast? = some (i, h - 1)
      rw [List.getLast?_eq_getElem?, length_row']; exact getElem?_row' (by omega)

theorem isSubpath_col (hr : 2 ≤ r) (j : ℕ) : IsSubpath (col r j) (col r j) := by
  refine ⟨(0, j), (r - 1, j), mem_col.2 ⟨by omega, rfl⟩, Or.inr ?_, ?_⟩
  · exact ⟨by simp; omega, 0, r - 1, by omega, getElem?_col' (by omega), getElem?_col' (by omega)⟩
  · rw [subpath_eq_self (col_nodup r j)]
    · show (col r j).head? = some (0, j)
      rw [List.head?_eq_getElem?]; exact getElem?_col' (by omega)
    · show (col r j).getLast? = some (r - 1, j)
      rw [List.getLast?_eq_getElem?, length_col']; exact getElem?_col' (by omega)

/-- `h = γ n_* = 2^164·3^21` columns for `cor:timed-dense`. -/
def hT : ℕ := 2 ^ 164 * 3 ^ 21

attribute [irreducible] hT

theorem hT_pos : 2 ≤ hT := by unfold hT; norm_num
theorem r0_ge : 2 ≤ r0 := by unfold r0; norm_num

end DensityCor

open DensityCor

/-! ### Witnesses for the corollaries -/

/-- Hypotheses of `cor_acyclic`: the acyclic grid with `r = n_*` rows and `h = h_M` columns. -/
theorem cor_acyclic_hyps :
    ∃ (w0 L : ℕ) (δ : ℝ) (D : Digraph (ℕ × ℕ)) (T C : Finset (List (ℕ × ℕ))),
      1 ≤ w0 ∧ 3 ≤ L ∧ IsDensDelta δ ∧ IsLinkage D T ∧ IsLinkage D C ∧
      IsAcyclic (linkGraph (T ∪ C)) ∧ densNStar w0 L δ ≤ T.card ∧ densHM w0 L δ ≤ C.card ∧
      δ * T.card * C.card ≤ ((meetPairs T C).card : ℝ) :=
  ⟨1, 3, 1, gridD r0 h0, rows r0 h0, cols r0 h0, le_rfl, le_rfl, isDensDelta_one,
    isLinkage_rows h0_pos, isLinkage_cols r0_pos, isAcyclic_grid, densityHyp0.G4.1,
    by rw [card_C0, densHM_v]; unfold h0; push_cast; norm_num, densityHyp0.G5⟩

/-- Hypotheses of `cor_acyclic.rows` (all `n = n_*` rows are kept). -/
theorem cor_acyclic_rows_hyps :
    ∃ (w0 L : ℕ) (δ : ℝ) (D : Digraph (ℕ × ℕ)) (T C T' : Finset (List (ℕ × ℕ))) (n : ℕ),
      1 ≤ w0 ∧ 3 ≤ L ∧ IsDensDelta δ ∧ IsLinkage D T ∧ IsLinkage D C ∧
      densNStar w0 L δ ≤ T.card ∧ δ * T.card * C.card ≤ ((meetPairs T C).card : ℝ) ∧
      (n : ℝ) = densNStar w0 L δ ∧ IsTopRows T C T' n :=
  ⟨1, 3, 1, gridD r0 h0, rows r0 h0, cols r0 h0, rows r0 h0, r0, le_rfl, le_rfl, isDensDelta_one,
    isLinkage_rows h0_pos, isLinkage_cols r0_pos, densityHyp0.G4.1, densityHyp0.G5,
    by rw [densNStar_v]; unfold r0; push_cast; ring,
    ⟨subset_rfl, card_rows h0_pos, fun P _ P' hP' => absurd hP' (by simp)⟩⟩

/-- Hypotheses of `cor_timed_dense`: `𝓠` the columns and `𝓡 = 𝓣` the rows of the grid with
`r = n_*` rows and `h = γ n_*` columns (`𝓡` is `𝓠`-minimal), `𝓥 = 𝓠`, `c = r`, `δ = 1` (all pairs
meet). -/
theorem cor_timed_dense_hyps :
    ∃ (w0 L : ℕ) (δ : ℝ) (D : Digraph (ℕ × ℕ)) (Q R T C : Finset (List (ℕ × ℕ))) (c : ℕ),
      1 ≤ w0 ∧ 3 ≤ L ∧ IsDensDelta δ ∧ IsMinimalPair D R Q ∧ R.card = c ∧
      SubpathsOfDistinct T R ∧ SubpathsOfDistinct C Q ∧ densNStar w0 L δ ≤ T.card ∧
      densGamma w0 L δ * c ≤ C.card ∧ δ * T.card * C.card ≤ ((meetPairs T C).card : ℝ) := by
  have hh : 1 ≤ hT := by have := hT_pos; omega
  refine ⟨1, 3, 1, gridD r0 hT, cols r0 hT, rows r0 hT, rows r0 hT, cols r0 hT, r0, le_rfl, le_rfl,
    isDensDelta_one, isMinimalPair_grid r0_pos hT_pos, card_rows hh,
    subpathsOfDistinct_self _ ?_, subpathsOfDistinct_self _ ?_, ?_, ?_, ?_⟩
  · intro P hP; obtain ⟨i, -, rfl⟩ := mem_rows.1 hP; exact isSubpath_row hT_pos i
  · intro P hP; obtain ⟨j, -, rfl⟩ := mem_cols.1 hP; exact isSubpath_col r0_ge j
  · rw [card_rows hh, densNStar_v]; unfold r0; push_cast; norm_num
  · rw [card_cols r0_pos, densGamma_v]; unfold r0 hT; push_cast; norm_num
  · rw [card_rows hh, card_cols r0_pos, card_meetPairs r0_pos hh]; push_cast; norm_num

end Paper.Checks
