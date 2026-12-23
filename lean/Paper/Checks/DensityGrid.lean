import Paper.Checks.Density

/-!
# Checks for Section 6 (`sec:density`): a large instance of `thm:density`

The hypotheses of `thm:density` force `r = |𝓣| ≥ n_*` and `h = |𝓥| ≥ 8w₀r/ν`; at
`(w₀, L, δ) = (1, 3, 1)` this is `r ≥ 2^108·3^14` and `h ≥ 2^142·3^18`. This file builds the
instance parametrically: the `r × h` grid on `ℕ × ℕ`, with the rows `(i,0), …, (i,h-1)` (`i < r`), the
columns `(0,j), …, (r-1,j)` (`j < h`), the digraph `D(𝓣 ∪ 𝓥)`, and the time `t(i,j) = i` (the row
index). Every row meets every column (in one vertex), so all `rh` pairs meet; the time is constant on
the rows and increasing along the columns; `Π({i})` consists of the `h` pairs of the row `i`.

With `r = n_*`, `h = h_M`, `ξ = 0`, all hypotheses (G1)-(G5) hold, and the slots of the proof are
`J_k = ((k-1)N, kN]` with `N = νr = 2^77·3^10` (each slot contains `N` rows), for `k = 1, …, K`
(`K = 2^20·3^3`, and `KN ≤ r`). This gives a `thm_density.Setup` with `Valid`, which witnesses the
hypotheses of the steps of the proof of `thm:density`.
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib Paper.Checks.DensityAux

namespace DensityGrid

/-! ### The grid -/

/-- The row `i`: the vertices `(i, 0), …, (i, h-1)`. -/
def row (h i : ℕ) : List (ℕ × ℕ) := (List.range h).map (fun j => (i, j))
/-- The column `j`: the vertices `(0, j), …, (r-1, j)`. -/
def col (r j : ℕ) : List (ℕ × ℕ) := (List.range r).map (fun i => (i, j))
/-- The rows `𝓣`. -/
def rows (r h : ℕ) : Finset (List (ℕ × ℕ)) := (Finset.range r).image (row h)
/-- The columns `𝓥`. -/
def cols (r h : ℕ) : Finset (List (ℕ × ℕ)) := (Finset.range h).image (col r)
/-- The digraph `D(𝓣 ∪ 𝓥)` of the grid. -/
def gridD (r h : ℕ) : Digraph (ℕ × ℕ) := linkGraph (rows r h ∪ cols r h)
/-- The time: the row index. -/
def tm (v : ℕ × ℕ) : ℤ := v.1

variable {r h : ℕ}

theorem mem_row {i : ℕ} {v : ℕ × ℕ} : v ∈ row h i ↔ v.1 = i ∧ v.2 < h := by
  obtain ⟨a, b⟩ := v
  simp only [row, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨rfl, hj⟩
  · rintro ⟨rfl, hb⟩; exact ⟨b, hb, rfl, rfl⟩

theorem mem_col {j : ℕ} {v : ℕ × ℕ} : v ∈ col r j ↔ v.1 < r ∧ v.2 = j := by
  obtain ⟨a, b⟩ := v
  simp only [col, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨hi, rfl⟩
  · rintro ⟨ha, rfl⟩; exact ⟨a, ha, rfl, rfl⟩

theorem row_nodup (h i : ℕ) : (row h i).Nodup :=
  (List.nodup_range).map (fun _ _ hab => by simpa using hab)

theorem col_nodup (r j : ℕ) : (col r j).Nodup :=
  (List.nodup_range).map (fun _ _ hab => by simpa using hab)

theorem row_ne_nil (hh : 1 ≤ h) (i : ℕ) : row h i ≠ [] := by
  intro hc; have : (i, 0) ∈ row h i := mem_row.2 ⟨rfl, hh⟩
  rw [hc] at this; simp at this

theorem col_ne_nil (hr : 1 ≤ r) (j : ℕ) : col r j ≠ [] := by
  intro hc; have : (0, j) ∈ col r j := mem_col.2 ⟨hr, rfl⟩
  rw [hc] at this; simp at this

theorem row_injective (hh : 1 ≤ h) : Function.Injective (row h) := by
  intro i i' hii
  have : (i, 0) ∈ row h i' := hii ▸ mem_row.2 ⟨rfl, hh⟩
  exact (mem_row.1 this).1

theorem col_injective (hr : 1 ≤ r) : Function.Injective (col r) := by
  intro j j' hjj
  have : (0, j) ∈ col r j' := hjj ▸ mem_col.2 ⟨hr, rfl⟩
  exact (mem_col.1 this).2

theorem mem_rows {R : List (ℕ × ℕ)} : R ∈ rows r h ↔ ∃ i < r, row h i = R := by
  simp [rows]

theorem mem_cols {Q : List (ℕ × ℕ)} : Q ∈ cols r h ↔ ∃ j < h, col r j = Q := by
  simp [cols]

theorem card_rows (hh : 1 ≤ h) : (rows r h).card = r := by
  rw [rows, Finset.card_image_of_injective _ (row_injective hh), Finset.card_range]

theorem card_cols (hr : 1 ≤ r) : (cols r h).card = h := by
  rw [cols, Finset.card_image_of_injective _ (col_injective hr), Finset.card_range]

theorem isLinkage_rows (hh : 1 ≤ h) : IsLinkage (gridD r h) (rows r h) := by
  refine ⟨fun R hR => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_rows.1 hR
    exact isPath_linkGraph_of_mem (Finset.mem_union_left _ hR) (row_ne_nil hh i) (row_nodup h i)
  · intro R hR R' hR' hne
    obtain ⟨i, -, rfl⟩ := mem_rows.1 (Finset.mem_coe.1 hR)
    obtain ⟨i', -, rfl⟩ := mem_rows.1 (Finset.mem_coe.1 hR')
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [List.mem_toFinset, mem_row] at hv hv'
    exact hne (by rw [← hv.1, hv'.1])

theorem isLinkage_cols (hr : 1 ≤ r) : IsLinkage (gridD r h) (cols r h) := by
  refine ⟨fun Q hQ => ?_, ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_cols.1 hQ
    exact isPath_linkGraph_of_mem (Finset.mem_union_right _ hQ) (col_ne_nil hr j) (col_nodup r j)
  · intro Q hQ Q' hQ' hne
    obtain ⟨j, -, rfl⟩ := mem_cols.1 (Finset.mem_coe.1 hQ)
    obtain ⟨j', -, rfl⟩ := mem_cols.1 (Finset.mem_coe.1 hQ')
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [List.mem_toFinset, mem_col] at hv hv'
    exact hne (by rw [← hv.2, hv'.2])

/-- (G1): the time is constant, hence non-decreasing, along every row. -/
theorem nondec_rows : ∀ R ∈ rows r h, NondecAlong tm R := by
  intro R hR x y hxy
  obtain ⟨i, -, rfl⟩ := mem_rows.1 hR
  have hx := (mem_row.1 (Precedes.mem_left hxy)).1
  have hy := (mem_row.1 (Precedes.mem_right hxy)).1
  simp [tm, hx, hy]

/-- On a column, the earlier vertex has the smaller row index. -/
theorem precedes_col {j : ℕ} {x y : ℕ × ℕ} (hxy : Precedes (col r j) x y) : x.1 < y.1 := by
  obtain ⟨-, a, b, hab, ha, hb⟩ := hxy
  simp only [col, List.getElem?_map] at ha hb
  obtain ⟨a', ha1, rfl⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨b', hb1, rfl⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨_, ha2⟩ := List.getElem?_eq_some_iff.1 ha1
  obtain ⟨_, hb2⟩ := List.getElem?_eq_some_iff.1 hb1
  rw [List.getElem_range] at ha2
  rw [List.getElem_range] at hb2
  subst ha2; subst hb2
  exact hab

/-- (G3), first alternative: the time is increasing along every column. -/
theorem nondec_cols : ∀ Q ∈ cols r h, NondecAlong tm Q := by
  intro Q hQ x y hxy
  obtain ⟨j, -, rfl⟩ := mem_cols.1 hQ
  have := precedes_col hxy
  simp only [tm]; omega

/-- A row and a column meet exactly at the vertex `(i, j)`. -/
theorem mem_row_col {i j : ℕ} (hi : i < r) (hj : j < h) {v : ℕ × ℕ} :
    (v ∈ row h i ∧ v ∈ col r j) ↔ v = (i, j) := by
  rw [mem_row, mem_col]
  obtain ⟨a, b⟩ := v
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl, -⟩, -, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, hj⟩, hi, rfl⟩

open Classical in
/-- The pairs with a hit of time in `J` are the pairs of the rows `i ∈ J` with all columns. -/
theorem hitPairs_eq (J : Set ℤ) :
    hitPairs (rows r h) (cols r h) tm J =
      ((Finset.range r).filter (fun i : ℕ => (i : ℤ) ∈ J)).image (row h) ×ˢ cols r h := by
  classical
  ext ⟨R, Q⟩
  simp only [hitPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hR, hQ⟩, v, hvR, hvQ, hvJ⟩
    obtain ⟨i, hi, rfl⟩ := mem_rows.1 hR
    obtain ⟨j, hj, rfl⟩ := mem_cols.1 hQ
    have hv := (mem_row_col hi hj).1 ⟨hvR, hvQ⟩
    subst hv
    exact ⟨⟨i, ⟨hi, hvJ⟩, rfl⟩, hQ⟩
  · rintro ⟨⟨i, ⟨hi, hiJ⟩, rfl⟩, hQ⟩
    obtain ⟨j, hj, rfl⟩ := mem_cols.1 hQ
    exact ⟨⟨mem_rows.2 ⟨i, hi, rfl⟩, hQ⟩, (i, j), ((mem_row_col hi hj).2 rfl).1,
      ((mem_row_col hi hj).2 rfl).2, hiJ⟩

/-- The number of rows with time in `J`. -/
noncomputable def cnt (r : ℕ) (J : Set ℤ) : ℕ :=
  open Classical in ((Finset.range r).filter (fun i : ℕ => (i : ℤ) ∈ J)).card

theorem card_hitPairs (hr : 1 ≤ r) (hh : 1 ≤ h) (J : Set ℤ) :
    (hitPairs (rows r h) (cols r h) tm J).card = cnt r J * h := by
  classical
  rw [hitPairs_eq, Finset.card_product, Finset.card_image_of_injective _ (row_injective hh),
    card_cols hr, cnt]

/-- All pairs meet. -/
theorem meetPairs_eq :
    meetPairs (rows r h) (cols r h) = rows r h ×ˢ cols r h := by
  ext ⟨R, Q⟩
  simp only [meetPairs, Finset.mem_filter, Finset.mem_product, and_iff_left_iff_imp]
  rintro ⟨hR, hQ⟩
  obtain ⟨i, hi, rfl⟩ := mem_rows.1 hR
  obtain ⟨j, hj, rfl⟩ := mem_cols.1 hQ
  exact ⟨(i, j), ((mem_row_col hi hj).2 rfl).1, ((mem_row_col hi hj).2 rfl).2⟩

theorem card_meetPairs (hr : 1 ≤ r) (hh : 1 ≤ h) :
    (meetPairs (rows r h) (cols r h)).card = r * h := by
  rw [meetPairs_eq, Finset.card_product, card_rows hh, card_cols hr]

/-- `e(J) = cnt(J)/r`. -/
theorem e_eq (hr : 1 ≤ r) (hh : 1 ≤ h) (J : Set ℤ) :
    thm_density.e (rows r h) (cols r h) tm J = (cnt r J : ℝ) / r := by
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  rw [thm_density.e, card_hitPairs hr hh, card_rows hh, card_cols hr]
  push_cast
  rw [mul_div_mul_right _ _ hh']

theorem cnt_singleton_le (i : ℤ) : cnt r {i} ≤ 1 := by
  classical
  unfold cnt
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Set.mem_singleton_iff] at ha hb
  omega

/-- The rows with time in `((k-1)N, kN]`, for `kN ≤ r`, are the `N` rows `(k-1)N, …, kN-1`. -/
theorem cnt_slot {N k : ℕ} (hk : 1 ≤ k) (hkr : k * N ≤ r) :
    cnt r (Set.Ioc (((k - 1 : ℕ) : ℤ) * N - 1) ((k : ℤ) * N - 1)) = N := by
  have h1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have h4 : (((k - 1) * N : ℕ) : ℤ) = ((k : ℤ) - 1) * N := by
    push_cast [Nat.cast_sub hk]; ring
  calc cnt r (Set.Ioc (((k - 1 : ℕ) : ℤ) * N - 1) ((k : ℤ) * N - 1))
      = (Finset.Ico ((k - 1) * N) (k * N)).card := by
        unfold cnt
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Set.mem_Ioc, Finset.mem_Ico]
        rw [h1]
        constructor
        · rintro ⟨-, h2, h3⟩
          have h5 : (((k - 1) * N : ℕ) : ℤ) ≤ i := by omega
          have h6 : (i : ℤ) < ((k * N : ℕ) : ℤ) := by push_cast; omega
          exact ⟨by exact_mod_cast h5, by exact_mod_cast h6⟩
        · rintro ⟨h2, h3⟩
          have h5 : (((k - 1) * N : ℕ) : ℤ) ≤ i := by exact_mod_cast h2
          have h6 : (i : ℤ) < ((k * N : ℕ) : ℤ) := by exact_mod_cast h3
          push_cast at h6
          refine ⟨by omega, by omega, by omega⟩
    _ = N := by
        rw [Nat.card_Ico]
        rcases k with _ | k
        · omega
        · simp [Nat.succ_mul]

/-- Fewer than `N` rows have time in `((k-1)N, τ']` if `τ' < kN - 1`. -/
theorem cnt_slot_lt {N k : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) {τ' : ℤ} (hτ : τ' < (k : ℤ) * N - 1) :
    cnt r (Set.Ioc (((k - 1 : ℕ) : ℤ) * N - 1) τ') < N := by
  have h1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have h4 : (((k - 1) * N : ℕ) : ℤ) = ((k : ℤ) - 1) * N := by
    push_cast [Nat.cast_sub hk]; ring
  have hN' : (((N - 1 : ℕ)) : ℤ) = (N : ℤ) - 1 := by omega
  calc cnt r (Set.Ioc (((k - 1 : ℕ) : ℤ) * N - 1) τ')
      ≤ (Finset.Ico ((k - 1) * N) ((k - 1) * N + (N - 1))).card := by
        unfold cnt
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_range, Set.mem_Ioc] at hi
        simp only [Finset.mem_Ico]
        rw [h1] at hi
        have h5 : (((k - 1) * N : ℕ) : ℤ) ≤ i := by omega
        have h6 : (i : ℤ) < (((k - 1) * N + (N - 1) : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hN]
          rw [h1]
          nlinarith [hi.2.2]
        exact ⟨by exact_mod_cast h5, by exact_mod_cast h6⟩
    _ = N - 1 := by rw [Nat.card_Ico]; omega
    _ < N := by omega

/-! ### The instance at `(w₀, L, δ, ξ) = (1, 3, 1, 0)` -/

/-- `r = n_* = 2^108·3^14` rows. -/
def r0 : ℕ := 2 ^ 108 * 3 ^ 14
/-- `h = h_M = 2^142·3^18` columns. -/
def h0 : ℕ := 2 ^ 142 * 3 ^ 18
/-- `N = νr = 2^77·3^10` rows per slot. -/
def N0 : ℕ := 2 ^ 77 * 3 ^ 10
/-- `K = 2^20·3^3` slots. -/
def K0 : ℕ := 2 ^ 20 * 3 ^ 3

/- The sizes are irreducible, so that no definitional unfolding ever expands a list or a set of
this size. -/
attribute [irreducible] r0 h0 N0 K0

theorem r0_pos : 1 ≤ r0 := Nat.one_le_iff_ne_zero.2 (by unfold r0; positivity)
theorem h0_pos : 1 ≤ h0 := Nat.one_le_iff_ne_zero.2 (by unfold h0; positivity)
theorem N0_pos : 1 ≤ N0 := Nat.one_le_iff_ne_zero.2 (by unfold N0; positivity)
theorem K0N0_le : K0 * N0 ≤ r0 := by unfold K0 N0 r0; norm_num
theorem nu_r0 : densNu 1 3 1 * r0 = N0 := by
  rw [densNu_v]; unfold r0 N0; push_cast; norm_num

/-- The slot boundaries `τ_k = kN - 1`. -/
def τg (N : ℕ) (k : ℕ) : ℤ := (k : ℤ) * N - 1

/-- The slot boundaries of the instance. -/
abbrev τ0 : ℕ → ℤ := τg N0

/-- The data of the proof of `thm:density` on the `r × h` grid, with `K` slots of `N` rows. -/
def Sg (r h N K : ℕ) : thm_density.Setup (ℕ × ℕ) where
  w0 := 1
  L := 3
  δ := 1
  ξ := 0
  D := gridD r h
  T := rows r h
  C := cols r h
  t := tm
  Kn := K
  τ := τg N
  X := fun _ => ∅

/-- The data of the proof of `thm:density` on the grid instance. -/
abbrev S0 : thm_density.Setup (ℕ × ℕ) := Sg r0 h0 N0 K0

theorem card_T0 : ((rows r0 h0).card : ℝ) = r0 := by rw [card_rows h0_pos]
theorem card_C0 : ((cols r0 h0).card : ℝ) = h0 := by rw [card_cols r0_pos]

theorem e0_eq (J : Set ℤ) : thm_density.e (rows r0 h0) (cols r0 h0) tm J = (cnt r0 J : ℝ) / r0 :=
  e_eq r0_pos h0_pos J

/-- `ν ≤ e(J)` iff at least `N` rows have time in `J`. -/
theorem nu_le_e_iff (J : Set ℤ) :
    densNu 1 3 1 ≤ thm_density.e (rows r0 h0) (cols r0 h0) tm J ↔ N0 ≤ cnt r0 J := by
  have hr : (0 : ℝ) < r0 := by exact_mod_cast r0_pos
  rw [e0_eq, le_div_iff₀ hr, nu_r0]
  exact_mod_cast Iff.rfl

theorem densityHyp0 : DensityHyp 1 3 1 0 (gridD r0 h0) (rows r0 h0) (cols r0 h0) tm where
  hw0 := le_rfl
  hL := le_rfl
  hδ := isDensDelta_one
  hξ := le_rfl
  hT := isLinkage_rows h0_pos
  hC := isLinkage_cols r0_pos
  G1 := nondec_rows
  G2 := by
    intro i
    rw [card_hitPairs r0_pos h0_pos, card_T0, card_C0, nu_r0]
    have h1 : cnt r0 {i} * h0 ≤ N0 * h0 :=
      Nat.mul_le_mul_right _ (le_trans (cnt_singleton_le i) N0_pos)
    rw [← Nat.cast_mul]
    exact Nat.cast_le.2 h1
  G3 := Or.inl nondec_cols
  G4 := by
    rw [card_T0, card_C0, densNStar_v, densNu_v]
    unfold r0 h0
    push_cast
    norm_num
  G5 := by
    rw [card_T0, card_C0, card_meetPairs r0_pos h0_pos]
    push_cast; norm_num

theorem isSlotSeq0 : thm_density.IsSlotSeq (rows r0 h0) (cols r0 h0) tm (densNu 1 3 1) K0 τ0 := by
  refine ⟨fun v _ => ?_, fun i hi hiK => ⟨?_, fun τ' hτ' => ?_⟩⟩
  · simp only [τ0, τg, tm]; omega
  · rw [nu_le_e_iff]
    unfold τ0 τg
    rw [cnt_slot hi (le_trans (Nat.mul_le_mul_right _ hiK) K0N0_le)]
  · rw [nu_le_e_iff] at hτ'
    by_contra hlt
    push Not at hlt
    unfold τ0 τg at hτ' hlt
    exact absurd hτ' (not_le.2 (cnt_slot_lt hi N0_pos hlt))

theorem valid0 : S0.Valid where
  hyp := densityHyp0
  hK := by show ((K0 : ℕ) : ℝ) = densK 1 3 1; rw [densK_v]; unfold K0; push_cast; norm_num
  slots := isSlotSeq0
  hX := Or.inl nondec_cols

/-- An order of examination of the crossers exists for every orientation and every web
(`IsEnum`): list the crossers of each window. -/
theorem exists_isEnum {V : Type} [DecidableEq V] (S : thm_density.Setup V) (fwd pc : Bool) :
    ∃ ord : ℕ → List (List V), S.IsEnum fwd pc ord :=
  ⟨fun i => ((S.webOf fwd pc).Q (S.order fwd i)).toList,
    fun _ _ => ⟨Finset.nodup_toList _, Finset.toList_toFinset _⟩⟩

theorem first0 : S0.first := nondec_cols

end DensityGrid

open DensityGrid

/-! ### `thm:density` and the steps of its proof that assume its hypotheses -/

/-- Hypotheses of `thm_density`: the grid with `r = n_*`, `h = h_M`, `ξ = 0`, time = row index. -/
theorem thm_density_hyps :
    ∃ (w0 L : ℕ) (δ ξ : ℝ) (D : Digraph (ℕ × ℕ)) (T C : Finset (List (ℕ × ℕ))) (t : ℕ × ℕ → ℤ),
      1 ≤ w0 ∧ 3 ≤ L ∧ IsDensDelta δ ∧ 0 ≤ ξ ∧ IsLinkage D T ∧ IsLinkage D C ∧
      (∀ R ∈ T, NondecAlong t R) ∧
      (∀ i : ℤ, ((hitPairs T C t {i}).card : ℝ) ≤ densNu w0 L δ * T.card * C.card) ∧
      ((∀ Q ∈ C, NondecAlong t Q) ∨
        ∀ i : ℤ, ∃ X : Finset (ℕ × ℕ), (X.card : ℝ) ≤ ξ ∧
          ∀ Q ∈ C, Disjoint Q.toFinset X → SublevelIsSuffix t i Q) ∧
      (densNStar w0 L δ ≤ T.card ∧
        8 * ((w0 : ℝ) * T.card + ξ * (densK w0 L δ + 1)) / densNu w0 L δ ≤ C.card) ∧
      δ * T.card * C.card ≤ ((meetPairs T C).card : ℝ) :=
  ⟨1, 3, 1, 0, gridD r0 h0, rows r0 h0, cols r0 h0, tm, le_rfl, le_rfl, isDensDelta_one, le_rfl,
    densityHyp0.hT, densityHyp0.hC, densityHyp0.G1, densityHyp0.G2, densityHyp0.G3, densityHyp0.G4,
    densityHyp0.G5⟩

/-- Hypotheses of `thm_density.d_bound`. -/
theorem thm_density_d_bound_hyps :
    ∃ (w0 L : ℕ) (δ ξ : ℝ) (D : Digraph (ℕ × ℕ)) (T C : Finset (List (ℕ × ℕ))) (t : ℕ × ℕ → ℤ),
      DensityHyp w0 L δ ξ D T C t :=
  ⟨1, 3, 1, 0, gridD r0 h0, rows r0 h0, cols r0 h0, tm, densityHyp0⟩

/-- Hypotheses of `thm_density.slot_bounds` (the first slot). -/
theorem thm_density_slot_bounds_hyps :
    ∃ (w0 L : ℕ) (δ ξ : ℝ) (D : Digraph (ℕ × ℕ)) (T C : Finset (List (ℕ × ℕ))) (t : ℕ × ℕ → ℤ)
      (τprev τ : ℤ), DensityHyp w0 L δ ξ D T C t ∧
      thm_density.IsLeastEnd T C t (densNu w0 L δ) τprev τ :=
  ⟨1, 3, 1, 0, gridD r0 h0, rows r0 h0, cols r0 h0, tm, τ0 0, τ0 1, densityHyp0,
    isSlotSeq0.2 1 le_rfl (Nat.one_le_iff_ne_zero.2 (by unfold K0; positivity))⟩

/-- Hypotheses of `thm_density.slots_remaining` (before the choice of the last slot `τ_K`). -/
theorem thm_density_slots_remaining_hyps :
    ∃ (w0 L : ℕ) (δ ξ : ℝ) (D : Digraph (ℕ × ℕ)) (T C : Finset (List (ℕ × ℕ))) (t : ℕ × ℕ → ℤ)
      (Kn : ℕ) (τ : ℕ → ℤ) (i : ℕ), DensityHyp w0 L δ ξ D T C t ∧ (Kn : ℝ) = densK w0 L δ ∧
      1 ≤ i ∧ i ≤ Kn ∧ (∀ v ∈ linkVerts (T ∪ C), τ 0 < t v) ∧
      (∀ j : ℕ, 1 ≤ j → j < i → thm_density.IsLeastEnd T C t (densNu w0 L δ) (τ (j - 1)) (τ j)) :=
  ⟨1, 3, 1, 0, gridD r0 h0, rows r0 h0, cols r0 h0, tm, K0, τ0, K0, densityHyp0, valid0.hK,
    Nat.one_le_iff_ne_zero.2 (by unfold K0; positivity), le_rfl, isSlotSeq0.1,
    fun j hj hjK => isSlotSeq0.2 j hj hjK.le⟩

/-- Hypotheses of `thm_density.slots_exist`. -/
theorem thm_density_slots_exist_hyps :
    ∃ (w0 L : ℕ) (δ ξ : ℝ) (D : Digraph (ℕ × ℕ)) (T C : Finset (List (ℕ × ℕ))) (t : ℕ × ℕ → ℤ)
      (Kn : ℕ), DensityHyp w0 L δ ξ D T C t ∧ (Kn : ℝ) = densK w0 L δ :=
  ⟨1, 3, 1, 0, gridD r0 h0, rows r0 h0, cols r0 h0, tm, K0, densityHyp0, valid0.hK⟩

/-! ### Steps of the proof of `thm:density` that assume `S.Valid` only -/

/-- `S.Valid` is satisfiable: hypotheses of `thm_density.slot_sum`, `thm_density.retained`,
`thm_density.orientation_bounds`, `thm_density.O2`, `thm_density.weight_sum`, `thm_density.breaks`,
`thm_density.pieces_web`, `thm_density.range_count`, `thm_density.y_ge_h1`. -/
theorem setup_valid_hyps : ∃ S : thm_density.Setup (ℕ × ℕ), S.Valid := ⟨S0, valid0⟩

/-- Hypotheses of `thm_density.slot_sum`. -/
theorem thm_density_slot_sum_hyps : ∃ S : thm_density.Setup (ℕ × ℕ), S.Valid := setup_valid_hyps
/-- Hypotheses of `thm_density.retained`. -/
theorem thm_density_retained_hyps : ∃ S : thm_density.Setup (ℕ × ℕ), S.Valid := setup_valid_hyps
/-- Hypotheses of `thm_density.orientation_bounds`. -/
theorem thm_density_orientation_bounds_hyps : ∃ S : thm_density.Setup (ℕ × ℕ), S.Valid :=
  setup_valid_hyps
/-- Hypotheses of `thm_density.O2`. -/
theorem thm_density_O2_hyps : ∃ S : thm_density.Setup (ℕ × ℕ), S.Valid := setup_valid_hyps
/-- Hypotheses of `thm_density.weight_sum`. -/
theorem thm_density_weight_sum_hyps : ∃ S : thm_density.Setup (ℕ × ℕ), S.Valid := setup_valid_hyps
/-- Hypotheses of `thm_density.breaks`. -/
theorem thm_density_breaks_hyps : ∃ S : thm_density.Setup (ℕ × ℕ), S.Valid := setup_valid_hyps
/-- Hypotheses of `thm_density.pieces_web`. -/
theorem thm_density_pieces_web_hyps : ∃ S : thm_density.Setup (ℕ × ℕ), S.Valid := setup_valid_hyps
/-- Hypotheses of `thm_density.range_count`. -/
theorem thm_density_range_count_hyps : ∃ S : thm_density.Setup (ℕ × ℕ), S.Valid := setup_valid_hyps
/-- Hypotheses of `thm_density.y_ge_h1`. -/
theorem thm_density_y_ge_h1_hyps : ∃ S : thm_density.Setup (ℕ × ℕ), S.Valid := setup_valid_hyps

/-- Hypotheses of `thm_density.sublevel` (with `j = K`). -/
theorem thm_density_sublevel_hyps : ∃ (S : thm_density.Setup (ℕ × ℕ)) (j : ℕ), S.Valid ∧ j ≤ S.Kn :=
  ⟨S0, K0, valid0, le_rfl⟩

/-- Hypotheses of `thm_density.O1` (`i = 0`, `j = K`, the row `0`). -/
theorem thm_density_O1_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (i j : ℕ) (x : List (ℕ × ℕ)),
      S.Valid ∧ i < j ∧ j ≤ S.Kn ∧ x ∈ S.T ∪ S.Vr :=
  ⟨S0, 0, K0, row h0 0, valid0, Nat.pos_of_ne_zero (by unfold K0; positivity), le_rfl,
    Finset.mem_union_left _ (mem_rows.2 ⟨0, r0_pos, rfl⟩)⟩

/-- Hypotheses of `eq_dens_cover` (`𝓨 = ∅`, `y = 1`, the first slot, any orientation and web). -/
theorem eq_dens_cover_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd pc : Bool) (Ycal : Finset (List (ℕ × ℕ))) (y : ℝ)
      (ord : ℕ → List (List (ℕ × ℕ))) (i : ℕ),
      S.Valid ∧ Ycal ⊆ (S.webOf fwd pc).A ∧ (Ycal.card : ℝ) ≤ y ∧ 0 < y ∧ S.IsEnum fwd pc ord ∧
      i ∈ Finset.Icc 1 S.Kn := by
  obtain ⟨ord, hord⟩ := exists_isEnum S0 true false
  exact ⟨S0, true, false, ∅, 1, ord, 1, valid0, Finset.empty_subset _, by simp, one_pos, hord,
    Finset.mem_Icc.2 ⟨le_rfl, Nat.one_le_iff_ne_zero.2 (by show K0 ≠ 0; unfold K0; positivity)⟩⟩

/-- Hypotheses of `thm_density.forward_count`, `thm_density.alpha`, `thm_density.score_sum` and
`thm_density.sigma_ge` (an order of examination of the forward covering). -/
theorem setup_valid_enum_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (ord : ℕ → List (List (ℕ × ℕ))),
      S.Valid ∧ S.IsEnum true false ord := by
  obtain ⟨ord, hord⟩ := exists_isEnum S0 true false
  exact ⟨S0, ord, valid0, hord⟩

/-- Hypotheses of `thm_density.forward_count`. -/
theorem thm_density_forward_count_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (ord : ℕ → List (List (ℕ × ℕ))),
      S.Valid ∧ S.IsEnum true false ord := setup_valid_enum_hyps
/-- Hypotheses of `thm_density.alpha`. -/
theorem thm_density_alpha_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (ord : ℕ → List (List (ℕ × ℕ))),
      S.Valid ∧ S.IsEnum true false ord := setup_valid_enum_hyps
/-- Hypotheses of `thm_density.score_sum`. -/
theorem thm_density_score_sum_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (ord : ℕ → List (List (ℕ × ℕ))),
      S.Valid ∧ S.IsEnum true false ord := setup_valid_enum_hyps
/-- Hypotheses of `thm_density.sigma_ge`. -/
theorem thm_density_sigma_ge_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (ord : ℕ → List (List (ℕ × ℕ))),
      S.Valid ∧ S.IsEnum true false ord := setup_valid_enum_hyps

/-- Hypotheses of `thm_density.replace` (the forward covering). -/
theorem thm_density_replace_hyps :
    ∃ (S : thm_density.Setup (ℕ × ℕ)) (fwd : Bool) (Ycal : Finset (List (ℕ × ℕ))) (y : ℝ)
      (ord : ℕ → List (List (ℕ × ℕ))), S.Valid ∧ S.IsCovering fwd Ycal y ord := by
  obtain ⟨ord, hord⟩ := exists_isEnum S0 true false
  exact ⟨S0, true, S0.T, S0.r, ord, valid0, Or.inl ⟨rfl, rfl, rfl, hord⟩⟩

end Paper.Checks
