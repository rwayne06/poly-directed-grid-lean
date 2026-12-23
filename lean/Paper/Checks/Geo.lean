import Paper.Checks.GeoInst

/-!
# Non-vacuity witnesses for the statements of Section 9 (`sec:geo`)

For each statement `X` of `Paper.Statements.Geo` of the form `∀ args, H₁ → ⋯ → Hₙ → C`, the
theorem `Paper.Checks.X_hyps` (dots replaced by underscores) proves `∃ args, H₁ ∧ ⋯ ∧ Hₙ` with an
explicit instance, so that `X` does not hold vacuously. Binders with a membership or an implication
hypothesis inside the conclusion (`∀ e ∈ …`, `∀ R, IsPath … R → …`) are witnessed as well, so that
these parts of the conclusions are not vacuous either. The statement `def_geo.paths_finite` has no
hypothesis besides its type and instance binders.

The instances (`Paper.Checks.GeoAux`, file `GeoInst.lean`), all with the vertex length `ω = 1`:

* the plain grid `box h n` with its `n` rows and `h` columns (`pgRows`, `pgCols`); for the source
  set `S` = left column and the sink set `T` = bottom row, the rows are `φ`-tight and the columns
  `ψ`-tight, and every row meets every column; the rows are also shortest paths from the left to
  the right column;
* the skew grid `box (n+h) (n+h)` (`sgRows`, `sgCols`, `sgS`, `sgT`), in which every row meets
  every column at a vertex with `Φ = φ + ψ = n + h`;
* the digraph `box 1 1` with a single vertex (for the linear program of `lem:geosystem`).

The thresholds of `thm:gdl` force huge instances: at `(w₀, L, θ) = (1, 3, 1)` (where `a = 6144`),
`n_A = 2^117 · 3^22 · 6144^14` and `h_A = 2^151 · 3^28 · 6144^18` (`GeoAux.NA`, `GeoAux.HA`). The
grids are built for symbolic `n`, `h`, and only then instantiated at these values; nothing is
evaluated.
-/

set_option linter.unusedSectionVars false

namespace Paper.Checks

open Paper.Defs Paper.Lib Paper.Checks.GeoAux

/-! ### The parameters of `sec:gdl` -/

theorem sec_gdl_params_hyps : ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 :=
  ⟨1, 3, 1, le_rfl, le_rfl, isDensDelta_one, le_rfl⟩

theorem sec_gdl_nA_hA_pos_hyps : ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 :=
  sec_gdl_params_hyps

theorem eq_gdl_ineq_hyps : ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 :=
  sec_gdl_params_hyps

theorem sec_gdl_verify_pos_hyps : ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 :=
  sec_gdl_params_hyps

theorem sec_gdl_verify_hA_ge_nA_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 :=
  sec_gdl_params_hyps

theorem sec_gdl_verify_L2a2_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 :=
  sec_gdl_params_hyps

theorem sec_gdl_verify_a_nu_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 :=
  sec_gdl_params_hyps

theorem sec_gdl_verify_nstar_nu_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 :=
  sec_gdl_params_hyps

theorem sec_gdl_verify_hM_nu_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 :=
  sec_gdl_params_hyps

theorem sec_gdl_verify_nstar_theta_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 :=
  sec_gdl_params_hyps

theorem sec_gdl_verify_8w0_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 :=
  sec_gdl_params_hyps

/-- Evaluation: at `(w₀, L, θ) = (1, 3, 1)`, `a = 6144`, `ν_θ = 1/(2^9 · 9 · 6144^2)`,
`n_A = 2^117 · 3^22 · 6144^14` and `h_A = 2^151 · 3^28 · 6144^18`. -/
theorem sec_gdl_eval_131 :
    densA 1 3 1 = 6144 ∧ densNu 1 3 1 = 1 / (2 ^ 9 * 9 * 6144 ^ 2) ∧
      gdlNA 1 3 1 = ((2 ^ 117 * 3 ^ 22 * 6144 ^ 14 : ℕ) : ℝ) ∧
      gdlHA 1 3 1 = ((2 ^ 151 * 3 ^ 28 * 6144 ^ 18 : ℕ) : ℝ) :=
  ⟨densA_131, densNu_131, gdlNA_131, gdlHA_131⟩

/-- `thm_gdl.case2_ineq`: `h = h_A`, `r_c = n_A`, `h_c = h_A`, `e = n_A h_A` at `(1, 3, 1)`. -/
theorem thm_gdl_case2_ineq_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 ∧
      ∃ (h rc hc e : ℕ), gdlHA w₀ L θ ≤ h ∧ (rc : ℝ) ≤ gdlNA w₀ L θ ∧ hc ≤ h ∧
        densNu w₀ L θ * gdlNA w₀ L θ * h < e ∧ e ≤ rc * hc := by
  refine ⟨1, 3, 1, le_rfl, le_rfl, isDensDelta_one, le_rfl, HA, NA, HA, NA * HA, ?_, ?_, le_rfl,
    ?_, le_rfl⟩
  · rw [gdlHA_131]
  · rw [gdlNA_131]
  · rw [gdlNA_131]
    have h1 := densNu_131_lt_one
    have h2 : (0 : ℝ) < (NA : ℝ) * HA := by exact_mod_cast Nat.mul_pos NA_pos HA_pos
    push_cast
    nlinarith


/-! ### `sec:geo-tight`: the plain `2 × 2` grid

`G = box 2 2`, `ω = 1`, `S` the left column `{(0,0), (0,1)}`, `T` the right column
`{(1,0), (1,1)}`; the two rows `[(0,0), (1,0)]` and `[(0,1), (1,1)]` are shortest `S`-`T`-paths. -/

namespace GeoAux

theorem pg22_row0_mem : hseg 0 0 2 ∈ pgRows 2 2 :=
  Finset.mem_image.2 ⟨0, by simp, rfl⟩

theorem pg22_row0_shortest : IsShortestST (box 2 2) ω1 (pgLeft 2) (pgRight 2 2) (hseg 0 0 2) :=
  pg_row_shortest (by norm_num) _ pg22_row0_mem

theorem pg22_S : pgLeft 2 ⊆ (box 2 2).verts := pgLeft_sub (by norm_num)

theorem pg22_T : pgRight 2 2 ⊆ (box 2 2).verts := pgRight_sub (by norm_num)

theorem pg22_row0_starts : StartsAt (hseg 0 0 2) (0, 0) := startsAt_hseg (by norm_num)

theorem pg22_row0_ends : EndsAt (hseg 0 0 2) (1, 0) := endsAt_hseg (by norm_num)

theorem pg22_00_mem_S : ((0, 0) : ℕ × ℕ) ∈ pgLeft 2 := by decide

theorem pg22_10_mem_T : ((1, 0) : ℕ × ℕ) ∈ pgRight 2 2 := by decide

theorem pg22_arc : (((0, 0), (1, 0)) : (ℕ × ℕ) × (ℕ × ℕ)) ∈ listArcs (hseg 0 0 2) := by decide

theorem pg22_arc_linkGraph :
    (((0, 0), (1, 0)) : (ℕ × ℕ) × (ℕ × ℕ)) ∈ (linkGraph (pgRows 2 2)).arcs :=
  (listGraph_isSubgraph_linkGraph pg22_row0_mem).2 (mem_listGraph_arcs.2 ⟨pg22_arc, by decide⟩)

theorem pg22_row0_path_linkGraph : IsPath (linkGraph (pgRows 2 2)) (hseg 0 0 2) :=
  isPath_linkGraph pg22_row0_mem pg22_row0_shortest.1

end GeoAux

theorem def_geo_path_sum_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (Q : List (ℕ × ℕ)), IsVertexLength G ω ∧ IsPath G Q :=
  ⟨box 2 2, ω1, hseg 0 0 2, isVertexLength_one _, pg22_row0_shortest.1⟩

theorem def_geo_dist_to_sum_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (T : Finset (ℕ × ℕ)) (Q : List (ℕ × ℕ)) (v : ℕ × ℕ),
      IsVertexLength G ω ∧ T ⊆ G.verts ∧ IsPath G Q ∧ StartsAt Q v ∧ (∃ t ∈ T, EndsAt Q t) :=
  ⟨box 2 2, ω1, pgRight 2 2, hseg 0 0 2, (0, 0), isVertexLength_one _, pg22_T,
    pg22_row0_shortest.1, pg22_row0_starts, (1, 0), pg22_10_mem_T, pg22_row0_ends⟩

/-- `def_geo.paths_finite` has no hypothesis besides its type and instance binders. -/
theorem def_geo_min_exists_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (v : ℕ × ℕ),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧ v ∈ G.verts :=
  ⟨box 2 2, ω1, pgLeft 2, pgRight 2 2, (0, 0), isVertexLength_one _, pg22_S, pg22_T,
    pg22_S pg22_00_mem_S⟩

theorem def_geo_dist_at_source_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S : Finset (ℕ × ℕ)),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ ∃ s, s ∈ S :=
  ⟨box 2 2, ω1, pgLeft 2, isVertexLength_one _, pg22_S, (0, 0), pg22_00_mem_S⟩

theorem sec_geo_tight_walk_path_le_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (W : List (ℕ × ℕ)) (x y : ℕ × ℕ),
      IsVertexLength G ω ∧ IsWalk G W ∧ StartsAt W x ∧ EndsAt W y :=
  ⟨box 2 2, ω1, hseg 0 0 2, (0, 0), (1, 0), isVertexLength_one _, pg22_row0_shortest.1.1,
    pg22_row0_starts, pg22_row0_ends⟩

/-- Also with `x ∈ S` and `y ∈ T`, so that all three bounds of the conclusion apply. -/
theorem sec_geo_tight_walk_bound_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (W : List (ℕ × ℕ)) (x y : ℕ × ℕ),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧ IsWalk G W ∧ StartsAt W x ∧ EndsAt W y ∧
        x ∈ S ∧ y ∈ T :=
  ⟨box 2 2, ω1, pgLeft 2, pgRight 2 2, hseg 0 0 2, (0, 0), (1, 0), isVertexLength_one _, pg22_S,
    pg22_T, pg22_row0_shortest.1.1, pg22_row0_starts, pg22_row0_ends, pg22_00_mem_S, pg22_10_mem_T⟩

theorem eq_geo_triangle_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧ ∃ u v, (u, v) ∈ G.arcs :=
  ⟨box 2 2, ω1, pgLeft 2, pgRight 2 2, isVertexLength_one _, pg22_S, pg22_T, (0, 0), (1, 0),
    IsPath.mem_arcs pg22_row0_shortest.1 pg22_arc⟩

theorem lem_shortest_i_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (𝒬 : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧ (∀ Q ∈ 𝒬, IsShortestST G ω S T Q) ∧
        ∃ e, e ∈ (linkGraph 𝒬).arcs :=
  ⟨box 2 2, ω1, pgLeft 2, pgRight 2 2, pgRows 2 2, isVertexLength_one _, pg22_S, pg22_T,
    pg_row_shortest (by norm_num), _, pg22_arc_linkGraph⟩

theorem lem_shortest_ii_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (𝒬 : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧ (∀ Q ∈ 𝒬, IsShortestST G ω S T Q) ∧
        ∃ R, IsPath (linkGraph 𝒬) R ∧ IsXYPath S T R :=
  ⟨box 2 2, ω1, pgLeft 2, pgRight 2 2, pgRows 2 2, isVertexLength_one _, pg22_S, pg22_T,
    pg_row_shortest (by norm_num), _, pg22_row0_path_linkGraph, pg22_row0_shortest.2.1⟩

theorem lem_shortest_finite_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (Q : List (ℕ × ℕ)) (x : ℕ × ℕ),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧ IsShortestST G ω S T Q ∧ x ∈ Q :=
  ⟨box 2 2, ω1, pgLeft 2, pgRight 2 2, hseg 0 0 2, (1, 0), isVertexLength_one _, pg22_S, pg22_T,
    pg22_row0_shortest, by decide⟩

theorem lem_shortest_chain_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (Q : List (ℕ × ℕ))
      (a b x : ℕ × ℕ),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧ IsShortestST G ω S T Q ∧
        StartsAt Q a ∧ EndsAt Q b ∧ x ∈ Q :=
  ⟨box 2 2, ω1, pgLeft 2, pgRight 2 2, hseg 0 0 2, (0, 0), (1, 0), (1, 0), isVertexLength_one _,
    pg22_S, pg22_T, pg22_row0_shortest, pg22_row0_starts, pg22_row0_ends, by decide⟩

theorem lem_shortest_prefix_suffix_eq_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (Q : List (ℕ × ℕ)) (a b : ℕ × ℕ),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧ IsShortestST G ω S T Q ∧
        StartsAt Q a ∧ EndsAt Q b ∧ ∃ x, x ∈ Q :=
  ⟨box 2 2, ω1, pgLeft 2, pgRight 2 2, hseg 0 0 2, (0, 0), (1, 0), isVertexLength_one _,
    pg22_S, pg22_T, pg22_row0_shortest, pg22_row0_starts, pg22_row0_ends, (1, 0), by decide⟩

theorem lem_shortest_arcs_tight_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (Q : List (ℕ × ℕ)),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧ IsShortestST G ω S T Q ∧
        ∃ e, e ∈ listArcs Q :=
  ⟨box 2 2, ω1, pgLeft 2, pgRight 2 2, hseg 0 0 2, isVertexLength_one _, pg22_S, pg22_T,
    pg22_row0_shortest, _, pg22_arc⟩

theorem lem_shortest_telescope_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (𝒬 : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧ (∀ Q ∈ 𝒬, IsShortestST G ω S T Q) ∧
        ∃ (R : List (ℕ × ℕ)) (t : ℕ × ℕ), IsPath (linkGraph 𝒬) R ∧ IsXYPath S T R ∧ EndsAt R t :=
  ⟨box 2 2, ω1, pgLeft 2, pgRight 2 2, pgRows 2 2, isVertexLength_one _, pg22_S, pg22_T,
    pg_row_shortest (by norm_num), _, (1, 0), pg22_row0_path_linkGraph, pg22_row0_shortest.2.1,
    pg22_row0_ends⟩

theorem lem_shortest_upper_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (𝒬 : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧ (∀ Q ∈ 𝒬, IsShortestST G ω S T Q) ∧
        ∃ t, t ∈ (linkGraph 𝒬).verts :=
  ⟨box 2 2, ω1, pgLeft 2, pgRight 2 2, pgRows 2 2, isVertexLength_one _, pg22_S, pg22_T,
    pg_row_shortest (by norm_num), (1, 0),
    IsPath.mem_verts pg22_row0_path_linkGraph (by decide)⟩

theorem lem_shortest_lower_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧ ∃ t, t ∈ T :=
  ⟨box 2 2, ω1, pgLeft 2, pgRight 2 2, isVertexLength_one _, pg22_S, pg22_T, (1, 0),
    pg22_10_mem_T⟩

theorem sec_geo_tight_subpaths_shortest_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (Q : List (ℕ × ℕ)) (a b : ℕ × ℕ),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧ IsShortestST G ω S T Q ∧
        StartsAt Q a ∧ EndsAt Q b ∧ ∃ x, x ∈ Q :=
  lem_shortest_prefix_suffix_eq_hyps


/-! ### `sec:system`: two commodities on the `2 × 2` grid, and the single vertex

`lem:geosystem` and its first step: `G = box 2 2`, the commodities `Fin 2` with
`(S₀, T₀)` = (left column, right column) and `(S₁, T₁)` = (top row, bottom row), `g = 2`, with the
linkages of the two rows and of the two columns.

The other steps (which carry a solution of the linear program or of its dual): `G = box 1 1`, a
single vertex `o = (0,0)`, one commodity (`Unit`) with `S = T = {o}`, `g = 1`, the weights `f = 1`
(the only path from `S` to `T` is the trivial path `o`), the dual solution `π = 1`, `λ = 0`, and
`ω = 1`. -/

namespace GeoAux

/-- The terminal sets of the two commodities on the `2 × 2` grid. -/
def gsS : Fin 2 → Finset (ℕ × ℕ) := ![pgLeft 2, pgTop 2]
/-- See `gsS`. -/
def gsT : Fin 2 → Finset (ℕ × ℕ) := ![pgRight 2 2, pgBottom 2 2]

theorem gs_setting :
    1 ≤ Fintype.card (Fin 2) ∧ 1 ≤ 2 ∧ (∀ κ, gsS κ ⊆ (box 2 2).verts ∧ gsT κ ⊆ (box 2 2).verts) ∧
      (∀ κ, ∃ 𝓡, IsXYLinkage (box 2 2) (gsS κ) (gsT κ) 𝓡 ∧ 𝓡.card = 2) := by
  refine ⟨by simp, by norm_num, ?_, ?_⟩
  · intro κ
    fin_cases κ
    · exact ⟨pgLeft_sub (by norm_num), pgRight_sub (by norm_num)⟩
    · exact ⟨pgTop_sub (by norm_num), pgBottom_sub (by norm_num)⟩
  · intro κ
    fin_cases κ
    · exact ⟨pgRows 2 2, ⟨pg_rows_linkage (by norm_num),
        fun Q hQ => (pg_row_shortest (by norm_num) Q hQ).2.1⟩, card_pgRows (by norm_num)⟩
    · exact ⟨pgCols 2 2, ⟨pg_cols_linkage (by norm_num),
        fun Q hQ => (pg_col_shortest (by norm_num) Q hQ).2.1⟩, card_pgCols (by norm_num)⟩

/-- The terminal sets of the single commodity on the single vertex. -/
def s1S : Unit → Finset (ℕ × ℕ) := fun _ => {(0, 0)}

/-- The weights `f = 1`. -/
def s1f : Unit → List (ℕ × ℕ) → ℝ := fun _ _ => 1

theorem s1_setting :
    1 ≤ Fintype.card Unit ∧ 1 ≤ 1 ∧ (∀ κ, s1S κ ⊆ (box 1 1).verts ∧ s1S κ ⊆ (box 1 1).verts) ∧
      (∀ κ, ∃ 𝓡, IsXYLinkage (box 1 1) (s1S κ) (s1S κ) 𝓡 ∧ 𝓡.card = 1) := by
  have hsub : ({(0, 0)} : Finset (ℕ × ℕ)) ⊆ (box 1 1).verts := by
    intro v hv; rw [Finset.mem_singleton] at hv; exact box11_verts.2 hv
  refine ⟨by simp, le_rfl, fun _ => ⟨hsub, hsub⟩, fun _ => ⟨{[(0, 0)]}, ⟨?_, ?_⟩, by simp⟩⟩
  · exact isLinkage_singleton (box11_path.2 rfl)
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    exact ⟨⟨(0, 0), by simp [s1S], by simp⟩, ⟨(0, 0), by simp [s1S], by simp [EndsAt]⟩⟩

theorem s1_stPaths (κ : Unit) : stPaths (box 1 1) (s1S κ) (s1S κ) = {[(0, 0)]} :=
  box11_stPaths

theorem s1_feasible :
    geoLPFeasible (box 1 1) s1S s1S ((Fintype.card Unit : ℝ) / (1 : ℕ)) s1f := by
  refine ⟨fun κ R _ => zero_le_one, fun κ => ?_, fun v hv => ?_⟩
  · rw [s1_stPaths]; simp [s1f]
  · unfold geoLoad
    simp only [s1_stPaths]
    simp only [Finset.univ_unique, s1f, Finset.sum_const, nsmul_eq_mul,
      mul_one, Fintype.card_unit, Nat.cast_one, div_one, Finset.card_singleton, one_mul]
    have : ({R ∈ ({[(0, 0)]} : Finset (List (ℕ × ℕ))) | v ∈ R}).card ≤ 1 :=
      Finset.card_le_one.2 (fun a ha b hb => by
        simp only [Finset.mem_filter, Finset.mem_singleton] at ha hb; rw [ha.1, hb.1])
    exact_mod_cast this

theorem s1_cost (f : Unit → List (ℕ × ℕ) → ℝ) :
    geoLPCost (box 1 1) s1S s1S f = f () [(0, 0)] := by
  unfold geoLPCost
  simp [s1_stPaths]

theorem s1_optimal :
    geoLPOptimal (box 1 1) s1S s1S ((Fintype.card Unit : ℝ) / (1 : ℕ)) s1f := by
  refine ⟨s1_feasible, fun f' hf' => ?_⟩
  have h := hf'.2.1 ()
  rw [s1_stPaths, Finset.sum_singleton] at h
  rw [s1_cost, s1_cost, h]
  simp [s1f]

theorem s1_dualFeasible :
    geoDualFeasible (box 1 1) s1S s1S (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) := by
  refine ⟨fun v _ => le_rfl, fun κ R hR => ?_⟩
  rw [s1_stPaths, Finset.mem_singleton] at hR
  subst hR
  simp

theorem s1_slack :
    ∀ κ, ∀ R ∈ stPaths (box 1 1) (s1S κ) (s1S κ), 0 < s1f κ R →
      (fun _ => (1 : ℝ)) κ = ∑ v ∈ R.toFinset, (1 + (fun _ => (0 : ℝ)) v) := by
  intro κ R hR _
  rw [s1_stPaths, Finset.mem_singleton] at hR
  subst hR
  simp

theorem s1_positiveUnion (κ : Unit) :
    geoPositiveUnion (box 1 1) s1S s1S s1f κ = linkGraph {[(0, 0)]} := by
  unfold geoPositiveUnion
  rw [s1_stPaths]
  congr 1
  ext R
  simp [s1f]

theorem s1_positiveUnion_verts (κ : Unit) :
    (geoPositiveUnion (box 1 1) s1S s1S s1f κ).verts = {(0, 0)} := by
  rw [s1_positiveUnion, linkGraph_verts, linkVerts_singleton]
  rfl

/-- A vertex set containing all vertices separates any two sets. -/
theorem isSeparator_of_verts_subset {V : Type} [DecidableEq V] {D : Digraph V} {X Y Z : Finset V}
    (h : D.verts ⊆ Z) : IsSeparator D X Y Z := by
  intro Q hQ _
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil (IsPath.ne_nil hQ)
  have ha := IsPath.mem_verts hQ (List.mem_cons_self (a := a) (l := rest))
  rw [Paper.Lib.Digraph.deleteVerts_verts, Finset.mem_sdiff] at ha
  exact ha.2 (h ha.1)

theorem s1_shortest : ∀ κ, ∀ R ∈ stPaths (box 1 1) (s1S κ) (s1S κ), 0 < s1f κ R →
    IsShortestST (box 1 1) ω1 (s1S κ) (s1S κ) R := by
  intro κ R hR _
  rw [s1_stPaths, Finset.mem_singleton] at hR
  subst hR
  refine isShortestST_of_potential (p := fun _ => (1 : ℝ))
    (box_potential (fun _ _ => by norm_num) (fun _ _ => by norm_num)) (fun _ _ => le_rfl)
    (fun _ _ => by simp) (box11_path.2 rfl)
    ⟨⟨(0, 0), by simp [s1S], by simp⟩, ⟨(0, 0), by simp [s1S], by simp [EndsAt]⟩⟩

end GeoAux

theorem lem_geosystem_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (g : ℕ) (S T : Fin 2 → Finset (ℕ × ℕ)),
      1 ≤ Fintype.card (Fin 2) ∧ 1 ≤ g ∧ (∀ κ, S κ ⊆ G.verts ∧ T κ ⊆ G.verts) ∧
        (∀ κ, ∃ 𝓡, IsXYLinkage G (S κ) (T κ) 𝓡 ∧ 𝓡.card = g) :=
  ⟨box 2 2, 2, gsS, gsT, gs_setting⟩

theorem lem_geosystem_feasible_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (g : ℕ) (S T : Fin 2 → Finset (ℕ × ℕ)),
      1 ≤ Fintype.card (Fin 2) ∧ 1 ≤ g ∧ (∀ κ, S κ ⊆ G.verts ∧ T κ ⊆ G.verts) ∧
        (∀ κ, ∃ 𝓡, IsXYLinkage G (S κ) (T κ) 𝓡 ∧ 𝓡.card = g) :=
  lem_geosystem_hyps

theorem lem_geosystem_optimal_exists_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (g : ℕ) (S T : Unit → Finset (ℕ × ℕ)),
      1 ≤ Fintype.card Unit ∧ 1 ≤ g ∧ (∀ κ, S κ ⊆ G.verts ∧ T κ ⊆ G.verts) ∧
        (∀ κ, ∃ 𝓡, IsXYLinkage G (S κ) (T κ) 𝓡 ∧ 𝓡.card = g) ∧
        (∃ f, geoLPFeasible G S T ((Fintype.card Unit : ℝ) / g) f) :=
  ⟨box 1 1, 1, s1S, s1S, s1_setting.1, s1_setting.2.1, s1_setting.2.2.1, s1_setting.2.2.2,
    s1f, s1_feasible⟩

theorem lem_geosystem_dual_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (g : ℕ) (S T : Unit → Finset (ℕ × ℕ)) (f : Unit → List (ℕ × ℕ) → ℝ),
      1 ≤ Fintype.card Unit ∧ 1 ≤ g ∧ (∀ κ, S κ ⊆ G.verts ∧ T κ ⊆ G.verts) ∧
        (∀ κ, ∃ 𝓡, IsXYLinkage G (S κ) (T κ) 𝓡 ∧ 𝓡.card = g) ∧
        geoLPOptimal G S T ((Fintype.card Unit : ℝ) / g) f :=
  ⟨box 1 1, 1, s1S, s1S, s1f, s1_setting.1, s1_setting.2.1, s1_setting.2.2.1, s1_setting.2.2.2,
    s1_optimal⟩

theorem lem_geosystem_positive_shortest_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (g : ℕ) (S T : Unit → Finset (ℕ × ℕ)) (f : Unit → List (ℕ × ℕ) → ℝ)
      (π : Unit → ℝ) (lam : ℕ × ℕ → ℝ),
      1 ≤ Fintype.card Unit ∧ 1 ≤ g ∧ (∀ κ, S κ ⊆ G.verts ∧ T κ ⊆ G.verts) ∧
        (∀ κ, ∃ 𝓡, IsXYLinkage G (S κ) (T κ) 𝓡 ∧ 𝓡.card = g) ∧
        geoDualFeasible G S T π lam ∧
        (∀ κ, ∀ R ∈ stPaths G (S κ) (T κ), 0 < f κ R → π κ = ∑ v ∈ R.toFinset, (1 + lam v)) :=
  ⟨box 1 1, 1, s1S, s1S, s1f, fun _ => 1, fun _ => 0, s1_setting.1, s1_setting.2.1,
    s1_setting.2.2.1, s1_setting.2.2.2, s1_dualFeasible, s1_slack⟩

/-- Also with a commodity `κ` and a separator `Z ⊆ V(G_κ)` (here `Z = V(G_κ) = {o}`). -/
theorem lem_geosystem_separator_bound_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (g : ℕ) (S T : Unit → Finset (ℕ × ℕ)) (f : Unit → List (ℕ × ℕ) → ℝ),
      1 ≤ Fintype.card Unit ∧ 1 ≤ g ∧ (∀ κ, S κ ⊆ G.verts ∧ T κ ⊆ G.verts) ∧
        (∀ κ, ∃ 𝓡, IsXYLinkage G (S κ) (T κ) 𝓡 ∧ 𝓡.card = g) ∧
        geoLPFeasible G S T ((Fintype.card Unit : ℝ) / g) f ∧
        ∃ (κ : Unit) (Z : Finset (ℕ × ℕ)), Z ⊆ (geoPositiveUnion G S T f κ).verts ∧
          IsSeparator (geoPositiveUnion G S T f κ) (S κ ∩ (geoPositiveUnion G S T f κ).verts)
            (T κ ∩ (geoPositiveUnion G S T f κ).verts) Z :=
  ⟨box 1 1, 1, s1S, s1S, s1f, s1_setting.1, s1_setting.2.1, s1_setting.2.2.1, s1_setting.2.2.2,
    s1_feasible, (), {(0, 0)}, (s1_positiveUnion_verts ()).symm.subset,
    isSeparator_of_verts_subset (s1_positiveUnion_verts ()).subset⟩

theorem lem_geosystem_menger_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (g : ℕ) (S T : Unit → Finset (ℕ × ℕ)) (f : Unit → List (ℕ × ℕ) → ℝ),
      1 ≤ Fintype.card Unit ∧ 1 ≤ g ∧ (∀ κ, S κ ⊆ G.verts ∧ T κ ⊆ G.verts) ∧
        (∀ κ, ∃ 𝓡, IsXYLinkage G (S κ) (T κ) 𝓡 ∧ 𝓡.card = g) ∧
        geoLPFeasible G S T ((Fintype.card Unit : ℝ) / g) f :=
  ⟨box 1 1, 1, s1S, s1S, s1f, s1_setting.1, s1_setting.2.1, s1_setting.2.2.1, s1_setting.2.2.2,
    s1_feasible⟩

/-- Also with a commodity `κ` and an `S_κ`-`T_κ`-linkage `𝓛` of `G_κ` (here `𝓛 = {o}`). -/
theorem lem_geosystem_shortest_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (g : ℕ) (S T : Unit → Finset (ℕ × ℕ)) (f : Unit → List (ℕ × ℕ) → ℝ)
      (ω : ℕ × ℕ → ℝ),
      1 ≤ Fintype.card Unit ∧ 1 ≤ g ∧ (∀ κ, S κ ⊆ G.verts ∧ T κ ⊆ G.verts) ∧
        (∀ κ, ∃ 𝓡, IsXYLinkage G (S κ) (T κ) 𝓡 ∧ 𝓡.card = g) ∧ IsVertexLength G ω ∧
        (∀ κ, ∀ R ∈ stPaths G (S κ) (T κ), 0 < f κ R → IsShortestST G ω (S κ) (T κ) R) ∧
        ∃ (κ : Unit) (𝓛 : Finset (List (ℕ × ℕ))),
          IsXYLinkage (geoPositiveUnion G S T f κ) (S κ) (T κ) 𝓛 := by
  refine ⟨box 1 1, 1, s1S, s1S, s1f, ω1, s1_setting.1, s1_setting.2.1, s1_setting.2.2.1,
    s1_setting.2.2.2, isVertexLength_one _, s1_shortest, (), {[(0, 0)]}, ?_, ?_⟩
  · rw [s1_positiveUnion]
    exact isLinkage_singleton (Paper.Checks.LibCopy.isPath_singleton (by simp [linkVerts]))
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    exact ⟨⟨(0, 0), by simp [s1S], by simp⟩, ⟨(0, 0), by simp [s1S], by simp [EndsAt]⟩⟩


/-! ### The setting of `lem:monotone` and `thm:gdl` on the grids -/

namespace GeoAux

/-- The setting of `lem:monotone` (and `thm:gdl`) on the plain grid: `S` the left column, `T` the
bottom row, the rows `φ`-tight from `S`, the columns `ψ`-tight to `T`. -/
theorem pg_setting {n h : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) :
    IsVertexLength (box h n) ω1 ∧ pgLeft n ⊆ (box h n).verts ∧ pgBottom n h ⊆ (box h n).verts ∧
      IsLinkage (box h n) (pgRows n h) ∧
      (∀ R ∈ pgRows n h, IsPhiTightPath (box h n) ω1 (pgLeft n) R ∧ ∃ s ∈ pgLeft n, StartsAt R s) ∧
      IsLinkage (box h n) (pgCols n h) ∧
      (∀ R ∈ pgCols n h, IsPsiTightPath (box h n) ω1 (pgBottom n h) R ∧
        ∃ t ∈ pgBottom n h, EndsAt R t) :=
  ⟨isVertexLength_one _, pgLeft_sub hh, pgBottom_sub hn, pg_rows_linkage hh, pg_rows_tight hh,
    pg_cols_linkage hn, pg_cols_tight hn⟩

/-- The setting of `lem:monotone` (and `thm:gdl`) on the skew grid. -/
theorem sg_setting {n h : ℕ} (hh : 1 ≤ h) :
    IsVertexLength (box (n + h) (n + h)) ω1 ∧ sgS n ⊆ (box (n + h) (n + h)).verts ∧
      sgT n h ⊆ (box (n + h) (n + h)).verts ∧ IsLinkage (box (n + h) (n + h)) (sgRows n h) ∧
      (∀ R ∈ sgRows n h, IsPhiTightPath (box (n + h) (n + h)) ω1 (sgS n) R ∧
        ∃ s ∈ sgS n, StartsAt R s) ∧
      IsLinkage (box (n + h) (n + h)) (sgCols n h) ∧
      (∀ R ∈ sgCols n h, IsPsiTightPath (box (n + h) (n + h)) ω1 (sgT n h) R ∧
        ∃ t ∈ sgT n h, EndsAt R t) :=
  ⟨isVertexLength_one _, sgS_sub hh, sgT_sub, sg_rows_linkage hh, sg_rows_tight hh,
    sg_cols_linkage, sg_cols_tight⟩

/-! The skew grid with `n = 1`, `h = 5`: one row `R₀ = (1,0) → ⋯ → (5,0)`, five columns, `Φ = 6` on
`R₀`; the path of well-linked sets `wl4 (1,0) (2,0) (3,0) (4,0)` lies on `R₀`, and the column
`C₄ = (5,0) → (5,1)` misses it. -/

/-- `Φ` on the skew grid with `n = 1`, `h = 5`. -/
noncomputable abbrev Φ15 : ℕ × ℕ → WithTop ℝ := distSum (box (1 + 5) (1 + 5)) ω1 (sgS 1) (sgT 1 5)

theorem sg15_rows : sgRows 1 5 = {hseg 0 1 5} := by decide

theorem sg15_row0_mem : hseg 0 1 5 ∈ sgRows 1 5 := by rw [sg15_rows]; exact Finset.mem_singleton_self _

theorem sg15_col4_mem : vseg 5 0 2 ∈ sgCols 1 5 := Finset.mem_image.2 ⟨4, by simp, rfl⟩

theorem sg15_Φ_row0 : ∀ v ∈ hseg 0 1 5, Φ15 v = ((6 : ℝ) : WithTop ℝ) := by
  intro v hv
  obtain ⟨h1, h2, h3⟩ := mem_hseg.1 hv
  obtain ⟨x, y⟩ := v
  simp only at h1 h2 h3
  subst h1
  have := sg_distSum (n := 1) (h := 5) (j := x - 1) (y := 0) (by norm_num) (by omega)
  rw [show 1 + (x - 1) = x by omega] at this
  rw [Φ15, this]
  norm_num

theorem sg15_levelSeg_row0 : levelSeg Φ15 6 (hseg 0 1 5) = hseg 0 1 5 := by
  classical
  unfold levelSeg
  rw [List.filter_eq_self]
  intro v hv
  simp [sg15_Φ_row0 v hv]

theorem sg15_level_rows : gdlLevel (box (1 + 5) (1 + 5)) ω1 (sgS 1) (sgT 1 5) 6 (sgRows 1 5) =
    {hseg 0 1 5} := by
  unfold gdlLevel levelFamily
  rw [sg15_rows, Finset.image_singleton]
  rw [show distSum (box (1 + 5) (1 + 5)) ω1 (sgS 1) (sgT 1 5) = Φ15 from rfl, sg15_levelSeg_row0]
  ext Q
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro rfl; exact ⟨rfl, by decide⟩

theorem sg15_levelPaths_rows :
    gdlLevelPaths (box (1 + 5) (1 + 5)) ω1 (sgS 1) (sgT 1 5) 6 (sgRows 1 5) = {hseg 0 1 5} := by
  unfold gdlLevelPaths
  rw [sg15_rows]
  ext Q
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro rfl
    refine ⟨rfl, ?_⟩
    rw [show distSum (box (1 + 5) (1 + 5)) ω1 (sgS 1) (sgT 1 5) = Φ15 from rfl, sg15_levelSeg_row0]
    decide

theorem sg15_Φ_50 : Φ15 (5, 0) = ((6 : ℝ) : WithTop ℝ) := sg15_Φ_row0 (5, 0) (by decide)

theorem sg15_level_col4 :
    levelSeg Φ15 6 (vseg 5 0 2) ∈ gdlLevel (box (1 + 5) (1 + 5)) ω1 (sgS 1) (sgT 1 5) 6 (sgCols 1 5) ∧
      ∀ v ∈ levelSeg Φ15 6 (vseg 5 0 2), v.1 = 5 := by
  refine ⟨?_, fun v hv => (mem_vseg.1 (mem_levelSeg.1 hv).1).1⟩
  unfold gdlLevel levelFamily
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨⟨vseg 5 0 2, sg15_col4_mem, rfl⟩, ?_⟩
  intro h
  have : ((5, 0) : ℕ × ℕ) ∈ levelSeg Φ15 6 (vseg 5 0 2) :=
    mem_levelSeg.2 ⟨by decide, sg15_Φ_50⟩
  rw [h] at this
  exact List.not_mem_nil this

theorem sg15_levelPaths_col4 :
    vseg 5 0 2 ∈ gdlLevelPaths (box (1 + 5) (1 + 5)) ω1 (sgS 1) (sgT 1 5) 6 (sgCols 1 5) := by
  unfold gdlLevelPaths
  rw [Finset.mem_filter]
  refine ⟨sg15_col4_mem, ?_⟩
  intro h
  have : ((5, 0) : ℕ × ℕ) ∈ levelSeg Φ15 6 (vseg 5 0 2) :=
    mem_levelSeg.2 ⟨by decide, sg15_Φ_50⟩
  rw [show distSum (box (1 + 5) (1 + 5)) ω1 (sgS 1) (sgT 1 5) = Φ15 from rfl, h] at *
  exact List.not_mem_nil this

/-- The path of well-linked sets on `R₀`. -/
abbrev p15 : WLData (ℕ × ℕ) := wl4 (1, 0) (2, 0) (3, 0) (4, 0)

theorem p15_isWLPath {F : Digraph (ℕ × ℕ)} (hF : (listGraph (hseg 0 1 5)).IsSubgraph F) :
    IsWLPath F p15 1 1 2 := by
  have harc : ∀ e ∈ listArcs (hseg 0 1 5), e ∈ F.arcs := fun e he =>
    hF.2 (mem_listGraph_arcs.2 ⟨he, IsWalk.fst_ne_snd (isPath_hseg (W := 6) (H := 1)
      (by norm_num) (by norm_num) (by norm_num)).1 he⟩)
  exact wl4_isWLPath (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (harc _ (by decide)) (harc _ (by decide)) (harc _ (by decide))

theorem p15_entered {Y : Finset (List (ℕ × ℕ))} (hY : ∃ Q ∈ Y, ∀ v ∈ Q, v.1 = 5) :
    IsEnteredMissed p15 1 1 2 {hseg 0 1 5} Y := by
  have hA : p15.A 1 = {(1, 0)} := rfl
  have hB : p15.B 2 = {(4, 0)} := rfl
  have hnd : (hseg 0 1 5).Nodup := nodup_hseg 0 1 5
  refine ⟨⟨⟨{hseg 0 1 5}, le_rfl, rfl, ?_⟩, ⟨{hseg 0 1 5}, le_rfl, rfl, ?_⟩⟩, ⟨?_, ?_⟩, ?_⟩
  · intro P hP; rw [Finset.mem_singleton] at hP; subst hP; rw [hA]; decide
  · intro P hP; rw [Finset.mem_singleton] at hP; subst hP; rw [hB]; decide
  · intro P hP c hc u hu
    rw [Finset.mem_singleton] at hP; subst hP
    rw [hA, Finset.mem_singleton] at hc; subst hc
    rw [precedes_iff_idxOf hnd] at hu
    obtain ⟨hu1, -, hu3⟩ := hu
    exact absurd hu3 (by
      have : (hseg 0 1 5).idxOf ((1, 0) : ℕ × ℕ) = 0 := by decide
      omega)
  · intro P hP c hc u hu
    rw [Finset.mem_singleton] at hP; subst hP
    rw [hB, Finset.mem_singleton] at hc; subst hc
    rw [precedes_iff_idxOf hnd] at hu
    obtain ⟨-, hu1, hu3⟩ := hu
    rw [wl4_part_verts]
    have key : ∀ u ∈ hseg 0 1 5, (hseg 0 1 5).idxOf ((4, 0) : ℕ × ℕ) < (hseg 0 1 5).idxOf u →
        ¬ (u = (1, 0) ∨ u = (2, 0) ∨ u = (3, 0) ∨ u = (4, 0)) := by decide
    exact key u hu1 hu3
  · obtain ⟨Q, hQ, hQ5⟩ := hY
    unfold MissedD3
    refine Finset.card_pos.2 ⟨Q, Finset.mem_filter.2 ⟨hQ, ?_⟩⟩
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [List.mem_toFinset] at hv
    have h5 := hQ5 v hv
    rw [wl4_part_verts] at hv'
    rcases hv' with rfl | rfl | rfl | rfl <;> simp at h5

end GeoAux

/-! ### `sec:geo-sum` (`lem:monotone`): the skew grid with `n = 1`, `h = 5` -/

theorem lem_monotone_i_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (𝒯 𝒱 : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
        IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
        IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) :=
  ⟨_, _, _, _, _, _, sg_setting (n := 1) (h := 5) (by norm_num)⟩

theorem lem_monotone_ii_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (𝒯 𝒱 : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
        IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
        IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) :=
  lem_monotone_i_hyps

theorem lem_monotone_phi_tight_arc_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (u v : ℕ × ℕ),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧ IsPhiTight G ω S (u, v) :=
  ⟨box (1 + 5) (1 + 5), ω1, sgS 1, sgT 1 5, (1, 0), (2, 0), isVertexLength_one _,
    sgS_sub (by norm_num), sgT_sub, sg_row_tight (n := 1) (h := 5) (y := 0) (by norm_num) _
      (by decide)⟩

theorem lem_monotone_psi_tight_arc_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (u v : ℕ × ℕ),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧ IsPsiTight G ω T (u, v) :=
  ⟨box (1 + 5) (1 + 5), ω1, sgS 1, sgT 1 5, (1, 0), (1, 1), isVertexLength_one _,
    sgS_sub (by norm_num), sgT_sub, sg_col_tight (n := 1) (h := 5) (j := 0) (by norm_num) _
      (by decide)⟩

/-- Also with a level `c = 6` and a path `R₀ ∈ 𝒯 ∪ 𝒱` whose level-`c` segment is non-empty. -/
theorem lem_monotone_levels_subpath_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (𝒯 𝒱 : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
        IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
        IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) ∧
        ∃ (c : ℝ), ∃ R ∈ 𝒯 ∪ 𝒱, levelSeg (distSum G ω S T) c R ≠ [] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := sg_setting (n := 1) (h := 5) (by norm_num)
  refine ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, 6, hseg 0 1 5,
    Finset.mem_union_left _ sg15_row0_mem, ?_⟩
  rw [show distSum (box (1 + 5) (1 + 5)) ω1 (sgS 1) (sgT 1 5) = Φ15 from rfl, sg15_levelSeg_row0]
  decide

/-- Also with a level `c = 6`, a path `R₀ ∈ 𝒯 ∪ 𝒱` and an arc of its level-`c` segment. -/
theorem lem_monotone_phi_increment_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (𝒯 𝒱 : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
        IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
        IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) ∧
        ∃ (c : ℝ), ∃ R ∈ 𝒯 ∪ 𝒱, ∃ u v, (u, v) ∈ listArcs (levelSeg (distSum G ω S T) c R) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := sg_setting (n := 1) (h := 5) (by norm_num)
  refine ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, 6, hseg 0 1 5,
    Finset.mem_union_left _ sg15_row0_mem, (1, 0), (2, 0), ?_⟩
  rw [show distSum (box (1 + 5) (1 + 5)) ω1 (sgS 1) (sgT 1 5) = Φ15 from rfl, sg15_levelSeg_row0]
  decide

theorem lem_monotone_segments_linkages_acyclic_hyps :
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (𝒯 𝒱 : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
        IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
        IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) :=
  lem_monotone_i_hyps


/-! ### Steps of the proof of `thm:gdl` without size hypotheses: the skew grid with `n = 1`, `h = 5`

`(w₀, L, θ) = (1, 3, 1)`, `𝒯' = 𝒯 = {R₀}`; the level is `c = 6`, and the path of well-linked sets is
`wl4 (1,0) (2,0) (3,0) (4,0)` on `R₀` (width `1`, clusters `S₁`, `S₂`), entered along the rows and
missed by the column `C₄`. -/

namespace GeoAux

theorem sg15_row0_sub_level :
    (listGraph (hseg 0 1 5)).IsSubgraph (linkGraph
      (gdlLevel (box (1 + 5) (1 + 5)) ω1 (sgS 1) (sgT 1 5) 6 (sgRows 1 5) ∪
        gdlLevel (box (1 + 5) (1 + 5)) ω1 (sgS 1) (sgT 1 5) 6 (sgCols 1 5))) := by
  apply listGraph_isSubgraph_linkGraph
  rw [sg15_level_rows]
  exact Finset.mem_union_left _ (Finset.mem_singleton_self _)

theorem sg15_row0_sub_union :
    (listGraph (hseg 0 1 5)).IsSubgraph (linkGraph (sgRows 1 5 ∪ sgCols 1 5)) :=
  listGraph_isSubgraph_linkGraph (Finset.mem_union_left _ sg15_row0_mem)

theorem sg15_cols_missed : ∃ Q ∈ sgCols 1 5, ∀ v ∈ Q, v.1 = 5 :=
  ⟨vseg 5 0 2, sg15_col4_mem, fun _ hv => (mem_vseg.1 hv).1⟩

end GeoAux

theorem thm_gdl_time_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 ∧
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ))
      (𝒯 𝒱 𝒯' : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
        IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
        IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) ∧
        𝒯' ⊆ 𝒯 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := sg_setting (n := 1) (h := 5) (by norm_num)
  exact ⟨1, 3, 1, le_rfl, le_rfl, isDensDelta_one, le_rfl, _, _, _, _, _, _, sgRows 1 5, h1, h2, h3,
    h4, h5, h6, h7, subset_rfl⟩

theorem thm_gdl_case2_levels_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 ∧
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ))
      (𝒯 𝒱 𝒯' : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
        IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
        IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) ∧
        𝒯' ⊆ 𝒯 :=
  thm_gdl_time_hyps

/-- With `i` the time of `(1,0)` and `c = 6`. -/
theorem thm_gdl_case2_pairs_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 ∧
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ))
      (𝒯 𝒱 𝒯' : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
        IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
        IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) ∧
        𝒯' ⊆ 𝒯 ∧
        ∃ (i : ℤ) (c : ℝ), ∀ v ∈ linkVerts (𝒯' ∪ 𝒱), gdlTime G ω S T 𝒯' 𝒱 v = i →
          distSum G ω S T v = (c : WithTop ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := sg_setting (n := 1) (h := 5) (by norm_num)
  refine ⟨1, 3, 1, le_rfl, le_rfl, isDensDelta_one, le_rfl, _, _, _, _, _, _, sgRows 1 5, h1, h2,
    h3, h4, h5, h6, h7, subset_rfl,
    gdlTime (box (1 + 5) (1 + 5)) ω1 (sgS 1) (sgT 1 5) (sgRows 1 5) (sgCols 1 5) (1, 0), 6, ?_⟩
  intro v hv ht
  have h10 : ((1, 0) : ℕ × ℕ) ∈ linkVerts (sgRows 1 5 ∪ sgCols 1 5) :=
    mem_linkVerts_of_mem (Finset.mem_union_left _ sg15_row0_mem) (by decide)
  rw [rankTime_inj hv h10 ht]
  exact sg15_Φ_row0 (1, 0) (by decide)

theorem thm_gdl_case2_outside_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 ∧
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ))
      (𝒯 𝒱 𝒯' : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
        IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
        IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) ∧
        𝒯' ⊆ 𝒯 ∧
        ∃ (c : ℝ) (p : WLData (ℕ × ℕ)),
          IsWLPath (linkGraph (gdlLevel G ω S T c 𝒯' ∪ gdlLevel G ω S T c 𝒱)) p w₀ 1 (L - 2 + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := sg_setting (n := 1) (h := 5) (by norm_num)
  exact ⟨1, 3, 1, le_rfl, le_rfl, isDensDelta_one, le_rfl, _, _, _, _, _, _, sgRows 1 5, h1, h2,
    h3, h4, h5, h6, h7, subset_rfl, 6, p15, p15_isWLPath sg15_row0_sub_level⟩

/-- Also with the antecedent of the first implication of the conclusion: the path of well-linked
sets is entered along `𝒯_c` and missed by `𝒱_c`. -/
theorem thm_gdl_case2_extend_segments_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 ∧
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ))
      (𝒯 𝒱 𝒯' : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
        IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
        IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) ∧
        𝒯' ⊆ 𝒯 ∧
        ∃ (c : ℝ) (p : WLData (ℕ × ℕ)),
          IsWLPath (linkGraph (gdlLevel G ω S T c 𝒯' ∪ gdlLevel G ω S T c 𝒱)) p w₀ 1 (L - 2 + 1) ∧
          IsEnteredMissed p w₀ 1 (L - 2 + 1) (gdlLevel G ω S T c 𝒯') (gdlLevel G ω S T c 𝒱) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := sg_setting (n := 1) (h := 5) (by norm_num)
  refine ⟨1, 3, 1, le_rfl, le_rfl, isDensDelta_one, le_rfl, _, _, _, _, _, _, sgRows 1 5, h1, h2,
    h3, h4, h5, h6, h7, subset_rfl, 6, p15, p15_isWLPath sg15_row0_sub_level, ?_⟩
  rw [sg15_level_rows]
  exact p15_entered ⟨_, sg15_level_col4.1, sg15_level_col4.2⟩

/-- Also with the antecedent of the first implication of the conclusion: the path of well-linked
sets is entered along the rows that have a level-`c` segment and missed by such columns. -/
theorem thm_gdl_case2_extend_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 ∧
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ))
      (𝒯 𝒱 𝒯' : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
        IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
        IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) ∧
        𝒯' ⊆ 𝒯 ∧
        ∃ (c : ℝ) (p : WLData (ℕ × ℕ)),
          IsWLPath (linkGraph (gdlLevel G ω S T c 𝒯' ∪ gdlLevel G ω S T c 𝒱)) p w₀ 1 (L - 2 + 1) ∧
          IsEnteredMissed p w₀ 1 (L - 2 + 1)
            (gdlLevelPaths G ω S T c 𝒯') (gdlLevelPaths G ω S T c 𝒱) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := sg_setting (n := 1) (h := 5) (by norm_num)
  refine ⟨1, 3, 1, le_rfl, le_rfl, isDensDelta_one, le_rfl, _, _, _, _, _, _, sgRows 1 5, h1, h2,
    h3, h4, h5, h6, h7, subset_rfl, 6, p15, p15_isWLPath sg15_row0_sub_level, ?_⟩
  rw [sg15_levelPaths_rows]
  exact p15_entered ⟨_, sg15_levelPaths_col4, fun _ hv => (mem_vseg.1 hv).1⟩

theorem thm_gdl_case2_sub_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 ∧
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ))
      (𝒯 𝒱 𝒯' : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
        IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
        IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) ∧
        𝒯' ⊆ 𝒯 ∧
        ∃ c : ℝ, HasEnteredEither (linkGraph (gdlLevel G ω S T c 𝒯' ∪ gdlLevel G ω S T c 𝒱))
          w₀ (L - 2) 𝒯' 𝒱 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := sg_setting (n := 1) (h := 5) (by norm_num)
  refine ⟨1, 3, 1, le_rfl, le_rfl, isDensDelta_one, le_rfl, _, _, _, _, _, _, sgRows 1 5, h1, h2,
    h3, h4, h5, h6, h7, subset_rfl, 6, p15, p15_isWLPath sg15_row0_sub_level, Or.inl ?_⟩
  rw [sg15_rows]
  exact p15_entered sg15_cols_missed

theorem thm_gdl_conclude_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 ∧
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ))
      (𝒯 𝒱 𝒯' : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
        IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
        IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) ∧
        𝒯' ⊆ 𝒯 ∧ HasEnteredEither (linkGraph (𝒯' ∪ 𝒱)) w₀ (L - 2) 𝒯' 𝒱 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := sg_setting (n := 1) (h := 5) (by norm_num)
  refine ⟨1, 3, 1, le_rfl, le_rfl, isDensDelta_one, le_rfl, _, _, _, _, _, _, sgRows 1 5, h1, h2,
    h3, h4, h5, h6, h7, subset_rfl, p15, p15_isWLPath sg15_row0_sub_union, Or.inl ?_⟩
  rw [sg15_rows]
  exact p15_entered sg15_cols_missed


/-! ### `thm:gdl` and the steps with size hypotheses: grids of size `n_A × h_A`

On the plain grid with `n` rows and `h` columns, every row meets every column, so the density
hypothesis holds with `θ = 1`; at most `n` pairs have a hit of a given time, since the time of the
hit `(x,y)` of the row `y` and the column `x` determines `Φ(x,y) = (x+1) + (n-1-y)`, hence `x`.
On the skew grid, all hits lie on the level `Φ = n + h`. -/

namespace GeoAux

theorem pg_density {n h : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) :
    (1 : ℝ) * (pgRows n h).card * (pgCols n h).card ≤ (meetPairs (pgRows n h) (pgCols n h)).card := by
  rw [card_pg_meetPairs hn hh, card_pgRows hh, card_pgCols hn]; push_cast; linarith

/-- The rows and the columns of the plain grid are co-geodesic linkages, for the pairs
(left column, right column) and (top row, bottom row). -/
theorem pg_cogeodesic {n h : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) :
    AreCoGeodesic (box h n) ![pgRows n h, pgCols n h] ![pgLeft n, pgTop h]
      ![pgRight n h, pgBottom n h] := by
  refine ⟨fun i => ?_, ω1, isVertexLength_one _, fun i => ?_⟩
  · fin_cases i
    · exact ⟨pgLeft_sub hh, pgRight_sub hh⟩
    · exact ⟨pgTop_sub hn, pgBottom_sub hn⟩
  · fin_cases i
    · exact ⟨pg_rows_linkage hh, pg_row_shortest hh⟩
    · exact ⟨pg_cols_linkage hn, pg_col_shortest hn⟩

/-- On the plain grid, at most `n` pairs have a hit of a given time. -/
theorem pg_hitPairs_le {n h : ℕ} (hh : 1 ≤ h) (i : ℤ) :
    (hitPairs (pgRows n h) (pgCols n h)
      (gdlTime (box h n) ω1 (pgLeft n) (pgBottom n h) (pgRows n h) (pgCols n h)) {i}).card ≤ n := by
  refine le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) (card_pgRows (n := n) hh).le
  · intro pq hpq
    simp only [Finset.mem_coe, hitPairs, Finset.mem_filter, Finset.mem_product] at hpq
    exact hpq.1.1
  · intro pq₁ h₁ pq₂ h₂ heq
    obtain ⟨R₁, C₁⟩ := pq₁
    obtain ⟨R₂, C₂⟩ := pq₂
    simp only [Finset.mem_coe, hitPairs, Finset.mem_filter, Finset.mem_product,
      Set.mem_singleton_iff] at h₁ h₂ heq
    subst heq
    obtain ⟨⟨hR, hC₁⟩, v₁, hv₁R, hv₁C, ht₁⟩ := h₁
    obtain ⟨⟨-, hC₂⟩, v₂, hv₂R, hv₂C, ht₂⟩ := h₂
    have hX₁ := mem_linkVerts_of_mem (Finset.mem_union_left (pgCols n h) hR) hv₁R
    have hX₂ := mem_linkVerts_of_mem (Finset.mem_union_left (pgCols n h) hR) hv₂R
    have hΦ := rankTime_inj hX₁ hX₂ (ht₁.trans ht₂.symm)
    simp only [pgRows, pgCols, Finset.mem_image, Finset.mem_range] at hR hC₁ hC₂
    obtain ⟨y, hy, rfl⟩ := hR
    obtain ⟨x₁, hx₁, rfl⟩ := hC₁
    obtain ⟨x₂, hx₂, rfl⟩ := hC₂
    obtain ⟨a₁, b₁⟩ := v₁
    obtain ⟨a₂, b₂⟩ := v₂
    obtain ⟨e₁, -, -⟩ := mem_hseg.1 hv₁R
    obtain ⟨f₁, -, -⟩ := mem_vseg.1 hv₁C
    obtain ⟨e₂, -, -⟩ := mem_hseg.1 hv₂R
    obtain ⟨f₂, -, -⟩ := mem_vseg.1 hv₂C
    simp only at e₁ f₁ e₂ f₂
    subst a₁ b₁ a₂ b₂
    unfold distSum at hΦ
    rw [pg_distFrom (v := (x₁, y)) (mem_box_verts.2 ⟨hx₁, hy⟩),
      pg_distTo (v := (x₁, y)) (mem_box_verts.2 ⟨hx₁, hy⟩),
      pg_distFrom (v := (x₂, y)) (mem_box_verts.2 ⟨hx₂, hy⟩),
      pg_distTo (v := (x₂, y)) (mem_box_verts.2 ⟨hx₂, hy⟩), ← WithTop.coe_add, ← WithTop.coe_add,
      WithTop.coe_inj] at hΦ
    have : x₁ = x₂ := by exact_mod_cast (by simp only at hΦ; linarith : (x₁ : ℝ) = x₂)
    rw [this]

/-- The level families of the skew grid at `c = n + h`: all `n` rows and all `h` columns have a
level segment, and every row segment meets every column segment. -/
theorem sg_levels {n h : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) :
    (gdlLevel (box (n + h) (n + h)) ω1 (sgS n) (sgT n h) ((n : ℝ) + h) (sgRows n h)).card = n ∧
    (gdlLevel (box (n + h) (n + h)) ω1 (sgS n) (sgT n h) ((n : ℝ) + h) (sgCols n h)).card = h ∧
    (meetPairs (gdlLevel (box (n + h) (n + h)) ω1 (sgS n) (sgT n h) ((n : ℝ) + h) (sgRows n h))
      (gdlLevel (box (n + h) (n + h)) ω1 (sgS n) (sgT n h) ((n : ℝ) + h) (sgCols n h))).card =
      n * h := by
  have hrow : ∀ y ∈ Finset.range n, levelSeg (distSum (box (n + h) (n + h)) ω1 (sgS n) (sgT n h))
      ((n : ℝ) + h) (hseg y (n - y) (h + y)) ≠ [] := by
    intro y hy he
    rw [Finset.mem_range] at hy
    have : (n + 0, y) ∈ levelSeg (distSum (box (n + h) (n + h)) ω1 (sgS n) (sgT n h))
        ((n : ℝ) + h) (hseg y (n - y) (h + y)) :=
      mem_levelSeg.2 ⟨mem_hseg.2 ⟨rfl, by simp, by simp; omega⟩, sg_distSum hy (by omega)⟩
    rw [he] at this; exact List.not_mem_nil this
  have hcol : ∀ j ∈ Finset.range h, levelSeg (distSum (box (n + h) (n + h)) ω1 (sgS n) (sgT n h))
      ((n : ℝ) + h) (vseg (n + j) 0 (n + h - j)) ≠ [] := by
    intro j hj he
    rw [Finset.mem_range] at hj
    have : (n + j, 0) ∈ levelSeg (distSum (box (n + h) (n + h)) ω1 (sgS n) (sgT n h))
        ((n : ℝ) + h) (vseg (n + j) 0 (n + h - j)) :=
      mem_levelSeg.2 ⟨mem_vseg.2 ⟨rfl, le_rfl, by omega⟩, sg_distSum (by omega) hj⟩
    rw [he] at this; exact List.not_mem_nil this
  refine ⟨?_, ?_, ?_⟩
  · unfold gdlLevel sgRows
    rw [card_levelFamily_image Prod.snd hrow (fun y _ v hv => (mem_hseg.1 hv).1), Finset.card_range]
  · unfold gdlLevel sgCols
    rw [card_levelFamily_image (fun v => v.1 - n) hcol
      (fun j _ v hv => by rw [(mem_vseg.1 hv).1]; omega), Finset.card_range]
  · unfold gdlLevel sgRows sgCols
    rw [levelFamily_image hrow, levelFamily_image hcol, meetPairs_eq_product, Finset.card_product,
      card_image_key Prod.snd hrow (fun y _ v hv => (mem_hseg.1 (mem_levelSeg.1 hv).1).1),
      card_image_key (fun v => v.1 - n) hcol
        (fun j _ v hv => by rw [(mem_vseg.1 (mem_levelSeg.1 hv).1).1]; omega),
      Finset.card_range, Finset.card_range]
    intro P hP Q hQ
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hQ
    rw [Finset.mem_range] at hy hj
    refine ⟨(n + j, y), mem_levelSeg.2 ⟨mem_hseg.2 ⟨rfl, by simp; omega, by simp; omega⟩,
      sg_distSum hy hj⟩, mem_levelSeg.2 ⟨mem_vseg.2 ⟨rfl, by simp, by simp; omega⟩,
      sg_distSum hy hj⟩⟩

/-- On the skew grid, every pair (row, column) has a hit of the time of `(n, 0)`. -/
theorem sg_hitPairs {n h : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) :
    hitPairs (sgRows n h) (sgCols n h)
      (gdlTime (box (n + h) (n + h)) ω1 (sgS n) (sgT n h) (sgRows n h) (sgCols n h))
      {gdlTime (box (n + h) (n + h)) ω1 (sgS n) (sgT n h) (sgRows n h) (sgCols n h) (n + 0, 0)} =
      sgRows n h ×ˢ sgCols n h := by
  unfold gdlTime
  apply hitPairs_rankTime_eq_product
  intro P hP Q hQ
  obtain ⟨v, hv1, hv2, hv3⟩ := sg_meet P hP Q hQ
  exact ⟨v, hv1, hv2, by rw [hv3, sg_distSum (by omega) (by omega)]⟩

end GeoAux

theorem thm_gdl_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 ∧
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (𝒯 𝒱 : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
        IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
        IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) ∧
        gdlNA w₀ L θ ≤ 𝒯.card ∧ gdlHA w₀ L θ ≤ 𝒱.card ∧
        θ * 𝒯.card * 𝒱.card ≤ (meetPairs 𝒯 𝒱).card := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := pg_setting (n := NA) (h := HA) NA_pos HA_pos
  refine ⟨1, 3, 1, le_rfl, le_rfl, isDensDelta_one, le_rfl, _, _, _, _, _, _, h1, h2, h3, h4, h5,
    h6, h7, ?_, ?_, pg_density NA_pos HA_pos⟩
  · rw [gdlNA_131, card_pgRows HA_pos]
  · rw [gdlHA_131, card_pgCols NA_pos]

theorem thm_gdl_rows_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 ∧
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (𝒯 𝒱 : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
        IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
        IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) ∧
        gdlNA w₀ L θ ≤ 𝒯.card ∧ gdlHA w₀ L θ ≤ 𝒱.card ∧
        θ * 𝒯.card * 𝒱.card ≤ (meetPairs 𝒯 𝒱).card :=
  thm_gdl_hyps

theorem sec_geo_gdl_applies_cogeodesic_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 ∧
    ∃ (G : Digraph (ℕ × ℕ)) (S₁ T₁ S₂ T₂ : Finset (ℕ × ℕ)) (𝒯 𝒱 : Finset (List (ℕ × ℕ))),
      AreCoGeodesic G ![𝒯, 𝒱] ![S₁, S₂] ![T₁, T₂] ∧
        gdlNA w₀ L θ ≤ 𝒯.card ∧ gdlHA w₀ L θ ≤ 𝒱.card ∧
        θ * 𝒯.card * 𝒱.card ≤ (meetPairs 𝒯 𝒱).card := by
  refine ⟨1, 3, 1, le_rfl, le_rfl, isDensDelta_one, le_rfl, box HA NA, pgLeft NA, pgRight NA HA,
    pgTop HA, pgBottom NA HA, pgRows NA HA, pgCols NA HA, pg_cogeodesic NA_pos HA_pos, ?_, ?_,
    pg_density NA_pos HA_pos⟩
  · rw [gdlNA_131, card_pgRows HA_pos]
  · rw [gdlHA_131, card_pgCols NA_pos]

/-- With `𝒯' = 𝒯` (all `n_A` rows). -/
theorem thm_gdl_case1_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 ∧
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ))
      (𝒯 𝒱 𝒯' : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
        IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
        IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) ∧
        gdlNA w₀ L θ ≤ 𝒯.card ∧ gdlHA w₀ L θ ≤ 𝒱.card ∧
        θ * 𝒯.card * 𝒱.card ≤ (meetPairs 𝒯 𝒱).card ∧
        𝒯' ⊆ 𝒯 ∧ (𝒯'.card : ℝ) = gdlNA w₀ L θ ∧
        θ * gdlNA w₀ L θ * 𝒱.card ≤ (meetPairs 𝒯' 𝒱).card ∧
        (∀ i : ℤ, ((hitPairs 𝒯' 𝒱 (gdlTime G ω S T 𝒯' 𝒱) {i}).card : ℝ) ≤
          densNu w₀ L θ * gdlNA w₀ L θ * 𝒱.card) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := pg_setting (n := NA) (h := HA) NA_pos HA_pos
  refine ⟨1, 3, 1, le_rfl, le_rfl, isDensDelta_one, le_rfl, _, _, _, _, _, _, pgRows NA HA, h1, h2,
    h3, h4, h5, h6, h7, ?_, ?_, pg_density NA_pos HA_pos, subset_rfl, ?_, ?_, fun i => ?_⟩
  · rw [gdlNA_131, card_pgRows HA_pos]
  · rw [gdlHA_131, card_pgCols NA_pos]
  · rw [gdlNA_131, card_pgRows HA_pos]
  · rw [gdlNA_131]
    calc (1 : ℝ) * (NA : ℝ) * ((pgCols NA HA).card : ℝ)
        = 1 * ((pgRows NA HA).card : ℝ) * ((pgCols NA HA).card : ℝ) := by
          rw [card_pgRows HA_pos]
      _ ≤ _ := pg_density NA_pos HA_pos
  · rw [gdlNA_131, card_pgCols NA_pos]
    have hle : ((hitPairs (pgRows NA HA) (pgCols NA HA)
        (gdlTime (box HA NA) ω1 (pgLeft NA) (pgBottom NA HA) (pgRows NA HA) (pgCols NA HA))
          {i}).card : ℝ) ≤ NA := by exact_mod_cast pg_hitPairs_le HA_pos i
    have hν := one_le_densNu_131_mul_HA
    have hNA : (0 : ℝ) ≤ NA := Nat.cast_nonneg _
    calc _ ≤ (NA : ℝ) := hle
      _ = (NA : ℝ) * 1 := (mul_one _).symm
      _ ≤ (NA : ℝ) * (densNu 1 3 1 * HA) := mul_le_mul_of_nonneg_left hν hNA
      _ = densNu 1 3 1 * NA * HA := by ring

/-- On the skew grid with `n_A` rows and one column, with `i` the time of the hit `(n_A, 0)`: all
`n_A` pairs have a hit of time `i`, and `ν n_A · 1 < n_A`. -/
theorem thm_gdl_case2_finite_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 ∧
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ))
      (𝒯 𝒱 𝒯' : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
        IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
        IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) ∧
        𝒯' ⊆ 𝒯 ∧ (𝒯'.card : ℝ) = gdlNA w₀ L θ ∧
        ∃ i : ℤ, densNu w₀ L θ * gdlNA w₀ L θ * 𝒱.card <
          ((hitPairs 𝒯' 𝒱 (gdlTime G ω S T 𝒯' 𝒱) {i}).card : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := sg_setting (n := NA) (h := 1) le_rfl
  refine ⟨1, 3, 1, le_rfl, le_rfl, isDensDelta_one, le_rfl, _, _, _, _, _, _, sgRows NA 1, h1, h2,
    h3, h4, h5, h6, h7, subset_rfl, ?_,
    gdlTime (box (NA + 1) (NA + 1)) ω1 (sgS NA) (sgT NA 1) (sgRows NA 1) (sgCols NA 1) (NA + 0, 0),
    ?_⟩
  · rw [gdlNA_131, card_sgRows le_rfl]
  · rw [sg_hitPairs NA_pos le_rfl, Finset.card_product, card_sgRows le_rfl, card_sgCols, gdlNA_131]
    have hν := densNu_131_lt_one
    have hNA : (0 : ℝ) < NA := by exact_mod_cast NA_pos
    push_cast
    nlinarith

/-- On the skew grid with `N = ⌈n_*(ν)⌉ + 1` rows and `H = ⌈h_M(ν)⌉ + 1` columns, at the level
`c = N + H`, with `e = N H` (all pairs of level segments meet). -/
theorem thm_gdl_case2_acyclic_hyps :
    ∃ (w₀ L : ℕ) (θ : ℝ), 1 ≤ w₀ ∧ 3 ≤ L ∧ IsDensDelta θ ∧ θ ≤ 1 ∧
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ))
      (𝒯 𝒱 𝒯' : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
        IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
        IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) ∧
        𝒯' ⊆ 𝒯 ∧
        ∃ (c : ℝ) (e : ℕ), e ≤ (meetPairs (gdlLevel G ω S T c 𝒯') (gdlLevel G ω S T c 𝒱)).card ∧
          densNStar w₀ L (densNu w₀ L θ) < (gdlLevel G ω S T c 𝒯').card ∧
          densHM w₀ L (densNu w₀ L θ) < (gdlLevel G ω S T c 𝒱).card ∧
          densNu w₀ L θ <
            (e : ℝ) / (((gdlLevel G ω S T c 𝒯').card : ℝ) * (gdlLevel G ω S T c 𝒱).card) := by
  set N := ⌈densNStar 1 3 (densNu 1 3 1)⌉₊ + 1 with hN
  set H := ⌈densHM 1 3 (densNu 1 3 1)⌉₊ + 1 with hH
  have hN1 : 1 ≤ N := by omega
  have hH1 : 1 ≤ H := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := sg_setting (n := N) (h := H) hH1
  obtain ⟨l1, l2, l3⟩ := sg_levels hN1 hH1
  refine ⟨1, 3, 1, le_rfl, le_rfl, isDensDelta_one, le_rfl, _, _, _, _, _, _, sgRows N H, h1, h2,
    h3, h4, h5, h6, h7, subset_rfl, (N : ℝ) + H, N * H, l3.ge, ?_, ?_, ?_⟩
  · rw [l1, hN]; push_cast
    linarith [Nat.le_ceil (densNStar 1 3 (densNu 1 3 1))]
  · rw [l2, hH]; push_cast
    linarith [Nat.le_ceil (densHM 1 3 (densNu 1 3 1))]
  · rw [l1, l2]
    have hpos : (0 : ℝ) < (N : ℝ) * H := by
      have : (0 : ℝ) < N := by exact_mod_cast hN1
      have : (0 : ℝ) < H := by exact_mod_cast hH1
      positivity
    push_cast
    rw [div_self hpos.ne']
    exact densNu_131_lt_one


/-! ### Evaluations of the definitions on small inputs

Section 9 has no figure. The definitions are evaluated on the plain `2 × 2` grid
(`S` = left column `{(0,0), (0,1)}`, `T` = bottom row `{(0,1), (1,1)}`, `ω = 1`) and on the path
`(0,0) → (1,0) → (2,0)` with `S = T = {(2,0)}`, where some distances are infinite. -/

namespace GeoAux

/-- In the box, the first coordinate does not decrease along a walk. -/
theorem box_walk_fst_le {W H : ℕ} {Q : List (ℕ × ℕ)} {x y : ℕ × ℕ} (hQ : IsWalk (box W H) Q)
    (hx : StartsAt Q x) (hy : EndsAt Q y) : x.1 ≤ y.1 := by
  have h := potential_walk (G := box W H) (ω := fun _ => (0 : ℝ)) (p := fun v => -(v.1 : ℝ))
    (fun u v huv => by rcases box_arc huv with rfl | rfl <;> simp) Q x y hQ hx hy
  have h0 : omegaLength (fun _ => (0 : ℝ)) Q = 0 := by simp [omegaLength]
  rw [h0] at h
  have : (x.1 : ℝ) ≤ y.1 := by linarith
  exact_mod_cast this

/-- `d_ω(S,v) = ∞` if no path goes from `S` to `v`. -/
theorem distFrom_eq_top {V : Type} [DecidableEq V] {G : Digraph V} {ω : V → ℝ} {S : Finset V}
    {v : V} (h : ∀ Q, IsPath G Q → ∀ s ∈ S, StartsAt Q s → ¬ EndsAt Q v) :
    distFrom G ω S v = ⊤ := by
  unfold distFrom
  rw [Finset.min_eq_top, Finset.image_eq_empty]
  ext Q
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  rintro hQ ⟨s, hs, hst⟩ hen
  exact h Q (mem_pathsOf.1 hQ) s hs hst hen

/-- `φ`, `ψ` and `Φ` on the plain `2 × 2` grid. -/
theorem pg22_Φ (x y : ℕ) (hx : x < 2) (hy : y < 2) :
    distFrom (box 2 2) ω1 (pgLeft 2) (x, y) = (((x : ℝ) + 1 : ℝ) : WithTop ℝ) ∧
      distTo (box 2 2) ω1 (x, y) (pgBottom 2 2) = (((1 : ℝ) - y : ℝ) : WithTop ℝ) ∧
      distSum (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (x, y) = (((x : ℝ) + 2 - y : ℝ) : WithTop ℝ) := by
  have h1 := pg_distFrom (n := 2) (h := 2) (v := (x, y)) (mem_box_verts.2 ⟨hx, hy⟩)
  have h2 := pg_distTo (n := 2) (h := 2) (v := (x, y)) (mem_box_verts.2 ⟨hx, hy⟩)
  refine ⟨h1, by rw [h2]; norm_num, ?_⟩
  unfold distSum
  rw [h1, h2, ← WithTop.coe_add]
  congr 1; push_cast; ring

/-- The vertices of the rows and columns of the `2 × 2` grid. -/
theorem pg22_linkVerts :
    linkVerts (pgRows 2 2 ∪ pgCols 2 2) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by decide

/-- The rank of a value among finitely many real values. -/
theorem rankTime_eq_of_image {V : Type} [DecidableEq V] {Φ : V → WithTop ℝ} {X : Finset V}
    {s : Finset ℝ} {v : V} {r : ℝ} (hX : X.image Φ = s.image (fun x : ℝ => (x : WithTop ℝ)))
    (hv : Φ v = (r : WithTop ℝ)) :
    rankTime Φ X v = ((s.filter (· < r)).card : ℤ) := by
  classical
  unfold rankTime
  rw [hX, hv, Finset.filter_image, Finset.card_image_of_injective _ WithTop.coe_injective]
  congr 2

theorem levelSeg_pair_left {V : Type} [DecidableEq V] {Φ : V → WithTop ℝ} {c : ℝ} {a b : V}
    (ha : Φ a = (c : WithTop ℝ)) (hb : Φ b ≠ (c : WithTop ℝ)) : levelSeg Φ c [a, b] = [a] := by
  classical
  unfold levelSeg
  simp [ha, hb]

theorem levelSeg_pair_right {V : Type} [DecidableEq V] {Φ : V → WithTop ℝ} {c : ℝ} {a b : V}
    (ha : Φ a ≠ (c : WithTop ℝ)) (hb : Φ b = (c : WithTop ℝ)) : levelSeg Φ c [a, b] = [b] := by
  classical
  unfold levelSeg
  simp [ha, hb]

/-- `Φ` on the `2 × 2` grid, as real values. -/
theorem pg22_Φ_vals :
    distSum (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (0, 0) = ((2 : ℝ) : WithTop ℝ) ∧
    distSum (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (1, 0) = ((3 : ℝ) : WithTop ℝ) ∧
    distSum (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (0, 1) = ((1 : ℝ) : WithTop ℝ) ∧
    distSum (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (1, 1) = ((2 : ℝ) : WithTop ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(pg22_Φ 0 0 (by norm_num) (by norm_num)).2.2]; norm_num
  · rw [(pg22_Φ 1 0 (by norm_num) (by norm_num)).2.2]; norm_num
  · rw [(pg22_Φ 0 1 (by norm_num) (by norm_num)).2.2]; norm_num
  · rw [(pg22_Φ 1 1 (by norm_num) (by norm_num)).2.2]; norm_num

end GeoAux

/-- Evaluation on the plain `2 × 2` grid: `φ(x,y) = x + 1`, `ψ(x,y) = 1 - y`, and
`Φ = φ + ψ` takes the values `Φ(0,1) = 1`, `Φ(0,0) = Φ(1,1) = 2`, `Φ(1,0) = 3`; the distance from the
left to the right column is `2`, as is the distance from the top to the bottom row. -/
theorem geo_eval_pg22_dist :
    distSum (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (0, 1) = ((1 : ℝ) : WithTop ℝ) ∧
    distSum (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (0, 0) = ((2 : ℝ) : WithTop ℝ) ∧
    distSum (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (1, 1) = ((2 : ℝ) : WithTop ℝ) ∧
    distSum (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (1, 0) = ((3 : ℝ) : WithTop ℝ) ∧
    distST (box 2 2) ω1 (pgLeft 2) (pgRight 2 2) = ((2 : ℝ) : WithTop ℝ) ∧
    distST (box 2 2) ω1 (pgTop 2) (pgBottom 2 2) = ((2 : ℝ) : WithTop ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(pg22_Φ 0 1 (by norm_num) (by norm_num)).2.2]; norm_num
  · rw [(pg22_Φ 0 0 (by norm_num) (by norm_num)).2.2]; norm_num
  · rw [(pg22_Φ 1 1 (by norm_num) (by norm_num)).2.2]; norm_num
  · rw [(pg22_Φ 1 0 (by norm_num) (by norm_num)).2.2]; norm_num
  · rw [← pg22_row0_shortest.2.2, omegaLength_hseg]; norm_num
  · rw [← (pg_col_shortest (n := 2) (h := 2) (by norm_num) (vseg 0 0 2)
      (Finset.mem_image.2 ⟨0, by simp, rfl⟩)).2.2, omegaLength_vseg]; norm_num

/-- Evaluation of the level segments (`levelSeg`) and of the level family (`gdlLevel`) of the rows
of the `2 × 2` grid at `c = 2`: the level-`2` segments of the rows are `[(0,0)]` and `[(1,1)]`. -/
theorem geo_eval_pg22_levels :
    levelSeg (distSum (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2)) 2 (hseg 0 0 2) = [(0, 0)] ∧
    levelSeg (distSum (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2)) 2 (hseg 1 0 2) = [(1, 1)] ∧
    gdlLevel (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) 2 (pgRows 2 2) = {[(0, 0)], [(1, 1)]} := by
  obtain ⟨e00, e10, e01, e11⟩ := pg22_Φ_vals
  have ne : ∀ a b : ℝ, a ≠ b → ((a : ℝ) : WithTop ℝ) ≠ ((b : ℝ) : WithTop ℝ) :=
    fun a b h h' => h (WithTop.coe_injective h')
  have l0 : levelSeg (distSum (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2)) 2 (hseg 0 0 2) = [(0, 0)] :=
    levelSeg_pair_left e00 (by rw [e10]; exact ne 3 2 (by norm_num))
  have l1 : levelSeg (distSum (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2)) 2 (hseg 1 0 2) = [(1, 1)] :=
    levelSeg_pair_right (by rw [e01]; exact ne 1 2 (by norm_num)) e11
  refine ⟨l0, l1, ?_⟩
  have hR : pgRows 2 2 = {hseg 0 0 2, hseg 1 0 2} := by decide
  unfold gdlLevel levelFamily
  rw [hR, Finset.image_insert, Finset.image_singleton, l0, l1]
  decide

/-- Evaluation of the rank time `t` of the proof of `thm:gdl` (`gdlTime`) on the `2 × 2` grid, with
`𝒯'` the rows and `𝒱` the columns: the values `1 < 2 < 3` of `Φ` get the ranks `0, 1, 2`, so
`t(0,1) = 0`, `t(0,0) = t(1,1) = 1`, `t(1,0) = 2`; exactly two (row, column) pairs have a hit of
time `1` (`hitPairs`). -/
theorem geo_eval_pg22_time :
    gdlTime (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (pgRows 2 2) (pgCols 2 2) (0, 1) = 0 ∧
    gdlTime (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (pgRows 2 2) (pgCols 2 2) (0, 0) = 1 ∧
    gdlTime (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (pgRows 2 2) (pgCols 2 2) (1, 1) = 1 ∧
    gdlTime (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (pgRows 2 2) (pgCols 2 2) (1, 0) = 2 ∧
    (hitPairs (pgRows 2 2) (pgCols 2 2)
      (gdlTime (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (pgRows 2 2) (pgCols 2 2)) {1}).card = 2 := by
  obtain ⟨e00, e10, e01, e11⟩ := pg22_Φ_vals
  have himg : (linkVerts (pgRows 2 2 ∪ pgCols 2 2)).image
      (distSum (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2)) =
      ({2, 3, 1} : Finset ℝ).image (fun x : ℝ => (x : WithTop ℝ)) := by
    rw [pg22_linkVerts]
    simp only [Finset.image_insert, Finset.image_singleton, e00, e10, e01, e11]
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have t01 : gdlTime (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (pgRows 2 2) (pgCols 2 2) (0, 1) = 0 := by
    unfold gdlTime; rw [rankTime_eq_of_image himg e01]
    norm_num [Finset.filter_insert, Finset.filter_singleton]
  have t00 : gdlTime (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (pgRows 2 2) (pgCols 2 2) (0, 0) = 1 := by
    unfold gdlTime; rw [rankTime_eq_of_image himg e00]
    norm_num [Finset.filter_insert, Finset.filter_singleton]
  have t11 : gdlTime (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (pgRows 2 2) (pgCols 2 2) (1, 1) = 1 := by
    unfold gdlTime; rw [rankTime_eq_of_image himg e11]
    norm_num [Finset.filter_insert, Finset.filter_singleton]
  have t10 : gdlTime (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (pgRows 2 2) (pgCols 2 2) (1, 0) = 2 := by
    unfold gdlTime; rw [rankTime_eq_of_image himg e10]
    norm_num [Finset.filter_insert, Finset.filter_singleton]
  refine ⟨t01, t00, t11, t10, ?_⟩
  have hR : pgRows 2 2 = {hseg 0 0 2, hseg 1 0 2} := by decide
  have hC : pgCols 2 2 = {vseg 0 0 2, vseg 1 0 2} := by decide
  have : hitPairs (pgRows 2 2) (pgCols 2 2)
      (gdlTime (box 2 2) ω1 (pgLeft 2) (pgBottom 2 2) (pgRows 2 2) (pgCols 2 2)) {1} =
      {(hseg 0 0 2, vseg 0 0 2), (hseg 1 0 2, vseg 1 0 2)} := by
    unfold hitPairs
    ext pq
    simp only [Finset.mem_filter, Finset.mem_product, Set.mem_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
    rw [hR, hC]
    have r0 : hseg 0 0 2 = [(0, 0), (1, 0)] := rfl
    have r1 : hseg 1 0 2 = [(0, 1), (1, 1)] := rfl
    have c0 : vseg 0 0 2 = [(0, 0), (0, 1)] := rfl
    have c1 : vseg 1 0 2 = [(1, 0), (1, 1)] := rfl
    rw [r0, r1, c0, c1]
    obtain ⟨P, Q⟩ := pq
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hP, hQ⟩, v, hvP, hvQ, hv⟩
      rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvP hvQ <;>
        first
          | (left; exact ⟨rfl, rfl⟩)
          | (right; exact ⟨rfl, rfl⟩)
          | (exfalso; rcases hvP with rfl | rfl <;> simp_all)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨Or.inl rfl, Or.inl rfl⟩, (0, 0), by simp, by simp, t00⟩
      · exact ⟨⟨Or.inr rfl, Or.inr rfl⟩, (1, 1), by simp, by simp, t11⟩
  rw [this]
  decide

/-- Evaluation with infinite distances: on the path `(0,0) → (1,0) → (2,0)` (`box 3 1`) with
`S = T = {(2,0)}`, `φ(0,0) = φ(1,0) = ∞` (no path from `S`), so `Φ(0,0) = Φ(1,0) = ∞`, and
`Φ(2,0) = 1`. The arc `(0,0) → (1,0)` is `φ`-tight (`∞ = ∞ + 1`, as `def:geo` computes in
`ℝ ∪ {∞}`) and `ψ`-tight, while the arc `(1,0) → (2,0)` is not `φ`-tight. The rank time puts `∞`
last: `t(2,0) = 0` and `t(0,0) = t(1,0) = 1`. -/
theorem geo_eval_infinite :
    distFrom (box 3 1) ω1 {(2, 0)} (0, 0) = ⊤ ∧ distFrom (box 3 1) ω1 {(2, 0)} (1, 0) = ⊤ ∧
    distSum (box 3 1) ω1 {(2, 0)} {(2, 0)} (0, 0) = ⊤ ∧
    distSum (box 3 1) ω1 {(2, 0)} {(2, 0)} (2, 0) = ((1 : ℝ) : WithTop ℝ) ∧
    IsPhiTight (box 3 1) ω1 {(2, 0)} ((0, 0), (1, 0)) ∧
    IsPsiTight (box 3 1) ω1 {(2, 0)} ((0, 0), (1, 0)) ∧
    ¬ IsPhiTight (box 3 1) ω1 {(2, 0)} ((1, 0), (2, 0)) ∧
    rankTime (distSum (box 3 1) ω1 {(2, 0)} {(2, 0)}) {(0, 0), (1, 0), (2, 0)} (2, 0) = 0 ∧
    rankTime (distSum (box 3 1) ω1 {(2, 0)} {(2, 0)}) {(0, 0), (1, 0), (2, 0)} (0, 0) = 1 := by
  have top : ∀ x : ℕ, x < 2 → distFrom (box 3 1) ω1 {(2, 0)} (x, 0) = ⊤ := by
    intro x hx
    apply distFrom_eq_top
    intro Q hQ s hs hst hen
    rw [Finset.mem_singleton] at hs
    subst hs
    have := box_walk_fst_le hQ.1 hst hen
    simp at this; omega
  -- `φ(2,0) = 1` and `ψ(x,0) = 2 - x`
  have f2 : distFrom (box 3 1) ω1 {(2, 0)} (2, 0) = ((1 : ℝ) : WithTop ℝ) := by
    have := distFrom_eq (G := box 3 1) (ω := ω1) (S := {(2, 0)}) (v := (2, 0))
      (p := fun v : ℕ × ℕ => (v.1 : ℝ) - 1) (Q := [(2, 0)])
      (box_potential (fun x y => by push_cast; linarith) (fun x y => by simp))
      (fun s hs => by rw [Finset.mem_singleton] at hs; subst hs; norm_num)
      (Paper.Checks.LibCopy.isPath_singleton (by decide)) ⟨(2, 0), by simp, by simp⟩ (by simp)
      (by simp [omegaLength]; norm_num)
    rw [this]; norm_num
  have g : ∀ x : ℕ, x < 3 → distTo (box 3 1) ω1 (x, 0) {(2, 0)} = (((2 : ℝ) - x : ℝ) : WithTop ℝ) := by
    intro x hx
    refine distTo_eq (q := fun v : ℕ × ℕ => (2 : ℝ) - v.1) (Q := hseg 0 x (3 - x))
      (box_potential' (fun x y => by push_cast; linarith) (fun x y => by simp))
      (fun t ht => by rw [Finset.mem_singleton] at ht; subst ht; norm_num)
      (isPath_hseg (by omega) (by omega) (by norm_num)) (startsAt_hseg (by omega))
      ⟨(2, 0), by simp, ?_⟩ ?_
    · have := endsAt_hseg (y := 0) (a := x) (m := 3 - x) (by omega)
      rwa [show x + (3 - x) - 1 = 2 by omega] at this
    · rw [omegaLength_hseg, Nat.cast_sub (by omega)]; push_cast; ring
  have s00 : distSum (box 3 1) ω1 {(2, 0)} {(2, 0)} (0, 0) = ⊤ := by
    unfold distSum; rw [top 0 (by norm_num)]; exact WithTop.top_add _
  have s10 : distSum (box 3 1) ω1 {(2, 0)} {(2, 0)} (1, 0) = ⊤ := by
    unfold distSum; rw [top 1 (by norm_num)]; exact WithTop.top_add _
  have s20 : distSum (box 3 1) ω1 {(2, 0)} {(2, 0)} (2, 0) = ((1 : ℝ) : WithTop ℝ) := by
    unfold distSum; rw [f2, g 2 (by norm_num), ← WithTop.coe_add]; norm_num
  have himg : ({(0, 0), (1, 0), (2, 0)} : Finset (ℕ × ℕ)).image
      (distSum (box 3 1) ω1 {(2, 0)} {(2, 0)}) = {⊤, ((1 : ℝ) : WithTop ℝ)} := by
    simp only [Finset.image_insert, Finset.image_singleton, s00, s10, s20]
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  refine ⟨top 0 (by norm_num), top 1 (by norm_num), s00, s20, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact mem_box_arcs.2 ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, Or.inl rfl⟩
  · simp only; rw [top 0 (by norm_num), top 1 (by norm_num)]; exact (WithTop.top_add _).symm
  · exact mem_box_arcs.2 ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, Or.inl rfl⟩
  · simp only; rw [g 0 (by norm_num), g 1 (by norm_num), ← WithTop.coe_add]; norm_num
  · rintro ⟨-, h⟩
    simp only at h
    rw [f2, top 1 (by norm_num), WithTop.top_add] at h
    exact WithTop.coe_ne_top h
  · unfold rankTime; rw [himg, s20]
    simp only [Finset.filter_insert, Finset.filter_singleton, lt_irrefl, ite_false,
      not_top_lt]
    rfl
  · unfold rankTime; rw [himg, s00]
    simp only [Finset.filter_insert, Finset.filter_singleton, lt_irrefl, WithTop.coe_lt_top,
      ite_true, ite_false]
    rfl

/-! ### Mechanical check of the transcription

Each `example` below applies the statement to the components of its witness: it elaborates only if
the conjuncts of `X_hyps` are exactly the hypotheses of `Paper.Statements.X`, in order (and, where
the witness includes them, the binders of the conclusion). -/

section Transcription

open Paper.Statements

example (h : def_geo.path_sum) : True := by
  obtain ⟨_, _, _, h1, h2⟩ := def_geo_path_sum_hyps
  have := h _ _ _ _ h1 h2; trivial

example (h : def_geo.dist_to_sum) : True := by
  obtain ⟨_, _, _, _, _, h1, h2, h3, h4, h5⟩ := def_geo_dist_to_sum_hyps
  have := h _ _ _ _ _ _ h1 h2 h3 h4 h5; trivial

example (h : def_geo.min_exists) : True := by
  obtain ⟨_, _, _, _, _, h1, h2, h3, h4⟩ := def_geo_min_exists_hyps
  have := h _ _ _ _ _ _ h1 h2 h3 h4; trivial

example (h : def_geo.dist_at_source) : True := by
  obtain ⟨_, _, _, h1, h2, s, hs⟩ := def_geo_dist_at_source_hyps
  have := h _ _ _ _ h1 h2 s hs; trivial

example (h : sec_geo_tight.walk_path_le) : True := by
  obtain ⟨_, _, _, _, _, h1, h2, h3, h4⟩ := sec_geo_tight_walk_path_le_hyps
  have := h _ _ _ _ _ _ h1 h2 h3 h4; trivial

example (h : sec_geo_tight.walk_bound) : True := by
  obtain ⟨_, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, hx, hy⟩ := sec_geo_tight_walk_bound_hyps
  have := (h _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6).1 hx
  have := (h _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6).2.1 hy
  have := (h _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6).2.2 hx hy; trivial

example (h : eq_geo_triangle) : True := by
  obtain ⟨_, _, _, _, h1, h2, h3, u, v, huv⟩ := eq_geo_triangle_hyps
  have := h _ _ _ _ _ h1 h2 h3 u v huv; trivial

example (h : lem_shortest.i) : True := by
  obtain ⟨_, _, _, _, _, h1, h2, h3, h4, e, he⟩ := lem_shortest_i_hyps
  have := h _ _ _ _ _ _ h1 h2 h3 h4 e he; trivial

example (h : lem_shortest.ii) : True := by
  obtain ⟨_, _, _, _, _, h1, h2, h3, h4, R, hR1, hR2⟩ := lem_shortest_ii_hyps
  have := h _ _ _ _ _ _ h1 h2 h3 h4 R hR1 hR2; trivial

example (h : lem_shortest.finite) : True := by
  obtain ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5⟩ := lem_shortest_finite_hyps
  have := h _ _ _ _ _ _ _ h1 h2 h3 h4 h5; trivial

example (h : lem_shortest.chain) : True := by
  obtain ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7⟩ := lem_shortest_chain_hyps
  have := h _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7; trivial

example (h : lem_shortest.prefix_suffix_eq) : True := by
  obtain ⟨_, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, x, hx⟩ := lem_shortest_prefix_suffix_eq_hyps
  have := h _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 x hx; trivial

example (h : lem_shortest.arcs_tight) : True := by
  obtain ⟨_, _, _, _, _, h1, h2, h3, h4, e, he⟩ := lem_shortest_arcs_tight_hyps
  have := h _ _ _ _ _ _ h1 h2 h3 h4 e he; trivial

example (h : lem_shortest.telescope) : True := by
  obtain ⟨_, _, _, _, _, h1, h2, h3, h4, R, t, hR1, hR2, hR3⟩ := lem_shortest_telescope_hyps
  have := h _ _ _ _ _ _ h1 h2 h3 h4 R t hR1 hR2 hR3; trivial

example (h : lem_shortest.upper) : True := by
  obtain ⟨_, _, _, _, _, h1, h2, h3, h4, t, ht⟩ := lem_shortest_upper_hyps
  have := h _ _ _ _ _ _ h1 h2 h3 h4 t ht; trivial

example (h : lem_shortest.lower) : True := by
  obtain ⟨_, _, _, _, h1, h2, h3, t, ht⟩ := lem_shortest_lower_hyps
  have := h _ _ _ _ _ h1 h2 h3 t ht; trivial

example (h : sec_geo_tight.subpaths_shortest) : True := by
  obtain ⟨_, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, x, hx⟩ :=
    sec_geo_tight_subpaths_shortest_hyps
  have := h _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 x hx; trivial

example (h : lem_geosystem) : True := by
  obtain ⟨_, _, _, _, h1, h2, h3, h4⟩ := lem_geosystem_hyps
  have := h _ _ _ _ _ _ h1 h2 h3 h4; trivial

example (h : lem_geosystem.feasible) : True := by
  obtain ⟨_, _, _, _, h1, h2, h3, h4⟩ := lem_geosystem_feasible_hyps
  have := h _ _ _ _ _ _ h1 h2 h3 h4; trivial

example (h : lem_geosystem.optimal_exists) : True := by
  obtain ⟨_, _, _, _, h1, h2, h3, h4, h5⟩ := lem_geosystem_optimal_exists_hyps
  have := h _ _ _ _ _ _ h1 h2 h3 h4 h5; trivial

example (h : lem_geosystem.dual) : True := by
  obtain ⟨_, _, _, _, _, h1, h2, h3, h4, h5⟩ := lem_geosystem_dual_hyps
  have := h _ _ _ _ _ _ _ h1 h2 h3 h4 h5; trivial

example (h : lem_geosystem.positive_shortest) : True := by
  obtain ⟨_, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6⟩ := lem_geosystem_positive_shortest_hyps
  have := h _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6; trivial

example (h : lem_geosystem.separator_bound) : True := by
  obtain ⟨_, _, _, _, _, h1, h2, h3, h4, h5, κ, Z, hZ1, hZ2⟩ := lem_geosystem_separator_bound_hyps
  have := h _ _ _ _ _ _ _ h1 h2 h3 h4 h5 κ Z hZ1 hZ2; trivial

example (h : lem_geosystem.menger) : True := by
  obtain ⟨_, _, _, _, _, h1, h2, h3, h4, h5⟩ := lem_geosystem_menger_hyps
  have := h _ _ _ _ _ _ _ h1 h2 h3 h4 h5; trivial

example (h : lem_geosystem.shortest) : True := by
  obtain ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, h6, κ, 𝓛, h7⟩ := lem_geosystem_shortest_hyps
  have := h _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 κ 𝓛 h7; trivial

example (h : lem_monotone.i) : True := by
  obtain ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7⟩ := lem_monotone_i_hyps
  have := h _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7; trivial

example (h : lem_monotone.ii) : True := by
  obtain ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7⟩ := lem_monotone_ii_hyps
  have := h _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7; trivial

example (h : lem_monotone.phi_tight_arc) : True := by
  obtain ⟨_, _, _, _, _, _, h1, h2, h3, h4⟩ := lem_monotone_phi_tight_arc_hyps
  have := h _ _ _ _ _ _ _ h1 h2 h3 h4; trivial

example (h : lem_monotone.psi_tight_arc) : True := by
  obtain ⟨_, _, _, _, _, _, h1, h2, h3, h4⟩ := lem_monotone_psi_tight_arc_hyps
  have := h _ _ _ _ _ _ _ h1 h2 h3 h4; trivial

example (h : lem_monotone.levels_subpath) : True := by
  obtain ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, c, R, hR, hne⟩ :=
    lem_monotone_levels_subpath_hyps
  have := h _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 c R hR hne; trivial

example (h : lem_monotone.phi_increment) : True := by
  obtain ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, c, R, hR, u, v, huv⟩ :=
    lem_monotone_phi_increment_hyps
  have := h _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 c R hR u v huv; trivial

example (h : lem_monotone.segments_linkages_acyclic) : True := by
  obtain ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7⟩ := lem_monotone_segments_linkages_acyclic_hyps
  have := h _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7; trivial

example (h : sec_gdl.params) : True := by
  obtain ⟨_, _, _, h1, h2, h3, h4⟩ := sec_gdl_params_hyps
  have := h _ _ _ h1 h2 h3 h4; trivial

example (h : sec_gdl.nA_hA_pos) : True := by
  obtain ⟨_, _, _, h1, h2, h3, h4⟩ := sec_gdl_nA_hA_pos_hyps
  have := h _ _ _ h1 h2 h3 h4; trivial

example (h : eq_gdl_ineq) : True := by
  obtain ⟨_, _, _, h1, h2, h3, h4⟩ := eq_gdl_ineq_hyps
  have := h _ _ _ h1 h2 h3 h4; trivial

example (h : sec_gdl.verify_pos) : True := by
  obtain ⟨_, _, _, h1, h2, h3, h4⟩ := sec_gdl_verify_pos_hyps
  have := h _ _ _ h1 h2 h3 h4; trivial

example (h : sec_gdl.verify_hA_ge_nA) : True := by
  obtain ⟨_, _, _, h1, h2, h3, h4⟩ := sec_gdl_verify_hA_ge_nA_hyps
  have := h _ _ _ h1 h2 h3 h4; trivial

example (h : sec_gdl.verify_L2a2) : True := by
  obtain ⟨_, _, _, h1, h2, h3, h4⟩ := sec_gdl_verify_L2a2_hyps
  have := h _ _ _ h1 h2 h3 h4; trivial

example (h : sec_gdl.verify_a_nu) : True := by
  obtain ⟨_, _, _, h1, h2, h3, h4⟩ := sec_gdl_verify_a_nu_hyps
  have := h _ _ _ h1 h2 h3 h4; trivial

example (h : sec_gdl.verify_nstar_nu) : True := by
  obtain ⟨_, _, _, h1, h2, h3, h4⟩ := sec_gdl_verify_nstar_nu_hyps
  have := h _ _ _ h1 h2 h3 h4; trivial

example (h : sec_gdl.verify_hM_nu) : True := by
  obtain ⟨_, _, _, h1, h2, h3, h4⟩ := sec_gdl_verify_hM_nu_hyps
  have := h _ _ _ h1 h2 h3 h4; trivial

example (h : sec_gdl.verify_nstar_theta) : True := by
  obtain ⟨_, _, _, h1, h2, h3, h4⟩ := sec_gdl_verify_nstar_theta_hyps
  have := h _ _ _ h1 h2 h3 h4; trivial

example (h : sec_gdl.verify_8w0) : True := by
  obtain ⟨_, _, _, h1, h2, h3, h4⟩ := sec_gdl_verify_8w0_hyps
  have := h _ _ _ h1 h2 h3 h4; trivial

set_option maxRecDepth 5000 in
example (h : thm_gdl.case2_ineq) : True := by
  obtain ⟨w, L, θ, h1, h2, h3, h4, a, b, c, d, g1, g2, g3, g4, g5⟩ := thm_gdl_case2_ineq_hyps
  have := h w L θ h1 h2 h3 h4 a b c d g1 g2 g3 g4 g5; trivial

example (h : thm_gdl) : True := by
  obtain ⟨_, _, _, p1, p2, p3, p4, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, s1, s2, s3⟩ :=
    thm_gdl_hyps
  have := h _ _ _ p1 p2 p3 p4 _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 s1 s2 s3; trivial

example (h : thm_gdl.rows) : True := by
  obtain ⟨_, _, _, p1, p2, p3, p4, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, s1, s2, s3⟩ :=
    thm_gdl_rows_hyps
  have := h _ _ _ p1 p2 p3 p4 _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 s1 s2 s3; trivial

example (h : sec_geo.gdl_applies_cogeodesic) : True := by
  obtain ⟨_, _, _, p1, p2, p3, p4, _, _, _, _, _, _, _, h1, s1, s2, s3⟩ :=
    sec_geo_gdl_applies_cogeodesic_hyps
  have := h _ _ _ p1 p2 p3 p4 _ _ _ _ _ _ _ _ h1 s1 s2 s3; trivial

example (h : thm_gdl.time) : True := by
  obtain ⟨_, _, _, p1, p2, p3, p4, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    thm_gdl_time_hyps
  have := h _ _ _ p1 p2 p3 p4 _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8; trivial

example (h : thm_gdl.case1) : True := by
  obtain ⟨_, _, _, p1, p2, p3, p4, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, s1, s2, s3,
    h8, h9, h10, h11⟩ := thm_gdl_case1_hyps
  have := h _ _ _ p1 p2 p3 p4 _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 s1 s2 s3 h8 h9 h10 h11; trivial

set_option maxRecDepth 5000 in
example (h : thm_gdl.case2_finite) : True := by
  obtain ⟨w, L, θ, p1, p2, p3, p4, G, ω, S, T, 𝒯, 𝒱, 𝒯', h1, h2, h3, h4, h5, h6, h7, h8, h9, i,
    hi⟩ := thm_gdl_case2_finite_hyps
  have := h w L θ p1 p2 p3 p4 _ G ω S T 𝒯 𝒱 𝒯' h1 h2 h3 h4 h5 h6 h7 h8 h9 i hi; trivial

example (h : thm_gdl.case2_levels) : True := by
  obtain ⟨_, _, _, p1, p2, p3, p4, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    thm_gdl_case2_levels_hyps
  have := h _ _ _ p1 p2 p3 p4 _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8; trivial

example (h : thm_gdl.case2_pairs) : True := by
  obtain ⟨_, _, _, p1, p2, p3, p4, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, i, c, hic⟩ :=
    thm_gdl_case2_pairs_hyps
  have := h _ _ _ p1 p2 p3 p4 _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 i c hic; trivial

example (h : thm_gdl.case2_acyclic) : True := by
  obtain ⟨_, _, _, p1, p2, p3, p4, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, c, e,
    g1, g2, g3, g4⟩ := thm_gdl_case2_acyclic_hyps
  have := h _ _ _ p1 p2 p3 p4 _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 c e g1 g2 g3 g4; trivial

example (h : thm_gdl.case2_outside) : True := by
  obtain ⟨_, _, _, p1, p2, p3, p4, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, c, p, hp⟩ :=
    thm_gdl_case2_outside_hyps
  have := h _ _ _ p1 p2 p3 p4 _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 c p hp; trivial

example (h : thm_gdl.case2_extend_segments) : True := by
  obtain ⟨_, _, _, p1, p2, p3, p4, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, c, p, hp,
    hem⟩ := thm_gdl_case2_extend_segments_hyps
  have := (h _ _ _ p1 p2 p3 p4 _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 c p hp).1 hem; trivial

example (h : thm_gdl.case2_extend) : True := by
  obtain ⟨_, _, _, p1, p2, p3, p4, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, c, p, hp,
    hem⟩ := thm_gdl_case2_extend_hyps
  have := (h _ _ _ p1 p2 p3 p4 _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 c p hp).1 hem; trivial

example (h : thm_gdl.case2_sub) : True := by
  obtain ⟨_, _, _, p1, p2, p3, p4, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, c, hc⟩ :=
    thm_gdl_case2_sub_hyps
  have := h _ _ _ p1 p2 p3 p4 _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 c hc; trivial

example (h : thm_gdl.conclude) : True := by
  obtain ⟨_, _, _, p1, p2, p3, p4, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    thm_gdl_conclude_hyps
  have := h _ _ _ p1 p2 p3 p4 _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9; trivial

end Transcription

end Paper.Checks
