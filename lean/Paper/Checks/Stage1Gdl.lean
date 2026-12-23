import Paper.Checks.Stage1
import Paper.Checks.GeoInst
import Paper.Checks.LibCopy

/-!
# Checks for Section 11 (`sec:stage1`) that use the distance lemmas of `Paper.Checks.GeoInst`: the
hypotheses of the `thm:gdl` step and a non-degenerate instance of the transfer step of the proof of
`thm:core`

The step `thm_core.part_core_4.gdl` needs two linkages of order `d'` (row (P4) of `tab:params`, a number
of order `2^{409}`) of tight paths with at least `θ d'^2` meeting pairs. The witness is the plain
`d' × d'` grid of `Paper.Checks.GeoInst` (arcs to the right and downwards, vertex length `1`): its rows
start on the left column and are `d_ω(S,·)`-tight, its columns end on the bottom row and are
`d_ω(·,T)`-tight, and every row meets every column, so `d'^2 ≥ θ d'^2` pairs meet. The grid is built for
the symbolic size `d'`, which is never evaluated.
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib Paper.Statements ES1 GeoAux

/-- Hypotheses of `thm_core.part_core_4.gdl`: `k = w = ℓ = 1`, the plain grid `box d' d'` with the
vertex length `1`, `S` = its left column, `T` = its bottom row, `𝒯` = its rows and `𝒱` = its columns. -/
theorem thm_core_part_core_4_gdl_hyps :
    ∃ k w ℓ : ℕ, 1 ≤ k ∧ 1 ≤ w ∧ 1 ≤ ℓ ∧
    ∃ (G : Digraph (ℕ × ℕ)) (ω : ℕ × ℕ → ℝ) (S T : Finset (ℕ × ℕ)) (𝒯 𝒱 : Finset (List (ℕ × ℕ))),
      IsVertexLength G ω ∧ S ⊆ G.verts ∧ T ⊆ G.verts ∧
      IsLinkage G 𝒯 ∧ (∀ R ∈ 𝒯, IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s) ∧
      IsLinkage G 𝒱 ∧ (∀ R ∈ 𝒱, IsPsiTightPath G ω T R ∧ ∃ t ∈ T, EndsAt R t) ∧
      𝒯.card = stage1DPrime k w ℓ ∧ 𝒱.card = stage1DPrime k w ℓ ∧
      stage1Theta k * 𝒯.card * 𝒱.card ≤ (meetPairs 𝒯 𝒱).card := by
  set d := stage1DPrime 1 1 1 with hd_def
  have hd : 1 ≤ d := one_le_stage1DPrime le_rfl
  refine ⟨1, 1, 1, le_rfl, le_rfl, le_rfl, box d d, ω1, pgLeft d, pgBottom d d, pgRows d d,
    pgCols d d, isVertexLength_one _, pgLeft_sub hd, pgBottom_sub hd, pg_rows_linkage hd,
    pg_rows_tight hd, pg_cols_linkage hd, pg_cols_tight hd, card_pgRows hd, card_pgCols hd, ?_⟩
  rw [card_pgRows hd, card_pgCols hd, card_pg_meetPairs hd hd]
  have hθ : stage1Theta 1 ≤ 1 := by unfold stage1Theta; norm_num
  have hd' : (0 : ℝ) ≤ (d : ℝ) * d := by positivity
  push_cast
  nlinarith

/-! ### A non-degenerate instance of the transfer step (part 4 of the proof of `thm:core`) -/

namespace ES1

/-- The digraph with the arcs `0 → 4 → 1` and `2 → 4 → 3`. -/
def trD : Digraph ℕ := ⟨{0, 1, 2, 3, 4}, {(0, 4), (4, 1), (2, 4), (4, 3)}, by decide, by decide⟩

/-- The pair linkages: `{[x, 4, y]}` for the pair `(x, y)`. -/
def trC (p : Fin 4 × Fin 4) : Finset (List ℕ) := {[(p.1 : ℕ), 4, (p.2 : ℕ)]}

/-- The pairs `{(0,1), (2,3)}`. -/
def trJ : Finset (Fin 4 × Fin 4) := {(0, 1), (2, 3)}

/-- The routing digraph of the instance: `0⁺ → 4 → 1⁻` and `2⁺ → 4 → 3⁻`. -/
abbrev trR : Digraph (RVert ℕ) := coreRouting trD (blockNS 4 1) trJ trC

/-- The linkages `𝒢'_{xy} = {[x⁺, 4, y⁻]}` of `D'`. -/
def trG (p : Fin 4 × Fin 4) : Finset (List (RVert ℕ)) :=
  {[RVert.plus (p.1 : ℕ), RVert.orig 4, RVert.minus (p.2 : ℕ)]}

/-- The potential `1` on start copies, `2` on original vertices, `3` on end copies. -/
def trPot : RVert ℕ → ℕ
  | RVert.plus _ => 1
  | RVert.orig _ => 2
  | RVert.minus _ => 3

theorem trNS : IsNodeSystem trD (blockNS 4 1) := by
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := isNodeSystem_blockNS (n := 4) (c := 1) (by norm_num) le_rfl
  refine ⟨h1, fun i => ⟨?_, ?_⟩, h3, h4, h5, h6⟩ <;> fin_cases i <;> decide

theorem trPL : IsPairLinkages trD {0, 1, 2, 3} (blockNS 4 1) trJ 1 trC := by
  refine ⟨le_rfl, by decide, fun p hp => ?_⟩
  have hpath : IsPath trD [(p.1 : ℕ), 4, (p.2 : ℕ)] := by
    unfold trJ at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      exact isPath_cons_cons.2 ⟨by decide, by decide, isPath_pair.2 (by decide)⟩
  have hA : (p.1 : ℕ) ∈ ({0, 1, 2, 3} : Finset ℕ) ∧ (p.2 : ℕ) ∈ ({0, 1, 2, 3} : Finset ℕ) := by
    unfold trJ at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have hvert : ∀ v ∈ ({0, 1, 2, 3} : Finset ℕ), v ∈ trD.verts := by decide
  refine ⟨⟨isLinkage_singleton hpath, ⟨fun v => [v], ?_, ?_⟩, ⟨fun v => [v], ?_, ?_⟩⟩,
    ⟨isLinkage_singleton hpath, ?_⟩, rfl, ?_⟩
  · intro v hv
    rw [trC, starts_singleton (show StartsAt [(p.1 : ℕ), 4, (p.2 : ℕ)] p.1 from rfl),
      Finset.mem_singleton] at hv
    subst hv
    exact ⟨Paper.Checks.LibCopy.isPath_singleton (hvert _ hA.1), ⟨_, hA.1, rfl⟩, rfl⟩
  · intro u hu v hv huv
    rw [trC, starts_singleton (show StartsAt [(p.1 : ℕ), 4, (p.2 : ℕ)] p.1 from rfl),
      Finset.mem_singleton] at hu hv
    exact absurd (hu.trans hv.symm) huv
  · intro v hv
    rw [trC, ends_singleton (show EndsAt [(p.1 : ℕ), 4, (p.2 : ℕ)] p.2 from rfl),
      Finset.mem_singleton] at hv
    subst hv
    exact ⟨Paper.Checks.LibCopy.isPath_singleton (hvert _ hA.2), rfl, ⟨_, hA.2, rfl⟩⟩
  · intro u hu v hv huv
    rw [trC, ends_singleton (show EndsAt [(p.1 : ℕ), 4, (p.2 : ℕ)] p.2 from rfl),
      Finset.mem_singleton] at hu hv
    exact absurd (hu.trans hv.symm) huv
  · intro Q hQ
    rw [trC, Finset.mem_singleton] at hQ
    subst hQ
    refine ⟨⟨_, ?_, rfl⟩, ⟨_, ?_, rfl⟩⟩
    · show (p.1 : ℕ) ∈ blk 1 p.1
      simpa using add_mem_blk (c := 1) (i := p.1) (t := 0) one_pos
    · show (p.2 : ℕ) ∈ blk 1 p.2
      simpa using add_mem_blk (c := 1) (i := p.2) (t := 0) one_pos
  · intro Q hQ v hv _
    rw [trC, Finset.mem_singleton] at hQ
    subst hQ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso
      have : (4 : ℕ) ∉ (blockNS 4 1).XX := by decide
      contradiction
    · exact Or.inr rfl

theorem trPot_arcs : ∀ e ∈ trR.arcs, trPot e.2 ≤ trPot e.1 + 1 := by decide

theorem trG_props : ∀ p ∈ trJ,
    IsXYLinkage trR (startCopies (trC p)) (endCopies (trC p)) (trG p) ∧ (trG p).card = 1 ∧
      ∀ Q ∈ trG p, IsShortestST trR (fun _ => 1) (startCopies (trC p)) (endCopies (trC p)) Q := by
  intro p hp
  have hpath : IsPath trR [RVert.plus (p.1 : ℕ), RVert.orig 4, RVert.minus (p.2 : ℕ)] := by
    unfold trJ at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      exact isPath_cons_cons.2 ⟨by decide, by decide, isPath_pair.2 (by decide)⟩
  have hxy : IsXYPath (startCopies (trC p)) (endCopies (trC p))
      [RVert.plus (p.1 : ℕ), RVert.orig 4, RVert.minus (p.2 : ℕ)] := by
    refine ⟨⟨_, ?_, rfl⟩, ⟨_, ?_, rfl⟩⟩
    · rw [startCopies, trC, starts_singleton (show StartsAt [(p.1 : ℕ), 4, (p.2 : ℕ)] p.1 from rfl)]
      simp
    · rw [endCopies, trC, ends_singleton (show EndsAt [(p.1 : ℕ), 4, (p.2 : ℕ)] p.2 from rfl)]
      simp
  refine ⟨⟨isLinkage_singleton hpath, fun Q hQ => ?_⟩, rfl, fun Q hQ => ?_⟩
  · rw [trG, Finset.mem_singleton] at hQ; subst hQ; exact hxy
  · rw [trG, Finset.mem_singleton] at hQ
    subst hQ
    refine isShortestST_of_potential (p := fun v => (trPot v : ℝ)) (fun u w huw => ?_) (fun s hs => ?_)
      (fun t ht => ?_) hpath hxy
    · have := trPot_arcs (u, w) huw
      have : (trPot w : ℝ) ≤ trPot u + 1 := by exact_mod_cast this
      linarith
    · rw [startCopies, Finset.mem_image] at hs
      obtain ⟨a, -, rfl⟩ := hs
      simp [trPot]
    · rw [endCopies, Finset.mem_image] at ht
      obtain ⟨a, -, rfl⟩ := ht
      rw [omegaLength_one]
      simp [trPot]

end ES1

/-- A non-degenerate instance of the hypotheses of `thm_core.part_core_4.transfer` (complementing
`thm_core_part_core_4_transfer_hyps`, which has `d' = 0`): the digraph with the arcs `0 → 4 → 1` and
`2 → 4 → 3`, four nodes `{0}, {1}, {2}, {3}`, `𝒥 = {(0,1), (2,3)}`, the pair linkages `{[0,4,1]}` and
`{[2,4,3]}` (anchored with respect to `{0,1,2,3}`), the vertex length `1`, `d' = 1`, the linkages
`𝒢'_{01} = {[0⁺, 4, 1⁻]}`, `𝒢'_{23} = {[2⁺, 4, 3⁻]}` of shortest paths of `D'` (certified by the
potential `1, 2, 3` on start copies, original vertices and end copies), and `θ = 1`: the images
`{[0,4,1]}` and `{[2,4,3]}` meet in `1 = θ d'^2` pair, so `(0,1)`, `(2,3)` form a dense pair. -/
theorem thm_core_part_core_4_transfer_hyps_dense :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (n g : ℕ) (N : NodeSystem ℕ n) (J : Finset (Fin n × Fin n))
      (C : Fin n × Fin n → Finset (List ℕ)), IsNodeSystem D N ∧ IsPairLinkages D A N J g C ∧
    ∃ (ω : RVert ℕ → ℝ) (d' : ℕ) (G' : Fin n × Fin n → Finset (List (RVert ℕ))),
      IsVertexLength (coreRouting D N J C) ω ∧
      (∀ p ∈ J, IsXYLinkage (coreRouting D N J C) (startCopies (C p)) (endCopies (C p)) (G' p) ∧
        (G' p).card = d' ∧
        ∀ Q ∈ G' p, IsShortestST (coreRouting D N J C) ω (startCopies (C p)) (endCopies (C p)) Q) ∧
    ∃ (θ : ℝ) (p p' : Fin n × Fin n), 0 < θ ∧ 0 < d' ∧
      IsDensePair J (fun q => mapPaths RVert.base (G' q)) θ d' p p' := by
  refine ⟨trD, {0, 1, 2, 3}, 4, 1, blockNS 4 1, trJ, trC, trNS, trPL, fun _ => 1, 1, trG,
    fun _ _ => one_pos, trG_props, 1, (0, 1), (2, 3), one_pos, one_pos, by decide, by decide,
    by decide, ?_⟩
  have : (meetPairs (mapPaths RVert.base (trG (0, 1))) (mapPaths RVert.base (trG (2, 3)))).card = 1 := by
    decide
  rw [this]
  norm_num

end Paper.Checks
