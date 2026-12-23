import Paper.Statements.Density
import Paper.Lib.Linkages
import Paper.Lib.Paths
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Checks for Section 6 (`sec:density`): non-vacuity witnesses on small instances

For every statement of `Paper.Statements.Density` whose hypotheses can be met by a small instance,
a theorem `Paper.Checks.<name>_hyps` exhibits an explicit instance satisfying all of its hypotheses
(the name is the statement's name with dots replaced by underscores). The statements whose
hypotheses force a large instance (`thm:density`, the steps of its proof, `cor:timed-dense`,
`cor:acyclic`) are witnessed on a grid in `Paper.Checks.DensityGrid`, `Paper.Checks.DensitySteps`,
`Paper.Checks.DensityForward` and `Paper.Checks.DensityCor`; `Paper.Checks.DensityMatch` applies
every statement to its witness, which checks that the witnessed hypotheses are exactly those of the
statement.

Instances used here:
* the parameters at `(w₀, L, δ) = (1, 3, 1)`, where `a = 6144`, `K = 2^20·3^3`,
  `ν = 1/(2^31·3^4)`, `h₁ = 2^73·3^10`, `n_* = 2^108·3^14`, `h_M = 2^142·3^18`, `γ = 2^56·3^7`,
  `ρ = 1/24` (`DensityAux.densA_v`, ...);
* a path of well-linked sets of width `1` and length `0` (one cluster, the arc `1 → 2`), entered
  along the linkage `{(0,1,2,3)}` and missed by `{(5)}` (`DensityAux.smallWL`);
* two minimal pairs with chains of cuts: `𝓡 = {(0,1)}`, `𝓠 = {(1)}` (the row arc `(0,1)` is not an
  arc of `𝓠` and raises the time), and `𝓡 = 𝓠 = {(0,1)}` (the column arc `(0,1)` raises the time);
* a windowed web with one line `(0,1,2)`, one window `{1}` and one crosser `(1)`.

All witnesses fix the vertex type (`ℕ`).
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib

namespace DensityAux

/-! ### Parameters at `(w₀, L, δ) = (1, 3, 1)` -/

theorem densA_v : densA 1 3 1 = 6144 := by unfold densA; norm_num
theorem densK_v : densK 1 3 1 = 2 ^ 20 * 3 ^ 3 := by unfold densK; rw [densA_v]; norm_num
theorem densEps_v : densEps 1 3 1 = 1 / 6144 := by unfold densEps; rw [densA_v]
theorem densNu_v : densNu 1 3 1 = 1 / (2 ^ 31 * 3 ^ 4) := by
  unfold densNu; rw [densEps_v, densK_v]; norm_num
theorem densH1_v : densH1 1 3 1 = 2 ^ 73 * 3 ^ 10 := by
  unfold densH1; rw [densNu_v]; norm_num
theorem densNStar_v : densNStar 1 3 1 = 2 ^ 108 * 3 ^ 14 := by
  unfold densNStar; rw [densH1_v, densNu_v]; norm_num
theorem densHM_v : densHM 1 3 1 = 2 ^ 142 * 3 ^ 18 := by
  unfold densHM; rw [densNStar_v, densNu_v]; norm_num
theorem densGamma_v : densGamma 1 3 1 = 2 ^ 56 * 3 ^ 7 := by
  unfold densGamma; rw [densK_v, densNu_v]; norm_num
theorem densRho_v : densRho 1 3 = 1 / 24 := by unfold densRho; norm_num
theorem isDensDelta_one : IsDensDelta 1 := ⟨one_pos, 1, by norm_num⟩

/-- At `δ = 1/2` the first term of the maximum defining `a` is still the smaller one. -/
theorem densA_half : densA 1 3 (1 / 2) = 6144 := by unfold densA; norm_num
/-- `IsDensDelta` holds for `1/N`, `N ≥ 1`. -/
theorem isDensDelta_inv (N : ℕ) (hN : 1 ≤ N) : IsDensDelta (1 / (N : ℝ)) :=
  ⟨by positivity, N, by simp⟩
/-- `IsDensDelta` fails for `δ = 2/3` (`1/δ = 3/2` is not an integer). -/
theorem not_isDensDelta_two_thirds : ¬ IsDensDelta (2 / 3) := by
  rintro ⟨-, N, hN⟩
  have h : (N : ℝ) * 2 = 3 := by rw [← hN]; norm_num
  have h' : N * 2 = 3 := by exact_mod_cast h
  omega

/-! ### Paths and linkages of small digraphs -/

variable {V : Type} [DecidableEq V]

/-- A non-empty list without repetitions is a path of the digraph it forms. -/
theorem isPath_listGraph_self {Q : List V} (hne : Q ≠ []) (hnd : Q.Nodup) :
    IsPath (listGraph Q) Q := by
  refine ⟨?_, hnd⟩
  rw [isWalk_iff_listArcs]
  refine ⟨hne, fun v hv => mem_listGraph_verts.2 hv, fun e he => mem_listGraph_arcs.2 ⟨he, ?_⟩⟩
  have h1 := (mem_listArcs.1 he).sublist.nodup hnd
  simpa using h1

/-- A non-empty member without repetitions of a family is a path of the digraph of the family. -/
theorem isPath_linkGraph_of_mem {R : Finset (List V)} {Q : List V} (hQ : Q ∈ R) (hne : Q ≠ [])
    (hnd : Q.Nodup) : IsPath (linkGraph R) Q :=
  isPath_linkGraph hQ (isPath_listGraph_self hne hnd)

omit [DecidableEq V] in
/-- A digraph with a strictly increasing potential along its arcs is acyclic. -/
theorem isAcyclic_of_potential (D : Digraph V) (f : V → ℕ) (hf : ∀ e ∈ D.arcs, f e.1 < f e.2) :
    IsAcyclic D := by
  rintro C ⟨hlen, hP, a, b, ha, hb, hab⟩
  have hch : C.IsChain (fun u v => f u < f v) :=
    List.IsChain.imp (fun u v h => hf (u, v) h) hP.1.2.2
  have hpw : C.Pairwise (fun u v => f u < f v) := hch.pairwise
  obtain ⟨b', C', rfl⟩ : ∃ b' C', C = b' :: C' := by
    cases C with
    | nil => simp at hlen
    | cons x xs => exact ⟨x, xs, rfl⟩
  simp only [List.head?_cons, Option.some.injEq] at hb
  subst hb
  have haC' : a ∈ C' := by
    have hne : C' ≠ [] := by rintro rfl; simp at hlen
    rw [List.getLast?_cons, List.getLast?_eq_some_getLast hne] at ha
    simp only [Option.getD_some, Option.some.injEq] at ha
    rw [← ha]; exact List.getLast_mem hne
  have h1 : f b' < f a := List.rel_of_pairwise_cons hpw haC'
  have h2 := hf _ hab
  simp only at h2
  omega

/-- A family of paths that are subpaths of themselves consists of subpaths of distinct members of
itself. -/
theorem subpathsOfDistinct_self (R : Finset (List V)) (h : ∀ P ∈ R, IsSubpath P P) :
    SubpathsOfDistinct R R :=
  ⟨id, fun P hP => ⟨hP, h P hP⟩, Set.injOn_id _⟩

/-! ### A path of well-linked sets of width `1` and length `0` -/

/-- One cluster `S₀ = (1, 2)` with `A(S₀) = {1}` and `B(S₀) = {2}`. -/
def smallWL : WLData ℕ where
  S := fun _ => listGraph [1, 2]
  A := fun _ => {1}
  B := fun _ => {2}
  P := fun _ => ∅

theorem wellLinked_small : WellLinkedTo (listGraph [1, 2]) {1} {2} := by
  intro X' hX' Y' hY' hc
  rcases Finset.subset_singleton_iff.1 hX' with rfl | rfl <;>
    rcases Finset.subset_singleton_iff.1 hY' with rfl | rfl
  · exact ⟨∅, isXYLinkage_empty, rfl⟩
  · simp at hc
  · simp at hc
  · refine ⟨{[1, 2]}, ⟨isLinkage_singleton (isPath_listGraph_self (by simp) (by simp)), ?_⟩, rfl⟩
    intro Q hQ
    rw [Finset.mem_singleton] at hQ; subst hQ
    exact ⟨⟨1, by simp, rfl⟩, ⟨2, by simp, rfl⟩⟩

theorem isWLPath_small (F : Digraph ℕ) (hF : (listGraph [1, 2]).IsSubgraph F) :
    IsWLPath F smallWL 1 0 0 := by
  refine ⟨le_rfl, le_rfl, fun i _ _ => hF, fun i j _ hi _ hj hij => by omega,
    fun i _ _ => ⟨by simp [smallWL], by simp [smallWL], by simp [smallWL], rfl, rfl,
      wellLinked_small⟩, fun i j _ hi => by omega, fun i _ hi => by omega⟩

theorem part_small : (smallWL.part 0 0).verts = {1, 2} := by
  simp [WLData.part, smallWL, Digraph.union, Digraph.biUnion, linkGraph]

/-- The linkage `𝓧` of the small instance: one path through the cluster. -/
def smallX : Finset (List ℕ) := {[0, 1, 2, 3]}
/-- A larger linkage `𝓧' ⊇ 𝓧`. -/
def smallX' : Finset (List ℕ) := {[0, 1, 2, 3], [6]}
/-- The linkage `𝓨` of the small instance: one path missing the cluster. -/
def smallY : Finset (List ℕ) := {[5]}
/-- A larger linkage `𝓨' ⊇ 𝓨`. -/
def smallY' : Finset (List ℕ) := {[5], [6]}
/-- The digraph of the small instance. -/
def smallG : Digraph ℕ := linkGraph {[0, 1, 2, 3], [5], [6]}

theorem cluster_sub_smallG : (listGraph [1, 2]).IsSubgraph smallG :=
  IsSubgraph.trans (listGraph_isSubgraph_of_infix (by decide : [1, 2] <:+: [0, 1, 2, 3]))
    (listGraph_isSubgraph_linkGraph (by simp))

theorem isLinkage_smallX : IsLinkage smallG smallX :=
  isLinkage_singleton (isPath_linkGraph_of_mem (by simp) (by simp) (by simp))

theorem isLinkage_smallY : IsLinkage smallG smallY :=
  isLinkage_singleton (isPath_linkGraph_of_mem (by simp) (by simp) (by simp))

theorem isLinkage_smallX' : IsLinkage smallG smallX' :=
  IsLinkage.insert (isLinkage_singleton (isPath_linkGraph_of_mem (by simp) (by simp) (by simp)))
    (isPath_linkGraph_of_mem (by simp) (by simp) (by simp)) (by decide)

theorem isLinkage_smallY' : IsLinkage smallG smallY' :=
  IsLinkage.insert (isLinkage_singleton (isPath_linkGraph_of_mem (by simp) (by simp) (by simp)))
    (isPath_linkGraph_of_mem (by simp) (by simp) (by simp)) (by decide)

theorem enteredD1_small : EnteredD1 smallWL 1 0 0 smallX :=
  ⟨⟨smallX, subset_rfl, rfl, by intro P hP; simp [smallX] at hP; subst hP; decide⟩,
   ⟨smallX, subset_rfl, rfl, by intro P hP; simp [smallX] at hP; subst hP; decide⟩⟩

theorem enteredD2_small : EnteredD2 smallWL 0 0 smallX := by
  rw [EnteredD2, part_small]
  refine ⟨?_, ?_⟩
  · intro P hP c hc u hu
    simp only [smallX, Finset.mem_singleton] at hP
    simp only [smallWL, Finset.mem_singleton] at hc
    subst hP hc
    have hm := Precedes.mem_left hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> revert hu <;> decide
  · intro P hP c hc u hu
    simp only [smallX, Finset.mem_singleton] at hP
    simp only [smallWL, Finset.mem_singleton] at hc
    subst hP hc
    have hm := Precedes.mem_right hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> revert hu <;> decide

theorem missedD3_small : MissedD3 smallWL 1 0 0 smallY := by
  rw [MissedD3, part_small]; decide

theorem isEnteredMissed_small : IsEnteredMissed smallWL 1 0 0 smallX smallY :=
  ⟨enteredD1_small, enteredD2_small, missedD3_small⟩

/-- In the small instance, (D1) fails for `𝓨` (no path of `𝓨` meets `A(S₀)`), so the path is not
entered along `𝓨`. -/
theorem not_enteredD1_smallY : ¬ EnteredD1 smallWL 1 0 0 smallY := by
  rintro ⟨⟨X₁, hX₁, hc, hP⟩, -⟩
  rcases Finset.subset_singleton_iff.1 hX₁ with rfl | rfl
  · simp at hc
  · have := hP [5] (by simp); simp [smallWL] at this

/-- In the small instance, (D3) fails for `𝓧` (its only path meets the cluster). -/
theorem not_missedD3_smallX : ¬ MissedD3 smallWL 1 0 0 smallX := by
  rw [MissedD3, part_small]; decide

end DensityAux

open DensityAux

/-! ### Parameter statements (lines 4829-4860): hypotheses `w₀ ≥ 1`, `L ≥ 3`, `IsDensDelta δ` -/

/-- Hypotheses of `eq_dense_params.closed_forms` at `(1, 3, 1)`. -/
theorem eq_dense_params_closed_forms_hyps :
    ∃ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 ∧ 3 ≤ L ∧ IsDensDelta δ := ⟨1, 3, 1, le_rfl, le_rfl, isDensDelta_one⟩
/-- Hypotheses of `sec_density.a_integer`. -/
theorem sec_density_a_integer_hyps :
    ∃ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 ∧ 3 ≤ L ∧ IsDensDelta δ := eq_dense_params_closed_forms_hyps
/-- Hypotheses of `sec_density.params_pos_int`. -/
theorem sec_density_params_pos_int_hyps :
    ∃ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 ∧ 3 ≤ L ∧ IsDensDelta δ := eq_dense_params_closed_forms_hyps
/-- Hypotheses of `sec_density.params_poly`. -/
theorem sec_density_params_poly_hyps :
    ∃ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 ∧ 3 ≤ L ∧ IsDensDelta δ := eq_dense_params_closed_forms_hyps
/-- Hypotheses of `sec_density.eps_le_delta`. -/
theorem sec_density_eps_le_delta_hyps :
    ∃ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 ∧ 3 ≤ L ∧ IsDensDelta δ := eq_dense_params_closed_forms_hyps
/-- Hypotheses of `sec_density.eps_le_rho`. -/
theorem sec_density_eps_le_rho_hyps :
    ∃ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 ∧ 3 ≤ L ∧ IsDensDelta δ := eq_dense_params_closed_forms_hyps
/-- Hypotheses of `sec_density.K_eps_nu`. -/
theorem sec_density_K_eps_nu_hyps :
    ∃ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 ∧ 3 ≤ L ∧ IsDensDelta δ := eq_dense_params_closed_forms_hyps
/-- Hypotheses of `eq_nstar`. -/
theorem eq_nstar_hyps :
    ∃ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 ∧ 3 ≤ L ∧ IsDensDelta δ := eq_dense_params_closed_forms_hyps
/-- Hypotheses of `sec_density.params_at_facts` (at `(w', L, δ') = (1, 3, 1)`). -/
theorem sec_density_params_at_facts_hyps :
    ∃ (w' L : ℕ) (δ' : ℝ), 1 ≤ w' ∧ 3 ≤ L ∧ IsDensDelta δ' := eq_dense_params_closed_forms_hyps

/-! ### `rem:dense-D` (lines 4879-4899) -/

/-- Hypotheses of `item_dense_superset.named_paths`. -/
theorem item_dense_superset_named_paths_hyps :
    ∃ (F G : Digraph ℕ) (p : WLData ℕ) (w a b : ℕ) (X X' : Finset (List ℕ)),
      IsWLPath F p w a b ∧ IsLinkage G X ∧ IsLinkage G X' ∧ X ⊆ X' :=
  ⟨smallG, smallG, smallWL, 1, 0, 0, smallX, smallX', isWLPath_small _ cluster_sub_smallG,
    isLinkage_smallX, isLinkage_smallX', by decide⟩

/-- Hypotheses of `item_dense_superset.D1_D2`. -/
theorem item_dense_superset_D1_D2_hyps :
    ∃ (F G : Digraph ℕ) (p : WLData ℕ) (w a b : ℕ) (X X' : Finset (List ℕ)),
      IsWLPath F p w a b ∧ IsLinkage G X ∧ IsLinkage G X' ∧ X ⊆ X' ∧ EnteredD1 p w a b X :=
  ⟨smallG, smallG, smallWL, 1, 0, 0, smallX, smallX', isWLPath_small _ cluster_sub_smallG,
    isLinkage_smallX, isLinkage_smallX', by decide, enteredD1_small⟩

/-- Hypotheses of `item_dense_superset.D3`. -/
theorem item_dense_superset_D3_hyps :
    ∃ (F G : Digraph ℕ) (p : WLData ℕ) (w a b : ℕ) (Y Y' : Finset (List ℕ)),
      IsWLPath F p w a b ∧ IsLinkage G Y ∧ IsLinkage G Y' ∧ Y ⊆ Y' ∧ MissedD3 p w a b Y :=
  ⟨smallG, smallG, smallWL, 1, 0, 0, smallY, smallY', isWLPath_small _ cluster_sub_smallG,
    isLinkage_smallY, isLinkage_smallY', by decide, missedD3_small⟩

/-- Hypotheses of `item_dense_superset`. -/
theorem item_dense_superset_hyps :
    ∃ (F G : Digraph ℕ) (p : WLData ℕ) (w a b : ℕ) (X X' Y Y' : Finset (List ℕ)),
      IsWLPath F p w a b ∧ IsLinkage G X ∧ IsLinkage G X' ∧ X ⊆ X' ∧
      IsLinkage G Y ∧ IsLinkage G Y' ∧ Y ⊆ Y' ∧ IsEnteredMissed p w a b X Y :=
  ⟨smallG, smallG, smallWL, 1, 0, 0, smallX, smallX', smallY, smallY',
    isWLPath_small _ cluster_sub_smallG, isLinkage_smallX, isLinkage_smallX', by decide,
    isLinkage_smallY, isLinkage_smallY', by decide, isEnteredMissed_small⟩

/-- Hypotheses of `item_dense_superset.sub`: `𝓣 = 𝓧'`, `𝓣' = 𝓧`, `𝓥 = 𝓨`, the path in
`D(𝓣' ∪ 𝓥)`. -/
theorem item_dense_superset_sub_hyps :
    ∃ (D : Digraph ℕ) (T T' C : Finset (List ℕ)) (p : WLData ℕ) (w a b : ℕ),
      IsLinkage D T ∧ IsLinkage D C ∧ T' ⊆ T ∧ IsWLPath (linkGraph (T' ∪ C)) p w a b ∧
      (IsEnteredMissed p w a b T' C ∨ IsEnteredMissed p w a b C T') :=
  ⟨smallG, smallX', smallX, smallY, smallWL, 1, 0, 0, isLinkage_smallX', isLinkage_smallY,
    by decide,
    isWLPath_small _ (IsSubgraph.trans
      (listGraph_isSubgraph_of_infix (by decide : [1, 2] <:+: [0, 1, 2, 3]))
      (listGraph_isSubgraph_linkGraph (by decide))),
    Or.inl isEnteredMissed_small⟩

/-- Hypotheses of `item_dense_extension`: `φ` appends the vertex `4` to the path of `𝓧`, `ψ`
prepends the vertex `6` to the path of `𝓨`. -/
theorem item_dense_extension_hyps :
    ∃ (F G G' : Digraph ℕ) (p : WLData ℕ) (w a b : ℕ) (X Y : Finset (List ℕ))
      (φ ψ : List ℕ → List ℕ),
      IsWLPath F p w a b ∧ IsLinkage G X ∧ IsLinkage G Y ∧
      (∀ P ∈ X, IsPath G' (φ P)) ∧ (∀ P ∈ Y, IsPath G' (ψ P)) ∧
      (∀ P ∈ X, ∀ P' ∈ X, P ≠ P' → Disjoint (φ P).toFinset (φ P').toFinset) ∧
      (∀ P ∈ Y, ∀ P' ∈ Y, P ≠ P' → Disjoint (ψ P).toFinset (ψ P').toFinset) ∧
      (∀ P ∈ X, P <:+: φ P) ∧ (∀ P ∈ Y, P <:+: ψ P) ∧
      (∀ P ∈ X, ∀ v ∈ φ P, v ∉ P → v ∉ (p.part a b).verts) ∧
      (∀ P ∈ Y, ∀ v ∈ ψ P, v ∉ P → v ∉ (p.part a b).verts) := by
  refine ⟨smallG, smallG, linkGraph {[0, 1, 2, 3, 4], [6, 5]}, smallWL, 1, 0, 0, smallX, smallY,
    fun P => P ++ [4], fun P => 6 :: P, isWLPath_small _ cluster_sub_smallG, isLinkage_smallX,
    isLinkage_smallY, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP; simp only [smallX, Finset.mem_singleton] at hP; subst hP
    exact isPath_linkGraph_of_mem (by decide) (by simp) (by decide)
  · intro P hP; simp only [smallY, Finset.mem_singleton] at hP; subst hP
    exact isPath_linkGraph_of_mem (by decide) (by simp) (by decide)
  · intro P hP P' hP' hne; simp only [smallX, Finset.mem_singleton] at hP hP'; subst hP hP'
    exact absurd rfl hne
  · intro P hP P' hP' hne; simp only [smallY, Finset.mem_singleton] at hP hP'; subst hP hP'
    exact absurd rfl hne
  · intro P hP; simp only [smallX, Finset.mem_singleton] at hP; subst hP; decide
  · intro P hP; simp only [smallY, Finset.mem_singleton] at hP; subst hP; decide
  · intro P hP; simp only [smallX, Finset.mem_singleton] at hP; subst hP
    rw [part_small]; decide
  · intro P hP; simp only [smallY, Finset.mem_singleton] at hP; subst hP
    rw [part_small]; decide

/-- Hypotheses of `item_dense_ends`. -/
theorem item_dense_ends_hyps :
    ∃ (F G : Digraph ℕ) (p : WLData ℕ) (w a b : ℕ) (X : Finset (List ℕ)),
      IsWLPath F p w a b ∧ IsLinkage G X ∧ EnteredD1 p w a b X ∧ EnteredD2 p a b X :=
  ⟨smallG, smallG, smallWL, 1, 0, 0, smallX, isWLPath_small _ cluster_sub_smallG,
    isLinkage_smallX, enteredD1_small, enteredD2_small⟩

/-- Hypotheses of `item_dense_ends.ne`. -/
theorem item_dense_ends_ne_hyps :
    ∃ (F : Digraph ℕ) (p : WLData ℕ) (w a b : ℕ) (c c' : ℕ),
      IsWLPath F p w a b ∧ c ∈ p.A a ∧ c' ∈ p.B b :=
  ⟨smallG, smallWL, 1, 0, 0, 1, 2, isWLPath_small _ cluster_sub_smallG, by decide, by decide⟩

/-- Hypotheses of `item_dense_ends.precedes`. -/
theorem item_dense_ends_precedes_hyps :
    ∃ (F G : Digraph ℕ) (p : WLData ℕ) (w a b : ℕ) (X : Finset (List ℕ)) (P : List ℕ) (c c' : ℕ),
      IsWLPath F p w a b ∧ IsLinkage G X ∧ EnteredD1 p w a b X ∧ EnteredD2 p a b X ∧ P ∈ X ∧
      c ∈ P ∧ c ∈ p.A a ∧ c' ∈ P ∧ c' ∈ p.B b :=
  ⟨smallG, smallG, smallWL, 1, 0, 0, smallX, [0, 1, 2, 3], 1, 2,
    isWLPath_small _ cluster_sub_smallG, isLinkage_smallX, enteredD1_small, enteredD2_small,
    by decide, by decide, by decide, by decide, by decide⟩

/-- Hypotheses of `item_dense_ends.disjoint`. -/
theorem item_dense_ends_disjoint_hyps :
    ∃ (G : Digraph ℕ) (P : List ℕ) (c c' : ℕ), IsPath G P ∧ Precedes P c c' :=
  ⟨smallG, [0, 1, 2, 3], 1, 2, isPath_linkGraph_of_mem (by decide) (by simp) (by decide),
    by decide⟩

/-! ### Generic steps of the proof of `thm:density` -/

/-- Hypotheses of `thm_density.breaks_block` (`ρ = 1`, all weights `1/2`, `K = 4`). -/
theorem thm_density_breaks_block_hyps :
    ∃ (ρ : ℝ) (m : ℕ → ℝ) (K : ℕ), 0 < ρ ∧ ∀ i ∈ Finset.Icc 1 K, 0 ≤ m i :=
  ⟨1, fun _ => 1 / 2, 4, one_pos, fun _ _ => by norm_num⟩

/-- Hypotheses of `thm_density.ranges`. -/
theorem thm_density_ranges_hyps :
    ∃ (ρ : ℝ) (m : ℕ → ℝ) (K : ℕ), 0 < ρ ∧ ∀ i ∈ Finset.Icc 1 K, 0 ≤ m i :=
  thm_density_breaks_block_hyps

/-- Evaluation of the greedy scan (lines 5003-5005): with `ρ = 1` and all weights `1/2`, the breaks
among the slots `1, …, 4` are `2` and `4`. -/
theorem greedyBreaks_eval : thm_density.greedyBreaks 1 (fun _ => 1 / 2) 4 = {2, 4} := by
  simp only [thm_density.greedyBreaks, thm_density.greedyScan]
  norm_num
  decide

/-- Evaluation: with weights `1/4, 1, 0, 1/2, 1/2` and `ρ = 1`, the breaks are `2` and `5`. -/
theorem greedyBreaks_eval' :
    thm_density.greedyBreaks 1 (fun i => if i = 1 then 1 / 4 else if i = 2 then 1 else
      if i = 3 then 0 else 1 / 2) 5 = {2, 5} := by
  simp only [thm_density.greedyBreaks, thm_density.greedyScan]
  norm_num
  decide

/-- Evaluation of the ranges (line 5011): with breaks `{2, 4}` among `1, …, 4`, the ranges are the
runs `{1}` and `{3}`. -/
theorem runRanges_eval : thm_density.runRanges 4 {2, 4} = {(1, 1), (3, 3)} := by decide

/-- Evaluation: with breaks `{2, 5}` among `1, …, 6`, the ranges are `{1}`, `{3, 4}` and `{6}`. -/
theorem runRanges_eval' : thm_density.runRanges 6 {2, 5} = {(1, 1), (3, 4), (6, 6)} := by decide

/-- Evaluation: with no break, the only range is `[1, K]`. -/
theorem runRanges_eval_nobreak : thm_density.runRanges 5 ∅ = {(1, 5)} := by decide

/-- Evaluation of the blocks (line 5006): with breaks `{2, 5}`, the block of `5` is `{3, 4, 5}` and
the block of `2` is `{1, 2}`. -/
theorem breakBlock_eval : thm_density.breakBlock {2, 5} 5 = {3, 4, 5} ∧
    thm_density.breakBlock {2, 5} 2 = {1, 2} := by decide

namespace DensityAux

/-- A windowed web with one line `(0, 1, 2)`, one window `{1}` and one crosser `(1)`. -/
def smallW : WindowedWeb ℕ where
  A := {[0, 1, 2]}
  K := 1
  I := fun _ => {1}
  Q := fun _ => {[1]}

/-- The digraph of `smallW`. -/
def smallWD : Digraph ℕ := linkGraph {[0, 1, 2]}

theorem isWindowedWeb_smallW : IsWindowedWeb smallWD smallW := by
  refine ⟨isLinkage_singleton (isPath_linkGraph_of_mem (by decide) (by simp) (by decide)),
    fun k _ => by simp only [smallW]; decide, fun k hk k' hk' hne => ?_,
    fun k _ => ⟨?_, by simp only [smallW]; decide⟩, fun a ha k _ => ?_,
    fun a ha k hk k' hk' hlt => ?_⟩
  · simp only [WindowedWeb.windows, smallW, Finset.mem_Icc] at hk hk'; omega
  · exact isLinkage_singleton ⟨isWalk_singleton (by decide), by simp⟩
  · simp only [smallW, Finset.mem_singleton] at ha; subst ha
    exact ⟨[0], [2], rfl⟩
  · simp only [WindowedWeb.windows, smallW, Finset.mem_Icc] at hk hk'; omega

end DensityAux

/-- Hypotheses of `thm_density.cover_chains`. -/
theorem thm_density_cover_chains_hyps :
    ∃ (D : Digraph ℕ) (W : WindowedWeb ℕ) (w0 k : ℕ) (Ycal : Finset (List ℕ)) (y ν : ℝ)
      (ord : List (List ℕ)),
      1 ≤ w0 ∧ IsWindowedWeb D W ∧ k ∈ W.windows ∧ Ycal ⊆ W.A ∧ (Ycal.card : ℝ) ≤ y ∧ 0 < y ∧
      0 < ν ∧ ord.Nodup ∧ ord.toFinset = W.Q k :=
  ⟨smallWD, smallW, 1, 1, {[0, 1, 2]}, 1, 1, [[1]], le_rfl, isWindowedWeb_smallW, by decide,
    subset_rfl, by simp, one_pos, one_pos, by simp, by decide⟩

/-- Hypotheses of `thm_density.uncovered`. -/
theorem thm_density_uncovered_hyps :
    ∃ (D : Digraph ℕ) (W : WindowedWeb ℕ) (w0 k : ℕ) (Ycal : Finset (List ℕ)) (y ν rB : ℝ)
      (ord : List (List ℕ)),
      1 ≤ w0 ∧ IsWindowedWeb D W ∧ k ∈ W.windows ∧ Ycal ⊆ W.A ∧ (Ycal.card : ℝ) ≤ y ∧ 0 < y ∧
      0 < ν ∧ ord.Nodup ∧ ord.toFinset = W.Q k ∧ ((W.Q k).card : ℝ) ≤ rB :=
  ⟨smallWD, smallW, 1, 1, {[0, 1, 2]}, 1, 1, 1, [[1]], le_rfl, isWindowedWeb_smallW, by decide,
    subset_rfl, by simp, one_pos, one_pos, by simp, by decide, by simp [smallW]⟩

/-- Evaluation of the pruned sets of `lem:prune` and of the covering process on `smallW`: the
crosser `(1)` meets the line, `Y⁻((1)) = Y((1)) = {(0,1,2)}`, and the covering with threshold
`νy/16 = 1/16` records it. -/
theorem greedyCover_smallW :
    thm_density.greedyCover (1 * 1 / 16) (DensityAux.smallW.pruned 1 1 {[0, 1, 2]}) [[1]] =
      ({[0, 1, 2]}, [([1], {[0, 1, 2]})]) := by
  have hp : DensityAux.smallW.pruned 1 1 {[0, 1, 2]} [1] = {[0, 1, 2]} := by decide
  simp only [thm_density.greedyCover, List.foldl, thm_density.coverStep, hp]
  norm_num

/-! ### Small minimal pairs with chains of cuts (for the steps of `cor:timed-dense`) -/

namespace DensityAux

/-- First minimal pair: the row `(0, 1)` and the column `(1)`. -/
def mpR : Finset (List ℕ) := {[0, 1]}
/-- The column of the first minimal pair. -/
def mpQ : Finset (List ℕ) := {[1]}
/-- The digraph of the first minimal pair. -/
def mpD : Digraph ℕ := linkGraph {[0, 1], [1]}
/-- A chain of cuts of the residual digraph of `mpR` and `D(mpQ)`:
`∅ ⊆ {0⁺, 0⁻} ⊆ V(𝓝)`. -/
def mpΩ : ℕ → Finset (ℕ × Bool) := fun i =>
  if i = 0 then ∅ else if i = 1 then {(0, true), (0, false)}
  else {(0, true), (0, false), (1, true), (1, false)}

theorem isMinimalPair_mp : IsMinimalPair mpD mpR mpQ := by
  refine ⟨isLinkage_singleton (isPath_linkGraph_of_mem (by decide) (by simp) (by decide)),
    isLinkage_singleton (isPath_linkGraph_of_mem (by decide) (by simp) (by decide)), ?_⟩
  intro e he _ ⟨L, hL, hc⟩
  have key : ∀ e ∈ (linkGraph mpR).arcs, e = (0, 1) := by decide
  have he' : e = (0, 1) := key e he
  subst he'
  have harcs : ((linkUnion mpR (linkGraph mpQ)).deleteArc (0, 1)).arcs = ∅ := by decide
  have hst : starts mpR = {0} := by decide
  have hen : ends mpR = {1} := by decide
  obtain ⟨P, hP⟩ : L.Nonempty := Finset.card_pos.1 (by rw [hc]; decide)
  have hpath := hL.1.1 P hP
  obtain ⟨⟨x, hx, hsx⟩, ⟨y, hy, hey⟩⟩ := hL.2 P hP
  rw [hst, Finset.mem_singleton] at hx
  rw [hen, Finset.mem_singleton] at hy
  subst hx hy
  match P, hpath, hsx, hey with
  | [], hp, _, _ => exact absurd rfl hp.1.1
  | [z], _, hs, he => simp [StartsAt, EndsAt] at hs he; omega
  | z :: z' :: _, hp, _, _ =>
    have := hp.1.2.2
    rw [List.isChain_cons_cons] at this
    rw [harcs] at this
    simp at this

theorem isCutChain_mp : IsCutChain mpR (linkGraph mpQ) 2 mpΩ := by
  unfold IsCutChain IsCut Leaves; decide

theorem separatesRowArcs_mp : SeparatesRowArcs mpR (linkGraph mpQ) 2 mpΩ := by
  unfold SeparatesRowArcs; decide

theorem isSubpath_01 : IsSubpath [0, 1] [0, 1] := ⟨0, 1, by simp, Or.inr (by decide), by decide⟩
theorem isSubpath_1 : IsSubpath [1] [1] := ⟨1, 1, by simp, Or.inl rfl, by decide⟩
theorem isSubpath_01_0 : IsSubpath [0, 1] [0] := ⟨0, 0, by simp, Or.inl rfl, by decide⟩

theorem subpaths_mpR : SubpathsOfDistinct mpR mpR :=
  subpathsOfDistinct_self _ (by intro P hP; simp [mpR] at hP; subst hP; exact isSubpath_01)
theorem subpaths_mpQ : SubpathsOfDistinct mpQ mpQ :=
  subpathsOfDistinct_self _ (by intro P hP; simp [mpQ] at hP; subst hP; exact isSubpath_1)

/-- Second minimal pair: the row and the column are both `(0, 1)` (so `𝓡` is trivially
`𝓠`-minimal), and the column arc `(0, 1)` raises the time. -/
def mp2R : Finset (List ℕ) := {[0, 1]}
/-- The digraph of the second minimal pair. -/
def mp2D : Digraph ℕ := linkGraph {[0, 1]}
/-- A chain of cuts of the residual digraph of `mp2R` and `D(mp2R)`: `∅ ⊆ {0⁺, 0⁻, 1⁻} ⊆ V(𝓝)`. -/
def mp2Ω : ℕ → Finset (ℕ × Bool) := fun i =>
  if i = 0 then ∅ else if i = 1 then {(0, true), (0, false), (1, false)}
  else {(0, true), (0, false), (1, true), (1, false)}

theorem isMinimalPair_mp2 : IsMinimalPair mp2D mp2R mp2R := by
  refine ⟨isLinkage_singleton (isPath_linkGraph_of_mem (by decide) (by simp) (by decide)),
    isLinkage_singleton (isPath_linkGraph_of_mem (by decide) (by simp) (by decide)), ?_⟩
  intro e he hne; exact absurd he hne

theorem isCutChain_mp2 : IsCutChain mp2R (linkGraph mp2R) 2 mp2Ω := by
  unfold IsCutChain IsCut Leaves; decide

theorem separatesRowArcs_mp2 : SeparatesRowArcs mp2R (linkGraph mp2R) 2 mp2Ω := by
  unfold SeparatesRowArcs; decide

/-- The time of `cor:timed-dense` on the second minimal pair: `t(0) = 1`. -/
theorem tm_mp2_0 : cor_timed_dense.tm mp2R mp2R 2 mp2Ω 0 = 1 := by
  have h : cor_timed_dense.time 2 mp2Ω (residual mp2R (linkGraph mp2R)).verts 0 = 1 := by
    unfold cor_timed_dense.time
    apply le_antisymm
    · exact Nat.sInf_le (by decide)
    · refine le_csInf ⟨1, by decide⟩ fun i hi => ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · revert hi; decide
      · exact hi'
  simp [cor_timed_dense.tm, h]

/-- The time of `cor:timed-dense` on the second minimal pair: `t(1) = 2`. -/
theorem tm_mp2_1 : cor_timed_dense.tm mp2R mp2R 2 mp2Ω 1 = 2 := by
  have h : cor_timed_dense.time 2 mp2Ω (residual mp2R (linkGraph mp2R)).verts 1 = 2 := by
    unfold cor_timed_dense.time
    apply le_antisymm
    · exact Nat.sInf_le (by decide)
    · refine le_csInf ⟨2, by decide⟩ fun i hi => ?_
      rcases i with _ | _ | i
      · revert hi; decide
      · revert hi; decide
      · omega
  simp [cor_timed_dense.tm, h]

end DensityAux

/-! ### Steps of the proof of `cor:timed-dense` -/

/-- Hypotheses of `cor_timed_dense.linkages`. -/
theorem cor_timed_dense_linkages_hyps :
    ∃ (D : Digraph ℕ) (Q R T C : Finset (List ℕ)),
      IsMinimalPair D R Q ∧ SubpathsOfDistinct T R ∧ SubpathsOfDistinct C Q :=
  ⟨mpD, mpQ, mpR, mpR, mpQ, isMinimalPair_mp, subpaths_mpR, subpaths_mpQ⟩

/-- Hypotheses of `cor_timed_dense.time_def`. -/
theorem cor_timed_dense_time_def_hyps :
    ∃ (D : Digraph ℕ) (Q R : Finset (List ℕ)) (M : ℕ) (Ω : ℕ → Finset (ℕ × Bool)),
      IsMinimalPair D R Q ∧ IsCutChain R (linkGraph Q) M Ω :=
  ⟨mpD, mpQ, mpR, 2, mpΩ, isMinimalPair_mp, isCutChain_mp⟩

/-- Hypotheses of `cor_timed_dense.prefix_suffix`. -/
theorem cor_timed_dense_prefix_suffix_hyps :
    ∃ (D : Digraph ℕ) (Q R : Finset (List ℕ)) (c M : ℕ) (Ω : ℕ → Finset (ℕ × Bool)),
      IsMinimalPair D R Q ∧ R.card = c ∧ IsCutChain R (linkGraph Q) M Ω :=
  ⟨mpD, mpQ, mpR, 1, 2, mpΩ, isMinimalPair_mp, rfl, isCutChain_mp⟩

/-- Hypotheses of `cor_timed_dense.subpaths`. -/
theorem cor_timed_dense_subpaths_hyps :
    ∃ (D : Digraph ℕ) (Q R T C : Finset (List ℕ)) (c M : ℕ) (Ω : ℕ → Finset (ℕ × Bool)),
      IsMinimalPair D R Q ∧ R.card = c ∧ SubpathsOfDistinct T R ∧ SubpathsOfDistinct C Q ∧
      IsCutChain R (linkGraph Q) M Ω :=
  ⟨mpD, mpQ, mpR, mpR, mpQ, 1, 2, mpΩ, isMinimalPair_mp, rfl, subpaths_mpR, subpaths_mpQ,
    isCutChain_mp⟩

/-- Hypotheses of `cor_timed_dense.G1_G3`. -/
theorem cor_timed_dense_G1_G3_hyps :
    ∃ (D : Digraph ℕ) (Q R T C : Finset (List ℕ)) (c M : ℕ) (Ω : ℕ → Finset (ℕ × Bool)),
      IsMinimalPair D R Q ∧ R.card = c ∧ SubpathsOfDistinct T R ∧ SubpathsOfDistinct C Q ∧
      IsCutChain R (linkGraph Q) M Ω :=
  cor_timed_dense_subpaths_hyps

/-- Hypotheses of `cor_timed_dense.row_arc_raises`, including those of its conclusion: the row
`(0, 1)` and its arc `(0, 1)`, which is not an arc of `𝓠`. -/
theorem cor_timed_dense_row_arc_raises_hyps :
    ∃ (D : Digraph ℕ) (Q R T : Finset (List ℕ)) (M : ℕ) (Ω : ℕ → Finset (ℕ × Bool)),
      IsMinimalPair D R Q ∧ SubpathsOfDistinct T R ∧ IsCutChain R (linkGraph Q) M Ω ∧
      SeparatesRowArcs R (linkGraph Q) M Ω ∧
      ∃ P ∈ T, ∃ e ∈ (listGraph P).arcs, e ∉ (linkGraph Q).arcs :=
  ⟨mpD, mpQ, mpR, mpR, 2, mpΩ, isMinimalPair_mp, subpaths_mpR, isCutChain_mp, separatesRowArcs_mp,
    [0, 1], by decide, (0, 1), by decide, by decide⟩

/-- Hypotheses of `cor_timed_dense.constant_segment`, including those of its conclusion (the
segment `(0)` of the row `(0, 1)`). -/
theorem cor_timed_dense_constant_segment_hyps :
    ∃ (D : Digraph ℕ) (Q R T C : Finset (List ℕ)) (M : ℕ) (Ω : ℕ → Finset (ℕ × Bool)),
      IsMinimalPair D R Q ∧ SubpathsOfDistinct T R ∧ SubpathsOfDistinct C Q ∧
      IsCutChain R (linkGraph Q) M Ω ∧ SeparatesRowArcs R (linkGraph Q) M Ω ∧
      ∃ P ∈ T, ∃ σ : List ℕ, IsSubpath P σ ∧
        ∀ u ∈ σ, ∀ v ∈ σ, cor_timed_dense.tm R Q M Ω u = cor_timed_dense.tm R Q M Ω v :=
  ⟨mpD, mpQ, mpR, mpR, mpQ, 2, mpΩ, isMinimalPair_mp, subpaths_mpR, subpaths_mpQ, isCutChain_mp,
    separatesRowArcs_mp, [0, 1], by decide, [0], isSubpath_01_0, by
      intro u hu v hv; simp at hu hv; subst hu hv; rfl⟩

/-- Hypotheses of `cor_timed_dense.Pi_le_r`. -/
theorem cor_timed_dense_Pi_le_r_hyps :
    ∃ (D : Digraph ℕ) (Q R T C : Finset (List ℕ)) (M : ℕ) (Ω : ℕ → Finset (ℕ × Bool)),
      IsMinimalPair D R Q ∧ SubpathsOfDistinct T R ∧ SubpathsOfDistinct C Q ∧
      IsCutChain R (linkGraph Q) M Ω ∧ SeparatesRowArcs R (linkGraph Q) M Ω :=
  ⟨mpD, mpQ, mpR, mpR, mpQ, 2, mpΩ, isMinimalPair_mp, subpaths_mpR, subpaths_mpQ, isCutChain_mp,
    separatesRowArcs_mp⟩

/-- Hypotheses of `fig_residual_clock.raise_only_if_X`, including those of its conclusion: the
column arc `(0, 1)` of the second minimal pair raises the time from `1` to `2`. -/
theorem fig_residual_clock_raise_only_if_X_hyps :
    ∃ (D : Digraph ℕ) (Q R : Finset (List ℕ)) (M : ℕ) (Ω : ℕ → Finset (ℕ × Bool)),
      IsMinimalPair D R Q ∧ IsCutChain R (linkGraph Q) M Ω ∧ SeparatesRowArcs R (linkGraph Q) M Ω ∧
      ∃ e ∈ (linkGraph Q).arcs, cor_timed_dense.tm R Q M Ω e.1 < cor_timed_dense.tm R Q M Ω e.2 :=
  ⟨mp2D, mp2R, mp2R, 2, mp2Ω, isMinimalPair_mp2, isCutChain_mp2, separatesRowArcs_mp2, (0, 1),
    by decide, by rw [tm_mp2_0, tm_mp2_1]; norm_num⟩

/-- Hypotheses of `fig_residual_clock.raised_head_hit` (the same instance). -/
theorem fig_residual_clock_raised_head_hit_hyps :
    ∃ (D : Digraph ℕ) (Q R : Finset (List ℕ)) (M : ℕ) (Ω : ℕ → Finset (ℕ × Bool)),
      IsMinimalPair D R Q ∧ IsCutChain R (linkGraph Q) M Ω ∧ SeparatesRowArcs R (linkGraph Q) M Ω ∧
      ∃ e ∈ (linkGraph Q).arcs, cor_timed_dense.tm R Q M Ω e.1 < cor_timed_dense.tm R Q M Ω e.2 :=
  fig_residual_clock_raise_only_if_X_hyps

/-- In the second minimal pair, the head `1` of the raising column arc lies in `X(Ω_{t(0)})`
(as `fig_residual_clock.raise_only_if_X` asserts in general). -/
theorem mp2_head_in_X :
    1 ∈ xSet mp2R (linkGraph mp2R) (cor_timed_dense.Om mp2R mp2R 2 mp2Ω 1) := by decide

namespace DensityAux

/-- The family of the trivial paths `(x)`, `x ∈ s`. -/
def singl (s : Finset ℕ) : Finset (List ℕ) := s.image (fun x => [x])

theorem card_singl (s : Finset ℕ) : (singl s).card = s.card := card_trivial_linkage s

theorem hitPairs_singl_disjoint {s s' : Finset ℕ} (h : Disjoint s s') (t : ℕ → ℤ) (J : Set ℤ) :
    hitPairs (singl s) (singl s') t J = ∅ := by
  classical
  unfold hitPairs
  rw [Finset.filter_eq_empty_iff]
  rintro ⟨R, Q⟩ hRQ ⟨v, hv, hvQ, -⟩
  simp only [singl, Finset.mem_product, Finset.mem_image] at hRQ
  obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩ := hRQ
  simp only [List.mem_singleton] at hv hvQ
  subst hv
  exact Finset.disjoint_left.1 h hx (hvQ ▸ hy)

/-- The digraph of the small instance of `obs:dens-rows` and `cor:acyclic`. -/
def rowsD : Digraph ℕ := linkGraph {[0, 1], [3], [1, 2]}

end DensityAux

/-- Hypotheses of `cor_timed_dense.G4` (`𝓡 = 𝓣 = {(0)}`, `c = 1`, and `γ` trivial columns). -/
theorem cor_timed_dense_G4_hyps :
    ∃ (w0 L : ℕ) (δ : ℝ) (R T C : Finset (List ℕ)) (c : ℕ),
      1 ≤ w0 ∧ 3 ≤ L ∧ IsDensDelta δ ∧ R.card = c ∧ SubpathsOfDistinct T R ∧
      densGamma w0 L δ * c ≤ C.card := by
  refine ⟨1, 3, 1, {[0]}, {[0]}, singl (Finset.range (2 ^ 56 * 3 ^ 7)), 1, le_rfl, le_rfl,
    isDensDelta_one, rfl, subpathsOfDistinct_self _ ?_, ?_⟩
  · intro P hP; simp at hP; subst hP; exact ⟨0, 0, by simp, Or.inl rfl, by decide⟩
  · rw [card_singl, Finset.card_range, densGamma_v]; push_cast; norm_num

/-- Hypotheses of `cor_timed_dense.G2`: `n_*` trivial rows and `h_M` trivial columns, disjoint
from the rows (so no pair has a hit), `c = 0`. -/
theorem cor_timed_dense_G2_hyps :
    ∃ (w0 L : ℕ) (δ : ℝ) (T C : Finset (List ℕ)) (t : ℕ → ℤ) (c : ℕ),
      1 ≤ w0 ∧ 3 ≤ L ∧ IsDensDelta δ ∧ densNStar w0 L δ ≤ T.card ∧
      8 * ((w0 : ℝ) * T.card + c * (densK w0 L δ + 1)) / densNu w0 L δ ≤ C.card ∧
      ∀ i : ℤ, (hitPairs T C t {i}).card ≤ T.card := by
  refine ⟨1, 3, 1, singl (Finset.range (2 ^ 108 * 3 ^ 14)),
    singl (Finset.Ico (2 ^ 108 * 3 ^ 14) (2 ^ 108 * 3 ^ 14 + 2 ^ 142 * 3 ^ 18)), fun _ => 0, 0,
    le_rfl, le_rfl, isDensDelta_one, ?_, ?_, ?_⟩
  · rw [card_singl, Finset.card_range, densNStar_v]; push_cast; norm_num
  · rw [card_singl, card_singl, Finset.card_range, Nat.card_Ico, densNu_v]; push_cast; norm_num
  · intro i
    rw [hitPairs_singl_disjoint _ _ _]
    · simp
    · rw [Finset.disjoint_left]; intro x hx hx'
      simp only [Finset.mem_range, Finset.mem_Ico] at hx hx'; omega

/-! ### `obs:dens-rows` and the steps of `cor:acyclic` -/

/-- Hypotheses of `obs_dens_rows`: rows `(0,1)`, `(3)`, column `(1,2)`, `n = 1`, and the kept row
`(0,1)` (it meets the column, the other row does not). -/
theorem obs_dens_rows_hyps :
    ∃ (D : Digraph ℕ) (T C T' : Finset (List ℕ)) (n : ℕ),
      IsLinkage D T ∧ IsLinkage D C ∧ 1 ≤ n ∧ n ≤ T.card ∧ IsTopRows T C T' n :=
  ⟨rowsD, {[0, 1], [3]}, {[1, 2]}, {[0, 1]}, 1,
    IsLinkage.insert (isLinkage_singleton (isPath_linkGraph_of_mem (by decide) (by simp) (by simp)))
      (isPath_linkGraph_of_mem (by decide) (by simp) (by simp)) (by decide),
    isLinkage_singleton (isPath_linkGraph_of_mem (by decide) (by simp) (by simp)),
    le_rfl, by decide, by unfold IsTopRows colDeg; decide⟩

/-- Evaluation of `colDeg` on the instance of `obs_dens_rows_hyps`. -/
theorem colDeg_eval : colDeg {[1, 2]} [0, 1] = 1 ∧ colDeg {[1, 2]} [3] = 0 := by
  unfold colDeg; decide

/-- Hypotheses of `cor_acyclic.time`: `𝓣' = 𝓣 = {(0,1)}`, `𝓥 = {(1,2)}`. -/
theorem cor_acyclic_time_hyps :
    ∃ (T C T' : Finset (List ℕ)), T' ⊆ T ∧ IsAcyclic (linkGraph (T ∪ C)) :=
  ⟨{[0, 1]}, {[1, 2]}, {[0, 1]}, subset_rfl,
    isAcyclic_of_potential _ id (by decide)⟩

/-- `D((0,1) ∪ (1,2))` has the topological order `id`. -/
theorem isTopologicalOrder_small :
    IsTopologicalOrder (linkGraph ({[0, 1]} ∪ {[1, 2]} : Finset (List ℕ))) id :=
  ⟨Set.injOn_id _, by decide⟩

/-- Hypotheses of `cor_acyclic.G1_G3`. -/
theorem cor_acyclic_G1_G3_hyps :
    ∃ (D : Digraph ℕ) (T' C : Finset (List ℕ)) (t : ℕ → ℕ),
      IsLinkage D T' ∧ IsLinkage D C ∧ IsTopologicalOrder (linkGraph (T' ∪ C)) t :=
  ⟨rowsD, {[0, 1]}, {[1, 2]}, id,
    isLinkage_singleton (isPath_linkGraph_of_mem (by decide) (by simp) (by simp)),
    isLinkage_singleton (isPath_linkGraph_of_mem (by decide) (by simp) (by simp)),
    isTopologicalOrder_small⟩

/-- Hypotheses of `cor_acyclic.G2` (`ν = 1`). -/
theorem cor_acyclic_G2_hyps :
    ∃ (D : Digraph ℕ) (T' C : Finset (List ℕ)) (t : ℕ → ℕ) (ν : ℝ),
      IsLinkage D T' ∧ IsLinkage D C ∧ IsTopologicalOrder (linkGraph (T' ∪ C)) t ∧
      1 ≤ ν * T'.card * C.card :=
  ⟨rowsD, {[0, 1]}, {[1, 2]}, id, 1,
    isLinkage_singleton (isPath_linkGraph_of_mem (by decide) (by simp) (by simp)),
    isLinkage_singleton (isPath_linkGraph_of_mem (by decide) (by simp) (by simp)),
    isTopologicalOrder_small, by simp⟩

/-- Hypotheses of `cor_acyclic.G4` at `(1, 3, 1)` with `r = n_*` and `h = h_M`. -/
theorem cor_acyclic_G4_hyps :
    ∃ (w0 L : ℕ) (δ : ℝ) (r h : ℝ), 1 ≤ w0 ∧ 3 ≤ L ∧ IsDensDelta δ ∧
      r = densNStar w0 L δ ∧ densHM w0 L δ ≤ h :=
  ⟨1, 3, 1, densNStar 1 3 1, densHM 1 3 1, le_rfl, le_rfl, isDensDelta_one, rfl, le_rfl⟩

/-! ### Witnesses for the statements added after the review (small instances) -/

/-- Hypotheses of `item_dense_extension.inter`: the extension `φ` of `item_dense_extension_hyps`
(appending the vertex `4` to the path of `𝓧`). -/
theorem item_dense_extension_inter_hyps :
    ∃ (F : Digraph ℕ) (p : WLData ℕ) (w a b : ℕ) (Z : Finset (List ℕ)) (χ : List ℕ → List ℕ),
      IsWLPath F p w a b ∧ (∀ P ∈ Z, P <:+: χ P) ∧
      (∀ P ∈ Z, ∀ v ∈ χ P, v ∉ P → v ∉ (p.part a b).verts) := by
  obtain ⟨F, -, -, p, w, a, b, X, -, φ, -, hp, -, -, -, -, -, -, hi, -, ho, -⟩ :=
    item_dense_extension_hyps
  exact ⟨F, p, w, a, b, X, φ, hp, hi, ho⟩

/-- Hypotheses of `thm_density.nested_diff_order`, prefix part: the path `(0,1,2,3)` with the
prefixes `{0} ⊆ {0,1}`. -/
theorem thm_density_nested_diff_order_hyps :
    ∃ (D : Digraph ℕ) (Q : List ℕ) (X X' : Finset ℕ), IsPath D Q ∧ X ⊆ X' ∧
      IsPrefixSet Q X ∧ IsPrefixSet Q X' :=
  ⟨smallG, [0, 1, 2, 3], {0}, {0, 1}, isPath_linkGraph_of_mem (by decide) (by simp) (by decide),
    by decide, ⟨1, by decide, by decide⟩, ⟨2, by decide, by decide⟩⟩

/-- Hypotheses of `thm_density.nested_diff_order`, suffix part: the path `(0,1,2,3)` with the
suffixes `{3} ⊆ {2,3}`. -/
theorem thm_density_nested_diff_order_suffix_hyps :
    ∃ (D : Digraph ℕ) (Q : List ℕ) (X X' : Finset ℕ), IsPath D Q ∧ X ⊆ X' ∧
      IsSuffixSet Q X ∧ IsSuffixSet Q X' :=
  ⟨smallG, [0, 1, 2, 3], {3}, {2, 3}, isPath_linkGraph_of_mem (by decide) (by simp) (by decide),
    by decide, ⟨3, by decide, by decide⟩, ⟨2, by decide, by decide⟩⟩

/-- Hypotheses of `thm_density.range_nobreak` (`K = 1`). -/
theorem thm_density_range_nobreak_hyps : ∃ K : ℕ, 1 ≤ K := ⟨1, le_rfl⟩

/-- Hypotheses of `obs_dens_rows.mean`: the instance of `obs_dens_rows_hyps`. -/
theorem obs_dens_rows_mean_hyps :
    ∃ (D : Digraph ℕ) (T C T' : Finset (List ℕ)) (n : ℕ),
      IsLinkage D T ∧ IsLinkage D C ∧ 1 ≤ n ∧ n ≤ T.card ∧ IsTopRows T C T' n :=
  obs_dens_rows_hyps

end Paper.Checks
