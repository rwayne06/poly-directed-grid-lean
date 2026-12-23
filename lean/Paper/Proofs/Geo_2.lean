import Paper.Statements.Geo
import Paper.Statements.PrelimDigraphs
import Paper.Statements.PrelimTextbook
import Paper.Lib.Geo
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Monoid

/-!
# Proofs of Section 9 (`sec:geo`), continued: `lem:geosystem` (a common geodesic system)

Each theorem `Paper.Proofs.X` proves the claim `Paper.Statements.X` from the claims that the paper's
proof of `X` uses, which are its hypotheses.
-/

set_option linter.unusedSectionVars false

open Paper.Defs Paper.Lib Paper.Lib.Geo Matrix

/-- Proof of `lem:geosystem`, lines 6042-6044: weight `1/g` on each path of the given linkage of each
commodity and `0` on all other paths is feasible: the weights of each commodity sum to `1`, and every
vertex lies on at most one path of positive weight for each commodity, so its load is at most
`q/g = β`. -/
theorem Paper.Proofs.lem_geosystem.feasible : Paper.Statements.lem_geosystem.feasible := by
  intro V _ G K _ g S T _ hg _ hlink
  classical
  choose 𝓡 h𝓡 using hlink
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hsub : ∀ κ, 𝓡 κ ⊆ stPaths G (S κ) (T κ) := fun κ R hR =>
    mem_stPaths.2 ⟨IsXYLinkage.isPath (h𝓡 κ).1 hR, IsXYLinkage.isXYPath (h𝓡 κ).1 hR⟩
  refine ⟨fun κ R => if R ∈ 𝓡 κ then (1 : ℝ) / g else 0, fun κ R _ => ?_, fun κ => ?_,
    fun v _ => ?_⟩
  · show 0 ≤ if R ∈ 𝓡 κ then (1 : ℝ) / g else 0
    split_ifs <;> positivity
  · rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (hsub κ), Finset.sum_const, (h𝓡 κ).2,
      nsmul_eq_mul]
    field_simp
  · unfold geoLoad
    have hle : ∀ κ, ∑ R ∈ (stPaths G (S κ) (T κ)).filter (fun R => v ∈ R),
        (if R ∈ 𝓡 κ then (1 : ℝ) / g else 0) ≤ 1 / g := by
      intro κ
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
      have hcard : (((stPaths G (S κ) (T κ)).filter (fun R => v ∈ R)) ∩ 𝓡 κ).card ≤ 1 := by
        apply Finset.card_le_one.2
        intro R hR R' hR'
        rw [Finset.mem_inter, Finset.mem_filter] at hR hR'
        exact IsLinkage.eq_of_mem (h𝓡 κ).1.1 hR.2 hR'.2 hR.1.2 hR'.1.2
      have : ((((stPaths G (S κ) (T κ)).filter (fun R => v ∈ R)) ∩ 𝓡 κ).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard
      calc ((((stPaths G (S κ) (T κ)).filter (fun R => v ∈ R)) ∩ 𝓡 κ).card : ℝ) * (1 / g)
          ≤ 1 * (1 / g) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = 1 / g := one_mul _
    calc ∑ κ, ∑ R ∈ (stPaths G (S κ) (T κ)).filter (fun R => v ∈ R),
          (if R ∈ 𝓡 κ then (1 : ℝ) / g else 0) ≤ ∑ _κ : K, (1 : ℝ) / g :=
        Finset.sum_le_sum fun κ _ => hle κ
      _ = (Fintype.card K : ℝ) / g := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Proof of `lem:geosystem`, line 6045: the feasible set is a closed subset of a finite product of
simplices, hence compact (in the finite-dimensional space of the weights `f_{κ,R}`, `R ∈ 𝒬_κ`), and
the program has an optimal solution. -/
theorem Paper.Proofs.lem_geosystem.optimal_exists : Paper.Statements.lem_geosystem.optimal_exists := by
  intro V _ G K _ g S T _ _ _ _ hfe
  classical
  set β : ℝ := (Fintype.card K : ℝ) / g
  let ι := (κ : K) × (stPaths G (S κ) (T κ))
  let ext : (ι → ℝ) → K → List V → ℝ := fun x κ R =>
    if h : R ∈ stPaths G (S κ) (T κ) then x ⟨κ, ⟨R, h⟩⟩ else 0
  let res : (K → List V → ℝ) → ι → ℝ := fun f i => f i.1 i.2.1
  have hext_res : ∀ f : K → List V → ℝ, ∀ κ, ∀ R ∈ stPaths G (S κ) (T κ), ext (res f) κ R = f κ R := by
    intro f κ R hR
    simp [ext, res, hR]
  have hcont : ∀ κ R, Continuous (fun x : ι → ℝ => ext x κ R) := by
    intro κ R
    by_cases hR : R ∈ stPaths G (S κ) (T κ)
    · simp only [ext, hR, dite_true]; exact continuous_apply _
    · simp only [ext, hR, dite_false]; exact continuous_const
  let F : Set (ι → ℝ) := {x | geoLPFeasible G S T β (ext x)}
  have hFeq : F = (⋂ κ, ⋂ R ∈ stPaths G (S κ) (T κ), {x : ι → ℝ | 0 ≤ ext x κ R}) ∩
      ((⋂ κ, {x : ι → ℝ | ∑ R ∈ stPaths G (S κ) (T κ), ext x κ R = 1}) ∩
        (⋂ v ∈ G.verts, {x : ι → ℝ | geoLoad G S T (ext x) v ≤ β})) := by
    ext x
    simp only [F, geoLPFeasible, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  have hclosed : IsClosed F := by
    rw [hFeq]
    refine IsClosed.inter (isClosed_iInter fun κ => isClosed_biInter fun R _ =>
      isClosed_le continuous_const (hcont κ R)) (IsClosed.inter (isClosed_iInter fun κ =>
        isClosed_eq (continuous_finsetSum _ fun R _ => hcont κ R) continuous_const)
        (isClosed_biInter fun v _ => isClosed_le ?_ continuous_const))
    unfold geoLoad
    exact continuous_finsetSum _ fun κ _ => continuous_finsetSum _ fun R _ => hcont κ R
  have hsubIcc : F ⊆ Set.Icc 0 1 := by
    intro x hx
    obtain ⟨h0, h1, -⟩ := hx
    refine ⟨fun i => ?_, fun i => ?_⟩
    · obtain ⟨κ, R, hR⟩ := i
      have := h0 κ R hR
      simp only [ext, hR, dite_true] at this
      exact this
    · obtain ⟨κ, R, hR⟩ := i
      have h := Finset.single_le_sum (f := fun R => ext x κ R) (fun R' hR' => h0 κ R' hR') hR
      rw [h1 κ] at h
      simp only [ext, hR, dite_true] at h
      exact h
  have hcomp : IsCompact F := IsCompact.of_isClosed_subset isCompact_Icc hclosed hsubIcc
  obtain ⟨f₀, hf₀⟩ := hfe
  have hres : ∀ f, geoLPFeasible G S T β f → res f ∈ F := fun f hf =>
    (geoLPFeasible_congr (hext_res f)).2 hf
  have hne : F.Nonempty := ⟨res f₀, hres f₀ hf₀⟩
  have hcc : Continuous (fun x : ι → ℝ => geoLPCost G S T (ext x)) := by
    unfold geoLPCost
    exact continuous_finsetSum _ fun κ _ => continuous_finsetSum _ fun R _ =>
      continuous_const.mul (hcont κ R)
  obtain ⟨x, hxF, hxmin⟩ := hcomp.exists_isMinOn hne hcc.continuousOn
  refine ⟨ext x, hxF, fun f' hf' => ?_⟩
  have := hxmin (hres f' hf')
  simp only [Set.mem_ofPred_eq] at this
  rw [geoLPCost_congr (hext_res f')] at this
  exact this

/-- Proof of `lem:geosystem`, lines 6047-6054: the program written in the form of `prop:lp` (one variable
per pair `(κ, R)` with `R ∈ 𝒬_κ`; `M` the commodity incidence, `b = 1`; `N` the vertex-path incidence,
`h = β`; cost `|V(R)|`); its dual is the program displayed in the paper (`eq:sys-dual`), and `prop:lp`
gives a dual optimum with complementary slackness. -/
theorem Paper.Proofs.lem_geosystem.dual (hlp : Paper.Statements.prop_lp) :
    Paper.Statements.lem_geosystem.dual := by
  intro V _ G K _ g S T f hq hg hST hlink hopt
  classical
  set β : ℝ := (Fintype.card K : ℝ) / g with hβ
  let ι := (κ : K) × (stPaths G (S κ) (T κ))
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eK : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let eV : G.verts ≃ Fin G.verts.card := G.verts.equivFin
  let κj : Fin (Fintype.card ι) → K := fun j => (eι.symm j).1
  let Rj : Fin (Fintype.card ι) → List V := fun j => (eι.symm j).2.1
  have hRj : ∀ j, Rj j ∈ stPaths G (S (κj j)) (T (κj j)) := fun j => (eι.symm j).2.2
  let c : Fin (Fintype.card ι) → ℝ := fun j => ((Rj j).toFinset.card : ℝ)
  let b : Fin (Fintype.card K) → ℝ := fun _ => 1
  let hv : Fin G.verts.card → ℝ := fun _ => β
  let M : Matrix (Fin (Fintype.card K)) (Fin (Fintype.card ι)) ℝ :=
    fun k j => if κj j = eK.symm k then 1 else 0
  let N : Matrix (Fin G.verts.card) (Fin (Fintype.card ι)) ℝ :=
    fun r j => if ((eV.symm r : G.verts) : V) ∈ Rj j then 1 else 0
  let xf : (K → List V → ℝ) → Fin (Fintype.card ι) → ℝ := fun f j => f (κj j) (Rj j)
  let fx : (Fin (Fintype.card ι) → ℝ) → K → List V → ℝ := fun x κ R =>
    if h : R ∈ stPaths G (S κ) (T κ) then x (eι ⟨κ, ⟨R, h⟩⟩) else 0
  let lamOf : (Fin G.verts.card → ℝ) → V → ℝ := fun l v =>
    if h : v ∈ G.verts then l (eV ⟨v, h⟩) else 0
  -- transport of sums
  have hsum : ∀ F : K → List V → ℝ,
      ∑ j : Fin (Fintype.card ι), F (κj j) (Rj j) = ∑ κ, ∑ R ∈ stPaths G (S κ) (T κ), F κ R := by
    intro F
    rw [Equiv.sum_comp eι.symm (fun i => F i.1 i.2.1), Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun κ _ => Finset.sum_coe_sort _ (F κ)
  have hsumV : ∀ F : V → ℝ, ∑ r : Fin G.verts.card, F (eV.symm r) = ∑ v ∈ G.verts, F v := by
    intro F
    rw [Equiv.sum_comp eV.symm (fun u => F u.1)]
    exact Finset.sum_coe_sort _ F
  have hj : ∀ κ R (hR : R ∈ stPaths G (S κ) (T κ)),
      κj (eι ⟨κ, ⟨R, hR⟩⟩) = κ ∧ Rj (eι ⟨κ, ⟨R, hR⟩⟩) = R := by
    intro κ R hR
    constructor
    · show (eι.symm (eι ⟨κ, ⟨R, hR⟩⟩)).1 = κ
      rw [Equiv.symm_apply_apply]
    · show ((eι.symm (eι ⟨κ, ⟨R, hR⟩⟩)).2 : List V) = R
      rw [Equiv.symm_apply_apply]
  have hxf_fx : ∀ x, xf (fx x) = x := by
    intro x
    funext j
    simp only [xf, fx, dite_eq_left (hRj j)]
    congr 1
    simp [κj, Rj]
  -- the program in matrix form
  have hMx : ∀ f' : K → List V → ℝ, ∀ k,
      (M *ᵥ xf f') k = ∑ R ∈ stPaths G (S (eK.symm k)) (T (eK.symm k)), f' (eK.symm k) R := by
    intro f' k
    have e1 : (M *ᵥ xf f') k = ∑ j : Fin (Fintype.card ι),
        (fun κ R => if κ = eK.symm k then f' κ R else 0) (κj j) (Rj j) := by
      simp only [Matrix.mulVec, dotProduct, M, xf]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [e1]
    refine (hsum (fun κ R => if κ = eK.symm k then f' κ R else 0)).trans ?_
    rw [Fintype.sum_eq_single (eK.symm k)]
    · simp
    · intro κ hκ; simp [hκ]
  have hNx : ∀ f' : K → List V → ℝ, ∀ r,
      (N *ᵥ xf f') r = geoLoad G S T f' ((eV.symm r : G.verts) : V) := by
    intro f' r
    have e1 : (N *ᵥ xf f') r = ∑ j : Fin (Fintype.card ι),
        (fun κ R => if ((eV.symm r : G.verts) : V) ∈ R then f' κ R else 0) (κj j) (Rj j) := by
      simp only [Matrix.mulVec, dotProduct, N, xf]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [e1]
    refine (hsum (fun κ R => if ((eV.symm r : G.verts) : V) ∈ R then f' κ R else 0)).trans ?_
    unfold geoLoad
    exact Finset.sum_congr rfl fun κ _ => (Finset.sum_filter _ _).symm
  have hcx : ∀ f' : K → List V → ℝ, c ⬝ᵥ xf f' = geoLPCost G S T f' := by
    intro f'
    simp only [dotProduct, c, xf]
    unfold geoLPCost
    exact hsum (fun κ R => (R.toFinset.card : ℝ) * f' κ R)
  have hfeas : ∀ f' : K → List V → ℝ, LPFeasible M b N hv (xf f') ↔ geoLPFeasible G S T β f' := by
    intro f'
    unfold LPFeasible geoLPFeasible
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun κ R hR => ?_, fun κ => ?_, fun v hvG => ?_⟩
      · have := h3 (eι ⟨κ, ⟨R, hR⟩⟩)
        simp only [Pi.zero_apply, xf] at this
        rwa [(hj κ R hR).1, (hj κ R hR).2] at this
      · have := congrFun h1 (eK κ)
        rwa [hMx, Equiv.symm_apply_apply] at this
      · have := h2 (eV ⟨v, hvG⟩)
        rwa [hNx, Equiv.symm_apply_apply] at this
    · rintro ⟨h1, h2, h3⟩
      refine ⟨funext fun k => ?_, fun r => ?_, fun j => ?_⟩
      · rw [hMx]; exact h2 _
      · rw [hNx]; exact h3 _ (eV.symm r).2
      · exact h1 _ _ (hRj j)
  -- optimality in matrix form
  have hLPopt : LPOptimal c M b N hv (xf f) := by
    refine ⟨(hfeas f).2 hopt.1, fun x' hx' => ?_⟩
    rw [← hxf_fx x'] at hx' ⊢
    rw [hcx, hcx]
    exact hopt.2 _ ((hfeas _).1 hx')
  -- nonemptiness of the index sets
  obtain ⟨κ₀⟩ : Nonempty K := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨𝓡₀, h𝓡₀, hc₀⟩ := hlink κ₀
  obtain ⟨Q₀, hQ₀⟩ : 𝓡₀.Nonempty := by rw [← Finset.card_pos, hc₀]; omega
  have hQ₀st : Q₀ ∈ stPaths G (S κ₀) (T κ₀) :=
    mem_stPaths.2 ⟨IsXYLinkage.isPath h𝓡₀ hQ₀, IsXYLinkage.isXYPath h𝓡₀ hQ₀⟩
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨⟨κ₀, ⟨Q₀, hQ₀st⟩⟩⟩
  have hm₂ : 1 ≤ G.verts.card := by
    obtain ⟨x, hx⟩ := exists_startsAt (IsPath.ne_nil (IsXYLinkage.isPath h𝓡₀ hQ₀))
    exact Finset.card_pos.2 ⟨x, IsPath.mem_verts (IsXYLinkage.isPath h𝓡₀ hQ₀) (StartsAt.mem hx)⟩
  obtain ⟨π', lam', ⟨⟨hdf1, hdf2⟩, hdopt⟩, -, hcs⟩ :=
    hlp _ _ _ hn hq hm₂ c b hv M N (xf f) hLPopt
  -- the dual in matrix form
  have hMt : ∀ (p : Fin (Fintype.card K) → ℝ) j, (Mᵀ *ᵥ p) j = p (eK (κj j)) := by
    intro p j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    show ∑ k, (if κj j = eK.symm k then (1 : ℝ) else 0) * p k = p (eK (κj j))
    calc ∑ k, (if κj j = eK.symm k then (1 : ℝ) else 0) * p k
        = ∑ k, (if eK (κj j) = k then p k else 0) := Finset.sum_congr rfl fun k _ => by
          by_cases h : κj j = eK.symm k
          · rw [ite_eq_left h, ite_eq_left ((Equiv.eq_symm_apply eK).1 h), one_mul]
          · rw [ite_eq_right h, ite_eq_right (fun h' => h ((Equiv.eq_symm_apply eK).2 h')), zero_mul]
      _ = p (eK (κj j)) := by simp
  have hNt : ∀ (l : Fin G.verts.card → ℝ) j,
      (Nᵀ *ᵥ l) j = ∑ v ∈ (Rj j).toFinset, lamOf l v := by
    intro l j
    have hRG : (Rj j).toFinset ⊆ G.verts := fun v hv' =>
      IsPath.mem_verts (mem_stPaths.1 (hRj j)).1 (List.mem_toFinset.1 hv')
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    show ∑ r, (if ((eV.symm r : G.verts) : V) ∈ Rj j then (1 : ℝ) else 0) * l r = _
    have e1 : ∀ r : Fin G.verts.card, (if ((eV.symm r : G.verts) : V) ∈ Rj j then (1 : ℝ) else 0) * l r =
        (fun v => if v ∈ Rj j then lamOf l v else 0) ((eV.symm r : G.verts) : V) := by
      intro r
      simp only [lamOf, dite_eq_left (eV.symm r).2, Subtype.coe_eta, Equiv.apply_symm_apply]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun r _ => e1 r]
    refine (hsumV (fun v => if v ∈ Rj j then lamOf l v else 0)).trans ?_
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hRG (List.mem_toFinset.2 h), h⟩⟩
  have hbp : ∀ p : Fin (Fintype.card K) → ℝ, b ⬝ᵥ p = ∑ κ, p (eK κ) := by
    intro p
    simp only [dotProduct, b, one_mul]
    exact (Equiv.sum_comp eK p).symm
  have hhl : ∀ l : Fin G.verts.card → ℝ, hv ⬝ᵥ l = β * ∑ v ∈ G.verts, lamOf l v := by
    intro l
    simp only [dotProduct, hv]
    rw [← Finset.mul_sum, ← hsumV]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [lamOf]
  -- the constraint of the dual for a pair (κ, R)
  have hcon : ∀ (p : Fin (Fintype.card K) → ℝ) (l : Fin G.verts.card → ℝ) κ R
      (hR : R ∈ stPaths G (S κ) (T κ)),
      (Mᵀ *ᵥ p - Nᵀ *ᵥ l) (eι ⟨κ, ⟨R, hR⟩⟩) = p (eK κ) - ∑ v ∈ R.toFinset, lamOf l v ∧
        c (eι ⟨κ, ⟨R, hR⟩⟩) = (R.toFinset.card : ℝ) := by
    intro p l κ R hR
    obtain ⟨h1, h2⟩ := hj κ R hR
    refine ⟨?_, ?_⟩
    · rw [Pi.sub_apply, hMt, hNt, h1, h2]
    · simp only [c, h2]
  have hsplit : ∀ (R : List V) (l : V → ℝ),
      ∑ v ∈ R.toFinset, (1 + l v) = (R.toFinset.card : ℝ) + ∑ v ∈ R.toFinset, l v := by
    intro R l
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine ⟨fun κ => π' (eK κ), lamOf lam', ⟨⟨fun v hvG => ?_, fun κ R hR => ?_⟩, ?_⟩, ?_⟩
  · simp only [lamOf, dite_eq_left hvG]; exact hdf2 _
  · have := hdf1 (eι ⟨κ, ⟨R, hR⟩⟩)
    rw [(hcon π' lam' κ R hR).1, (hcon π' lam' κ R hR).2] at this
    rw [hsplit]; linarith
  · intro π'' lam'' hd''
    obtain ⟨hl'', hc''⟩ := hd''
    let p₂ : Fin (Fintype.card K) → ℝ := fun k => π'' (eK.symm k)
    let l₂ : Fin G.verts.card → ℝ := fun r => lam'' ((eV.symm r : G.verts) : V)
    have hl₂ : ∀ v ∈ G.verts, lamOf l₂ v = lam'' v := by
      intro v hvG; simp [lamOf, l₂, hvG]
    have hfeas₂ : LPDualFeasible c M N p₂ l₂ := by
      refine ⟨fun j => ?_, fun r => ?_⟩
      · have hRG : (Rj j).toFinset ⊆ G.verts := fun v hv' =>
          IsPath.mem_verts (mem_stPaths.1 (hRj j)).1 (List.mem_toFinset.1 hv')
        rw [Pi.sub_apply, hMt, hNt]
        have := hc'' (κj j) (Rj j) (hRj j)
        rw [hsplit] at this
        rw [Finset.sum_congr rfl fun v hv' => hl₂ v (hRG hv')]
        simp only [p₂, Equiv.symm_apply_apply, c]
        linarith
      · exact hl'' _ (eV.symm r).2
    have hle := hdopt p₂ l₂ hfeas₂
    rw [hbp, hbp, hhl, hhl] at hle
    unfold geoDualObj
    rw [Finset.sum_congr rfl fun v hvG => (hl₂ v hvG).symm]
    simpa [p₂] using hle
  · intro κ R hR hfpos
    have hx : 0 < xf f (eι ⟨κ, ⟨R, hR⟩⟩) := by
      simp only [xf, (hj κ R hR).1, (hj κ R hR).2]; exact hfpos
    have := hcs _ hx
    rw [(hcon π' lam' κ R hR).1, (hcon π' lam' κ R hR).2] at this
    rw [hsplit]; linarith

/-- Proof of `lem:geosystem`, lines 6053-6056: `ω = 1 + λ > 0`; by `def_geo.path_sum`, the right-hand
side of `eq:sys-dual` is the `ω`-length of `R`, so `π_κ` is at most the `ω`-length of every
`S_κ`-`T_κ`-path, with equality for the paths of positive weight, which are therefore shortest. -/
theorem Paper.Proofs.lem_geosystem.positive_shortest (hps : Paper.Statements.def_geo.path_sum) :
    Paper.Statements.lem_geosystem.positive_shortest := by
  intro V _ G K _ g S T f π lam _ _ _ _ hdual hcs
  obtain ⟨hlam, hd⟩ := hdual
  have hω : IsVertexLength G (fun v => 1 + lam v) := fun v hv => by
    have := hlam v hv; linarith
  refine ⟨hω, fun κ R hR hf => ?_⟩
  obtain ⟨hRp, hRst⟩ := mem_stPaths.1 hR
  refine ⟨hRp, hRst, le_antisymm ?_ (distST_le hRp hRst)⟩
  apply le_distST
  intro Q hQ hQst
  have hQmem : Q ∈ stPaths G (S κ) (T κ) := mem_stPaths.2 ⟨hQ, hQst⟩
  rw [hps V G _ R hω hRp, hps V G _ Q hω hQ, ← hcs κ R hR hf]
  exact WithTop.coe_le_coe.2 (hd κ Q hQmem)

/-- Proof of `lem:geosystem`, lines 6058-6066: a separator `Z ⊆ V(G_κ)` between `S_κ ∩ V(G_κ)` and
`T_κ ∩ V(G_κ)` in `G_κ` meets each path of positive weight for `κ` (these are paths of `G_κ` from
`S_κ ∩ V(G_κ)` to `T_κ ∩ V(G_κ)`), so
`1 = ∑_R f_{κ,R} ≤ ∑_{z ∈ Z} ∑_{R ∋ z} f_{κ,R} ≤ ∑_{z ∈ Z} load_f(z) ≤ β|Z|`. The load bound of the
program applies to the vertices of `Z` because `Z ⊆ V(G_κ) ⊆ V(G)`: `G_κ`, a union of paths of `G`, is a
subgraph of `G` (`sec_prelim_digraphs.path_subgraph`, tacit use). -/
theorem Paper.Proofs.lem_geosystem.separator_bound (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.lem_geosystem.separator_bound := by
  intro V _ G K _ g S T f _ _ _ _ hfeas κ Z hZ hsep
  classical
  obtain ⟨hf0, hf1, hload⟩ := hfeas
  have hGκ : (geoPositiveUnion G S T f κ).verts ⊆ G.verts := by
    unfold geoPositiveUnion
    exact (linkGraph_isSubgraph hps fun R hR =>
      (mem_stPaths.1 (Finset.mem_filter.1 hR).1).1).1
  -- every path of positive weight meets `Z`
  have hmeet : ∀ R ∈ stPaths G (S κ) (T κ), 0 < f κ R → ∃ z ∈ Z, z ∈ R := by
    intro R hRst hRpos
    by_contra hno
    push Not at hno
    obtain ⟨hRp, ⟨⟨s, hs, hRs⟩, ⟨t, ht, hRt⟩⟩⟩ := mem_stPaths.1 hRst
    have hRG : IsPath (geoPositiveUnion G S T f κ) R := by
      unfold geoPositiveUnion
      exact isPath_linkGraph (Finset.mem_filter.2 ⟨hRst, hRpos⟩) hRp
    have hRdel : IsPath ((geoPositiveUnion G S T f κ).deleteVerts Z) R :=
      isPath_deleteVerts_iff.2 ⟨hRG, fun x hx hxZ => hno x hxZ hx⟩
    exact hsep R hRdel ⟨⟨s, Finset.mem_inter.2 ⟨hs, IsPath.mem_verts hRG (StartsAt.mem hRs)⟩, hRs⟩,
      ⟨t, Finset.mem_inter.2 ⟨ht, IsPath.mem_verts hRG (EndsAt.mem hRt)⟩, hRt⟩⟩
  -- the chain of inequalities
  have h1 : ∑ R ∈ stPaths G (S κ) (T κ), f κ R ≤
      ∑ R ∈ stPaths G (S κ) (T κ), ∑ z ∈ Z, (if z ∈ R then f κ R else 0) := by
    refine Finset.sum_le_sum fun R hR => ?_
    rcases lt_or_eq_of_le (hf0 κ R hR) with hpos | hzero
    · obtain ⟨z, hz, hzR⟩ := hmeet R hR hpos
      have := Finset.single_le_sum (f := fun z => if z ∈ R then f κ R else 0)
        (fun z' _ => by split_ifs <;> simp [hf0 κ R hR]) hz
      simpa [hzR] using this
    · rw [← hzero]
      exact Finset.sum_nonneg fun z _ => by split_ifs <;> simp
  have h2 : ∑ R ∈ stPaths G (S κ) (T κ), ∑ z ∈ Z, (if z ∈ R then f κ R else 0) =
      ∑ z ∈ Z, ∑ R ∈ (stPaths G (S κ) (T κ)).filter (fun R => z ∈ R), f κ R := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => (Finset.sum_filter _ _).symm
  have h3 : ∀ z ∈ Z, ∑ R ∈ (stPaths G (S κ) (T κ)).filter (fun R => z ∈ R), f κ R ≤
      (Fintype.card K : ℝ) / g := by
    intro z hz
    refine le_trans ?_ (hload z (hGκ (hZ hz)))
    unfold geoLoad
    exact Finset.single_le_sum (f := fun κ' => ∑ R ∈ (stPaths G (S κ') (T κ')).filter
        (fun R => z ∈ R), f κ' R)
      (fun κ' _ => Finset.sum_nonneg fun R hR => hf0 κ' R (Finset.mem_filter.1 hR).1)
      (Finset.mem_univ κ)
  calc (1 : ℝ) = ∑ R ∈ stPaths G (S κ) (T κ), f κ R := (hf1 κ).symm
    _ ≤ ∑ z ∈ Z, ∑ R ∈ (stPaths G (S κ) (T κ)).filter (fun R => z ∈ R), f κ R := h2 ▸ h1
    _ ≤ ∑ _z ∈ Z, (Fintype.card K : ℝ) / g := Finset.sum_le_sum h3
    _ = (Fintype.card K : ℝ) / g * Z.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Proof of `lem:geosystem`, line 6067: every separator of `G_κ` inside `V(G_κ)` has at least
`1/β = g/q` vertices (`lem_geosystem.separator_bound`), hence at least `⌈g/q⌉` as `|Z|` is an integer,
and `prop:menger` gives an `S_κ`-`T_κ`-linkage of order `⌈g/q⌉` in `G_κ` (applied to `S_κ ∩ V(G_κ)` and
`T_κ ∩ V(G_κ)`). -/
theorem Paper.Proofs.lem_geosystem.menger (hsep : Paper.Statements.lem_geosystem.separator_bound)
    (hmen : Paper.Statements.prop_menger) : Paper.Statements.lem_geosystem.menger := by
  intro V _ G K _ g S T f hq hg hST hlink hfeas κ
  have hq0 : (0 : ℝ) < Fintype.card K := by exact_mod_cast (show 0 < Fintype.card K by omega)
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  obtain ⟨𝓛, h𝓛, hcard⟩ := (hmen V (geoPositiveUnion G S T f κ)
    (S κ ∩ (geoPositiveUnion G S T f κ).verts) (T κ ∩ (geoPositiveUnion G S T f κ).verts)
    ⌈(g : ℝ) / (Fintype.card K : ℝ)⌉₊ Finset.inter_subset_right Finset.inter_subset_right).2
    (fun Z hZ hZsep => by
      have hb := hsep V G K g S T f hq hg hST hlink hfeas κ Z hZ hZsep
      apply Nat.ceil_le.2
      rw [div_le_iff₀ hq0]
      have : (1 : ℝ) * g ≤ (Fintype.card K : ℝ) / g * Z.card * g :=
        mul_le_mul_of_nonneg_right hb hg0.le
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hg0.ne'] at this
      linarith)
  exact ⟨𝓛, IsXYLinkage.mono_sets Finset.inter_subset_left Finset.inter_subset_left h𝓛, hcard.ge⟩

/-- Proof of `lem:geosystem`, line 6068: `G_κ` is a union of shortest `S_κ`-`T_κ`-paths, so by
`lem:shortest` (ii) the paths of an `S_κ`-`T_κ`-linkage of `G_κ` are shortest; they form a linkage of
`G` as `G_κ ⊆ G` (a union of paths of `G` is a subgraph of `G`: `sec_prelim_digraphs.path_subgraph`,
tacit use). -/
theorem Paper.Proofs.lem_geosystem.shortest (hii : Paper.Statements.lem_shortest.ii)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.lem_geosystem.shortest := by
  intro V _ G K _ g S T f ω _ _ hST _ hω hpos κ 𝓛 h𝓛
  have hsub : (geoPositiveUnion G S T f κ).IsSubgraph G := by
    unfold geoPositiveUnion
    exact linkGraph_isSubgraph hps fun R hR =>
      (mem_stPaths.1 (Finset.mem_filter.1 hR).1).1
  refine ⟨IsLinkage.mono hsub h𝓛.1, fun Q hQ => ?_⟩
  have hQp := IsXYLinkage.isPath h𝓛 hQ
  unfold geoPositiveUnion at hQp
  refine hii V G ω (S κ) (T κ) _ hω (hST κ).1 (hST κ).2 ?_ Q hQp (IsXYLinkage.isXYPath h𝓛 hQ)
  intro R hR
  exact hpos κ R (Finset.mem_filter.1 hR).1 (Finset.mem_filter.1 hR).2

/-- `lem:geosystem`, lines 6018-6069: the program is feasible (`lem_geosystem.feasible`) and has an
optimal solution `f` (`lem_geosystem.optimal_exists`); `prop:lp` gives a dual optimum `(π, λ)` with
complementary slackness (`lem_geosystem.dual`); `ω = 1 + λ` is a vertex length for which the paths of
positive weight are shortest (`lem_geosystem.positive_shortest`); for each commodity, `G_κ` has an
`S_κ`-`T_κ`-linkage of order at least `⌈g/q⌉` (`lem_geosystem.menger`), whose paths are shortest
(`lem_geosystem.shortest`). -/
theorem Paper.Proofs.lem_geosystem (hfeas : Paper.Statements.lem_geosystem.feasible)
    (hopt : Paper.Statements.lem_geosystem.optimal_exists)
    (hdual : Paper.Statements.lem_geosystem.dual)
    (hpos : Paper.Statements.lem_geosystem.positive_shortest)
    (hmen : Paper.Statements.lem_geosystem.menger)
    (hsh : Paper.Statements.lem_geosystem.shortest) : Paper.Statements.lem_geosystem := by
  intro V _ G K _ g S T hq hg hST hlink
  obtain ⟨f₀, hf₀⟩ := hfeas V G K g S T hq hg hST hlink
  obtain ⟨f, hf⟩ := hopt V G K g S T hq hg hST hlink ⟨f₀, hf₀⟩
  obtain ⟨π, lam, hπ, hcs⟩ := hdual V G K g S T f hq hg hST hlink hf
  obtain ⟨hω, hshort⟩ := hpos V G K g S T f π lam hq hg hST hlink hπ.1 hcs
  refine ⟨fun v => 1 + lam v, hω, fun κ => ?_⟩
  obtain ⟨𝓛, h𝓛, hcard⟩ := hmen V G K g S T f hq hg hST hlink hf.1 κ
  obtain ⟨hlk, hsh'⟩ := hsh V G K g S T f _ hq hg hST hlink hω hshort κ 𝓛 h𝓛
  exact ⟨𝓛, hlk, hcard, hsh'⟩
